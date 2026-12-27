import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s16891 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117653516124224) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 7231790286609372577804) (lf 1499191) (lf 1499191)) (lf 827437) (lf 1035947770123173978)) (node (node (lf 1155085) (lf 1035953265735155812) (lf 1155085) (lf 1155085)) (node (lf 1026937276964839556) (lf 8191246162823429537812) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3187075) (lf 15435874368)) (node (node (lf 85772310036618) (lf 137999849865254) (lf 85772310036618) (lf 85772310036618)) (node (lf 5839151171) (lf 882806693175001126) (lf 5839151171) (lf 5839151171)) (lf 3342663) (lf 1035926877187244076)) (node (node (lf 1026919682161262724) (lf 828744803935240200) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 69825498701915) (lf 14630838362) (lf 100059853570102))) (node (node (node (lf 1204363) (lf 1026932871938015304) (lf 1204363) (lf 1204363)) (node (lf 1414164371814629418) (lf 6272613637970259607564) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2023651) (lf 1117019160754192486)) (node (node (lf 13825556614) (lf 1130512367248523272) (lf 13825556614) (lf 13825556614)) (node (lf 57729259987013) (lf 999900282413105174) (lf 57729259987013) (lf 57729259987013)) (lf 3162383) (lf 13691076684)) (node (node (lf 121506840682637) (lf 134703463465030) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295916693) (lf 891806189405847594) (lf 14295916693) (lf 14295916693)) (lf 3408225) (lf 112155286831148)) (node (node (lf 1515685) (lf 7453205256490795139080) (lf 1515685) (lf 1515685)) (lf 23623114784) (lf 100064886702124) (lf 1116992771199598646))) (node (node (node (lf 9463472261) (lf 123153758814280) (lf 9463472261) (lf 9463472261)) (node (lf 5033746499) (lf 999876089398935564) (lf 5033746499) (lf 5033746499)) (lf 8121147495) (lf 12214255660)) (node (node (lf 14161240211) (lf 1130488178797658132) (lf 14161240211) (lf 14161240211)) (node (lf 981897982089117834) (lf 101165405028378) (lf 981897982089117834) (lf 981897982089117834)) (lf 3277083) (lf 15301689444)) (node (node (lf 6375858207) (lf 138002266128458) (lf 6375858207) (lf 6375858207)) (node (lf 9076798001593970114710) (lf 999907981276201030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251) (lf 112158642372652)) (node (node (lf 3154468903) (lf 101164197068808) (lf 3154468903) (lf 3154468903)) (lf 134155788370084) (lf 100064886784054) (lf 100064014712886))) (node (node (node (lf 1237127) (lf 1035940072937799756) (lf 1237127) (lf 1237127)) (node (lf 97926090784102505085681668) (lf 6272613642368306118676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 206716307161192) (lf 12080627764)) (node (node (lf 10256632915856606773254) (lf 1130512368456482842) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6375989319) (lf 882793494874718240) (lf 6375989319) (lf 6375989319)) (lf 3408183) (lf 8486322014807327686684)) (node (node (lf 6644097059) (lf 5534689829625983565832) (lf 6644097059) (lf 6644097059)) (node (lf 9224371956933029609626) (lf 999906876395864132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 360459) (lf 98960878862388)) (node (node (lf 169328347856932) (lf 882780301137838088) (lf 169328347856932) (lf 169328347856932)) (lf 135255433986214) (lf 112159514787904) (lf 112158642372666)))) (node (node (node (node (lf 548883) (lf 1035940071326974016) (lf 548883) (lf 548883)) (node (lf 101717107957911) (lf 666609717644263436) (lf 101717107957911) (lf 101717107957911)) (lf 69826438324303) (lf 1117012563684425818)) (node (node (lf 81000833945388945089052676) (lf 136347898544234) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 47834058006599) (lf 81371243282452) (lf 47834058006599) (lf 47834058006599)) (lf 3318163) (lf 14227767368)) (node (node (lf 119857170497674) (lf 137999850209318) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295916691) (lf 101166210678822) (lf 14295916691) (lf 14295916691)) (lf 3244363) (lf 100059853537324)) (node (node (lf 10846928735012479320070) (lf 8191029983444245594120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 105784551419033653416149022) (lf 15301927012) (lf 981884780365168694))) (node (node (node (lf 1597587) (lf 116555346772040) (lf 1597587) (lf 1597587)) (node (lf 12685058205) (lf 7453205258689818394636) (lf 12685058205) (lf 12685058205)) (lf 2056403) (lf 136348770959466)) (node (node (lf 1204243) (lf 137997836943368) (lf 1204243) (lf 1204243)) (node (lf 1477237857281687620) (lf 882787997316579350) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 3293455) (lf 125358687682646)) (node (node (lf 8117414157133615939724) (lf 138001997414462) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295802005) (lf 891806192090267690) (lf 14295802005) (lf 14295802005)) (lf 3457383) (lf 8456241196)) (node (node (lf 101166211170440) (lf 6272640657369000624136) (lf 101166211170440) (lf 101166211170440)) (lf 1843421) (lf 119856096297004) (lf 8486421108292781178934))) (node (node (node (lf 10000375941) (lf 8486457149184428113996) (lf 10000375941) (lf 10000375941)) (node (lf 14161584323) (lf 891789699013197836) (lf 14161584323) (lf 14161584323)) (lf 8523800663) (lf 14227767340)) (node (node (lf 10182981046450943836164) (lf 1130496975025029142) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5167996941) (lf 738678306798600224) (lf 5167996941) (lf 5167996941)) (lf 3244321) (lf 136354877866086)) (node (node (lf 53330676293661) (lf 138003608354910) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711950549) (lf 891820483057057854) (lf 16711950549) (lf 16711950549)) (lf 3187075) (lf 119853881704492)) (node (node (lf 7449468967) (lf 999900281473581064) (lf 7449468967) (lf 7449468967)) (lf 61029942616135) (lf 100064887128118) (lf 116553870213178))) (node (node (node (lf 9740205138888510980100) (lf 8486529211176512684116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 117111747289283) (lf 7453205263087864905748) (lf 117111747289283) (lf 117111747289283)) (lf 136905708437688) (lf 12214681654)) (node (node (lf 100065692762246) (lf 1130496975696117792) (lf 100065692762246) (lf 100065692762246)) (node (lf 1695943) (lf 909815092638990368) (lf 1695943) (lf 1695943)) (lf 3350935) (lf 85770363158556)) (node (node (lf 15235063971) (lf 828743704423596040) (lf 15235063971) (lf 15235063971)) (node (lf 14832853205) (lf 108859033976902) (lf 14832853205) (lf 14832853205)) (lf 12214951990) (lf 981883680853590068)) (node (node (lf 103915996995749) (lf 891787500392595464) (lf 103915996995749) (lf 103915996995749)) (lf 66527500755017) (lf 136348770959424) (lf 1035947767908483130)))) (node (node (node (node (lf 1138821) (lf 116556688949312) (lf 1138821) (lf 1138821)) (node (lf 1107986675685277846) (lf 828744804203675660) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 679987) (lf 1035951068658057312)) (node (node (lf 112160656171146) (lf 1130485978969063432) (lf 112160656171146) (lf 112160656171146)) (node (lf 98531217785703672605851654) (lf 7305631311597431685142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3211529) (lf 15435874376)) (node (node (lf 15944730714125) (lf 1130512369530224682) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698569923) (lf 91266444935206) (lf 14698569923) (lf 14698569923)) (lf 3490133) (lf 100062672109612)) (node (node (lf 88859811120685952352403462) (lf 6125012661583527231496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122610245099727) (lf 16644104312) (lf 1116992771199549494))) (node (node (node (lf 872488965) (lf 1035945568885194824) (lf 872488965) (lf 872488965)) (node (lf 69823350956087) (lf 828753600296828940) (lf 69823350956087) (lf 69823350956087)) (lf 1728691) (lf 10469572636)) (node (node (lf 10134659219) (lf 1130488178260787212) (lf 10134659219) (lf 10134659219)) (node (lf 58829979639883) (lf 999881587628425238) (lf 58829979639883) (lf 58829979639883)) (lf 3211543) (lf 123159932829786)) (node (node (lf 2214846487) (lf 16845226046) (lf 2214846487) (lf 2214846487)) (node (lf 12618104422856248672326) (lf 122058139484222) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309935) (lf 954875276826345516)) (node (node (lf 90067113590792198824411146) (lf 7305658325498614562824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15369789635) (lf 136348770959404) (lf 954863185017077814))) (node (node (node (lf 13221666949) (lf 963882477557563468) (lf 13221666949) (lf 13221666949)) (node (lf 15235342531) (lf 7305586274501646270484) (lf 15235342531) (lf 15235342531)) (lf 16712130775) (lf 868396)) (node (node (lf 117110136348821) (lf 137998776516630) (lf 117110136348821) (lf 117110136348821)) (node (lf 14832738501) (lf 101165807681568) (lf 14832738501) (lf 14832738501)) (lf 3227943) (lf 810733698323677212)) (node (node (lf 15033704604) (lf 5534653800828964536328) (lf 15033704604) (lf 15033704604)) (node (lf 16644833494) (lf 108859033698366) (lf 16644833494) (lf 16644833494)) (lf 3383707) (lf 125351439925292)) (node (node (lf 3959857203) (lf 891787497708175368) (lf 3959857203) (lf 3959857203)) (lf 108203214782563847118798918) (lf 119856096297018) (lf 125351036977210))) (node (node (node (lf 106507) (lf 1035945569153761366) (lf 106507) (lf 106507)) (node (lf 117111747289221) (lf 7305658332095684329492) (lf 117111747289221) (lf 117111747289221)) (lf 2007261) (lf 15301640250)) (node (node (lf 1269787) (lf 137999447605280) (lf 1269787) (lf 1269787)) (node (lf 14966972615) (lf 8191246171619522560036) (lf 14966972615) (lf 14966972615)) (lf 3522881) (lf 819754091852234796)) (node (node (lf 8338730055520019054755) (lf 8191020976244990836744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15101305037) (lf 1138752) (lf 98963160629300)) (node (node (lf 103916265447573) (lf 5534689831825006821388) (lf 103916265447573) (lf 103916265447573)) (lf 7449960523) (lf 112159515033676) (lf 1035951066443415610)))) (node (node (node (node (lf 1138823) (lf 125352782102592) (lf 1138823) (lf 1138823)) (node (lf 16711622839) (lf 6272586616372495335436) (lf 16711622839) (lf 16711622839)) (lf 2007267) (lf 1035953267949748324)) (node (node (lf 385031) (lf 1130496974085505032) (lf 385031) (lf 385031)) (node (lf 963883583311200390) (lf 7305658333195195957270) (lf 963883583311200390) (lf 963883583311200390)) (lf 3326217) (lf 116561923440716)) (node (node (lf 103914386186389) (lf 138000118644778) (lf 103914386186389) (lf 103914386186389)) (node (lf 186922681647172) (lf 891803993067012134) (lf 186922681647172) (lf 186922681647172)) (lf 3391835) (lf 125351036928044)) (node (node (lf 1368229) (lf 828750301493461000) (lf 1368229) (lf 1368229)) (lf 123160269340878) (lf 85771235573788) (lf 963870381587300406))) (node (node (node (lf 1409392645) (lf 1008926169741606984) (lf 1409392645) (lf 1409392645)) (node (lf 21475368992) (lf 101164465504268) (lf 21475368992) (lf 21475368992)) (lf 2007253) (lf 126454307012636)) (node (node (lf 10403111059) (lf 1130514566540247052) (lf 10403111059) (lf 10403111059)) (node (lf 99740291233317385788735498) (lf 720660606935629850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3326231) (lf 126458870415456)) (node (node (lf 4228112411) (lf 1130525565549002822) (lf 4228112411) (lf 4228112411)) (node (lf 16577650887) (lf 999906881764573252) (lf 16577650887) (lf 16577650887)) (lf 3252619) (lf 1026932871938015276)) (node (node (lf 11476942986) (lf 828755799051681800) (lf 11476942986) (lf 11476942986)) (lf 7047258149) (lf 963869285364187188) (lf 1026920777712959542))) (node (node (node (lf 188423) (lf 8486529206778466173004) (lf 188423) (lf 188423)) (node (lf 46734412161093) (lf 6272586620770541846548) (lf 46734412161093) (lf 46734412161093)) (lf 16577650871) (lf 12080185396)) (node (node (lf 954862087519248530) (lf 1130496975293464602) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1695823) (lf 882793492458749984) (lf 1695823) (lf 1695823)) (lf 3260715) (lf 85769020866588)) (node (node (lf 2617548835) (lf 828739306377019400) (lf 2617548835) (lf 2617548835)) (node (lf 52232909840411) (lf 7453376426261984362564) (lf 52232909840411) (lf 52232909840411)) (lf 1105931) (lf 136347495776300)) (node (node (lf 12148170899) (lf 74774173171720) (lf 12148170899) (lf 12148170899)) (lf 135255434215622) (lf 136348770959418) (lf 119852807815226))) (node (node (node (lf 1155211) (lf 1035947769519194202) (lf 1155211) (lf 1155211)) (node (lf 954875284410613892) (lf 891813891221798932) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438225983) (lf 14227767360)) (node (node (lf 85232590831888008332066826) (lf 137999716040740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15034073292) (lf 7305676356389798494246) (lf 15034073292) (lf 15034073292)) (lf 3211591) (lf 918833285130780716)) (node (node (lf 15369281699) (lf 5903633718300100444168) (lf 15369281699) (lf 15369281699)) (lf 14832738461) (lf 14228185172) (lf 954862084163272756)) (node (node (lf 9002857885867424759956) (lf 6124985642184786214924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 876645) (lf 981902375571374166) (lf 126452293746746))))) (node (node (node (node (node (lf 286725) (lf 7114129472) (lf 286725) (lf 286725)) (node (lf 30239992635415) (lf 7305577262904345001996) (lf 30239992635415) (lf 30239992635415)) (lf 630829) (lf 1035947770391609434)) (node (node (lf 24740152582149) (lf 1117018059967381604) (lf 24740152582149) (lf 24740152582149)) (node (lf 1630279) (lf 891794097059708948) (lf 1630279) (lf 1630279)) (lf 3195139) (lf 868416)) (node (node (lf 981870491076804746) (lf 1130514568285077542) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14430150867) (lf 891813892429758502) (lf 14430150867) (lf 14430150867)) (lf 3457353) (lf 98963160465452)) (node (node (lf 1368103) (lf 7231799291609604079624) (lf 1368103) (lf 1368103)) (lf 69825498701911) (lf 14630871130) (lf 100060390441014))) (node (node (node (lf 1335435) (lf 1035940071326974024) (lf 1335435) (lf 1335435)) (node (lf 1414164371814629402) (lf 828750301761896460) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2023635) (lf 126452897923174)) (node (node (lf 1140957193) (lf 1130514566271811592) (lf 1140957193) (lf 1140957193)) (node (lf 40136939708425) (lf 101165136936982) (lf 40136939708425) (lf 40136939708425)) (lf 3211535) (lf 126458065109076)) (node (node (lf 103914386137229) (lf 16443179112) (lf 103914386137229) (lf 103914386137229)) (node (lf 117112149942421) (lf 909820588183765034) (lf 117112149942421) (lf 117112149942421)) (lf 3440993) (lf 116553870213164)) (node (node (lf 1351817) (lf 720650714149552136) (lf 1351817) (lf 1351817)) (lf 1843423) (lf 112159514787884) (lf 954863182198407222))) (node (node (node (lf 10000343173) (lf 125351439925320) (lf 10000343173) (lf 10000343173)) (node (lf 6644392003) (lf 7305793435686459179020) (lf 6644392003) (lf 6644392003)) (lf 8121147479) (lf 475180)) (node (node (lf 7748434236364146507923) (lf 1130491477332590612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1679437) (lf 891813891624452122) (lf 1679437) (lf 1679437)) (lf 3326235) (lf 136354743648356)) (node (node (lf 1318945) (lf 138002266177610) (lf 1318945) (lf 1318945)) (node (lf 15101255893) (lf 108864000032838) (lf 15101255893) (lf 15101255893)) (lf 3473785) (lf 1026937269984591916)) (node (node (lf 4228243499) (lf 882806691161735176) (lf 4228243499) (lf 4228243499)) (lf 1099004218327990436) (lf 100064618414134) (lf 1116992771602710582))) (node (node (node (lf 1368199) (lf 1117004865827848268) (lf 1368199) (lf 1368199)) (node (lf 97926681079912863791333380) (lf 828750302298767380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 25233924214) (lf 12214288438)) (node (node (lf 10256777031044682629126) (lf 1130514567479771162) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7449731143) (lf 7453376406470775062560) (lf 7449731143) (lf 7449731143)) (lf 3359035) (lf 819740901202378780)) (node (node (lf 11208532131) (lf 5682263782215928414216) (lf 11208532131) (lf 11208532131)) (node (lf 9224362949183415074970) (lf 107759522349124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 12080701492) (lf 918833285130879028)) (node (node (lf 169328347856916) (lf 7453376393276635529224) (lf 169328347856916) (lf 169328347856916)) (lf 1108012517094375590) (lf 119856096297024) (lf 116556688949306)))) (node (node (node (node (lf 548899) (lf 112157300195392) (lf 548899) (lf 548899)) (node (lf 101717107859607) (lf 666609718046916620) (lf 101717107859607) (lf 101717107859607)) (lf 13503584176538181550126) (lf 119855828156506)) (node (node (lf 85771370446980) (lf 1130480481410842632) (lf 85771370446980) (lf 85771370446980)) (node (lf 56630151028807) (lf 5903651740395191353366) (lf 56630151028807) (lf 56630151028807)) (lf 3514795) (lf 14630469704)) (node (node (lf 1286173) (lf 137999850258470) (lf 1286173) (lf 1286173)) (node (lf 14698602707) (lf 101166210727974) (lf 14698602707) (lf 14698602707)) (lf 3260747) (lf 918834384642424876)) (node (node (lf 10847144907794593103878) (lf 675614717875765256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 105785658228184424664121374) (lf 15301959780) (lf 1026920777309962294))) (node (node (node (lf 1597603) (lf 981902372551442504) (lf 1597603) (lf 1597603)) (node (lf 12685050012) (lf 8191075021639542636556) (lf 12685050012) (lf 12685050012)) (lf 2056371) (lf 136348771008632)) (node (node (lf 1543675923) (lf 137997836992520) (lf 1543675923) (lf 1543675923)) (node (lf 1477237857281671176) (lf 7453376400973216923670) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3195157) (lf 126458199326806)) (node (node (lf 8117414155484147122316) (lf 138002265882686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9003002017000365523092) (lf 107764488110142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309929) (lf 116553870278700)) (node (node (lf 1400875) (lf 828753600028393480) (lf 1400875) (lf 1400875)) (lf 1843361) (lf 125353386082348) (lf 918834386655871030))) (node (node (node (lf 11074117765) (lf 954875278302806092) (lf 11074117765) (lf 11074117765)) (node (lf 15235326147) (lf 909804097522712588) (lf 15235326147) (lf 15235326147)) (lf 8523800631) (lf 14630469676)) (node (node (lf 99516339626131) (lf 137998776123414) (lf 99516339626131) (lf 99516339626131)) (node (lf 13758980293) (lf 828753601639006240) (lf 13758980293) (lf 13758980293)) (lf 3277089) (lf 15436071014)) (node (node (lf 10625756950164884652048) (lf 16442572904) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 136354475983060) (lf 107759119401022) (lf 136354475983060) (lf 136354475983060)) (lf 3219847) (lf 1026943867054456876)) (node (node (lf 7449600047) (lf 101164197412872) (lf 7449600047) (lf 7449600047)) (lf 61029942616103) (lf 1116992772475125814) (lf 117653516058682))) (node (node (node (lf 9740205138888510980100) (lf 9150611997831264501844) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125907840311491) (lf 8191075026037589147668) (lf 125907840311491) (lf 125907840311491)) (lf 2056411) (lf 12214845494)) (node (node (lf 117657878806662) (lf 137999447212064) (lf 117657878806662) (lf 117657878806662)) (node (lf 1827023) (lf 999887085186564128) (lf 1827023) (lf 1827023)) (lf 3375425) (lf 85770363207708)) (node (node (lf 11476983971) (lf 7231790284410349322248) (lf 11476983971) (lf 11476983971)) (node (lf 14832853197) (lf 999910174930747466) (lf 14832853197) (lf 14832853197)) (lf 1105978) (lf 1008905279020466228)) (node (node (lf 103915996995733) (lf 8191264170624869285896) (lf 103915996995733) (lf 103915996995733)) (lf 66527500738633) (lf 9329164352) (lf 119853881704506)))) (node (node (node (node (lf 1204357) (lf 117656200593472) (lf 1204357) (lf 1204357)) (node (lf 1107986675685179542) (lf 7305586270103599759372) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1666396739890462770) (lf 1117015861950873696)) (node (node (lf 253969) (lf 1130488177992351752) (lf 253969) (lf 253969)) (node (lf 98531217821735768226848774) (lf 720658410730946582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3227913) (lf 868424)) (node (node (lf 18143888187405) (lf 1130514568553513002) (lf 18143888187405) (lf 18143888187405)) (node (lf 14698569875) (lf 7305793449980110340134) (lf 14698569875) (lf 14698569875)) (lf 3539285) (lf 100064014286892)) (node (node (lf 12282290339) (lf 828747002958528520) (lf 12282290339) (lf 12282290339)) (lf 1008928926708973774) (lf 16644137080) (lf 100064014319670))) (node (node (node (lf 1409359877) (lf 117654858416200) (lf 1409359877) (lf 1409359877)) (node (lf 69823216705591) (lf 7305658327697637818380) (lf 69823216705591) (lf 69823216705591)) (lf 9224480056518695862450) (lf 116558702215196)) (node (node (lf 10403094675) (lf 1130491476795719692) (lf 10403094675) (lf 10403094675)) (node (lf 58829979607107) (lf 6125039693076896153626) (lf 58829979607107) (lf 58829979607107)) (lf 3227927) (lf 126458467762266)) (node (node (lf 4228128799) (lf 1103503967650562116) (lf 4228128799) (lf 4228128799)) (node (lf 14430134471) (lf 12348883006) (lf 14430134471) (lf 14430134471)) (lf 3482023) (lf 963882476215304236)) (node (node (lf 90068884532267570048622602) (lf 7453232278088559411208) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15369789603) (lf 9329164332) (lf 8486466144289054965814))) (node (node (node (lf 13221798021) (lf 963882478899740748) (lf 13221798021) (lf 13221798021)) (node (lf 15235375299) (lf 675621314945531924) (lf 15235375299) (lf 15235375299)) (lf 16712130743) (lf 16643981356)) (node (node (lf 117110136283269) (lf 1130491477735243802) (lf 117110136283269) (lf 117110136283269)) (node (lf 13758931085) (lf 891813892027105312) (lf 13758931085) (lf 13758931085)) (lf 3260711) (lf 819740897712635932)) (node (node (lf 15033704604) (lf 5682227753418909384712) (lf 15033704604) (lf 15033704604)) (node (lf 16644833492) (lf 122052770775102) (lf 16644833492) (lf 16644833492)) (lf 3408255) (lf 1117018059967332396)) (node (node (lf 3959873587) (lf 909801896486092808) (lf 3959873587) (lf 3959873587)) (lf 108203214782563847118798886) (lf 125353654517818) (lf 126450682822714))) (node (node (node (lf 221195) (lf 1035945570495938646) (lf 221195) (lf 221195)) (node (lf 125907840311429) (lf 747678908983590932) (lf 125907840311429) (lf 125907840311429)) (lf 2007229) (lf 868410)) (node (node (lf 50031738724379) (lf 1130496975964553252) (lf 50031738724379) (lf 50031738724379)) (node (lf 1695949) (lf 891802893152731172) (lf 1695949) (lf 1695949)) (lf 3547567) (lf 98959939239980)) (node (node (lf 1351717) (lf 666607518621007880) (lf 1351717) (lf 1351717)) (lf 15101304989) (lf 1105992) (lf 98964502806580)) (node (node (lf 101716973625493) (lf 5682263784414951669772) (lf 101716973625493) (lf 101716973625493)) (lf 7449960491) (lf 1117004867103031372) (lf 125351439925306)))) (node (node (node (node (lf 1204359) (lf 126452293746752) (lf 1204359) (lf 1204359)) (node (lf 16711622837) (lf 828747003226963980) (lf 16711622837) (lf 16711622837)) (lf 2007251) (lf 1117018061242564708)) (node (node (lf 81605370723245044590002182) (lf 134702523547656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1035941177349128326) (lf 7453250300183650320406) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3178765) (lf 117661435084876)) (node (node (lf 103914386186381) (lf 138000118693930) (lf 103914386186381) (lf 103914386186381)) (node (lf 186922681647124) (lf 909818391173873702) (lf 186922681647124) (lf 186922681647124)) (lf 3277151) (lf 7114014764)) (node (node (lf 12416508069) (lf 720650711330979848) (lf 12416508069) (lf 12416508069)) (lf 122610177982670) (lf 85771235688476) (lf 1026920777310011446))) (node (node (node (lf 4630618117) (lf 1035947767908483144) (lf 4630618117) (lf 4630618117)) (node (lf 1597507) (lf 891813890684928012) (lf 1597507) (lf 1597507)) (lf 2007221) (lf 10469851164)) (node (node (lf 12013723795) (lf 1130525561656688652) (lf 12013723795) (lf 12013723795)) (node (lf 927853687049044106) (lf 7305631313796454940698) (lf 927853687049044106) (lf 927853687049044106)) (lf 3162395) (lf 15033253984)) (node (node (lf 6375596059) (lf 134703462809670) (lf 6375596059) (lf 6375596059)) (node (lf 14430036119) (lf 107764488405060) (lf 14430036119) (lf 14430036119)) (lf 3375481) (lf 1035940071326973996)) (node (node (lf 11476942986) (lf 765686707604766728) (lf 11476942986) (lf 11476942986)) (lf 57731139018789) (lf 981883683873701940) (lf 1026920779055136822))) (node (node (node (lf 319495) (lf 1026932872340865100) (lf 319495) (lf 319495)) (node (lf 55530505183301) (lf 828747003763834900) (lf 55530505183301) (lf 55530505183301)) (lf 1117028512710705334) (lf 126455917625396)) (node (node (lf 954862087049461892) (lf 138001058578458) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5302214727) (lf 999887084515213344) (lf 5302214727) (lf 5302214727)) (lf 3375413) (lf 819740897981153308)) (node (node (lf 2885984291) (lf 7231754255613330292744) (lf 2885984291) (lf 2885984291)) (node (lf 1558297154224275482) (lf 8191246189211708604484) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 10469212167) (lf 8456585260)) (node (node (lf 12282388643) (lf 7305793433487435923464) (lf 12282388643) (lf 12282388643)) (lf 135255434215590) (lf 9060728890) (lf 8456306746))) (node (node (node (lf 1269899) (lf 119855224012890) (lf 1269899) (lf 1269899)) (node (lf 1026932878448541828) (lf 101165002719252) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1720444884563640414) (lf 14362001472)) (node (node (lf 85232590957989897477251082) (lf 1130496976098770982) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1728595) (lf 7453250308979743342630) (lf 1728595) (lf 1728595)) (lf 3227975) (lf 954862082686615596)) (node (node (lf 12148056197) (lf 6051207670890045292552) (lf 12148056197) (lf 12148056197)) (lf 8265136760400524181660) (lf 14228217940) (lf 954862085505450036)) (node (node (lf 9002839869819446395028) (lf 6272559594774731063308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 876621) (lf 1026938371845161046) (lf 8456585274))))) (node (node (node (node (node (lf 548869) (lf 8456306752) (lf 548869) (lf 548869)) (node (lf 34638307581975) (lf 7453151215494289850380) (lf 34638307581975) (lf 34638307581975)) (lf 69826438324327) (lf 119855827992666)) (node (node (lf 42334217805837) (lf 125352782151780) (lf 42334217805837) (lf 42334217805837)) (node (lf 47833655337027) (lf 909808495569223700) (lf 47833655337027) (lf 47833655337027)) (lf 3227907) (lf 1032256)) (node (node (lf 119857237680266) (lf 1130525563401519142) (lf 119857237680266) (lf 119857237680266)) (node (lf 14698586323) (lf 909828290939273254) (lf 14698586323) (lf 14698586323)) (lf 3162443) (lf 98964502642732)) (node (node (lf 30239724199971) (lf 7305586267904576503816) (lf 30239724199971) (lf 30239724199971)) (lf 52232909938767) (lf 15033491552) (lf 954863182198292534))) (node (node (node (lf 1597579) (lf 112157300195400) (lf 1597579) (lf 1597579)) (node (lf 1414164371814563866) (lf 720652910354235404) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 2023603) (lf 126452293746699)) (node (node (lf 2214731789) (lf 1130525561388253192) (lf 2214731789) (lf 2214731789)) (node (lf 57729259986953) (lf 891795194289569814) (lf 57729259986953) (lf 57729259986953)) (lf 3244303) (lf 119861129461846)) (node (node (lf 6936696433977169445004) (lf 16845832296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14832804037) (lf 999892582073352234) (lf 14832804037) (lf 14832804037)) (lf 3490145) (lf 125351036977196)) (node (node (lf 12416491657) (lf 7305649318299359805448) (lf 12416491657) (lf 12416491657)) (lf 15101321377) (lf 116557292929068) (lf 963870381587365942))) (node (node (node (lf 11074084997) (lf 126450951569480) (lf 11074084997) (lf 11074084997)) (node (lf 13356277955) (lf 882782499758440460) (lf 13356277955) (lf 13356277955)) (lf 8121147447) (lf 589868)) (node (node (lf 1220629) (lf 134700107366420) (lf 1220629) (lf 1220629)) (node (lf 5167996997) (lf 891797393312825370) (lf 5167996997) (lf 5167996997)) (lf 3178785) (lf 15301853284)) (node (node (lf 35736342732817) (lf 134705073422430) (lf 35736342732817) (lf 35736342732817)) (node (lf 16711868629) (lf 108864000081990) (lf 16711868629) (lf 16711868629)) (lf 3506553) (lf 116555346772012)) (node (node (lf 7449468971) (lf 891813890416492552) (lf 7449468971) (lf 7449468971)) (lf 134155788124324) (lf 1026920779927552054) (lf 4832362554))) (node (node (node (lf 1630343) (lf 112158642618444) (lf 1630343) (lf 1630343)) (node (lf 97926681115941660810297348) (lf 720657308400746516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 25233924200) (lf 12214337590)) (node (node (lf 84023517546408279781031942) (lf 1130525562596212762) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449862223) (lf 8191246169420499304480) (lf 7449862223) (lf 7449862223)) (lf 3391803) (lf 819740902544556060)) (node (node (lf 11476967587) (lf 5903624711100845686792) (lf 11476967587) (lf 11476967587)) (node (lf 9224371956382669815962) (lf 909835983359918150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 12080734260) (lf 954862082686713908)) (node (node (lf 1387137825643986964) (lf 8191246156226359771144) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66527500755045) (lf 126453166161984) (lf 117656200593466)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158642372672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828762948696850582) (lf 5682272791614206427148) (lf 828762948696850582) (lf 828762948696850582)) (lf 974931) (lf 119856096591962)) (node (node (lf 918820095354028164) (lf 1103463281693196296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 56630687899719) (lf 828747003898052630) (lf 56630687899719) (lf 56630687899719)) (lf 3383707) (lf 15033172040)) (node (node (lf 18143888236565) (lf 138001058709546) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430134467) (lf 891803990382592038) (lf 14430134467) (lf 14430134467)) (lf 3342667) (lf 1026920777309929516)) (node (node (lf 10847144912192639614982) (lf 675614718278418440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 105785658223678075989245982) (lf 15436144742) (lf 1035927976698921014))) (node (node (node (lf 7158066364012550996100) (lf 1008923970718318664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35738356244535) (lf 720652913172807692) (lf 35738356244535) (lf 35738356244535)) (lf 1859795) (lf 10469343260)) (node (node (lf 1812111379) (lf 1103463281961631756) (lf 1812111379) (lf 1812111379)) (node (lf 1663051) (lf 8191246163922941165590) (lf 1663051) (lf 1663051)) (lf 3227925) (lf 14362165334)) (node (node (lf 8117414157133615890572) (lf 138003608223806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1761367) (lf 108863999754302) (lf 1761367) (lf 1761367)) (lf 3342697) (lf 117653516124204)) (node (node (lf 32438747504683) (lf 747672309095251976) (lf 32438747504683) (lf 32438747504683)) (lf 7181492323) (lf 126453166161964) (lf 918834387998048310))) (node (node (node (lf 13221601413) (lf 9150539935839179931724) (lf 13221601413) (lf 13221601413)) (node (lf 13624729795) (lf 999876090070286348) (lf 13624729795) (lf 13624729795)) (lf 7986798679) (lf 15033172012)) (node (node (lf 117108525670547) (lf 1130514567211335702) (lf 117108525670547) (lf 117108525670547)) (node (lf 14832738507) (lf 7305658338692754096160) (lf 14832738507) (lf 14832738507)) (lf 3162407) (lf 16643981418)) (node (node (lf 1319068) (lf 16845226088) (lf 1319068) (lf 1319068)) (node (lf 15034138836) (lf 999907975236206654) (lf 15034138836) (lf 15034138836)) (lf 3416479) (lf 123152416636972)) (node (node (lf 1466419) (lf 101164197462024) (lf 1466419) (lf 1466419)) (lf 57731273252903) (lf 100064887291958) (lf 119852807749690))) (node (node (node (lf 1188989884648439812) (lf 8486484176279750525014) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 125908377182403) (lf 7305649324896429572116) (lf 125908377182403) (lf 125908377182403)) (lf 2056413) (lf 524346)) (node (node (lf 963870385950048390) (lf 1130514567882424352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13893198023) (lf 828753601907441700) (lf 13893198023) (lf 13893198023)) (lf 3408193) (lf 85769021095964)) (node (node (lf 12013854883) (lf 7305577260705321746440) (lf 12013854883) (lf 12013854883)) (node (lf 14832853149) (lf 111058057232458) (lf 14832853149) (lf 14832853149)) (lf 1138746) (lf 98963160563764)) (node (node (lf 99517816152213) (lf 999873891047030792) (lf 99517816152213) (lf 99517816152213)) (lf 1621361843598311524) (lf 136348502523976) (lf 1117012562409111610)))) (node (node (node (node (lf 1335429) (lf 119855223881792) (lf 1335429) (lf 1335429)) (node (lf 1107986125593821334) (lf 675616916899020812) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2023669) (lf 1117015862219309152)) (node (node (lf 385041) (lf 1130491476527284232) (lf 385041) (lf 385041)) (node (lf 98531217821735768159698950) (lf 738672809240461334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3260681) (lf 16643981384)) (node (node (lf 88521223397517) (lf 1130525563669954602) (lf 88521223397517) (lf 88521223397517)) (node (lf 1744981) (lf 882796793409601574) (lf 1744981) (lf 1744981)) (lf 3359063) (lf 4295442476)) (node (node (lf 15503646887) (lf 7305604282303086018568) (lf 15503646887) (lf 15503646887)) (lf 123160269373654) (lf 1106046) (lf 100060390490166))) (node (node (node (lf 2483101701) (lf 1117010363385823304) (lf 2483101701) (lf 2483101701)) (node (lf 21475369022) (lf 765688906628022284) (lf 21475369022) (lf 21475369022)) (lf 2040053) (lf 119857237147676)) (node (node (lf 12013707411) (lf 1130494775330652172) (lf 12013707411) (lf 12013707411)) (node (lf 99739700883462732043010058) (lf 6272613645666841002010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3277079) (lf 14630764634)) (node (node (lf 6375612447) (lf 1130514570432561222) (lf 6375612447) (lf 6375612447)) (node (lf 14967038151) (lf 12348932158) (lf 14967038151) (lf 14967038151)) (lf 3359091) (lf 981896874993221676)) (node (node (lf 90068884532267569981440010) (lf 747672311913824264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1035953273856082082) (lf 819754097556504628) (lf 963870384271835190))) (node (node (node (lf 1105927) (lf 981896876067078220) (lf 1105927) (lf 1105927)) (node (lf 1613893) (lf 5903651739295679725588) (lf 1613893) (lf 1613893)) (lf 16577781975) (lf 1032236)) (node (node (lf 810733704834072708) (lf 1130493676758532122) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14832738445) (lf 999900283084193824) (lf 14832738445) (lf 14832738445)) (lf 3309863) (lf 85766739165212)) (node (node (lf 1835169) (lf 5903588682303826657288) (lf 1835169) (lf 1835169)) (node (lf 1794139) (lf 122053173428286) (lf 1794139) (lf 1794139)) (lf 3506559) (lf 125352782102572)) (node (node (lf 12282405043) (lf 999873890375680008) (lf 12282405043) (lf 12282405043)) (lf 127008828350631) (lf 126453166161978) (lf 136347495432250))) (node (node (node (lf 352267) (lf 8486511200076538052698) (lf 352267) (lf 352267)) (node (lf 125908377182341) (lf 7305676346494193844244) (lf 125908377182341) (lf 125908377182341)) (lf 1810621) (lf 16643981370)) (node (node (lf 50031738740763) (lf 137999715647524) (lf 50031738740763) (lf 50031738740763)) (node (lf 1843407) (lf 999889284209819684) (lf 1843407) (lf 1843407)) (lf 3195205) (lf 98960341893164)) (node (node (lf 55528894341157) (lf 666607519023661064) (lf 55528894341157) (lf 55528894341157)) (lf 14832804045) (lf 1138760) (lf 918833287144243252)) (node (node (lf 103915996881045) (lf 5903624713299868942348) (lf 103915996881045) (lf 103915996881045)) (lf 7181262891) (lf 981901276059746388) (lf 125352782102586)))) (node (node (node (node (lf 1335431) (lf 8456585280) (lf 1335431) (lf 1335431)) (node (lf 136351858475188) (lf 693631312589963276) (lf 136351858475188) (lf 136351858475188)) (lf 2007219) (lf 126453166194790)) (node (node (lf 1695883) (lf 138001058430984) (lf 1695883) (lf 1695883)) (node (lf 1035945575395639430) (lf 891813891356016662) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3195149) (lf 125358016593996)) (node (node (lf 103914654638229) (lf 16443179070) (lf 103914654638229) (lf 103914654638229)) (node (lf 186922681532436) (lf 909818391576526886) (lf 186922681532436) (lf 186922681532436)) (lf 3318163) (lf 8456192044)) (node (node (lf 1515687) (lf 7231844327605877866504) (lf 1515687) (lf 1515687)) (lf 1843297) (lf 1026906486276390940) (lf 1035927976698970166))) (node (node (node (lf 4630683653) (lf 119855223881800) (lf 4630683653) (lf 4630683653)) (node (lf 4765294659) (lf 101164465848332) (lf 4765294659) (lf 4765294659)) (lf 2023543) (lf 10470015004)) (node (node (lf 14161207443) (lf 134699570495500) (lf 14161207443) (lf 14161207443)) (node (lf 981897982156300426) (lf 828753601236353050) (lf 981897982156300426) (lf 981897982156300426)) (lf 3195163) (lf 15033417824)) (node (node (lf 4228112407) (lf 138001997742150) (lf 4228112407) (lf 4228112407)) (node (lf 122609976631495) (lf 107764488454212) (lf 122609976631495) (lf 122609976631495)) (lf 3408249) (lf 112157300195372)) (node (node (lf 24741897609229) (lf 7231889363602151653384) (lf 24741897609229) (lf 24741897609229)) (lf 125909316706469) (lf 100059450884103) (lf 1035927976967716918))) (node (node (node (lf 581639) (lf 9150611993433217990732) (lf 581639) (lf 581639)) (node (lf 55531042054213) (lf 693635710636474388) (lf 55531042054213) (lf 55531042054213)) (lf 2039929) (lf 12080463924)) (node (node (lf 7822230220957683957892) (lf 137999044558874) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6375989323) (lf 7305793446681575456800) (lf 6375989323) (lf 6375989323)) (lf 3391797) (lf 819740898383806492)) (node (node (lf 2886000675) (lf 7305541231908302716936) (lf 2886000675) (lf 2886000675)) (node (lf 9224371956933029675210) (lf 891820485338775620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 10470088732) (lf 819754092523339828)) (node (node (lf 12282388627) (lf 8191237149027105013768) (lf 12282388627) (lf 12282388627)) (lf 127008761233574) (lf 9329164346) (lf 1035940071326974010))) (node (node (node (lf 1400971) (lf 1117012562812010586) (lf 1400971) (lf 1400971)) (node (lf 1026937276495052932) (lf 882786897804951572) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1720444884563640382) (lf 14630469696)) (node (node (lf 85232590957989897410068490) (lf 134702523793446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6107603027) (lf 765703203500408870) (lf 6107603027) (lf 6107603027)) (lf 3260743) (lf 981883680853491756)) (node (node (lf 15369412773) (lf 6124994647185017716744) (lf 15369412773) (lf 15369412773)) (lf 1826911) (lf 14362402902) (lf 981883683269722164)) (node (node (lf 9002857884217955877012) (lf 828743704692031500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 876589) (lf 1035945571099918422) (lf 136347898544186))))) (node (node (node (node (node (lf 286739) (lf 963882476215304256) (lf 286739) (lf 286739)) (node (lf 11437512784544503578662) (lf 8191020978444014092300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61030076833839) (lf 119856096428122)) (node (node (lf 80999653353768227677749252) (lf 1117019159881777254) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56629748359235) (lf 999880488116797460) (lf 56629748359235) (lf 56629748359235)) (lf 3260675) (lf 13690830920)) (node (node (lf 981870491076804746) (lf 134701315325990) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14295916739) (lf 999900283486847014) (lf 14295916739) (lf 14295916739)) (lf 3195211) (lf 100059450884140)) (node (node (lf 56628540203047) (lf 7453160220494521352200) (lf 56628540203047) (lf 56628540203047)) (lf 69825364451415) (lf 15033524320) (lf 963870381587251254))) (node (node (node (lf 1335443) (lf 112158642372680) (lf 1335443) (lf 1335443)) (node (lf 1414162721943142426) (lf 7305631306099873546252) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2056419) (lf 126453166358630)) (node (node (lf 2214731785) (lf 134699302060040) (lf 2214731785) (lf 2214731785)) (node (lf 57729259970569) (lf 7305793441184017317910) (lf 57729259970569) (lf 57729259970569)) (lf 3260687) (lf 123159664394326)) (node (node (lf 8117288054694580748428) (lf 16443179118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14832803989) (lf 891806191687614506) (lf 14832803989) (lf 14832803989)) (lf 3514795) (lf 7114063916)) (node (node (lf 1515657) (lf 738665112659066888) (lf 1515657) (lf 1515657)) (lf 15101321377) (lf 117656804573228) (lf 100064014434358))) (node (node (node (lf 13221568645) (lf 8412670172889455689804) (lf 13221568645) (lf 13221568645)) (node (lf 13624713411) (lf 7453376395475658784780) (lf 13624713411) (lf 13624713411)) (lf 8523800679) (lf 13690830892)) (node (node (lf 46732801187861) (lf 137998642249748) (lf 46732801187861) (lf 46732801187861)) (node (lf 42336231399437) (lf 7305649331493499338784) (lf 42336231399437) (lf 42336231399437)) (lf 3211553) (lf 15435907174)) (node (node (lf 53328528777233) (lf 138003608305758) (lf 53328528777233) (lf 53328528777233)) (node (lf 16711950551) (lf 111063023288394) (lf 16711950551) (lf 16711950551)) (lf 3539321) (lf 117654858416172)) (node (node (lf 4228243495) (lf 909828288926007304) (lf 4228243495) (lf 4228243495)) (lf 1892455) (lf 1035927979182309430) (lf 112155286831162))) (node (node (node (lf 1188959098322862084) (lf 1117004866230616140) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97926681115943859833552900) (lf 7305631310497920057364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712130745) (lf 125356540198966)) (node (node (lf 118209782145171) (lf 137999044952090) (lf 118209782145171) (lf 118209782145171)) (node (lf 1695947) (lf 891800694129475616) (lf 1695947) (lf 1695947)) (lf 3440955) (lf 85766202408988)) (node (node (lf 12013838499) (lf 6124985639985762959368) (lf 12013838499) (lf 12013838499)) (node (lf 15101305051) (lf 909835983762571334) (lf 15101305051) (lf 15101305051)) (lf 12214919222) (lf 963869282075672628)) (node (node (lf 169328347742228) (lf 891787499989942280) (lf 169328347742228) (lf 169328347742228)) (lf 57731273498697) (lf 9329000512) (lf 1026940568519524410)))) (node (node (node (node (lf 1106053) (lf 1008922871206674496) (lf 1106053) (lf 1106053)) (node (lf 1107986675685277862) (lf 5903633720499123699724) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 974899) (lf 1026943869403299936)) (node (node (lf 112159649513604) (lf 1103464381204840456) (lf 112159649513604) (lf 112159649513604)) (node (lf 98530627489893313900199942) (lf 828750302432985110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3178761) (lf 15301640264)) (node (node (lf 18143888236557) (lf 138000118300714) (lf 18143888236557) (lf 18143888236557)) (node (lf 14430134419) (lf 999890383050096678) (lf 14430134419) (lf 14430134419)) (lf 3391829) (lf 1035927976698888236)) (node (node (lf 10847144912193109417990) (lf 5903651732698609958920) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 123710025195735) (lf 868363) (lf 100062672142390))) (node (node (node (lf 1089541) (lf 1026938369496236104) (lf 1089541) (lf 1089541)) (node (lf 69823350956091) (lf 7305649320498383061004) (lf 69823350956091) (lf 69823350956091)) (lf 1859763) (lf 10469457948)) (node (node (lf 1812127763) (lf 1130484879725854732) (lf 1812127763) (lf 1812127763)) (node (lf 58829979623499) (lf 909809595080851478) (lf 58829979623499) (lf 58829979623499)) (lf 3162391) (lf 14362329174)) (node (node (lf 2214846491) (lf 16845176894) (lf 2214846491) (lf 2214846491)) (node (lf 52232641372183) (lf 111063023042622) (lf 52232641372183) (lf 52232641372183)) (lf 3285391) (lf 126450682888236)) (node (node (lf 58827831877675) (lf 7231871349203642138632) (lf 58827831877675) (lf 58827831877675)) (lf 15504023779) (lf 9329000492) (lf 8486457137089800208438))) (node (node (node (lf 11074183301) (lf 8486466156383682871372) (lf 11074183301) (lf 11074183301)) (node (lf 14161600707) (lf 5682272796012252938260) (lf 14161600707) (lf 14161600707)) (lf 16712130791) (lf 15301640236)) (node (node (lf 117110136283283) (lf 1130525562327777302) (lf 117110136283283) (lf 117110136283283)) (node (lf 13758980237) (lf 747685506053357600) (lf 13758980237) (lf 13758980237)) (lf 3211559) (lf 1032298)) (node (node (lf 15033704604) (lf 5460866824533992112136) (lf 15033704604) (lf 15033704604)) (node (lf 16644751572) (lf 108858631045182) (lf 16644751572) (lf 16644751572)) (lf 3359103) (lf 1035953265466703916)) (node (node (lf 3691421747) (lf 882780298319216648) (lf 3691421747) (lf 3691421747)) (lf 61029808136231) (lf 9328656442) (lf 123151745286202))) (node (node (node (lf 9195012228) (lf 8486511197877514797142) (lf 9195012228) (lf 9195012228)) (node (lf 125908377247941) (lf 828753600833699860) (lf 125908377247941) (lf 125908377247941)) (lf 2056381) (lf 13690830906)) (node (node (lf 117659959222406) (lf 134700912672800) (lf 117659959222406) (lf 117659959222406)) (node (lf 14966972619) (lf 7305658340891777351716) (lf 14966972619) (lf 14966972619)) (lf 3440961) (lf 918820093004709916)) (node (node (lf 15235080355) (lf 7453151213295266594824) (lf 15235080355) (lf 15235080355)) (lf 15101305045) (lf 1105984) (lf 963869282075738164)) (node (node (lf 103916265447589) (lf 74774173515784) (lf 103916265447589) (lf 103916265447589)) (lf 1621361843598295112) (lf 136348770959432) (lf 119855223881786)))) (node (node (node (node (lf 1597573) (lf 125351439925312) (lf 1597573) (lf 1597573)) (node (lf 12416639157) (lf 6125012663782550487052) (lf 12416639157) (lf 12416639157)) (lf 2056437) (lf 1035953267681312868)) (node (node (lf 647185) (lf 1130494775062216712) (lf 647185) (lf 647185)) (node (lf 127008023109831) (lf 828753600967917590) (lf 127008023109831) (lf 127008023109831)) (lf 3293449) (lf 1032264)) (node (node (lf 103914654638235) (lf 134701583761450) (lf 103914654638235) (lf 103914654638235)) (node (lf 46734814781461) (lf 7453376409769309945894) (lf 46734814781461) (lf 46734814781461)) (lf 3490135) (lf 112155286781996)) (node (node (lf 1035927981061849222) (lf 7453178234893030866952) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 123160269373646) (lf 1138814) (lf 954863182198341686))) (node (node (node (lf 4630585349) (lf 117656200593480) (lf 4630585349) (lf 4630585349)) (node (lf 175926223028256) (lf 7305676342096147333132) (lf 175926223028256) (lf 175926223028256)) (lf 2007269) (lf 125354795368476)) (node (node (lf 14161191059) (lf 137998105034764) (lf 14161191059) (lf 14161191059)) (node (lf 99740291179273090748661770) (lf 828750302701420570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3293463) (lf 125359358771296)) (node (node (lf 2080595991) (lf 1103503967784779846) (lf 2080595991) (lf 2080595991)) (node (lf 14967038103) (lf 891820490707484740) (lf 14967038103) (lf 14967038103)) (lf 3506547) (lf 1008918473160097836)) (node (node (lf 1400970) (lf 747672312316477448) (lf 1400970) (lf 1400970)) (lf 1876069) (lf 98965106786356) (lf 981884782781349942))) (node (node (node (lf 73735) (lf 1008918473831350348) (lf 73735) (lf 73735)) (node (lf 42336097181763) (lf 6125012668180596998164) (lf 42336097181763) (lf 42336097181763)) (lf 16577781943) (lf 12080119860)) (node (node (lf 954848892909928580) (lf 1130494776270176282) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 990904631520952460) (lf 101165808025632) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195179) (lf 918820090991181852)) (node (node (lf 1335331) (lf 6272523563778688778248) (lf 1335331) (lf 1335331)) (node (lf 52232909905995) (lf 7382827070) (lf 52232909905995) (lf 52232909905995)) (lf 3539327) (lf 126450951569452)) (node (node (lf 12148170915) (lf 74773770518536) (lf 12148170915) (lf 12148170915)) (lf 135805189808295) (lf 9060565050) (lf 117653516124218))) (node (node (node (lf 614411) (lf 1035947768177016922) (lf 614411) (lf 614411)) (node (lf 1026937276964839618) (lf 765693307493105684) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 137455329837244) (lf 1032250)) (node (node (lf 85231410240267290920763402) (lf 134701181108260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1843405) (lf 828755801064947750) (lf 1843405) (lf 1843405)) (lf 3162439) (lf 98960878764076)) (node (node (lf 12148056227) (lf 5682272789415183171592) (lf 12148056227) (lf 12148056227)) (lf 14832803997) (lf 13691314252) (lf 918833288486420532)) (node (node (lf 9002857885867424759972) (lf 6051198665889813790732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 61030076604459) (lf 1117009265149542484) (lf 126450951569466)))) (node (node (node (node (lf 1597575) (lf 136347898544192) (lf 1597575) (lf 1597575)) (node (lf 34638576050203) (lf 7305604284502109274124) (lf 34638576050203) (lf 34638576050203)) (lf 2056439) (lf 1117019160485757030)) (node (node (lf 1695879) (lf 137997836599304) (lf 1695879) (lf 1695879)) (node (lf 1035945575865442438) (lf 909828289865531414) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 3244301) (lf 126457528238156)) (node (node (lf 103914654638221) (lf 16845832254) (lf 103914654638221) (lf 103914654638221)) (node (lf 14295916741) (lf 101166479114282) (lf 14295916741) (lf 14295916741)) (lf 3342687) (lf 4832362540)) (node (node (lf 1368201) (lf 7305631303900850290696) (lf 1368201) (lf 1368201)) (lf 23623114846) (lf 1116978478823964700) (lf 100062672191542))) (node (node (node (lf 4630814725) (lf 123152416637000) (lf 4630814725) (lf 4630814725)) (node (lf 5033730115) (lf 891789696731430924) (lf 5033730115) (lf 5033730115)) (lf 8523817079) (lf 12080021548)) (node (node (lf 12013756563) (lf 137998105427980) (lf 12013756563) (lf 12013756563)) (node (lf 981896882577490058) (lf 747682204699901978) (lf 981896882577490058) (lf 981896882577490058)) (lf 3244315) (lf 126459138850916)) (node (node (lf 6375596055) (lf 1130525565817438282) (lf 6375596055) (lf 6375596055)) (node (lf 122609976533143) (lf 909835988728627270) (lf 122609976533143) (lf 122609976533143)) (lf 3424633) (lf 1117004865827602476)) (node (node (lf 3020201997) (lf 7305676339897124077576) (lf 3020201997) (lf 3020201997)) (lf 134155788370116) (lf 100064886734902) (lf 1035927978309894198))) (node (node (node (lf 1122439) (lf 1035940071595622476) (lf 1122439) (lf 1122439)) (node (lf 55531042086981) (lf 7305604288900155785236) (lf 55531042086981) (lf 55531042086981)) (lf 206716307161192) (lf 136351522422836)) (node (node (lf 954862087519248516) (lf 1130511268944838682) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7449731147) (lf 8191237162221244547104) (lf 7449731147) (lf 7449731147)) (lf 3522869) (lf 819740898920677404)) (node (node (lf 3422871587) (lf 7453115184498247565320) (lf 3422871587) (lf 3422871587)) (node (lf 9224371956933029675162) (lf 891820485741428804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 10470121500) (lf 98960341942324)) (node (node (lf 819754100241744018) (lf 882780300735184904) (lf 819754100241744018) (lf 819754100241744018)) (lf 1108012517094375590) (lf 9060286528) (lf 112157300195386))) (node (node (node (lf 1663115) (lf 1035951068054077536) (lf 1663115) (lf 1663115)) (node (lf 8412670172895966150788) (lf 7453376399873705295892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1720444884563509310) (lf 15301640256)) (node (node (lf 120407060603027) (lf 138001058676774) (lf 120407060603027) (lf 120407060603027)) (node (lf 6107619411) (lf 101166210334758) (lf 6107619411) (lf 6107619411)) (lf 3293511) (lf 1008905279020367916)) (node (node (lf 15369281669) (lf 6272568599774962565128) (lf 15369281669) (lf 15369281669)) (lf 53332690034775) (lf 14362435670) (lf 98964503085108)) (node (node (lf 9002857885867424645268) (lf 666609714825691148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 827469) (lf 1117010364661170262) (lf 112155286896704))))))
set_option maxRecDepth 524288 in
private def p16891 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x135c28381b50a9a06cc48a41b58952252416f80730272015c0e5809b0946152c26b89050efe24541fb821f02ba06d2254c4a90bb711ac03f82e7183114fe1e6894c8a630b9c16044a986b2250c60d84a91256244c10f84790bba176c05044a986b2250c60d89131256087c23c82e9126a14fc4a083c90ff1102e254851d0a62250c0e288db08f20ba449a894308160f244a04c1d9286109c20f8c1e98370d644a188db027601cc6108c1b1839308605187c11171307e1f18bf30ff1307602b807d02d606ec481801d0056055c0e48bc1078e0a6c5f94c1b813e02741ac894311b604ec039805702d606ec481802702ae072404d84a50a7213440c4820101d23054102892a98330b0400f807f0141305e23c8baa8367087c1fb8c0b036530564678359119923d647a8c14976f11ac5db4bff97fe0d6448a4c15921e07144984c1386520d4a608c05701c5303e0d688d911cd30361fb82b891eb070c47a41b38366100c15b4c0b8386087c004800b01fa0acc0da4c09971a24fa240c481127a0b6c4a144a18942026a603cb8d1251300e60181c903962402601c90b038e24c2600c3db053d2fbe235890f122611e41ac887897b30fdc3f54bc19782062a5e6c3f7121d2eee02b803500cd23e648d816511f12ee602b8bba97570fdc49f406b80ae01aa47ac1cb1235000602b80010a3a13540c4800700062f32000c057092e12dc00048db85ca2ee20c7cbd9031d05960b281b8903b018419b80ea8a0313a428047c180f206da3cfc4a30135153603e816a837301f40dc4541843e06c229fc427083e0ba41ec4519845e08d2272c54d09c9144603c8bee89df13ac277416b82d606ea245c48b0a21118621f84608a1f153428c44eb8a8214fa271c54d0a1d0ee60e881e2835b06b41dc88dd0e361d6c117872687731c6c215841f177a20740ce82150772300c3e0822f0f3d0ee62138417103a06841e08bbd0856107c0ce821511ea24bc39384e307721ee2271c71b03a6088c11a84eb09c520765de842b083e084438d88db0f3e2074119891e91b710ac20f82110e36247c117822d0f8123565d581e0835b06b4339476d83a207820d6c76d11b6235448781ad11aa243c03a891f180206f445b81a7113e2ef4465807b08d6042408a801b11d604c45ea82d90141301649582df1261235603d88d49803247c0d088f491b71db446e48d58372009c5d9477f80fa06da3b6cc0118061dfc1178c050ed901ae153803700d51db646a88db082e109c1e0879f042e1db40ba88168eff105c21387c1180a235460382170efd301e23784170856109c0fb877e980b068446d477f8efe05d41e0888498033004601c2330d9d30065de842b083e30041178c03180a066c10a879e980b2ef4215841f04221e7a601c417084e0f0420088169803105c2158427083e1f04108821503360f0420088849707074c11982228a9f15442a78bac91b323641fb88e291a72e0c44948c388d62dfa460c8c3118222bc08688b09183044c08788c09187230c469811111652ffe2358913171a24425fec53909a12fee07088c897f31324249c53909252fde02c809b17b603925facbab08c12fce48183cf126912762a5849c97e311ac46b88e3079e2e344704909879224225f7c04b01152f9e2a584d697b32f6426844ff80b62f9a19fc2f1067d1336097810f0136022425085490935122603c8041011511b6237846d0082010c09542bd85ce0af2240c2df05c624d2002c4cd09aa1204244848f09fe00125f6c4a501350016002806a97d714e427d4be982ae06ea5f3c15d03150af603c846b05792f96120832f05290cfe235833e97c7009c0dd433f867e0e6a5f0c3ab02a92ef603d8bbc8003019c00080e097bf01fc17380a097bb14e42594bdb89662f6629c84a4800b00141484bd780e601d446c44af8a9212ba5eac059006a029c5ddc06701362eec24744c18a5e130208ac11502092f4e2a484cc97a3152c25e44f78a9213da5e7c4c10a5e142a262c4c502950416235807b02092f360708067179712bc2a4848e9793131c255c54b09552f1e0208b7a978b0bac05042bd859e0af25e1c48909a92f0626a809b091212a25dec46b17792efe0ae8188977b02e40844bbb8a9212825dcc46b05c20b745dbc93d171a250a5dac427083e06541ed4bb388d62ec603d810896eb10fc5ba4b999732138a0b6c16d02de10ca245c48b0a89123621f8bad091a153a1adc22308220d6a5d7c44107d2117a5d6c43f08fd2e4e5c984e2975714f426ec54d09b92e9e21d8ba6891b123429d8462975311341468330974f07540fc4ba5886a11a25d1c41103c52e8621f846282cf059c01644eb891a13aa5cfc44b08fd2e761cf850f0a9a14825cdc54f1733154426d4b97839e078a5cac36b08ed2e4e2a8853a8a2b154428a4b91804e00a41da4523873e14fc2a08522877f10dc1df4207889608c41034b8f802600a413c433d867e0cf406141ed83da02d406a4b8d80fe0bb412682c0971713f45c4c52f09692e1e04e809f0059059e0b3816908652e1603282ed05312e0e451835911492e0621d817d07892dfe1d38b7d85d60e5a5bdc05f00dd2de6174829896ef0de423b4b7588c211f45b9c53b020715442a740c18182040a5b8c44508c52dbe183830900592d560e9822d04412c3e5aa8b4d079e2c3a154c28d0551) (q (ReplayFast.packedGroup 6 0x105e04f854d02822ef4235809d0212009c20b8427083e0a0c1ec4141800e06b447385db11b1045600382eb013a06b4235811502d605040848027037603f607e83f70bb60ba449a414185d2238208ac5db000e0244601809d035a11ac215841f09522ef40848215004e02a40dd8141014e028c23484bd07ee23b408a88b888d3107c213828307c62454240846889530b6404e8007035a239c46b88e311b201dc3e081bb1162055c05184a882830b6400381ad00ae050403a809b094a14e4259853f07ee240c26888cc8a7f015c46884d11215050616c809d00ae050447d88c900ee081404d8bdb17f5135e1fb88c889a3081407044bd91e2045445f448192360f3c47d4469923623ec4648479040a1efa20bc42b083e065c0ce82108813071c47d43f580f6042400d80a0836713dc24740fb800e11ac46e890f00f603ea0a0c00708d6238c48980fb97c60422048c13d0282233c5de88e4800f02440d9846b084e107c00380630bb603ec49884d112560ba426b83f7125e0f641e4887681f706cc00385db012211ac10f87eb0ba223a417580fb09462eaa07dc1b3000e11ac2e888e905d2105c213841f033206741e0894d07b211a43f387e907ca1fb2003c0910366001c051846b01f622dc4988079057a24ac1fb8605035606de17480a083572404498846b084e107c1f18929079e21da07dc091035606cc00380a708d6087c3f580fb05062e340db84a307ee23ac5bf88ec836f11ac07d8b8d0366024410f87eb07ea250a07dc46b0366024410f87ef0fd6109c20f83e30fd21014485853f127902460d980070146029c213841f184a22cc618809100c6153448a85db0c060ba4283891907b20f245f74091800e028c45a80a7116630940d9846b012206dc61a806501f624220dbc46b084e107c14183cf07c62fa443c4091836611ac213841f05d20f8c0db83cf10f2024423c82a5128d0246235883a800f06cc235809100c6153400382d9090212f449880a10c1a102430344bd91b606cc61088ea89030a0c2ed8480800f001c09c8c2b118604ea003c0070122153403181b30a0e134447c84bd0c05134649885db09a112f623584bc8c0711ac48d890f01f711e407d450785d603f40b584d7094623aa26bc2e91251128e235821f08f21fba0b5c2e9127903f61748910800f02442a681b300e6015c47a809b0946152c28380fd0c1601cc02b80910a9a001c47a809b00c606cc235816b097b087c2e880a0800f02442a6807300ae001c47a809b0946152c28380910a9a0bac3014007812215340d9807300ae23d404d84a30a96141c00380fd921e24c42ed86011255001e03980570136128c2a584d7097a06cc235816b043e1fac07e8007184505ae048854d036611ac0b584790bb621ec1f8891291f315340d9846b11d60e6c60f85db11f2087c3f583f7183224d247cc335122123ae2358939122a25245c6821f17b224fa305c4a30a96141c048854d11f2180e0d98073129224542ed893f0c030904606413b827204ec496418f831e026a1c6c1c1177d02460d9846b01220e3416c8c050816301a1c6c091036601cc02b846b071a24b447582eb025e0e6c601840b065a026c49484a5067e14e446584b3185d0e3604881b308d604ec1c68931081624a40328b8d09a324ac050846b00fa2f34303440b926224042358427083e0a0c1e783e30c02180c050438d81222404039805705ce0ba44958929180624c412083cf0136129429c84fb05220a94497409183660244610846b11b6252417182df181230d2048c8f9036611ac2058091120a242c23c860b01f718340504091827201cc02b840b1806026c253852f0a3606cc23584d105062e3404880fb043e1fac60b87ee81f7242403281390366109c20f838d065a3002048c13900e6015c04d84a30a96141c26b84bd036611ac0b58bb7043e057460582b50ba203ec0d882c3010a042c04888be89a3300c0d9846b084e107c1f18c3509a20f3c3f48879043e2fa623c89098efe2452268c4a30a96135c0d9807308d605ac10f815d18461faa205cc0308160ba40db440b836611ac213841f05060f8c2058905121611e44848878881704e403980570136129429c84d1013a06cc235840b079e1fa443c821f046611e448a8be90321102e09c807300ae026c0d9846b129205ac173840b043e0fd43f54c3989f230de2a58506986b11ac49c893d08f21fbc10f877f12210e3623c838c836f02740d9846b127224f423c87ef043e06dc48848b591f61f0445a4c338a7e242a618c8b70f82243a617c0af182130b604d8bdb01c523ae2358b7f11d530ae09788ea985311ac03f82c0984f08141fb878e91d3018c05048b388d62dfc47487c11165309648d87c1117d308e1fe81b0984311ac16c88ba8baf04e403985d6983f306449e4c1b85e224f260cc46b05e22fde19a839a8953015c25441b3836623e623582eb117505ae252853909a2246c03e816b1216300c02b88f902b206ec0c4801d004e080410280e911a10006102800091770e8c1cb45d7815e08145fb41b38bb606ca254c3cf178106ce2548949084e107c49f81b3014622ec03c892d0f8224541fb821f0bae0284174893907b2251c1e487f6928324144a48427083e24e41f181b5879e1fda0d9c4a9127e24b4254894905be01cc02b81390396026c251854b097a) (ReplayFast.packedGroup 6 0xd72275c43708ed08de2778236844f074411344e789ce13ac231460180ee0b7c25045db809a02322ebc49d09f116f612082a50a95154602c832f09762e2c072454d806e0a8c2a5c2910a9306cc03445418a8226840518a288a83029c052895e8a3f02e40744087810e147c0a5453f817e040229cc13d040a038229bc30b06ce0e3c1ae425184a2093c2194535845207da09dc13b165d14ce12582788a630ba414d44c588422e9225bc4af09890e3625b8bc30719149e5fe85268a5f028c01880668a5b08f4147452b80a609e2294c0eb00520a62293c201071914960a580890a3f1274263451d895a127a28dcbf90295145e0e882208a1b038c5c4800c8a0f0ba417c4505848a09e2281c02b04f513ee25084c4866f009c0c040ef866e03ba243c43b086a0872204c487081113d624f84f38926019a278c2d3011d13a6122827c89bf2f2c033424b84960924219439f89460e7a26cc3ab05f1084e17e82590631083610684250425135e02d8bc0831f016c0c744cd814a133226ac04316f5001602e800489a304c45ea44cb80ea150225ec0770c0112ee16e8be481f704c407d41b780ca06da25ac131182112ce00388d280db015c036406980ae01a20c4c05b031103e603980f885230174148408780e2021a15bc077056d0a3e02e828e852b017414a429380ba0a4a0c6c05b0319039602c80e481c7016407140e180b2038215ac077056902260388088857301dc15c43c58a720f12256c539095912862a484a08953152428244a789e613c2252c4f309bd128e2938524890f149c28b44858a6614a2241c5330a050fd62a883f4890313a4296446d89d2147a234c51d0a55105e297851a882714bc26543c38a960f0a205c54b09e9102629b841287eb14d4209400d890e00321e2c48500190f0e241800c871b016c1c641ed809e07b21e0c06516f1023e03c808e86cb10dc1e041fb887607ea0fec43b03f90aee03f82ba857f01fc15f419780c6065a1afc46b06bd0d86235836086c711ac1b1435d88d60d7214dc065053503be03080ee811b01e4046408b80f2022a076c06101d903ae03080ea867f10dc1e2432b886e0f0a15ec439065507e621d81f883ff10ec0ff41f7887607da060c07b0181040603d8100820f01ec08342b388d60d9214ec06505390a7e032829e8533019414c42ad855a0102158c24d170906ee00388a4836b001c45141b1800e22820d6c007112d06ae0038894833f001c4484191800e222a0c5c007112505ae003889e824f001c4544125824e11d409240e980c203a2033c05700cd05061cb839906160d8a09dcb05040a2a7a08ac4e90a1904262a484ba81fb004c5bd40fb8156038207ac07b17890106020807b08d6042401381bb002603c40d680f516f603da07ac1a701e903de003889c81eb001c451889907ee22aa020c041033e001c0ce889c8137011c5bd409180b6062a041c3ab029d01be253809a80831dfc213841f0082303c09c8137027624ac480890f1262232c19f83f707c624a40d583cf01ea1fda020cbd7000e03f46078141008201bc215841f042a03ec235821f0106240c466894300b6057405782050f261e3c23c8405127e0644178839b09aa0cb428e84b701c9020e10f82830856107c10a80fb08d6020c08a80f70fd602441fb8205121503de141808308d62fdc07b411585e206d207bc359182a08144824083843e11ac2de85bf0f121e3c158835901220fdc15980af1216252460d815d07360cb42eb80e5096a12cc2978539090e136425f800d036203dc01780830216022c45f4041800e0104037c115113d010620f842707c60504607842b01fa085410f8041120623344a18bf3040a1e32020c141181e087c215841f01fa08540b582bd05d6017c2358397074a01bc021804108da230437482c18db608c437342bd800e225c4488c2711550506607842b083e03f410a80fb000e11ac44c890f122623ec464891b00b602bc102814105060af4178839b065a039425a852f09a6068c479815903110af6235891517fe11e43db41419236109c20f891107c612041f887bc822b069c48f40fd81fa303c0a082bd05820cec08a42c188d60fd4495892908160d64160892c87eb107c21383e300c2087c1fa8903126a250c1e785d501410fd6235816b05830cdc1cd416b843e05ac1fb87fb08f225020b5c41f084e0f8c49e894906b205aa15ec0fd05d606d617481b5125624fc4a1821f08f230720dac1b5125a252410f83f7128106d620f842707c60d64283816b03560fdc498416b88d6087c2518c330fd10506003846b084e107c44b889f114622ac10f83f70fd6234c19f83e3036a228208ac0610856107c07781a7041d03f60038899034e243207dc0fb0386070448040fb8812243a048c4d711a1001e00381ad08d6024446e893100f6042401480fb07ee14c449540fb81f6024607e80910a9a05ac0a0409181fa001c2358091022a01fc5c682c111c200a4084411581fa05ac3bf8114812303f423588bb083e109c14183e3180603f4003805708d602441fa82ad00fe0b04014823b048e2ecc46f88e711ca2fc415182e308f20a4431284fb0a72129404d80a3057a22c21fac0fd02d6107c213828307c6001c47388d711ca045423c83cf00fa188c050416b88d60fd208ac007181d03f600381ad022a153420b80fd02d5))) (q (q (ReplayFast.packedGroup 6 0xa54194861e852b0ea4032805f036206ec23b83ab073a018400f801b001e2944533813f05ee023c13c8349052a040402f806512da029c0318a71003a042c114814b03720874264852714e917d60b0837d0b76019402f81b1013e0be447a82cb0bea0b4418f835d05a623c40aa82948beb017c03281b1013e0be447a82d300c20b4400f800f04fa0d4c23388d3069a055412688f1052916ee0dd825502c2019402f801f001e03dc487890504f209f4165890314f2244402f8065167e0df40318ac306c20d642fa81a902e605f418e85bb0a2612940f34903920a243c02f8161120625a402f801f001e09e416589c7058606ec4e5824100be01844c0806313560b8407b8055079a12ec27c8c37056a0d644c9891181be11da481c01f001e241413c805f01ee23d4481490580be0194194890512d1243e00f800f064a0b4413c448b89160c621fac0a707e924360ae84d691f7070427f454f8a9e118247cc01b001e07c408e80d48c2f0f3c2c6460f820226520f1c00f11f506ee00f800f087210dc13e41618c1e0584032805f003e003c0f183a3037627944f682a10c2e277247ac329038d0ab600d800f08760ab2467c05f003a239c19481b913790ab621c80da836b0ab40da41e38c1e058446782a7054623d421c834306920dbc003806507462d042c881e30af923d6151800700ca0e8c1d4893711f1233e30788cf02c20e8c003801f001e23d448686178652185a486c3ab15bd23d603280610036003c05388f516b62d0455683290262036c06b81f30216184c57848f5854a0ea447a832916c123d600388f5126623e6473847691eb001c30fc01f001e185e0e382788c27146c5dd461193960a844e1460f919e1612198c53d09ba2e5a14ac06514be299c092833114050586467816100ca2a0404f8a830746155430983e907d6184430788f507310586467809f00c6058415182a514fa29cc54383a305f20b0c1658a85052a18441e78a8887eb043c47c4331821e15720b0c16106620d1c2aa433180be25c41d1861682c3017c4b883a30661057e0b0815f07e9185e04f82f90586017c1a9835106ea1b6c18182bd059625bc02f806312ce01944b68973052a0f3430b861e919f0e74454438d80c6019402f89b100c2261400d800f003a07c406a821d023208040dc8995137e0e34467490b80ca018c1e4890987ba1632479c9ef0542278246dc59108c62ebc232843d0b1a0fac46d48d9875e0d9230bc3e907d6185a0e3c01b001e036c06b843b11b100060e38000915322a4031806507b922a645485550b220fa42c648a98aaa16342c8852311510f8626e81e6852b090416d809f078e0e641cb832d06aa23cc14a43dd87c210841ee490594f2240e1528a7a9203240415382a31685240659b82a5167523ee091808a91f300c427a80888017044c0054563820210462088abb0222289a208c113021a287a198c55506a1078e221846508ee14f429d81f109ba14542b181e308220cc236dc30306ea1b6a47ac45511a523ce61c82b491e3006c5d848ed82360402475c1f10439152e28e8965129e043c4b1451d8a3a2554088898e8a3b044c08689528017022428e80c88007002c001854a830f2eec24781870941153611e854c91cf006c00780d70452036a471c21b01b5155647188e50ace16142ca856f04622e7c1cf855491cb018c030820c91c7165410c856f0ace2386118844b08fe155c253823491bf08145a448dd91a609f246dc8d30b1123661148b768ad7158c3b6856a91af16342b9828d0af9234e032806308130ebc1ef4091889a10245d44005800a024214dcb8705352346056811101f1233e09b80af01c90c3618682530865037e08c80de919b008405048a98882117a207c30308b210ca206c40d081e22a2126c30b06ba09341a048cb875e0efa3dbc365077e014c3db48c9967a27341518b44918726ac58082a3160523062d883fd0c5122fe200861a9177113c5d248b9813a01fc03d842307320aca45bc4a3074117c620185f0916b0b4423b48b382fa0d92450ca6314b6043c4fe45a38b460fec2d7489f8bd6227c10f807900f6228444f48b18a7a13743b645eb80fa17ac458810f02222982458c5eb00f201f44fd810d144117c61fe85f0914701fc03d8369114515ee2af8565018e15ea455c1af055e2c8c54d820515f522a618d81e3114b129428948a3860a0d8a450c8a1040a293c54581131419228603c807b1566295c0898a168bd701e403e807b14322ad40898a588b9b17ac2e6822f0b8117ae11682330bd516f616d85bc913f01e403d8897912e225644a8a650222289244bc8971571227603f807b06160d8a44cc02101d1225e52e811314392256086810f13fd224e026808e91230e941cc488b85be09041e7829490f701dc16e84a0808b01145bd454f8a9e14ea11bc23716e121de1ac82b49077016461647fb80a600b23fbc2e307920a42176c33505e20a7a126c2ed04991fb60ea822903f11fae1a182788fd30dbc23b47e788a62e923e0c30b06bd037e059810081b3037c00980d8850310d423b424d849a0a6a13bc277002e0a023dbc24704f11e4e21083648f13138c18c46e7860a0af2112c22f04491b6e13782bc8c4b11641a0462388b20842306c42d06ca0efc029824904f1182e0ea81fa8c0b09bc195460387660ec401644ef860a) (ReplayFast.packedGroup 6 0xcc01d806300aa12d407d8131050a0cbc14483c3160e0614250418f827e038201dcbe1007505861a88377031d02460d08364807700ec003806501222b4c0b08065001e023c1808ae682c301940308a910156018c566803300aa007c0078a2700e2028c1c68161093e022416181a1158e2eec0ac8491078612ac12b80c915ba0c5413c416180ca289c0518160871b0194085841100360402180c2a705a62b7216fc0a700cd090e09880a70a3504ce00d88ec812301940308091026204cc5524161806613ca048c2df013e058417c82c30076001c053803300ca024415382031491024616f809f02c20be4161803b000e029c019806500c60244519820389ea078a048c2df013e058417c82c30076001c053803300ca019c248849d03c6080c52182cb0121080e00e81b88123029c019806500c20154033848f092212bc5e9849d03c6284c5238a37015612d407d81c103e613fc101887b0602090c04842df813e058417c803b000e029c019806505a60b3c033848f05be068448042df814e019402a801d03720b7c1c684bf0c022d641538b64897f2d7c1538b68871b07240e08b2885bf0194031806115322c5c57c8aef163201dc0e282df09a1058601d8007014e00cc1c68160895b0ea423b438d89e613220b0c39d0076001c05380650036052c08581610ac50e161d1835c83e30dc423b416182160e1201dc06500be001c0078be1133e00ec0b080a512ba0bdc0474161873a058201dc05f00ca01844c2800700762f844cf81310156038c258805f00ca267c04f82f903e20e3401c803d12ba0b4c4ed438d8586127402f806503c625741c2c00f0115078e08981e283e30b0c24e805f00ca01844c2899f0156018c4d88055003a042c0f8895d05a60b3c4ed89e3007a08fc0f982ad837226fa0f9c07502ba0f0a0f8c03903c7029404441c7895a12fa0c4c01b022e04020b0c05f00ca01844c281310156018c4d88161029613245ee853913a10586032805f0036042c086860e8213044c292403b807604242c8834905ee15e4032805f003e003c2bb827904b2276a084c06500be279c03183e91211002e01c80a5001500ee01d800681bf0efc057c42d057900ee19683510aaa0df41a680c5013e0be41ba858506fe1604182835d05960af2003c09f00ca018c030805f00aa006c007801d02c207cc00380df05f20b0c0c482ad0b4a06c44ed8985136225b409f8155133e071c196834d064e11dc0f881e301aa2574085811900e2029401d80890372265424d89bf015e04240e080f9070a13320e3c05f00ca06c40e3832708ee0e341a2857c8b4b017c2d289df121623ca2d2c06300be0a844da806500c6017c1ee861711e515be1a983510acf0dd40c7c3030579062600381f300ca017c0c440df800e07cc0b0806500be037c0c782ad0752159c0d8899f0fd625b22b3c3a9055a017c214856712d61fac4ce456780be0a841d589a2831f037c003805f0756266206fc00703e6019402f80df031318444e240df81be001c0f9806500be0ab41d4818f13b625b4032805f036206244ae81e308ed062602f806500c226140d88055003a01c4052803b08ee07c447388df0692042c08c88eb0372265410089bf015e07040ae8189099e12741e182570111063e1d4818e89670194031845507bd063e0f98007055a058421480df031e11da214c37d013e0194030805f003e006c214841f08d6067c6148bb306820cbc25985f8855b017c00d800f087610e406d888c831f0b8409a806100be063c156898a831f017c1e682a112d607c446f88e7119e048c1a480750382256c10e80a5031d0ab60d0832f06fa017c4b989df134e0cfc0f888e706860ab42dc81750bf50ab62d3852706860cac2d2825d0b55037e00381f300ca018c02f89b1135e0a844da40078ace00dc15385bb000e058403282ad073a0ea41d5856f014e04d44458a79124211dc06f81e30a362b0c0878a3a91bf006c00780d49117029c1d4839d000e019400d800f12762a0c23b81f101aa042c28d456f80ca2b9a156c567054e16ec03282ad02aa2b9a156c567054e16ec0f9816100ca24040328a83013e0be4003837d0036003c15685850ade071c1908327068a11dc2be81f106fe03542c0811906bd15be2c2806500c20d4c1a883210ade0d040a484590aba034410e47eb91f211da28dc51b00cd159e03281f30b762cdc0328b5d00c62c4c0308aa70bfa164410c88df0acd17f61f483eb0b1a232c2c445bb83e60a8c152806500c62c541ee861716c512ee1c4846d09710a560308aa8831f08040c741f382c2027c030801f001e16ec14a81f304f20ca425d82a514a60cbc17c87eb0af912ee02f801f001e09e4194827b013e018c030896112ce25cc19783cd05f21fac1a485fd11a60ebc22b836502fa08720f9c5bb003e006c00784bb065209f406d81f311160d9247ac06100be04d409f89789117109c47a44bb80be0a540b0806109760cbc4b082a514a512ee0b0829509760a9425d82e100c601845398a5305960b4c09f8a851412240c4458a889207028c03b806314e6015400e8beb17da07040dc8a768977017c16182e100c6018402a896112ce0b2c4b7824112e60f3425d84f9186e0ad41aa835911e2258a30fc159031117d60d78b548a4f0194030842d08420d0214ac06500be06c42dd81610bea)) (q (ReplayFast.packedGroup 6 0xff439f43e187fa0fec37c43c387860f8420083ff0e790f863a8840310b50f4620186ee878b1d64201886287870fec1fc83fd0e710e3638184030ee90a56063840d05290e2616782ba86af0b9c15d4331839e2352195c1490d6d0c6e14384628633052431d4237845a08da18bc0070bd90c0600385de85fb112c118847c85f72e6428b42cf84a6091c1df42ab8172041a14ac46302bf14f426e84e302bd0a2e1d7844f07b10a2620288c8850f0f8429e4285861e10ca113c38710dd080e18780e70c4907be081805e83c7089c5cc876c83970a341e841c386622dc20ddc43f09cd06b633d828d0d01067e00385b682c70fe4419415f97460c6a043c0a5010d01ce0528072826f04fc2a841338872103a070c1c3099501c616d84bc807300e40f1406588a222e202fc231173d001606281e68007000c0024055889a110c224888680770c141af401f848a0f0200ec163032d001e00f803b00c2017c00382a30542262a003c07102aa018402f801f0076001c04f806300aa0074070897d12f204dc4c182f905120b0c1658951130e00e416d824103c6126c25482b506aa23c44bb84cd03820192070c2a500c22f8414a8a9300c20a2404f82f905860a9401980a704062852038c01f0076001c03882a507460eac03080e1026604d4558413380c22a4a070c2a50756018454982a5054601840708aa900c20a2450a40e1814e00cc1ce81130a3501c61d183ab00c2017c00f819f0076001c4478979131223d4256813300e203844a8413385c2018402f800f0512023c099898305860b3c4bb823d130e02b40868359056a2f3c07c40e180c2017c00f83ab0746262447a8979014a262c02f801f00c2018c4be803b079a0b84070897b02b2135c0e4898c81c30684070413780c2017c00e807500cb06e44bf401f97c2001c032855900760a94151801f0156031404f8063026e057c17c832d0ace0d4c2aa8ae1162a04fc17080a7107607245b1418586ea0af209bc00700ca00ec15282a30066007c055839d07462b840538185026d062620d84150681019600f803b000e01940af81ad06a615540c4837d0a4d06b6062805f0036003c18182bd06ee0dd41b4814f0aba041c046851c8313017c1a284b30af216341df858904ba0f9c4ef415f83120d42032c01f0076017c0328591068e15f41d1832f13ba0a844f64065803e00ec00380c500ca018c22e815f11ae0d3c1b782bd084610b41f1415f803e17f42328543090614f426e853b000e0d0c2bc8559015600ec031805f00aa0aac11e803d062e09742c484370b2a10fc0af81ad095a0e8c0dd415f8206057c0068b8904ae14e423f41bb8a4e07bc195410985fa0c6200fc03b0212007c1a4834503130a142aa401f81c20424233818904aa00ec0328061003e003c13e857911a6235c1a385850aaa0df41a082fb0632138c29083a0821315640c48255000e02ac01d801f001e1644084827d04f20d3c1a981cb08c6150c29d84830b2a06ec469858d050e0a2c1f482ab00660c0409f813d0a9d0c061ce832d00c6015407184b1097211b41e18be105960e8c5678aeb15d2057c1ab83888377164400f800f021209f40e581bb06a6118c29e84dd083e10841b281ef095904260c481090b0a236c45b85448313095400380ab018a04c40c4839d06020d441a9859111b60cb42a180e309062e2424a838d0db616241f582ab05bf00cc16f438d83120e7404f82f8860306241ce81bb04aa038401d806500c2007c00784670aaa0df4214832f0afa0d14293834104fa09e42bc836505f60c6428984a5116a07be0b980e103de15aa0c4c0e10076007c00785850312119c1a3834911ba235a0c4c0070b0a04c412a80ab0076007c0078591021209f41a78579065a038c25c846d0396062423182e101f60e220f9c2fd0f11072e21e844111a616320c4c0070b2204241a7832d0ab204c412a80ab0076019403184630a8614ec24181030b2a11fc23d82e303960f7441d858d014e0f24155410980760194031834307ba235a039c039021101c6038807500be007403981b912ad01ce039807700be003c099808f059e265a09bc131015604dc5ee84c90296044c5224185814e0a2426f813784ae2d8207dc2fd0915038601d805f01c203ec30840e1800e017c03080fb130202ac03189ab113603dc01d80550512256401c830105860b2c16889c705b60904070899903e612c40c281371326062423b41f380c6017c4d58055003a07cc0dc89b8830b03ec02f8055000e018c4d5806113020a244ac8301058600ec16589c705b6090407089990156027c071832d065e22444e440e1807201c4055813103c6029424f849b17ba0f14250818501c10c0604f801f001e0be413c834300be018407d8981007615f419783a313910a2600784f081f700ec04f8065054a03ec05180a7120228f456b82d309b103ee003803300ce00ec15280070066027c032806300c2015400e849112022c2455180fb075602ac17c82cb168e09040f981b9163d0a16197857c81f7001c03081bb09221274019809f050a0be42c282c305a60a2407d837d11510a2654781e314210a1624a841300be03dc0038061073a0ea41d1847701f62a3c55081350296044c0868a1102662a3207dc0070ab2123c257803b015603ec56a8257827e0cbc07140fb800e02ac24784af0922) (ReplayFast.packedGroup 6 0x4ee108819b042904b610f83590ba1045e13783be81ef09cc289409f876209b41df400f84ea144a003c00711b206640b988cb1126003c1d78329013e0f6c22b8238813f0d4400388cb001e0ca446c81a1033205cc44983af08aa0f7c19d8155041a078a003c77f000e027c1d981790326076c0b8409f800e03dc0078329000e03dc04f8893001e09d413681170042006c353411d8cfa1ada08bcb8707120eac1d181250bfa2ec207bc33f077e06640d085b6813f001c3bf800f05f209d4136809d013e077407b809f04da09d404e81dd170e0d4422c80e70c46067410a40f7876605e40c98170800f1dfc0078377086e045c0b9817f02f2068c0cc81a1011e03dc0f985b905760efc21683b1057a0d0c06280cd023a046414e80ed170e0e2436a83a3000e0a2409d400789e60f8c14e8007063604b42bc85ab1669001e17d802d033e0c04003805f0b850bee1c788e10b4216fc2e482fb0b690e3e35b85e10bce17042f188ab0b9d0aee08b800f03e605fc0b98329011e08e61d581e283e7045c0bc817f001e0ddc0f983bf085a0ec415e80cd170e0be20f9c11702e605fc0078329011e05540f14117801e0cfc1b282750766065c10e810996f606a207dc6b10d29003e00783bf084210bc19f81990342083c00783bf084e10dc306847f0a26232c19f8173076204242dc808f084203ec06d80b1069e14c41d1834081f70dcc0f1811701f506d65e8849081f7050c1a7838f01f60f8c1e28ba10a8e129c11c867d0d6904b633c847915a228e44e08b2f15820b1c1fa4109862e04b42c282bb02122e1c1cc410986da15da007c3531126138c0da8373171e18342c0800f11ca04240f9811706c614741af41f3824a01ec353410984aa1b6a007c35309c611bc21b81a106ca10bc21085330022003c35340fb83e60424276823901f5138e1b9843708ee109c3db8040836b0d4c5c7860d086e1b5c0b983bd02f2068c3db81df036a10cc44984e308aa0d3a271cb8f04aa116c29b858103c6050c1f183c5174214f42a384e3094e08e42d241e3824a03c430b85730cee1b3c32a81e30cc115ce5d0853d0a8e15f425382350ae61bbe11786628db707cc1f146a785ea02820f9c3c5174214f40f983e0825b0f8c1e28ba1025a1a9c29e86b109ba1db41c646d7886e23641b28427085e10841d98533032e011c10e81a8862f067c18b80070662170a33dc30506122ec22dbc42f0842083a2c0c05101b515de44e85850059148e2db881e825b16045d0853d09ba1db43e787cd0702148a02ac0550aed032e114812d0252032c33d438f871e1f0236ac30506c6046415e46b78e4e0fec39046b58e461c7c12c87208d63100c1fe87de8d4f2e8429d81030a7a137434a822f0eda2eb437f83810df91a5638d83fb0e2d19f620183fd10150a1622a82848cf701ec016467996562ce423c8b3c8c2301fc308467585ce0e2232fc231045e1c1a2bec4e509ba15f45c1876d0eb915f63af83310f0103fe07f857c86c305041b0463b80a60efa30bc6750d9a197c32981e3835e078a308c2470059084e05580e28213137427182130eda04243bd877304b21dda109c7e30fde1f6c10987e08c1f30a402042898d2a1b2414486cc8b5711e411788c90b5513fe27f83628b6f1ff411687c281f716dc07d458586da0c4c07f82bb0a360d8a15dc36d0b0a0d7c15d80ff170d0bee0d782fa8bbf115c0ee84328b1b16342ef413b8f862224433887d055e04ea300c22f0f0504263bd81090ef917f6182858483b3075c0ec802c83bb076c0ee44f1809a13c20eec1dd005917ee17582f88bf3262c19789e68bdb0bac1cc45df8faa08cc3d045bb81fe0d8a187c459061e077421942ff85fe0e1c5d445b986e611da2dbc805101a096440845ab8fb20e1c3eb45a7845e08c43c340fb903e206c4028811102a03ec5d745a58cf2042433e4595845a19da29cc5390d620e1c35345918d6a0dfc357458d846208bc3c84589816a02dc219458586da0d7217dc76d045e0bea291c7c50f9a1f1c29187c888c322c423045818ed61d843b487630eca0e04291457d86260d7a2bcc769070e1d9a2bbc44110e515ae010856a8ae708c411a456b8022036c095456384d20af22aec17702f600b22acc3fd102d15563a983fd1105126e254849a8aa310041fc87588a9f03440fc405f80be2e6c207453987020e0c35245278dee0ff43b84525974a11441a6452384b22e740844521888e20c228ec2cf0a370bbc15d45178a2e100c1fd87108a2f1eac1fe870a897f148c23143e187c2100c1fd874487c3212c1fe8730871b0f841c644bd802a00ac13c41f383e612fc1fd83fd0e69128625e84a08a2705fc19f44ff85de0e6227ac0070ae513ce21f844508821efa095c07b00f204aa273c6ad055e1a6a26fc0c91792052a26bc26f048e0aea1f1c3e309a30fec1fe874087c71d6c2018864878b0f8c1e244cd88ae0654265c3af07b512fe3a4840310a912f61fe83fb0e6d0afe12382be8967012404544ab8d82129620086508943215c201874c89171004393447f87660efa23dc3b302f20d92143c46302e60a1a236c45508651136202844708f510f61fc843c83970eb420281ca88971b541fe86ec86630cc45b8443d87fa1c92214c45304322e9220dc6fb07fa1de2025c04b011910561fd86d6881f073c0f043e387f6)))) (q (q (q (ReplayFast.packedGroup 6 0x6e44fd44f3803623320e0c47f13f207044fd8027037113b61b782bc898b0cbc149447f833a27f2236c32d065e11b2125c24b0ff5082e4fe820b13e111b607689f08893069c4fe43f7841627f21dcc24100e214245f587f705420a94500809b129d01d603a890c82230444450433987720ce420083f6882313b43fc822d0f7d0fde3dd8819045a1fd219cc40106721e6c11987d0867308c4117878a82e313b4118817086670ce4199843287730ee4384871504661ca21dcc65f0e2608b438e439b843e1654342421f843e19aa1ccc58d0a450d86324862d018e18fa14dc23d0fed0a3e02880dc85170024147421f8dde199210cc2a509b50836118860083df1f943da822d10250606224852082e308bc3c6415d860611b20a9cb7117262d52070c0e10195050622e835281c315d4070845d07d6162c17b8353025b0dd4137817081d300440118180819717c42d140199146006403c80250042004401180d701b60db406540e181c2164a03fc46b013a01fc03d836081c3038401280210022008c14d844f174a050407080e900220274012829902aa01e403d812500420d1447140e9813a00940708299068a027401280e1053203a410c819506760832074c1410022008406b844f051615ec04e802501c20a6403f807b174a0ccc19a819d03420acc46c827d02a60e6401080e900f204b423f81ef02b904b603f807b14ca29ac52a812d14d107be0a9807b063607bc52e8571045e15b20f7c21f03dd0e660a984108517086c5d241ef821e16620a0c0e1013a00940a083470531050617b85f307f618a2070c1410aca07bc011819701c217642e785d5043617741fb84f281c307bc2b280e10bd20a2c2f240e18aca07bc07085930517008c0cb809d00fe01f403d821b0b9a0ee45d2845100ca0e6c262828b161e0d641cc85a881c3159407085c7045a15cc2d681af0c3915960f785650aef086c45d457380f201f42b945658aca07ba2b9ca350062028c03f807d164616f4590456582f215920f7c0e103de164a2b2c8bf0b61136e01883ef09c61206240849887ef08bc11885be87732b141e68abe83df01e4010801100f60fdc5f08125018a036c21488a3068a15c42cb856d0aca160c2b4857f07720e1c0f784da87ef0534008802101aa01e403d855f07ea0a942ba421f8822087c1fb44118bd6157a1fbc079112a157a1ccc5d1035e181a145c28b07960f2457c439781360cfa145cb29079a2bf2070c0e1028310a446040e181c20e5c0a081a311b1050646c81a10516172c2f481410c550e5e07083f707320e5c2b943f78346069c1b28421174a008c0cb85cb0bd21764310822d09e50fd620883f48733008c0cb83990af10e5e1cb861d07330f341fb40e18732038223fc07900f604942e2859d113e174a1ccc01116f505764fb83bb1401019603f807b084601941b3836281c30e640ae80e108521882070c39901c20f24214862b0bb217a411789d887330574070839907ef008c0cb807d00f626a44c889ad043e173c2df82310bb90e661e68619079a0fe430e43979132008c0cb807d072e0e641fb83cd0b8e189c11985d487ef26a41fb89b6873326ec1fb89d8872f008c0cb807f13a6261c4d9847f040a171a185c10f029509fe194827c82bb164c45d819d07b9050611889c081c30c2c070862900fe278c30d814105ee17cc13f85ef04b6276a070c44f174a086c0ce83c700fa26fc0088023136223ec2678be701c206044d240e180fa26fc0ae807b132a01e44ae81bd01c22742185c5770b160f9c2ba427f804a00442f9827f055e228c30441418c56186c0d8809d00fe0094008807b0c2a0c2c0a0839706d6228c2f9827f0bee097c4ed430b80f6265403f89e507320e0c30485ff06160aca2bcc9e9079626c22bbc6210042008c21481970b8e26c40748985040a27422b9c07d137e01fc4f189e907ee18a4145861c815f0dd413780af0c0914e621a8439069d038e055813f01c514762228bf5081d146e03681b383660a22289c49d0071140e16985da89bf04f4109412b818a11c42398439087604ac2bd43df8a72164435e4247802a140a110c0ab0262137a020c60f048e01020e9c23303a60882088c51302220f7a05bc0b3016e0d7a1bbc3770579144e08983de89e72cb41e68afe89db206c3e982330f39138e0518068853f0ba414f44c588fe2c6c5b283cf16d911fe23f8b1707922c7223fc3cd07962d9a1faca0314ce043c52f43df9446043450d411182222ada13dc02504f50e664f2835913c50d565298a87065e2a0a0c5c355020d0416082818a8523090416d82908713004c1c4438f877a0c5a1c4c02904f5077e015802903be092a18ec0b901d50c6e34286bd029218f218bc05303010c0610d817d098a0d9217dc0d10fd9094e216835f06c6094c28d42bb80a618420dac033015a043405380f9036a01a2144c2db04820a3a139c0ad025e03e201dc369007509b60a483a0844707441114239818e0c720fecb03065e2c1a07fc36d01fd07ce05880ea830f016c0c341e3814e184a0eec1310425067e0288b8f01ad05fe028827882f30ebc45940cd87022e7a003c437000e08a45c0817d06ca109c21785b9182607f2003c00705ee001c07b837908f60d4c137809f067e0efc0b9842d085e108415e80cd02e200b4030813b062d05c603c807f05ad) (ReplayFast.packedGroup 6 0x199c222829708c614f4272801b041b08b4338401b8e4a205c00d87d08083094446c817d04a223640208173004e106c19887970f0a08343d8404184a205e402042f5974223541c6404184a2009c46c88cb008207460cc82f480831174003822b11b205cc4658255075e10dc22a83d9008213ac0ef84f303e20dac0e843dd90520ff439542f5803e0f720f2c331071907460e881e5066219720f2c3fd06621c1437f86fd0de6033436841d183ca1e3c32e81d10dc507961fe87070de21b4c0e8c1d103c90a5e40c88850eaa1fd40a9c1af02a5094612882f5004e0a5c21f8725045a1c6221fc3fd102e08b43f942f587d6088a14bc70d07fa1ee2149c29707b90a1e143833e84db0ec41d983f6842b08ac149420990be100c3ab4167908a0ff4397413b813e10dc07083bf085a109c2108166804f04ec0134203841214ca09dc2f50429040e1fd83fd0c8d009e22b80270d2e0fa4365402788ba009c0038457027611ec070843f091a050404f800f005a1a445d0853b020611741a8853104060df422686ed04da20fa246c7ff07f6200a21fc45d004e115c23d80e107d20d4c04f800f09b200b4295845d06a6027c21f835101ce1234117853104060df425f87f08a570fa434041498c72052435c426d974209b42a2448d891a0df4298862489e70efc295836484d700b427781ed84d60efa09dc45d004e001c070835306a209bc06f8459067e0efc02781ed09de039c09d445788ba0d4422e80271196236402983af08ae10dc07083d906a6027c181804109e5154617b83c2841b08345d045498e86100c42345238c6e1a74042864e87cb0fe4363402787ca009c1f4868e804f009c1f286be8a431d3c1fe8880861f2e44187451987f61b02287c64f07fa1b021f2c02707ca0fac34843d9852e0f6220bc43908d60c1421943f781a60fda10ac0e10141009e0138457032a105c1ee833b0429059e0b382bc841f065422b820e804f142c17a8026883311741a74027832a115c5da841707b60f7420c8026841f075410b820e8a1711741a842518d8a0fac34b41d384a2074a1fbc0cf0059074e2ac87248327064c0bb81a881e702cc06b40cd846603341c080f303a50e1e18c8381070e20b2116cb71041b151c0a7c4a70a31030e061814f0f2900d601a8242829f030c0a787c481870fdc116820d0f4d01d60618075005913d61fe864489a31344318432389ea0c8a11cc4f504710c4e27a831282cf13d40b344f989ea2f7a125c4f504950aee27a82ba89e713d42ef44ef89ea180a0ecc4f503b1138e27a855c81eb13d407a40a189ea0282016c4f50059136627a8b6e89a3031c32c425f84be1a1a262c4c510420fe441244c587fe0fec42144c1847a098225dc3690dcd08d611682348127024c034448b826a052a060c3050181037e137837501bd0c8e21c85890646059a11cc07b0141079611c80c703c9099627c840b04c90c4e1898311005911fe2fc89ec88f301a41c5803300010ee6411884904ba2162160c2c107721ba2236c38106fe20da17ecb7116e60bf2224c135027e2a4a223c0a70146289a20bc425085e0f6a204c5510aa909b6251826c87ef08343ed427b802209ea1ebc69f07ab0fec36343d38d0e0fec34942c185820ee61dc86eb04661b721dcc22f045a1b921d6c68f04470fe434941bb8376088a1cdc2f706a50b8e17186ba83cb22940f24223845e088a177c10106c502fe05f8106825f04bc1774231888e08c20dac12f0369057621c815c81f3106407c438f86ea158a0b4c169071d0e2e01884e284e70434139405588ba01521c1c36909dd015621f805486b7091412782bc867b0ba426c4319905620f41c18838861712ec1094167809e059a177c0a506150a6e150829a81f31084217842701f10b8e18c868285b3113c46c819b08110a4e21c87e884ff09bc465425187f2122a118c3ad080a0f4a10fc05104fd036e0288329171e036a105c1310295074e2a984e50a1e0d6a013c2510531005600a802701ad070631c86a3018e196a0a7c22d0466201209ec2dd10ed04e62a48288826f0fec36740f984a20a7205dc6cf06ea134204bc5a70f3101d6138818480c700a400b80d480c321b41c18874803706bc0e94003843e0e6c11882330cd90006504807500020f2c5054001800611244a7806313f2018404b89f113fe04f400040039416038400d89f90006028200dc0e10892253c47480bb140606644fb8097003502ee07081b6803711244a782a5006a0b6400d85bd00d2281424782ef09ee281c14984c5041611b2001c1c90892253c16c80bb00060ba45014003854a000a05dc449129e025e0538be113e901c609a887a803701d404b8a0314160f3c03889f10176025c501807113e202a400d802101420bac1738a07026e281205dc20513fd02e65c4849500d9025e01081b680eb11fc4fc407193fe02e44f981390152006c0108027141601d405082e905d60b9c5018a07140a11e41ac80970a1601c4290409785d6281c1738a0506b2025c260841701f20e2c085839d028e053c4fa407594160ee44fc80750796282203ac0b913e604e41dc89f90382009c0dc89fb00ea02ec05c802905ca0b8c5038a03067a0f021dcc3f7017a02ec01388af115a065c1dc8a0307aa0f5c21943b9941602e44f984f3004e0b9c1758a05140e28241ac83b90a43)) (q (ReplayFast.packedGroup 6 0x109415e81fb0a4a0a7c19c804505ee2ccc0a48103165505260a489cf054a2d220a4c2a705422742081c68904be1a3a068c17901a208d417b83ad0672040c595815d03560fa4116410386722d2c1d6820d02d6096434e40d1802a0064114847501a2010403d80790732167c0a68896802b0054028801903ea05e4114802b0652040a015c47b16f605ea00ac019045200ac00a81f502f213540bd402b803207d40bc846f0876034c01583490686116c0848b7b02f60c840b6402b808200640fa822902a2034c19f81eb02f211bc21d810916f605ec015816f068a0a741d68003041e07fc0f782e3063610140a441ef95b20a9c4cd416f82de0eb41cc83510666083c36483e70d8505e62bb8179020900ee28f80ef0075034610482bc803300640f7843b040a07dc0f8841f08562e940fc80d1069d07de0fb817d078508160f782f703de0d1c0fb817d075a01041cc834304ee057459541f7803207bc21d81f7085616e20f7c01903de001c08241ff96ae2d4415289d883df2e9411a84250a9d06be1e583c91619025e0f780970466169c3e5406180c2089a0d5c3e907d621a20b5c54907fe1004398415d82ba05ac435417b832e06a20b5c25904ba21720aec25b04ba2132082c041081103360018151072a0f7c10f8adb164a06bc171404b86be081415940439146033200cc043003207e42128ba50321006608281910602040c00c82f7032200642bb8347060204145d2842503ee05ec02580d700520a742628003041e057435f85230d520a3451f415d87ce0f92082c01906920dbc0208399020a05ac27541058aa200660a8810502ba0064066c5690b0e165c2b6855f019a160a0aec07900f6000c44b855e820b08d40ff817702fa05ec0ae810503a60f0a0c8c041038504160ff817b01160c9c0a8843b09aa11dc0b581050356064408782c083ff07dc0ff842b064e10ec23b4235869a0d4c2288ba48293052434041c383861b32118c4ff06bd0186030887906fe21ca113c06110fd087e320862d0c86193432580cd0ca9010e0228b7b008607fa0ecc68b0d2e0e04346419f8652067a0aec1d902b9087610e83cb079a2d1210ecb0307922c2a102c2cd06ad07965988aa1040a2c1a0e1c3fd0ca505c61c3831908da21020aec3f703f1040e028821f0052035a042c0290201010602080850cd102be0be812d06a50216057804180361114020845f0a8e129c34182350ce501060208227010a11741fe83fb0736191a042c17d025a040a020c1530036117410e8227008223640b981e5038501060a9808508ba0874020801b0386117410e834302a22b5c0a481710635021600d844508be14f426e822702ba23640b9840f0109057622e821d0036089c0a9844508be150c242853d0082070c26e834302a22b5c18d815d001e0cfc084826f030608c414341c381b209fc53d415d82e6103c32b415383a2089a088c3fd0c7d01060208418815f0ff4320409f84de0cfa020c04108ba145c17b8350810b0ff437a404188ba0d4402080af09ea0a540208085003602bc1fd845d043a027c17b829d0d3e2d0c146869a815f197432884ab0662070c0b980c5015e100c3504041822205f40968517008204440be812d02a605741fd87fe82bb05f4096808500360d9423d80f907f605743e381b90e42201c0d7828d164d054e1fd817d025a19bc0a98646808311740208350825b1814096826c80831a0c04280410036117c2a384a705ee08d4358871a84db09b4057411182220a5604284ab087a006c020845f0a7a13941fc864f0bea19c2143c14907f620220c9c217032507b61d881ec83a70c1c1c74085810a04ec22e821d000e074a13fc3fd06c10216042841884a318dc195867e810b11741a8813b08ba087400d836f010a249411bc22b09d50216042822787f20ff432740858276117410e801b0cba1194255853d04fe236400784dd02e60234328840f147a1b8c04287aa841f2d3c4eb82a31695083612e825b0d3104ee0bc820f027508262188309060e138c0fd41d380360ce4599413b83a6044409d81c187f2129209dc20d027505c620282fc82cf05c4208404188820102030c0610702089a09dc2970f750446088870d07f21c42088c3fd08021ee200dc01b017f13d43494041888611143d9401b80820fa401381c1022202fc00d837504de037c19f80cf0275057642f82370f510446020811107d20f5a088c2f7028102fe088852702220f4c0b3815d088202fa0b3c11107590576088804102cd0446020815d07d204420e0c1c104120fec11bc73b1012054c3ee415d803601041f4815d088a0f5c05fc0bf04de037c062828682bb0fa40ae422d84b20ee20aec027038102fe05f8527017e057422e80070759057605f815d0386112c06383dc82bb009c3d182950dbd02fe02080bf02ba074622e800683831ef41fe870e82bb0fa41f58520817f0fa402080bf022319741fe8700817f01041f48027017e07040e140bf8f5e0a543704041822202fc020827f07a504461d680bf8082006c05f88cb11b20d0c0e840bf803623640be845d0036001c0208351004e038422e821d02a2232c1d781170bb623640b9809f08aa0f6426b860f04a2057419181cd017e0bd4088831b045a1ba411b86ea84a30c0c1b483630a7e105a0f2c3af022e0792116c7ad08061c4a00dc3eb004e) (ReplayFast.packedGroup 6 0x28c2005ca31058e002a028c5130f3d011e0288b0701c62c0c02380cf1601011e583805101c62c0c023814913550146583803114de03cc07a89ab0066029c0348491093a0bac1d182f905860b4c02840f5808e03ce17580f300f20282079c2eb006229bc27c83a305f228c416b811306f2166c05040f18446098a071c031016f0cd417883a305f20a6417680b706d60d6c45d834a81af03f454b408387560d440a18082819f0a8458440c384ae0cbc25c85010a5902de1788392816b00c4537832d0676038c54b40898756022456540b3843a2c22058c5070bf607f204bc03114de0774258849d059200e2044c39d0746052c09a8b06810300c416f8a6e80a300e45184049865a0cbc18e8a96806f0d6446840318092053447e88ff006e02040188b0100a20ca4122816109d205fc05a8371012e14c41d782848063053426a89ab010228c401880a307560e8c5658b0701122c1416e823f058e02c455e80b3016e1422059c0b3160a01240c582b4816f124c29740b1821e03d2044c14d006e01241588343026d020602484b2806f00dc58080490a0628c41948051029a0e8c58383ab15960ea40cf80f301ae0b2c55e80b7160a043c1ac8634806f05341d58acb07462c1c26a89ab014e030c58182a3006e01a424784f7019e14b454b832d03e501260408a310092023c0408a31029a048c47e88ff03e102060408abd0232053447e88ff095902060b58acb02ce26ac01880a301622c04040814d06e6042c1ce80f1025e04a42638229093a022416180da82d70eac0a641678162011c58040b18162028c0b340b1829a02c454b84d502160e744d583ab159605ac10540b1829a042c1ce80b1103a2c1c26a89ab07562b2c09a814b02d71324035c49300d62c220b3c4d5135505360a6823482cb0b0c2834161802a0a3a0a6c14d0652058428385fb160e0e0c26a88c303b1058e27386a482c3053417382f882bf0e541ef8b0682bb06cc1c5414d85860c541948155160213544d58acb029a053e1538b08829b029c01b8069091e1244257840b09820984581823b00120ba414c832d067612d454b4149854a2c2209dc3ab027605841a94143875604ee11a8ba508460dda084c083159503be05880ee81fb03f45378047028601145e38015024a2c24576881d16020eec075803d065a0cec58180c3047a0a8429684d104c9011e02381a3021104de00a80d8825b044c25b81dc823b231c4628476805b0c4c2dd802c820713443444101814e13ea07ac23f058e04f424d808881df0ca42c040e7863e09f206ac801106e1f5c06a8181045e039c23e814f0aad039e06a8831080a20ca06ac0150ede035441a801b01ce058c41784cd0a3a1e92073c83302e6236407340d590660354073c3f9105d035641b8801089e00543b783af099a0f6c39687a50306073c10384e109ba103c0b9817511b220ba069c0ab031d034602e807705b62fb2066c0cd05420a9c4cf40cf895e13dc19782e10516095a066cadd054a2672065c6970d960a3435740c786da08c2061cb0305c22c1a04ec47b01ee09aa031c06303a5025e158801f05ad013e5a783cf1621010e027833701a9008e02a802300861a7202ac0230a32010e1ff83f90d41008e46c81d10086008c00d833f00aa117c2a1848304aa04dc42988610552209a021c0150036008c02a8097023a0d9422f853b0a2a150c242853d09ca010c1b4825301e2027407d404387a6031c0618042818f0f541fd84030e8e0bfc3a440c387fa1ccc0e5873a8087217c42a82ff10a1008e1f1804100360d9404b83430046010c19f40239146008a021c27508b213bc0738325018e008e061802309420e0402140c7849a0df401140c3804612841fd840307021d2204ec22f037608945ba83f30cb9025e00a801b07c20e3404e809707fa0f42057c01507190276063840d02be117a04bc4150db101ce04b80c3051a059a021c73507fa2152012c13f0615008e2328545073e128200ac0150852010a00ac0230086085c039801480470054011817d0259008e0118408802b027400a84290049027610b804280eb0fd4152854a804b0f14011c023004a05f40208217025a01ce17b8234804b008c5c0802302fa010410b860b00a2075429a802501ae02c43c98210804b008c0be8041042e182c02880cf06ca032c27740238276010401381d500e60f0c03a80cd015e008c012809d076a183c09940af85f60dd422c81d5087602bc06980cf09aa022c068826905ae049c18640d1832600b2057c1d3015d03361e182f700e608d2057c43b174e182c237830f09c501d61e182f70a1501ce10b80408087005410d804100860bdc1e24043802a086c02083c5002a086c05780150436041201dc2c500e500ae089824280330524107401580560bdc11a8015020600ac0688179003208a40c88ba501360404288819902ca05dc00183ad06920544021842508a20c7c0e9803b00ea03d41658383019a0f7c0f286628077147c077803b112e0f7c31c863707ce2d4a081c17d06ca10bc0fd410183f6075c0bd402b81a205e404d802b04ee12f40be817a805700640bc80d1013608a42ed801508ea11bc21d802b04f6091c1c4820902f606e40f482bb04960bbc080819108a20d240a88003019a225c317402b82fa003c01540d1970200540bc801908ea03445d284510846))) (q (q (ReplayFast.packedGroup 6 0xf401d8219152100f610c8ae4807701dc16e832f027e2b1c033848f092e12bc23480d307da08040c38197159900de5158037144d00e622380a7014628ac01bc32f141d00c60b1847f06aa00c45758a4d156200dc57a4031889200c41978a4915ce2bcc01bc113006900c650a8a93152a044c0f14025800e0d1c210801500520d2417b8437084e10bc299804d005e2e3c1d8817f075e03e415f845d002e0e8c1d583b7073a150401b8025150a2dac5748b6514962abc2248030806f0d1c07540258a8200dc01c810b004a0a945718a7f0226291a01cc039054a11e424083ee80732b8c1218aaa806f15044d089eb12de278c4af8987026a00c6197812c8053001c19f83bf084206845d2402581b2040c00084db12dd001e17b83c5002a001c00b801b024e08dc21b84750959007e31d8364802f01141cb4013885a0ef415e400d889e232c46c8ba505b2014c282400b801626ac0098b01029e007c5838017006229bc00589ab0066003405c80b4803f005c19a800c802f005c0098b010016053c4d54017806229bc00589ab006601b427c8b05002e004c580823f006229bc00589ab0066124420580f0802f003400f8299002e004c58084f9160a0b0c163808f1461007e174800c8027003427c8b05006229bc174801f00262a5c2788a31016e2c1c09f80b5047212c455e8bd1006d004e067800c801700340058acb00620eac04d833d046a159c041400d80162b2c0188013001a026c09d400d960626ac0a4803114de00cc00684f9160a146c581400d801a004e0058108801b0cb40058acb001a03ac18e80bd0756031c0af400d80260034196800b1596026c0188082801b2c0c27c8b0504820b6c0068025096230dc15b83f11615009654b803114de137c57f4013952e2c0c27c8b05006229bc4d58033004a00a40098288805326ac0a48b02804b2a5c581832d065e2c1c0058acb074a17b2006c03114de2a5c05584f9160a2c0c16d800b1596003458082c714622f1c4d588c301862c1c1d38025065a17b2012c03d0a5a004e27e8501171212640498212801b2a5c1618b03001a28c407984f9160a002c56583ab016205240ae400d80162b2c47e88ff0a06048408f8476801701c45808047026a13e4582803114de002c0068a31058e00e401d849f093a0dfc5ee805103ba2c0c54b82e9016a14a2006c071001a2c0c0128bc711850036009807b09f22c140388b01047e00c4537803d008e0b7409a807711fa23fc014833b016a2a5c5c48059015601bc00680a70101009603d803114de01c4580803d008e04d427c8b0500d603445f584930091002e009800b00f613e45828071160208fc0188a6f007a011c16e813500ae28c40128b0300d603440288beb092630dc15a8259009301a414480491355009627c8b0505ba00c453788fd11fe00a4196833b016a2a5c2588025186e0e740b282b480af08fc163803909360ad2014c3c1002e00a404782d511da11da028c07b09f22c1402382dd026a01dc02e806b0f3d004e00584f9160a01c4580823f008e00c45378abd06b209cc2618115027a0b1c12c8a31036a0142005c03114de01c4580803d008e13e4582800b157a02b4086835901120322005c0711602011c09a84f9160a00c453788fd11fe002c1ce803b1462015c05389ab002612b202bc03114de13e45828047026a01c4580800b073a00ec5188085152e2f1c1d4839d00f600c45378071160200f427c8b05008e0b7409a837d00ee26ac02b810117da042c24982ab00d214dc1ae88c306220f02042c00b073a01ec0188a6f00e22c0401e84f9160a011c16e813500ee02ac110883b02160cb41978b03010a0f02035c0a5014e28c4028cbc71355004e08d8488801701ec0388b0109f22c1402382dd026a01dc04a800b00a2023400989ab00ae01ac5f6401380262f1c518408d828a051c4074051812a01c40058632802701ec0388b0109f22c1402382dd026a01dc0188a6f014a044c163855b00a1002e58084f9160a00c453784bb0182041c0c2801301520234005409580e200c404b80950cf60dda04bc07b006229bc0388b01007a13e4582804705ba04d403b89ab014e2ee204ac071160213e4582809505e62f1c51882c70d31025603884f905f20de45e382d68113071c139407b80f6025c4d54049808e00c4024832f01ad01ee0388b01029e01c403d832d012a00c45378b01007a011c03484950826026458182e90782093c059808909da042c00a810281670be40e9834c8133025427c8b0505ba0a0c059854c80f702540188a6f00e22c0401e84f9160a01ec54b80971356026458188c30271026619d814f01a9025e04b8af7038a2c2a04bc071160213e4582803114de01f458581b716062f1c51882c7161200e42eb829a80f7026427c8b0500e22c0411f803114de00f4023813500ee02ac0ee850d00f602064d5815703462bb40ad81b915ed01ee5c48495010101c60388a97008e01ec27c8b05012e038a03dc32d065e01ea038c071013626ac58482a51606033e19d801e80f7007c5814071819e03d455e807b01e613e4582804705ba04d40188a6f00ae00cc0538069091e125427b84a900e2104c0a580a105d22c2c581824105120a441bf8407057103d602384f9160a00c45378359036a03ce04d89aa81c713c451840cf806229bc08581130a06) (ReplayFast.packedGroup 5 0x11ec0038001086e0cd41c8800d03da03dc5ca836b16f608ac03f802d05960062007c00700022df2006c00105f1001e00080150852001c1a284510a4a068404888d9067e10b421383b10a620d04077851f00960554006812504560a04168837a801b000400383450a4a0684278833e800f005421b800708d600340d08ba500ca003c5ca809d01fe08aa007c007000200d41a6400d800e00041a6809f0069001e2148007053e003423d81970002000c5a88b4d00660182006c47b001a068419f81a70852001c0cb845d00020edc1a6800f04de023c33a838300e60a0c01b400d801a00e201bc03703fe00cc030803a806f05c401b400d974a10841b281730852001c00a8001022e19d41c1800d017e0f7c06581ad00be145a01dc9d5054a2d4a01cc001069900660018019017d00de52089d509b62d4a01ac675070500ce0d7804e805f00bc5f6403180361192017c56107fa163a015c925034a049a014c02708c90076066801c804b0924073401f80361b2200ecae715c20a8c4d1401785860152002c005001b044432e4007875e113c1b284cb033622ea000c00106ce0bdc0068385059e001a006c3050c19001e17b83568003001c0008365001a005c214801c802f001c0148017068e0bdc15f802b001a007c01280d5054a058c35583cd136500ae01282f7000e003401982f707a5007e0128001003e0bdc01482bf000e0d1c00b83a3086e049c0068349005e00ac019803b00622daa019c28d07ad00c61978aae805f2e3c1a380ed0fce114c101402b8d5a0fec34d400d85ee0032012c00705ee0094006c3490019009600384290002007c17b8437000e005c1a3829f036200bc1a4802500522e3c0158467002a077c13c402b802e000400f82f7000e0d1c1d5839d0fce2b4c4e280ed00662a74047802b147500be01482f7002a036a012c017000e0d1c14f81b10002007c17b8029086e0d2453c8279002a10a423381de80030bdc0148007068e0d245c78001085203b2000c0250052001c1a482f7086e109c21784210a6601345c783b102fe0ebc1a380f9077a117400b83a307560e74018802f000200d401b897112c20cbc01c83c912e900e6438886d055e213a01bc3b7043100d61ce896d14ce29445368035007500be1ce83ab05ee0e8c00b8007068e0ecc1d78029077a03e421083b1069205fc21b8427085e14cc017804d004a00c45c7845d076e058c01d803700720a3436386b3055e1a7a01cc95d133e26144d281130262021c0de82ac806f00e401b82a5007a00d40158a2e806b00d4085810700e900f6509811305be124c55684c9091500ee3458693055e1a1a01bc039006e)) (q (ReplayFast.packedGroup 4 0x7041288003004602fc22e801d09aa15ba005c0010022000c0118271000a05440e08251006215142518041004e2b240458a2d074206fc3a540058016000e0018041004e0054008800100560852001c041000a004400a8043001e0054002831703b605a402980250a161164001400f800a00041e185670a1500160b980010082009c002801900360efc00980bb001e02ba00dc041005214f426e802702e6000422e83bd003607840e6802b02660d4200dc005015d00660028041005214f426e8173018a079c0574005808200a429e84dd000205cc00a800501bd00460e881c102a61b02001c0030082009c0154001828200040064003800610ca007c46101f5002e17b8022800714e421b8435020a000c2388473087210ec0ca82930142004401080e1025615ac06e811c800710dc21d800300fa01e407080e911ee245c45e81bd0b5e16cc2d684051295000e00180a105d606dc0c44003801e000c21a81a70676248c490800b079a007a007c4350386003c00d88f70342248a007c003086a05cc0d48487004e241c02d88a7040210e44a581c90c3e2ff41a983a30756251447782e5026a029c0174003833a003c001891c801f067421a8923004e1b24007833b12420f24493400f883a188a006c1c10a1d001e00a8007000217b4007846b0852) (ReplayFast.packedGroup 2 0x1a001c0e180010006008c04f8011000a05440e082510002000c011801500c601040138201002e0c5422e800b001e14c41e38195159e2b245708159031a0d4419a803f099e134c196833b15d6102c5c48a930892099c00480e4801f002c008800502a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16891 : (runProg 6 (evenMask 217) (s16891,get4 s16891 0) p16891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h88 h93 h100 h104 h108 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1221 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u95 := (R (R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96) u127 127)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u104 (R u88 Z2914 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2924 88) 104) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s16891 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5589 u96 96) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,Z6893,Z1341,Z1341⟩,(R u62 (R u54 Z2790 54) 62),Z4630⟩,⟨⟨Z247,(R Z5853 u117 117),Z247,Z247⟩,⟨(R Z1764 u100 100),Z7155,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3318,(R (R (R Z4833 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z6416 u95 95),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u57 Z2097 57),(R Z7589 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3651,(R Z5203 u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z6754 u28 28),(R Z915 u86 86),(R Z915 u86 86)⟩,Z2404,(R (R Z4018 u12 12) u76 76),(R (R Z5418 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5657 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6934,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2955 121),Z4704⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),Z6004,(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨Z1821,(R Z7254 u28 28),Z1821,Z1821⟩,Z3382,(R (R (R Z4855 u12 12) u76 76) u117 117)⟩,⟨⟨Z693,(R Z6542 u28 28),Z693,Z693⟩,⟨(R u108 Z2166 108),(R Z7653 u95 95),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3759,(R (R Z5236 u86 86) u96 96)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z6787,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z4196 u86 86),(R Z5441 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5692 u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z1672 1),(R Z7006 u95 95),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3020 57),(R (R (R Z4769 u12 12) u76 76) u86 86)⟩,⟨⟨(R u65 Z431 65),Z6108,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1923 u117 117),(R (R Z7353 u28 28) u95 95),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3446,(R (R (R Z4890 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6668 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2241,(R Z7751 u28 28),Z2241,Z2241⟩,Z3861,(R (R Z5267 u86 86) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6839 u28 28) u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2608 u116 116) u118 118),(R Z4320 u96 96),(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5746 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1734,Z7070,Z1734,Z1734⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z514 u12 12),Z6268,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u7 Z1995 7),(R Z7466 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3574,Z4961⟩,⟨⟨(R u1 Z827 1),Z6731,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2345,(R Z7815 u116 116),Z2345,Z2345⟩,(R (R (R Z3983 u12 12) u76 76) u86 86),(R (R Z5340 u96 96) u100 100)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6862 u119 119),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2664 u116 116) u119 119),(R Z4428 u96 96),(R (R Z5541 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5603 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1370,(R Z6899 u116 116),Z1370,Z1370⟩,Z2839,Z4644⟩,⟨⟨Z269,(R (R Z5871 u117 117) u127 127),Z269,Z269⟩,⟨Z1770,(R (R Z7172 u116 116) u119 119),Z1770,Z1770⟩,Z3326,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z6444 u116 116),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u121 Z2119 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3665,(R (R Z5209 u86 86) u96 96)⟩,⟨⟨(R Z938 u20 20),Z6761,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2423,(R (R Z4026 u12 12) u76 76),(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5668 u100 100) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u126 Z1545 126),Z6940,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2959 121),(R Z4716 u117 117)⟩,⟨⟨Z387,(R Z6024 u116 116),Z387,Z387⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7270 u116 116),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z3388,(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z702,(R Z6576 u95 95),Z702,Z702⟩,⟨(R u108 Z2177 108),(R Z7672 u119 119),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3789,(R (R (R Z5246 u86 86) u96 96) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6806,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u108 (R u104 Z2491 104) 108),(R Z4224 u86 86),Z5459⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1694 65),(R Z7020 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3030 57),(R (R (R Z4774 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z462 u12 12),Z6188,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u54 Z1934 54),(R Z7409 u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3471,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨Z774,(R Z6708 u119 119),Z774,Z774⟩,⟨(R u108 Z2280 108),(R Z7769 u95 95),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3866,(R (R Z5288 u86 86) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z6845 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2619,(R Z4356 u117 117),(R (R Z5511 u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5774,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1743,Z7076,Z1743,Z1743⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z6304,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7477 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3613,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6738 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 Z2380 126),(R (R Z7832 u116 116) u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R Z3992 u12 12) u76 76),(R Z5344 u96 96)⟩,⟨⟨Z1319,(R Z6868 u119 119),Z1319,Z1319⟩,Z2674,(R Z4464 u96 96),(R Z5561 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5616 u96 96) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1390 u95 95),(R Z6907 u28 28),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u57 Z2947 57),Z4654⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z5964,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1788,Z7195,Z1788,Z1788⟩,Z3352,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩,⟨⟨Z657,Z6468,Z657,Z657⟩,⟨(R u121 Z2126 121),(R (R Z7603 u95 95) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3713,(R (R Z5218 u86 86) u117 117)⟩,⟨⟨Z943,Z6766,Z943,Z943⟩,Z2438,(R (R Z4042 u12 12) u76 76),(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5675 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1560,(R Z6961 u28 28),Z1560,Z1560⟩,(R u121 Z2963 121),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u65 Z415 65),Z6040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1885,(R Z7290 u116 116),Z1885,Z1885⟩,Z3424,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z6600 u95 95) u119 119),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2210 u44 44),(R (R Z7738 u28 28) u95 95),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3824,(R Z5258 u86 86)⟩,⟨⟨Z1044,Z6811,Z1044,Z1044⟩,(R u121 Z2541 121),(R Z4248 u86 86),(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5721 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1701 65),Z7046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3047 121),(R (R (R (R Z4780 u12 12) u76 76) u86 86) u117 117)⟩,⟨⟨Z485,(R Z6232 u119 119),Z485,Z485⟩,⟨(R u104 Z1961 104),(R (R Z7444 u28 28) u95 95),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3501,(R Z4921 u86 86)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z6714,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7781 u95 95) u119 119),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3881,(R (R Z5299 u86 86) u117 117)⟩,⟨⟨(R u57 Z1242 57),(R Z6849 u95 95),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2634,(R Z4392 u93 93),(R (R Z5515 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5807 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1756,Z7100,Z1756,Z1756⟩,(R u126 Z3205 126),(R (R (R Z4820 u12 12) u76 76) u93 93)⟩,⟨⟨Z599,(R Z6348 u119 119),Z599,Z599⟩,⟨(R u71 Z2021 71),Z7549,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3619,(R Z5193 u86 86)⟩,⟨⟨Z859,Z6745,Z859,Z859⟩,(R u126 Z2388 126),(R (R (R Z4000 u12 12) u76 76) u96 96),(R (R Z5359 u100 100) u117 117)⟩,⟨⟨Z1326,Z6884,Z1326,Z1326⟩,(R u54 Z2722 54),(R Z4540 u117 117),(R Z5567 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5642 u96 96) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1429 84),Z6920,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2951 121),Z4676⟩,⟨⟨(R u7 Z312 7),Z5984,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1813 u100 100),Z7220,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3359,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z684,(R Z6488 u116 116),Z684,Z684⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7617 u119 119),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3735,(R (R Z5229 u86 86) u93 93)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6783 u28 28),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R (R Z2452 u79 79) u127 127),(R Z4068 u93 93),(R Z5434 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5680 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z6992 u28 28) u95 95),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),Z6080,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1897,(R Z7298 u95 95),Z1897,Z1897⟩,Z3430,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z6644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z2223 108),(R Z7745 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3854,(R Z5262 u86 86)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z6819 u28 28),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,(R u54 Z2573 54),Z4278,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5738,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1723,Z7056,Z1723,Z1723⟩,(R u121 Z3060 121),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z489 u76 76),Z6248,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1977,(R Z7453 u95 95),Z1977,Z1977⟩,Z3522,(R (R Z4933 u86 86) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6721 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2310,Z7797,Z2310,Z2310⟩,(R (R Z3895 u12 12) u76 76),(R (R Z5308 u86 86) u117 117)⟩,⟨⟨(R u121 Z1271 121),(R (R Z6855 u95 95) u119 119),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2660 u116 116) u119 119),(R Z4416 u93 93),(R (R Z5524 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5831 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1760 u100 100),(R Z7130 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3231,(R (R (R Z4828 u12 12) u76 76) u96 96)⟩,⟨⟨Z621,(R Z6400 u119 119),Z621,Z621⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z7571,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,Z3644,(R Z5197 u86 86)⟩,⟨⟨(R u84 Z894 84),Z6749,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u126 Z2394 126),(R (R Z4010 u12 12) u76 76),(R Z5378 u117 117)⟩,⟨⟨Z1337,Z6888,Z1337,Z1337⟩,(R u62 (R u54 Z2777 54) 62),Z4590,(R (R Z5580 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1355,Z6894,Z1355,Z1355⟩,(R u62 (R u54 Z2792 54) 62),Z4632⟩,⟨⟨Z259,(R Z5858 u117 117),Z259,Z259⟩,⟨Z1765,(R Z7156 u116 116),Z1765,Z1765⟩,Z3319,(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117)⟩,⟨⟨(R Z647 u79 79),Z6428,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u121 Z2112 121),(R Z7590 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3656,(R (R Z5204 u86 86) u117 117)⟩,⟨⟨Z917,Z6756,Z917,Z917⟩,Z2407,(R (R Z4020 u12 12) u76 76),(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5658 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6936 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2956 121),(R Z4706 u127 127)⟩,⟨⟨(R u7 Z335 7),Z6008,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1822,(R (R Z7255 u28 28) u116 116),Z1822,Z1822⟩,Z3384,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z695,(R (R Z6562 u28 28) u116 116),Z695,Z695⟩,⟨Z2171,(R Z7654 u95 95),Z2171,Z2171⟩,Z3760,(R (R Z5237 u86 86) u96 96)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R Z6791 u116 116),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R u108 (R u104 Z2485 104) 108),(R Z4212 u86 86),(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5694 u100 100) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z1678 1),Z7009,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z3021 57),(R (R (R (R Z4770 u12 12) u76 76) u86 86) u93 93)⟩,⟨⟨Z436,Z6112,Z436,Z436⟩,⟨Z1924,(R Z7355 u28 28),Z1924,Z1924⟩,Z3449,(R (R Z4892 u12 12) u76 76)⟩,⟨⟨Z758,(R Z6672 u119 119),Z758,Z758⟩,⟨(R u108 Z2269 108),(R (R Z7752 u28 28) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3862,(R Z5271 u86 86)⟩,⟨⟨(R u7 Z1143 7),(R Z6840 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2611 u118 118),(R Z4322 u100 100),(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5748 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1735,(R Z7072 u28 28),Z1735,Z1735⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z515 u12 12),Z6272,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u7 Z1996 7),Z7468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3589,(R Z4962 u117 117)⟩,⟨⟨(R u65 Z840 65),Z6732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2346,(R (R Z7817 u116 116) u119 119),Z2346,Z2346⟩,(R (R Z3986 u12 12) u76 76),(R Z5341 u96 96)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6863,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2665 u119 119),(R Z4440 u96 96),(R (R Z5550 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5604 u96 96) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1375,(R Z6900 u119 119),Z1375,Z1375⟩,(R Z2850 u56 56),(R Z4646 u127 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z5956,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1771,Z7173,Z1771,Z1771⟩,Z3337,(R (R (R Z4841 u12 12) u76 76) u100 100)⟩,⟨⟨Z652,(R Z6448 u119 119),Z652,Z652⟩,⟨(R u121 Z2121 121),(R (R Z7596 u28 28) u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3666,(R Z5211 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z6762 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2425,(R (R Z4028 u12 12) u76 76),(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5672 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1547 u86 86) u93 93) u96 96),Z6943,(R (R (R Z1547 u86 86) u93 93) u96 96),(R (R (R Z1547 u86 86) u93 93) u96 96)⟩,(R u121 Z2960 121),(R Z4732 u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z6028 u119 119),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7272,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3413,(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z703,(R Z6580 u95 95),Z703,Z703⟩,⟨Z2187,(R (R Z7733 u28 28) u95 95),Z2187,Z2187⟩,Z3799,(R (R Z5248 u86 86) u100 100)⟩,⟨⟨Z1023,(R Z6808 u28 28),Z1023,Z1023⟩,(R u108 (R u104 Z2498 104) 108),(R Z4230 u86 86),(R Z5460 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5713 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1695 65),(R Z7025 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3031 57),(R (R (R Z4776 u12 12) u76 76) u86 86)⟩,⟨⟨Z472,(R Z6200 u95 95),Z472,Z472⟩,⟨(R u104 Z1951 104),(R Z7413 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3472,(R (R (R Z4897 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z6710 u116 116) u119 119),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7774 u95 95) u116 116),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3868,(R Z5292 u86 86)⟩,⟨⟨(R u7 Z1149 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2620,Z4364,(R (R Z5512 u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5777,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1744,Z7079,Z1744,Z1744⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z6316 u95 95),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7486 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3614,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6740,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z2382 126),(R Z7840 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R (R (R Z3994 u12 12) u76 76) u93 93),(R Z5345 u96 96)⟩,⟨⟨Z1320,Z6871,Z1320,Z1320⟩,Z2680,(R (R Z4468 u96 96) u127 127),(R (R Z5562 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5624 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1392 u95 95),Z6910,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4666⟩,⟨⟨(R u7 Z304 7),Z5968,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1790,(R Z7200 u116 116),Z1790,Z1790⟩,Z3353,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117)⟩,⟨⟨Z663,Z6472,Z663,Z663⟩,⟨(R u121 Z2128 121),Z7605,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3715,(R (R Z5221 u86 86) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z6769 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2449 u79 79),(R (R Z4044 u12 12) u76 76),(R (R Z5430 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5676 u100 100) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1566,Z6964,Z1566,Z1566⟩,(R u121 Z2964 121),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),Z6044,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1888,Z7294,Z1888,Z1888⟩,Z3425,(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6618,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u108 Z2217 108),(R (R (R Z7739 u28 28) u95 95) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3830,(R Z5259 u86 86)⟩,⟨⟨Z1047,Z6812,Z1047,Z1047⟩,(R u121 Z2542 121),(R (R Z4252 u86 86) u127 127),Z5476⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5724 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1704 65),(R Z7051 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3048 121),(R (R (R Z4782 u12 12) u76 76) u86 86)⟩,⟨⟨Z486,Z6236,Z486,Z486⟩,⟨(R u104 Z1963 104),(R Z7446 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3503,(R Z4922 u86 86)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z6715,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z7794 u95 95) u116 116),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3882,(R Z5301 u86 86)⟩,⟨⟨(R u57 Z1248 57),(R Z6850 u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2635,(R Z4400 u93 93),(R (R Z5516 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5810 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1757,(R Z7105 u116 116),Z1757,Z1757⟩,(R u126 Z3206 126),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨Z609,Z6356,Z609,Z609⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7550 u116 116),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3620,(R (R Z5194 u86 86) u93 93)⟩,⟨⟨Z864,(R Z6746 u116 116),Z864,Z864⟩,(R u126 Z2390 126),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R Z5362 u100 100) u127 127)⟩,⟨⟨Z1328,Z6885,Z1328,Z1328⟩,(R u54 Z2723 54),Z4548,(R (R Z5573 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5646 u96 96) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1435 84),(R Z6922 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2952 121),Z4688⟩,⟨⟨(R u7 Z317 7),(R Z5990 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1814 u100 100),Z7232,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3372,(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z686,(R Z6492 u119 119),Z686,Z686⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7621 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3754,(R (R (R Z5231 u86 86) u93 93) u117 117)⟩,⟨⟨(R u84 Z998 84),(R Z6784 u95 95),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z2453 u79 79) u127 127),(R Z4076 u100 100),(R Z5437 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5682 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1659,(R Z6994 u28 28),Z1659,Z1659⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z427 65),Z6092,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1920 u117 117),Z7300,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3441,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z6646 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z2224 108),(R (R Z7746 u28 28) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3858,(R Z5263 u86 86)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6820 u95 95),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2576,Z4282,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5739 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1724,(R Z7058 u28 28),Z1724,Z1724⟩,(R Z3069 u127 127),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z6256 u28 28),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u7 Z1990 7),(R Z7458 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3563,(R Z4952 u93 93)⟩,⟨⟨(R u1 Z817 1),Z6723,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3973 u12 12) u76 76),(R (R (R Z5309 u86 86) u117 117) u127 127)⟩,⟨⟨(R u121 Z1276 121),Z6856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2661 u116 116) u119 119),(R (R Z4418 u93 93) u127 127),(R (R (R Z5531 u93 93) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5834 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1761 u100 100),(R (R Z7135 u28 28) u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4829 u12 12) u76 76) u96 96)⟩,⟨⟨Z623,Z6404,Z623,Z623⟩,⟨Z2083,Z7572,Z2083,Z2083⟩,Z3645,(R Z5198 u86 86)⟩,⟨⟨(R u84 Z904 84),Z6750,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2396,(R (R Z4012 u12 12) u76 76),(R Z5381 u127 127)⟩,⟨⟨Z1338,Z6889,Z1338,Z1338⟩,(R u62 (R u54 Z2780 54) 62),Z4598,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1358,Z6895,Z1358,Z1358⟩,Z2836,(R Z4634 u117 117)⟩,⟨⟨Z267,(R (R Z5859 u117 117) u127 127),Z267,Z267⟩,⟨Z1767,(R Z7161 u116 116),Z1767,Z1767⟩,Z3321,(R (R (R (R Z4837 u12 12) u76 76) u96 96) u127 127)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6440,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u121 Z2115 121),(R Z7591 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3661,(R (R Z5207 u86 86) u127 127)⟩,⟨⟨Z928,Z6757,Z928,Z928⟩,Z2412,(R (R Z4022 u12 12) u76 76),(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5659 u100 100) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6937 u95 95),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2957 121),(R Z4707 u127 127)⟩,⟨⟨(R u7 Z336 7),Z6020,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1828,(R Z7258 u95 95),Z1828,Z1828⟩,Z3385,(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z699,(R (R Z6564 u28 28) u116 116),Z699,Z699⟩,⟨(R u108 Z2173 108),(R Z7657 u95 95),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3762,(R (R Z5241 u86 86) u96 96)⟩,⟨⟨(R u84 Z1010 84),Z6799,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u108 Z2487 108),(R Z4214 u86 86),(R Z5445 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5698 u100 100) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z1689 65),(R Z7014 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3022 57),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100)⟩,⟨⟨Z440,(R Z6162 u116 116),Z440,Z440⟩,⟨(R u54 Z1930 54),(R Z7363 u95 95),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3469,(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨Z772,(R Z6702 u116 116),Z772,Z772⟩,⟨(R u108 Z2271 108),(R (R Z7753 u28 28) u119 119),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3863,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨(R u7 Z1145 7),(R Z6841 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2612 u116 116) u118 118),Z4348,(R (R (R Z5509 u93 93) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5749 u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1736,(R Z7073 u95 95),Z1736,Z1736⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4800 u12 12) u76 76) u96 96)⟩,⟨⟨Z519,Z6284,Z519,Z519⟩,⟨(R u7 Z1997 7),Z7471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3591,(R Z4965 u127 127)⟩,⟨⟨(R u65 Z843 65),Z6733,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2347,(R Z7821 u116 116),Z2347,Z2347⟩,(R (R Z3988 u12 12) u76 76),(R Z5342 u96 96)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6866,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2668,(R Z4452 u96 96),(R (R Z5558 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5607 u96 96) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1388 u95 95),Z6901,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u57 Z2940 57),(R Z4648 u127 127)⟩,⟨⟨(R Z295 u72 72),Z5958,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1773,(R Z7178 u28 28),Z1773,Z1773⟩,Z3341,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨Z653,(R Z6456 u28 28),Z653,Z653⟩,⟨(R u121 Z2123 121),(R Z7598 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3670,(R Z5216 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z6763 u119 119),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2427,(R (R Z4030 u12 12) u76 76),(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5673 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1554,(R Z6944 u116 116),Z1554,Z1554⟩,(R u121 Z2961 121),(R (R (R Z4734 u12 12) u76 76) u86 86)⟩,⟨⟨(R u1 Z392 1),Z6030,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1871,Z7275,Z1871,Z1871⟩,Z3415,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩,⟨⟨Z704,(R Z6592 u95 95),Z704,Z704⟩,⟨Z2189,(R (R Z7734 u28 28) u95 95),Z2189,Z2189⟩,Z3800,(R (R Z5249 u86 86) u100 100)⟩,⟨⟨Z1025,(R Z6809 u95 95),Z1025,Z1025⟩,(R u57 Z2518 57),(R Z4236 u86 86),(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1698 65),(R Z7034 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3032 57),(R (R (R Z4777 u12 12) u76 76) u86 86)⟩,⟨⟨Z473,Z6212,Z473,Z473⟩,⟨(R u104 Z1952 104),Z7416,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3498,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R Z6712 u116 116) u119 119),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7779 u95 95),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3875,(R (R Z5294 u86 86) u117 117)⟩,⟨⟨Z1235,(R (R Z6847 u28 28) u119 119),Z1235,Z1235⟩,Z2623,(R Z4368 u127 127),(R (R Z5513 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5791,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1746,Z7088,Z1746,Z1746⟩,(R u126 Z3198 126),(R (R (R (R Z4813 u12 12) u76 76) u93 93) u96 96)⟩,⟨⟨(R Z543 u76 76),Z6328,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u71 Z2016 71),(R Z7491 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3615,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u65 Z851 65),Z6741,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 Z2384 126),(R (R Z7842 u116 116) u119 119),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R Z5348 u96 96) u117 117)⟩,⟨⟨Z1322,(R Z6881 u116 116),Z1322,Z1322⟩,(R (R Z2688 u20 20) u56 56),(R Z4506 u100 100),(R Z5564 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5631 u96 96) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1393 u95 95),(R Z6915 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u121 Z2949 121),Z4668⟩,⟨⟨(R u7 Z305 7),Z5972,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1791,(R Z7213 u116 116),Z1791,Z1791⟩,Z3355,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩,⟨⟨Z680,Z6484,Z680,Z680⟩,⟨Z2136,(R Z7610 u116 116),Z2136,Z2136⟩,Z3716,(R (R (R Z5222 u86 86) u93 93) u96 96)⟩,⟨⟨(R u84 Z952 84),Z6772,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2450 u79 79) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R Z5431 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5678 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6973 u95 95),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z6052,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1893,Z7295,Z1893,Z1893⟩,Z3427,(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6632,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z2220 108),(R (R (R Z7740 u28 28) u95 95) u119 119),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3833,(R Z5260 u86 86)⟩,⟨⟨Z1049,(R Z6816 u116 116),Z1049,Z1049⟩,(R Z2556 u117 117),Z4256,(R Z5480 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5728 u117 117),Z88,Z88⟩,⟨Z1712,Z7053,Z1712,Z1712⟩,(R u121 Z3058 121),(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127)⟩,⟨⟨(R Z487 u76 76),Z6240,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u104 Z1965 104),(R Z7450 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3505,(R (R Z4925 u86 86) u100 100)⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z6716,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z2295,(R (R Z7795 u95 95) u119 119),Z2295,Z2295⟩,Z3885,(R (R Z5302 u86 86) u127 127)⟩,⟨⟨(R u121 Z1265 121),(R Z6853 u95 95),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2655,(R Z4404 u93 93),(R (R Z5519 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1758,Z7111,Z1758,Z1758⟩,(R u126 Z3209 126),(R (R (R Z4824 u12 12) u76 76) u93 93)⟩,⟨⟨Z615,(R Z6368 u95 95),Z615,Z615⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7564 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3633,(R (R Z5195 u86 86) u96 96)⟩,⟨⟨Z882,(R Z6747 u119 119),Z882,Z882⟩,(R u126 Z2391 126),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z5369 u117 117)⟩,⟨⟨Z1331,Z6886,Z1331,Z1331⟩,(R u54 Z2729 54),Z4558,(R (R Z5576 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6923 u95 95),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u121 Z2953 121),(R Z4696 u117 117)⟩,⟨⟨(R u71 Z326 71),(R Z5992 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1815 u100 100),(R Z7250 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3373,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z690,(R (R Z6534 u28 28) u95 95),Z690,Z690⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7622 u119 119),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3756,(R (R (R Z5234 u86 86) u93 93) u127 127)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6785,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,Z2454,Z4100,(R Z5438 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5686 u100 100) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z1663 1),(R (R Z6999 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3018,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z6094 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1921 u117 117),(R Z7322 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3443,(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z6652 u119 119),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2226,(R (R Z7747 u28 28) u119 119),Z2226,Z2226⟩,Z3859,(R (R Z5264 u86 86) u117 117)⟩,⟨⟨Z1082,Z6821,Z1082,Z1082⟩,Z2596,(R Z4313 u93 93),(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1726,(R Z7059 u95 95),Z1726,Z1726⟩,Z3071,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨Z491,(R Z6260 u95 95),Z491,Z491⟩,⟨(R u7 Z1992 7),Z7461,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3564,(R Z4953 u96 96)⟩,⟨⟨(R u1 Z823 1),Z6724,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2342,(R Z7801 u116 116),Z2342,Z2342⟩,(R (R Z3974 u12 12) u76 76),(R Z5314 u96 96)⟩,⟨⟨(R u121 Z1277 121),Z6860,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2662 u116 116) u119 119),(R (R Z4420 u93 93) u127 127),(R Z5537 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5837 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1762 u100 100),(R Z7150 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4830 u12 12) u76 76) u96 96)⟩,⟨⟨Z625,(R Z6410 u28 28),Z625,Z625⟩,⟨(R u57 Z2089 57),(R Z7577 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3647,(R Z5200 u86 86)⟩,⟨⟨(R u84 Z905 84),Z6751,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2401,(R (R Z4014 u12 12) u76 76),(R Z5396 u127 127)⟩,⟨⟨Z1339,(R Z6891 u28 28),Z1339,Z1339⟩,(R u62 (R u54 Z2781 54) 62),Z4602,(R (R Z5586 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5599 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1363 u28 28),Z6898,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2838,(R Z4636 u117 117)⟩,⟨⟨Z268,(R Z5868 u127 127),Z268,Z268⟩,⟨Z1768,(R Z7170 u116 116),Z1768,Z1768⟩,Z3323,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z650 u93 93),(R Z6442 u116 116),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u121 Z2117 121),(R Z7594 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3663,(R (R Z5208 u86 86) u93 93)⟩,⟨⟨Z935,Z6758,Z935,Z935⟩,Z2413,(R (R Z4024 u12 12) u76 76),(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5662 u100 100) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6939,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2958 121),(R Z4708 u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z6022 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1834,Z7265,Z1834,Z1834⟩,Z3386,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z700,(R (R Z6566 u28 28) u119 119),Z700,Z700⟩,⟨(R u108 Z2175 108),(R Z7671 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3763,(R (R (R Z5243 u86 86) u96 96) u117 117)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z6804 u116 116),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R u104 Z2489 104),(R Z4218 u86 86),(R (R Z5453 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5711,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1692 65),Z7016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3029 57),(R (R (R Z4773 u12 12) u76 76) u86 86)⟩,⟨⟨Z459,(R Z6164 u116 116),Z459,Z459⟩,⟨Z1931,Z7404,Z1931,Z1931⟩,Z3470,(R (R (R Z4894 u12 12) u76 76) u117 117)⟩,⟨⟨Z773,(R Z6704 u116 116),Z773,Z773⟩,⟨(R u108 Z2274 108),(R (R Z7757 u28 28) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3864,(R (R Z5281 u86 86) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z6842 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2613,Z4352,(R (R Z5510 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5752 u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1737,Z7075,Z1737,Z1737⟩,(R u108 Z3107 108),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨Z535,(R Z6292 u119 119),Z535,Z535⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7472 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3593,(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u65 Z845 65),Z6735,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z2377 126),(R Z7822 u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R Z3990 u12 12) u76 76),(R Z5343 u96 96)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6867 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2669,(R (R Z4456 u96 96) u117 117),(R Z5560 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5610 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1389 u95 95),Z6902,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u57 Z2941 57),Z4650⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5962,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1787,(R Z7192 u28 28),Z1787,Z1787⟩,Z3351,(R (R (R Z4843 u12 12) u76 76) u100 100)⟩,⟨⟨Z654,(R Z6460 u95 95),Z654,Z654⟩,⟨(R u121 Z2125 121),(R Z7602 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3708,(R Z5217 u86 86)⟩,⟨⟨(R Z942 u20 20),Z6764,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2428,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5674 u100 100),Z35,Z35⟩,⟨Z1557,Z6952,Z1557,Z1557⟩,(R u121 Z2962 121),(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨(R u1 Z398 1),Z6032,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1879,(R Z7281 u116 116),Z1879,Z1879⟩,Z3422,(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z6596 u95 95) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2207,(R (R Z7735 u28 28) u95 95),Z2207,Z2207⟩,Z3823,(R (R Z5253 u86 86) u100 100)⟩,⟨⟨Z1032,Z6810,Z1032,Z1032⟩,(R u121 Z2535 121),(R (R Z4240 u86 86) u117 117),Z5468⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5720,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z1700 65),Z7037,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3046 121),(R (R (R Z4778 u12 12) u76 76) u86 86)⟩,⟨⟨Z476,Z6224,Z476,Z476⟩,⟨(R u104 Z1954 104),(R Z7421 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3500,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z6713,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7780 u95 95) u116 116),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3880,(R Z5298 u86 86)⟩,⟨⟨(R u57 Z1239 57),(R Z6848 u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2632,(R (R Z4372 u93 93) u96 96),(R (R Z5514 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5797,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1755,(R Z7097 u28 28),Z1755,Z1755⟩,(R u126 Z3199 126),(R (R (R Z4815 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z6342 u116 116),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u71 Z2018 71),Z7494,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3616,(R Z5008 u117 117)⟩,⟨⟨(R u65 Z853 65),Z6742,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u126 Z2386 126),(R (R (R Z3998 u12 12) u76 76) u96 96),(R Z5354 u100 100)⟩,⟨⟨Z1325,(R (R Z6883 u116 116) u119 119),Z1325,Z1325⟩,(R (R Z2692 u20 20) u56 56),(R Z4508 u100 100),(R (R Z5565 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5639 u96 96) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1422 84),Z6919,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2950 121),Z4674⟩,⟨⟨(R u7 Z306 7),Z5980,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1808,(R Z7217 u28 28),Z1808,Z1808⟩,Z3357,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127)⟩,⟨⟨Z681,(R Z6486 u116 116),Z681,Z681⟩,⟨Z2145,Z7612,Z2145,Z2145⟩,Z3722,(R (R Z5224 u86 86) u93 93)⟩,⟨⟨(R Z969 u87 87),Z6773,(R Z969 u87 87),(R Z969 u87 87)⟩,(R (R Z2451 u79 79) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5679 u100 100) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6975,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z6068 u95 95),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1894,(R Z7297 u28 28),Z1894,Z1894⟩,Z3428,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6642,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z2222 108),(R Z7741 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3840,(R Z5261 u86 86)⟩,⟨⟨(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),(R Z6817 u119 119),(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117)⟩,Z2560,(R Z4266 u100 100),(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5734 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1713,Z7055,Z1713,Z1713⟩,(R u121 Z3059 121),(R (R (R Z4786 u12 12) u76 76) u96 96)⟩,⟨⟨(R Z488 u76 76),Z6244,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1975 u118 118),(R (R Z7451 u28 28) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3519,(R Z4926 u86 86)⟩,⟨⟨Z811,Z6719,Z811,Z811⟩,⟨Z2306,(R (R (R Z7796 u95 95) u116 116) u119 119),Z2306,Z2306⟩,Z3886,(R (R Z5303 u86 86) u117 117)⟩,⟨⟨(R u121 Z1270 121),(R (R Z6854 u95 95) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2659,(R (R Z4406 u93 93) u117 117),(R (R Z5523 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5828 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1759 u100 100),(R Z7116 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127)⟩,⟨⟨Z620,(R Z6394 u116 116),Z620,Z620⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z7568 u28 28),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3642,(R (R Z5196 u86 86) u100 100)⟩,⟨⟨(R u84 Z892 84),Z6748,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u126 Z2393 126),(R (R Z4006 u12 12) u76 76),(R Z5372 u127 127)⟩,⟨⟨Z1336,Z6887,Z1336,Z1336⟩,Z2735,Z4584,(R (R Z5577 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5652 u96 96) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1461,Z6925,Z1461,Z1461⟩,(R u121 Z2954 121),Z4702⟩,⟨⟨(R u71 Z329 71),(R Z5996 u95 95),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1816 u100 100),(R Z7251 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z3375,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z692,(R (R Z6536 u28 28) u95 95),Z692,Z692⟩,⟨(R u108 Z2164 108),(R (R Z7650 u28 28) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3757,(R (R (R Z5235 u86 86) u96 96) u100 100)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6786,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z4116,(R (R Z5439 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5689 u100 100) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1666 1),(R Z7002 u95 95),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3019 57),(R (R (R Z4768 u12 12) u76 76) u86 86)⟩,⟨⟨(R u65 Z430 65),(R Z6100 u119 119),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1922 u117 117),(R Z7323 u95 95),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3445,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z6664,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2233,(R Z7748 u28 28),Z2233,Z2233⟩,Z3860,(R Z5266 u86 86)⟩,⟨⟨(R u54 Z1095 54),Z6822,(R u54 Z1095 54),(R u54 Z1095 54)⟩,(R (R Z2607 u116 116) u118 118),(R Z4316 u93 93),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5743 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1729,Z7061,Z1729,Z1729⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z6264,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u7 Z1993 7),Z7465,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3570,(R Z4954 u100 100)⟩,⟨⟨(R u1 Z825 1),Z6725,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2344,(R Z7802 u119 119),Z2344,Z2344⟩,(R (R Z3976 u12 12) u76 76),(R (R Z5327 u93 93) u96 96)⟩,⟨⟨(R Z1282 u93 93),(R Z6861 u116 116),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R Z2663 u116 116),(R (R Z4422 u96 96) u100 100),(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5846 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1763,Z7152,Z1763,Z1763⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4832 u12 12) u76 76) u96 96)⟩,⟨⟨Z632,(R Z6412 u28 28),Z632,Z632⟩,⟨(R u57 Z2095 57),(R (R Z7588 u28 28) u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3649,(R Z5201 u86 86)⟩,⟨⟨(R u84 Z906 84),Z6752,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2402,(R (R Z4016 u12 12) u76 76),(R (R Z5414 u117 117) u127 127)⟩,⟨⟨Z1340,(R Z6892 u95 95),Z1340,Z1340⟩,(R u62 (R u54 Z2789 54) 62),Z4616,(R (R Z5587 u96 96) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16891 ok16891)
