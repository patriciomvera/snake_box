import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959384) (lf 12349292570) (lf 57349)) (node (lf 3422871587) (lf 105557948629016) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 98964502806580) (lf 14161633475) (lf 14161633475)) (node (lf 1085498367919390896) (lf 136347898544214) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 614411) (lf 1008905281906409524) (lf 909834889216999492) (lf 614411)) (node (lf 32438747504683) (lf 810733699665920028) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1080963973643862070) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 8191075019440519381000) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 125353386082376) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 8486484144393913319452) (lf 132504104607919) (lf 132504104607919)) (node (lf 630813) (lf 1080987063388209210) (lf 630813) (lf 630813)) (node (lf 3473717) (lf 7305676342096147333132) (lf 3473717) (lf 3473717))) (node (node (lf 2214830093) (lf 1117024657037197319) (lf 2214830093) (lf 2214830093)) (node (lf 9076653868811560468630) (lf 1008900880974053420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400242012121219142) (lf 1008926169741606984) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375473) (lf 12349243412) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335431) (lf 85767678558219) (lf 12349341728) (lf 1335431)) (node (lf 55528357404677) (lf 8456306712) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217785703672605851654) (lf 8265123228703135580212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023543) (lf 9150612004428334268512) (lf 2023543) (lf 2023543))) (node (node (lf 774704907278172292) (lf 1008906378532012043) (lf 936857586895552582) (lf 774704907278172292)) (node (lf 1351106279510409228) (lf 8412535038512355262492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 131955422773392) (lf 1008906380545622070) (lf 131955422773392) (lf 131955422773392)) (node (lf 3211535) (lf 891817188951375880) (lf 3211535) (lf 3211535))) (node (node (lf 12147925139) (lf 126450682920971) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 1080949680932519964) (lf 3691405331) (lf 3691405331)) (node (lf 123160269373646) (lf 1035933474257174592) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440961) (lf 114358605185036) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413179532) (lf 1026906483658555416) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559221) (lf 9150566939844758159404) (lf 12953559221) (lf 12953559221)) (node (lf 9076870067985174806694) (lf 1117024657037197384) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 8191075027137100775446) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 819749699509993516) (lf 999900283352629284) (lf 2483200005)) (node (lf 1368103) (lf 1117012562409111576) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 1035926878798266420) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 25233924214) (lf 5903588682303826657288) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 119856096297018) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 864776895462899740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728661) (lf 105561572507706) (lf 1728661) (lf 1728661)) (node (lf 3293467) (lf 6493920523659648335884) (lf 3293467) (lf 3293467))) (node (node (lf 86871553228934) (lf 126453166162006) (lf 86871553228934) (lf 86871553228934)) (node (lf 101716973740181) (lf 8412535047308448284716) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248821409) (lf 1116998268757917760) (lf 17248821409) (lf 17248821409)) (node (lf 3195211) (lf 6493947549655459119124) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 94566456066072) (lf 14966579351) (lf 14966579351)) (node (lf 21475369008) (lf 8043600170231632674868) (lf 21475369008) (lf 21475369008)) (node (lf 1941677) (lf 1026943867054456908) (lf 1941677) (lf 1941677)) (node (lf 85763786211335) (lf 936849887629803542) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 999903582290165802) (lf 319495)) (node (lf 11208532105) (lf 6641602571436743295004) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 8412580088802280210486) (lf 1695823) (lf 1695823)) (node (lf 210015244632158) (lf 7305586267904576503816) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 14026940557) (lf 105562176667712) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 85770363273244) (lf 16040452263) (lf 16040452263)) (node (lf 6107586587) (lf 136347495530554) (lf 6107586587) (lf 6107586587)) (node (lf 3195179) (lf 828747003226963980) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 119855223881739) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195719848542244) (lf 1116998269160849472) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277151) (lf 7674584206371291693076) (lf 3277151) (lf 3277151))) (node (node (lf 106113677910173) (lf 100060658843672) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 864790090273521716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911023) (lf 1080983764853276758) (lf 16040911023) (lf 16040911023)) (node (lf 4832034827) (lf 828750302701420570) (lf 4832034827) (lf 4832034827))))) (node (node (node (node (lf 155655) (lf 810733698323546119) (lf 8191291202118238208026) (lf 155655)) (node (lf 15235063971) (lf 1008911876090232856) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 1026919677798481972) (lf 55530236715075) (lf 55530236715075)) (node (lf 974947) (lf 9150593986731289870426) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 1116991671687872523) (lf 936857586492899398) (lf 1663115)) (node (lf 11745468587) (lf 8264952078723155656732) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 1080963973643943990) (lf 62127843434569) (lf 62127843434569)) (node (lf 3547567) (lf 91268592222216) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 131950455947336) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 8486511165991677591580) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034767) (lf 1080989262411497530) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424567) (lf 96766418878476) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 136347898544139) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 1116987273641558060) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407143526599) (lf 119855223881800) (lf 131407143526599) (lf 131407143526599)) (node (lf 3482023) (lf 7453376399873705295892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 1008892087766876188) (lf 7305793446681575456800) (lf 1597579)) (node (lf 10773348927598900822020) (lf 125351037075480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 9150566944242804670516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 1080987064327864416) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 1080963973643681803) (lf 14899724382) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 819740902544556060) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150620988537844842550) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 7453376393276635529224) (lf 3326223) (lf 3326223))) (node (node (lf 810733704834072708) (lf 136347495530503) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 810742496027377708) (lf 12148170915) (lf 12148170915)) (node (lf 123160269275294) (lf 981890277923455040) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 6272568606372032331796) (lf 3178821) (lf 3178821))) (node (node (lf 6375612447) (lf 85770362912792) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 1008900882987483180) (lf 12685058205) (lf 12685058205)) (node (lf 15906463915) (lf 123151745466444) (lf 15906463915) (lf 15906463915)) (node (lf 3219847) (lf 8781388851895389683734) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 94563100622859) (lf 93469628776486) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1080987063388209176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 100060390441014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17249018103) (lf 5903624711100845686792) (lf 17249018103) (lf 17249018103))) (node (node (lf 1140957193) (lf 125353654517818) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 123151745351738) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244321) (lf 7674512144379207122956) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 136348502523990) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 94562832302124) (lf 101716973625493) (lf 101716973625493)) (node (lf 6778806339) (lf 8486484164185122619456) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 8191048004439824875540) (lf 3342673) (lf 3342673))) (node (node (lf 35736342749209) (lf 98960878764056) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389105) (lf 9150404814656219037748) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 1035953265466703948) (lf 1957999) (lf 1957999)) (node (lf 94567328481304) (lf 999903580947988502) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1368199) (lf 98959939239947) (lf 936849889374634032) (lf 1368199)) (node (lf 12416589989) (lf 774704902646890524) (lf 12416589989) (lf 12416589989)) (node (lf 6375989323) (lf 100061330079798) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 82472499068936) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879587985) (lf 1116998268757737483) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688749) (lf 1035913683047907356) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610245066907) (lf 126450683002938) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 7674539165976971395084) (lf 3375405) (lf 3375405))) (node (node (lf 8043492070650799079562) (lf 1080987063388209163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669463) (lf 8855301941074556616748) (lf 135802102669463) (lf 135802102669463)) (node (lf 125909316706469) (lf 125351037075528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 8781397857995132813332) (lf 3391845) (lf 3391845))) (node (node (lf 123705863938193) (lf 1116992771199516696) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 8486367063997741006900) (lf 4765294659) (lf 4765294659)) (node (lf 202317723713616) (lf 1035951066443415638) (lf 202317723713616) (lf 202317723713616)) (node (lf 9060401176) (lf 87971265249306) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 91270202834976) (lf 548899)) (node (lf 12013887651) (lf 105561572507672) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 98964502839348) (lf 15369543813) (lf 15369543813)) (node (lf 1666396739890462770) (lf 1026940570264436826) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 100064886734902) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8412697182392592056374) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 96766150443016) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 9060728904) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 8486529180390187106332) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364451415) (lf 126452293746746) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 891817189219811340) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 819740897712504856) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 1026915279752052780) (lf 16711622837) (lf 16711622837)) (node (lf 135805726941351) (lf 1117015860944044104) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 111060607123476) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 108862389141536) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 8456339480) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 8855446060660679245876) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798679) (lf 9150666049822886068324) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 100064014286859) (lf 122058944790596) (lf 1433745)) (node (lf 130304007577741) (lf 85767678803996) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 105558217064506) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 111059801817096) (lf 3211543) (lf 3211543))) (node (node (lf 47830836387863) (lf 8456339463) (lf 47830836387863) (lf 47830836387863)) (node (lf 819754100241744018) (lf 8486313016404165951532) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332689952801) (lf 1080969471202000960) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 7305586274501646270484) (lf 3293511) (lf 3293511))) (node (node (lf 10805829787) (lf 94563100622872) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 1026915281496997932) (lf 106115691372703) (lf 106115691372703)) (node (lf 15235375275) (lf 136347495612492) (lf 15235375275) (lf 15235375275)) (node (lf 3408255) (lf 8781397859094644441110) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 981879286095626284) (lf 999900283486847014) (lf 11074117765)) (node (lf 12282290339) (lf 1080989262411497496) (lf 12282290339) (lf 12282290339)) (node (lf 981897982089117834) (lf 1026920777309962294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140754200477880) (lf 8191020976244990836744) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214731785) (lf 136347495383051) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 85767007830044) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 136347495497786) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527685140) (lf 9329164374) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 828761849185206420) (lf 1026915279751823404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15369789603) (lf 1008911878103760960) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 6272613642368306118676) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293661) (lf 1026919677798285336) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 981883680853540916) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291535) (lf 1117019159478976588) (lf 69826438291535) (lf 69826438291535)) (node (lf 98965375057944) (lf 7674737329858134196246) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 9739988966106397196292) (lf 98960878764043) (lf 108863462883376) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 8264916049926136627228) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448523) (lf 1035927976699035702) (lf 14027448523) (lf 14027448523)) (node (lf 1157561459784024256) (lf 828747002958528520) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1204243) (lf 5100863499) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 981870486714236956) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489244826) (lf 1008926169741606970) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522861) (lf 6272613637970259607564) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 123153758814219) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 1008900880974020652) (lf 135802505322663) (lf 135802505322663)) (node (lf 125909249589412) (lf 8456339528) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 7674611227969055965204) (lf 3539301) (lf 3539301))) (node (node (lf 1008894837821505680) (lf 5771837464) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6644359235) (lf 98961147363380) (lf 6644359235) (lf 6644359235)) (node (lf 132507192107185) (lf 1035953265466703958) (lf 132507192107185) (lf 132507192107185)) (node (lf 125353386082328) (lf 855777398023864346) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1204357) (lf 85770967253020) (lf 882806692772347936) (lf 1204357)) (node (lf 55528357404707) (lf 125351037042712) (lf 55528357404707) (lf 55528357404707)) (node (lf 47834058006599) (lf 1035926877187522612) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859795) (lf 1080983765792981082) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 100060658843659) (lf 15973417070) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 819740898920677404) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 8412724203990356328502) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244301) (lf 909828288926007304) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 119852807847947) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 8855473069064303984668) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 105558888218688) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 107761535320076) (lf 3522875) (lf 3522875))) (node (node (lf 720662262378037388) (lf 85767007469592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 172627285393434) (lf 94566456410156) (lf 172627285393434) (lf 172627285393434)) (node (lf 1108016365720846502) (lf 1117018059967332424) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 828747003898052630) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 810742494416699403) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 15369412773) (lf 126450683002904) (lf 15369412773) (lf 15369412773)) (node (lf 1477224663142154308) (lf 8855464075059188760628) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16712130743) (lf 1117019159881777254) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 9328721978) (lf 122059079008326) (lf 1695883)) (node (lf 8707709976289488486564) (lf 1080949679992553500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 1026926274868150330) (lf 1728659) (lf 1728659)) (node (lf 3490073) (lf 130851011411976) (lf 3490073) (lf 3490073))) (node (node (lf 84022336846697872777953286) (lf 123151745466379) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 7084369473998944649260) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321377) (lf 1008911876090413120) (lf 15101321377) (lf 15101321377)) (node (lf 3424585) (lf 82473304375316) (lf 3424585) (lf 3424585))) (node (node (lf 10671579287) (lf 1026915279751708696) (lf 10671579287) (lf 10671579287)) (node (lf 105565935485086) (lf 1080958477025542188) (lf 105565935485086) (lf 105565935485086)) (node (lf 129757540335786) (lf 1035947767908483148) (lf 129757540335786) (lf 129757540335786)) (node (lf 3539327) (lf 96767089967126) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 1080958476085460999) (lf 855780697632538666) (lf 13221798021)) (node (lf 15503646887) (lf 1117019159478976536) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 864791189114060854) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181802684) (lf 6493929528659879837704) (lf 17181802684) (lf 17181802684))) (node (node (lf 5436219409) (lf 105562444988480) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1026906483658915868) (lf 11745452199) (lf 11745452199)) (node (lf 2031840) (lf 123151745384506) (lf 2031840) (lf 2031840)) (node (lf 3227943) (lf 5903651734897633214476) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 1026940571136852058) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 94566456180780) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859779) (lf 1026926276613275712) (lf 1859779) (lf 1859779)) (node (lf 3195229) (lf 7305631310497920057364) (lf 3195229) (lf 3195229))) (node (node (lf 87046200935750735069642768) (lf 98964502642712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197630113) (lf 1080962874132086836) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175194343) (lf 136347898544204) (lf 16175194343) (lf 16175194343)) (node (lf 105562176487448) (lf 122055857782806) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1138699) (lf 98965106901044) (lf 122058542874718) (lf 1138699)) (node (lf 101166882275464) (lf 774704906270769180) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 981884780365316150) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 8191047997842755108872) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 9328836680) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1080949679992782876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 745549) (lf 1117012562409111610) (lf 745549) (lf 745549)) (node (lf 3309873) (lf 855774098549407756) (lf 3309873) (lf 3309873))) (node (node (lf 1946378261) (lf 1117018061242564708) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 1116987273641525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808365607) (lf 126450683002952) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539303) (lf 104465953882132) (lf 3539303) (lf 3539303))) (node (node (lf 1335331) (lf 126450682773528) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1026919677798449204) (lf 15235326147) (lf 15235326147)) (node (lf 132507057660081) (lf 1117019159478976598) (lf 132507057660081) (lf 132507057660081)) (node (lf 131948911722507) (lf 882806692369694746) (lf 131948911722507) (lf 131948911722507)))))) (node (node (node (node (node (lf 90117) (lf 9060728856) (lf 909831588668850202) (lf 90117)) (node (lf 11208532131) (lf 105558217064472) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 98961818484788) (lf 15235375299) (lf 15235375299)) (node (lf 9445818464107209818288) (lf 8412724223781565628506) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1155211) (lf 1026919677798285323) (lf 999906881764573252) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 810733699934355484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1116992771199696950) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 87970057289736) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 125353654517832) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 8855419025868775440412) (lf 12953460909) (lf 12953460909)) (node (lf 1567305452923486236) (lf 1117015860944044090) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3522869) (lf 7453250294686092181516) (lf 3522869) (lf 3522869))) (node (node (lf 1946329101) (lf 1117024657037197323) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719541) (lf 1026915279751970860) (lf 106115288719541) (lf 106115288719541)) (node (lf 13208400242012121219110) (lf 1026940568519524424) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408241) (lf 1071957876316946452) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597575) (lf 85771235803164) (lf 909831589071503392) (lf 1597575)) (node (lf 55528894275589) (lf 5771984920) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8412697181293080428596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523817079) (lf 1026943868799320160) (lf 8523817079) (lf 8523817079))) (node (node (lf 139275) (lf 1008906381418037302) (lf 13289111622) (lf 139275)) (node (lf 97318390292645) (lf 8486322014807327686684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 8855464076158700388406) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244303) (lf 999903580008464392) (lf 3244303) (lf 3244303))) (node (node (lf 10537312389) (lf 131950455947340) (lf 10537312389) (lf 10537312389)) (node (lf 3959840803) (lf 1116978477951549468) (lf 3959840803) (lf 3959840803)) (node (lf 1008928926708908190) (lf 1116998268757803072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473729) (lf 130851279847436) (lf 3473729) (lf 3473729))) (node (node (lf 1302559) (lf 1035913683047514136) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 8412724198492798189612) (lf 12953559213) (lf 12953559213)) (node (lf 16040960227) (lf 131949851967560) (lf 16040960227) (lf 16040960227)) (node (lf 3506553) (lf 87970996813846) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 94561892663307) (lf 12349374500) (lf 4630683653)) (node (lf 30239724199971) (lf 119855223881752) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 9150666023434607001652) (lf 1663051) (lf 1663051)) (node (lf 25233924214) (lf 76974940848136) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 123154631229498) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 864776896133988380) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 5100863546) (lf 14161584277) (lf 14161584277)) (node (lf 3440925) (lf 828743704692031500) (lf 3440925) (lf 3440925))) (node (node (lf 100065692762246) (lf 131950455947350) (lf 100065692762246) (lf 100065692762246)) (node (lf 99517816152213) (lf 8855256905078282829868) (lf 99517816152213) (lf 99517816152213)) (node (lf 1153045214564843680) (lf 105561572687936) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391821) (lf 828747003763834900) (lf 3391821) (lf 3391821))) (node (node (lf 14966841503) (lf 819754091852234776) (lf 14966841503) (lf 14966841503)) (node (lf 21475368992) (lf 8264961099116549947444) (lf 21475368992) (lf 21475368992)) (node (lf 16175177957) (lf 1080987063388209228) (lf 16175177957) (lf 16175177957)) (node (lf 85770966892568) (lf 999900282413105174) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 581639) (lf 94566456066055) (lf 12752076842) (lf 581639)) (node (lf 12416589991) (lf 6715389547731715719196) (lf 12416589991) (lf 12416589991)) (node (lf 5436465223) (lf 9150449851752004452406) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 7453160220494521352200) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805715081) (lf 105558888153099) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 981870486714155036) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905947) (lf 8456339514) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 855768600991186956) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 119856096591962) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091763) (lf 8265006130714777223212) (lf 105015777091763) (lf 105015777091763)) (node (lf 1603336999258325028) (lf 5771984968) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 8781388850795878055956) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 100061329932312) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 8043645206227906461748) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1080995317645164718) (lf 1117012562409111638) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 9328721944) (lf 855771900465643546) (lf 9328721944) (lf 9328721944))))) (node (node (node (node (lf 286727) (lf 810733698323546123) (lf 114359544709146) (lf 286727)) (node (lf 11476983971) (lf 1026926274868150296) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1035926877187440692) (lf 55530505183301) (lf 55530505183301)) (node (lf 974899) (lf 1008926171754922074) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 1116991672963498036) (lf 999907981276201030) (lf 1155085)) (node (lf 11611234467) (lf 8412526031313100505116) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 1116992771199778870) (lf 62128917192783) (lf 62128917192783)) (node (lf 3383707) (lf 7453250292487068925960) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 131950724382792) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 8855446047466539712540) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701915) (lf 1117018059967332410) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473719) (lf 891813890684928012) (lf 3473719) (lf 3473719))) (node (node (lf 103914654638235) (lf 136348771008632) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622839) (lf 94566456328236) (lf 16711622839) (lf 16711622839)) (node (lf 131407143526567) (lf 1026943867054456904) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506545) (lf 7674737328758622568468) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1335443) (lf 1026906483658555403) (lf 107762877497376) (lf 1335443)) (node (lf 11611185315) (lf 126450682920984) (lf 11611185315) (lf 11611185315)) (node (lf 126457193447558) (lf 981883683269722164) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800679) (lf 1117015861346893920) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 1116992771199516679) (lf 15973466222) (lf 1187979)) (node (lf 130303739125925) (lf 864776894657544220) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 1035927978309894198) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 8191246156226359771144) (lf 3195157) (lf 3195157))) (node (node (lf 30238247673875) (lf 136348502523980) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 8043591158634331406380) (lf 12148170899) (lf 12148170899)) (node (lf 122610177917086) (lf 1008911876090331200) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162439) (lf 6493929535256949604372) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 810742494416699416) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 8486529189186280128556) (lf 12684992669) (lf 12684992669)) (node (lf 16040878283) (lf 125351037157452) (lf 16040878283) (lf 16040878283)) (node (lf 3416479) (lf 828753600967917590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 94567060389932) (lf 104465954029606) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1117015860944044056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 100060658876470) (lf 13893198019) (lf 13893198019)) (node (lf 141303956299961) (lf 828743704423596040) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731789) (lf 126450682773515) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 125351037042746) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 81373255860236) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 136347495612427) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 94563100737580) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 8855419045659984740416) (lf 15504023779) (lf 15504023779)) (node (lf 3162451) (lf 84672327663636) (lf 3162451) (lf 3162451))) (node (node (lf 18143888220177) (lf 98961147199512) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691389089) (lf 819754096684089396) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826572574823) (lf 1080989262411497548) (lf 69826572574823) (lf 69826572574823)) (node (lf 98959536357383) (lf 12751912982) (lf 98959536357383) (lf 98959536357383)))) (node (node (node (lf 1630343) (lf 98965375107124) (lf 999900284157935664) (lf 1630343)) (node (lf 11879620745) (lf 774704902915325980) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 981884780365283382) (lf 6375989319) (lf 6375989319)) (node (lf 17248952545) (lf 8781325793804024987656) (lf 17248952545) (lf 17248952545))) (node (node (lf 14027071633) (lf 1116998270033264704) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446959) (lf 1080949679992700956) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 131948912230458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 8191048000041778364428) (lf 3391789) (lf 3391789))) (node (node (lf 981871590655615114) (lf 1117015860944044039) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015642841255) (lf 9150449846254446313516) (lf 105015642841255) (lf 105015642841255)) (node (lf 130307497435301) (lf 126450682921032) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424613) (lf 828755799856988180) (lf 3424613) (lf 3424613))) (node (node (lf 123708011454621) (lf 100064014286872) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570601027) (lf 8855301945472603127860) (lf 5570601027) (lf 5570601027)) (node (lf 202317723713584) (lf 1080987063388209238) (lf 202317723713584) (lf 202317723713584)) (node (lf 119856096296984) (lf 6272631660065350516762) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85765799510027) (lf 855777398426517536) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 5100863512) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 981883680853770292) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023651) (lf 9150621008329054142554) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 864791188308672523) (lf 13960151120) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 810733703289798684) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 8486484158687564480566) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 104465953783816) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 9329164360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 8855464061865049227292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364451407) (lf 1117024657037197370) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 909831587729326092) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 85765799510040) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 1035922479141011500) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 123153758814280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424627) (lf 114359142055956) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 114359947362336) (lf 872488965)) (node (lf 11611185285) (lf 119852807929880) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 9150593965840568942644) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 1080989263351119972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 105557411708939) (lf 8191291226307494019142) (lf 1695889)) (node (lf 103915460010125) (lf 1008892084880883740) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470404365078690807826) (lf 105558888153146) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3227927) (lf 8191291192222633558024) (lf 3227927) (lf 3227927))) (node (node (lf 47832447000599) (lf 8456339467) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 6510223393) (lf 1116998268757835840) (lf 6510223393) (lf 6510223393)) (node (lf 3342663) (lf 7453160227091591118868) (lf 3342663) (lf 3342663))) (node (node (lf 10805829783) (lf 94563771711512) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 9150620983040286703660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130857723248842) (lf 8456421452) (lf 130857723248842) (lf 130857723248842)) (node (lf 3441023) (lf 828755799991205910) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 1008900880973791243) (lf 12349390886) (lf 13221601413)) (node (lf 15503515811) (lf 1117018059967332376) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1080963973643714614) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105581) (lf 81372987424776) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 136348770959418) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 85767678918684) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 8456306746) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227941) (lf 828744804203675660) (lf 3227941) (lf 3227941))) (node (node (lf 1261021641035644936) (lf 1008926169741606919) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 846776247694688404) (lf 1035922479140782124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892579) (lf 8486529200181396406336) (lf 1892579) (lf 1892579)) (node (lf 3424599) (lf 828750302298767380) (lf 3424599) (lf 3424599))) (node (node (lf 35736342700049) (lf 1035926877187244056) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115288670369) (lf 1008905279020417076) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438291503) (lf 126452293746764) (lf 69826438291503) (lf 69826438291503)) (node (lf 100064618266648) (lf 8191246163922941165590) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 9740205138888510980100) (lf 98965375221812) (lf 114361021104176) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 8412490002516081475612) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448519) (lf 1080963973643829302) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 855768600722751496) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 5771952135) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 1008892084881113116) (lf 62126769446929) (lf 62126769446929)) (node (lf 122060489179290) (lf 1026940568519524410) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 828750301761896460) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 123154631475296) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 1026915279751938092) (lf 135802505322647) (lf 135802505322647)) (node (lf 1062975421309026468) (lf 119852807929928) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359079) (lf 828759098391920660) (lf 3359079) (lf 3359079))) (node (node (lf 1008911880453079196) (lf 119852807700504) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13356277955) (lf 98961818452020) (lf 13356277955) (lf 13356277955)) (node (lf 141303419363537) (lf 1117018059967332438) (lf 141303419363537) (lf 141303419363537)) (node (lf 125353654517784) (lf 7674611231267590848538) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 1335429) (lf 85766739034123) (lf 891813892027105312) (lf 1335429)) (node (lf 55528894275619) (lf 126450682888216) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 1080962874132316212) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859763) (lf 1117012562812010586) (lf 1859763) (lf 1859763))) (node (node (lf 702640716170477700) (lf 100064618528822) (lf 891820491110137924) (lf 702640716170477700)) (node (lf 1351106279510458404) (lf 819740899189112860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353681) (lf 8486511180285328752694) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293453) (lf 936849886690279432) (lf 3293453) (lf 3293453))) (node (node (lf 29138736029701) (lf 119856096297036) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187619) (lf 9150620974244193681436) (lf 3557187619) (lf 3557187619)) (node (lf 105785658228184424395685918) (lf 981890277923422272) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228692) (lf 85767678558232) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 172627285327898) (lf 8265123224305089069100) (lf 172627285327898) (lf 172627285327898)) (node (lf 1071983720075411622) (lf 125352782102600) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408249) (lf 828750302432985110) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 855777398694952996) (lf 1409392645)) (node (lf 15369281669) (lf 131948912230424) (lf 15369281669) (lf 15369281669)) (node (lf 12101424440460528091144) (lf 9150611980239078457396) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781943) (lf 1117024657439916144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 5100748811) (lf 130855172161606) (lf 1302663)) (node (lf 8707655931444491223180) (lf 1116978477548388380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1035933474257109050) (lf 14698569923) (lf 14698569923)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 123154631229526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 819749695013699628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 141302345490641) (lf 1026926274868330560) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457353) (lf 8781325800401094754324) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 1035922479140667416) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 1116987274044571692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130857051963562) (lf 1080983764853276748) (lf 130857051963562) (lf 130857051963562)) (node (lf 9059893259) (lf 104465953898518) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1105927) (lf 1116987273641295879) (lf 891813892698193962) (lf 1105927)) (node (lf 8486322024707295297670) (lf 126452293746712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448781) (lf 864791189785149494) (lf 5436448781) (lf 5436448781)) (node (lf 1720444884563640414) (lf 828744803935240200) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 9731940489) (lf 105558217064455) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1035913683047874588) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 125351037075514) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 6051225687487578062860) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 1117012562409111563) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65424633159703) (lf 864785691287486508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1859747) (lf 9150620994035402981440) (lf 1859747) (lf 1859747)) (node (lf 3162463) (lf 7674566191972782178324) (lf 3162463) (lf 3162463))) (node (node (lf 87046201075363972919820304) (lf 100059450884120) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7121298999747529801888) (lf 1116991671687921716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175194319) (lf 1008926169741606998) (lf 16175194319) (lf 16175194319)) (node (lf 105557411430411) (lf 6051252716781923729434) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 106507) (lf 981883684142137396) (lf 1556664) (lf 106507)) (node (lf 101166882259080) (lf 6715425576528734748700) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 1008906378532192310) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 828750301493461000) (lf 3227907) (lf 3227907))) (node (node (lf 3422740499) (lf 123151745351687) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 1116978477548617756) (lf 11879702701) (lf 11879702701)) (node (lf 745501) (lf 119855223881786) (lf 745501) (lf 745501)) (node (lf 3375413) (lf 6272640659568023879692) (lf 3375413) (lf 3375413))) (node (node (lf 1946378253) (lf 125353654730852) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361651925142) (lf 94566456295468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 56631493189671) (lf 131948912230472) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244399) (lf 891813891221798932) (lf 3244399) (lf 3244399))) (node (node (lf 2617548835) (lf 131948912001048) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1035926877187407924) (lf 13624729795) (lf 13624729795)) (node (lf 141303419117745) (lf 126452293746774) (lf 141303419117745) (lf 141303419117745)) (node (lf 136347495104519) (lf 891813891624452122) (lf 136347495104519) (lf 136347495104519)))))) (node (node (node (node (node (lf 286725) (lf 8455913483) (lf 936853186433122330) (lf 286725)) (node (lf 11476967587) (lf 105558888153112) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 981883680853688372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153054011731607728) (lf 8486511200076538052698) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1269899) (lf 1080962874132037643) (lf 13154844740) (lf 1269899)) (node (lf 10994466657705893576714) (lf 810733700605444124) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 1008906378532274230) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 90169080578056) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 126452897726536) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 9150566931048665137180) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 123153758814266) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 93467883945996) (lf 3359031) (lf 3359031))) (node (node (lf 10477894764999764770828) (lf 131949851967499) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416639157) (lf 1035922479140929580) (lf 12416639157) (lf 12416639157)) (node (lf 13208400238163494748198) (lf 1080983764853276744) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441009) (lf 909831588266197012) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1204363) (lf 981870490002604060) (lf 999903581619077152) (lf 1204363)) (node (lf 10773132750418740527108) (lf 119852807847960) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 8486484157588052852788) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121147495) (lf 9150621011627589025888) (lf 8121147495) (lf 8121147495))) (node (node (lf 139271) (lf 1026920777309929483) (lf 13557547082) (lf 139271)) (node (lf 97318390292621) (lf 8855256896282189807644) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 9150611981338590085174) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260687) (lf 12751798280) (lf 3260687) (lf 3260687))) (node (node (lf 12147990677) (lf 131948912148491) (lf 12147990677) (lf 12147990677)) (node (lf 3959840787) (lf 7084360466799689891884) (lf 3959840787) (lf 3959840787)) (node (lf 123160269373598) (lf 105561572573248) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522881) (lf 5682272796012252938260) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 1080949679992307736) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 8486511174787770613804) (lf 12953559197) (lf 12953559197)) (node (lf 16040960203) (lf 136347898544200) (lf 16040960203) (lf 16040960203)) (node (lf 3539321) (lf 7305649325995941199894) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 864785690750451723) (lf 12752027684) (lf 4630814725)) (node (lf 56628540137507) (lf 1026943867054456856) (lf 56628540137507) (lf 56628540137507)) (node (lf 50033081294923) (lf 1080962875072053300) (lf 50033081294923) (lf 50033081294923)) (node (lf 25233924214) (lf 5534689829625983565832) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 125351036928007) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8043645193033766928412) (lf 3288719403) (lf 3288719403)) (node (lf 1613973) (lf 5771952186) (lf 1613973) (lf 1613973)) (node (lf 3178785) (lf 855765302456254476) (lf 3178785) (lf 3178785))) (node (node (lf 100066162565254) (lf 131948912230411) (lf 100066162565254) (lf 100066162565254)) (node (lf 103916265447589) (lf 819749698637578284) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859683) (lf 8265123235300205346880) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 7305604288900155785236) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 98959939239960) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 8412535051706494795828) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177901) (lf 1117015860944044108) (lf 16175177901) (lf 16175177901)) (node (lf 94567060045848) (lf 12349259798) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1122439) (lf 94566456066059) (lf 108863060230186) (lf 1122439)) (node (lf 11879637129) (lf 774704901707366428) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 864791192469504054) (lf 6376005711) (lf 6376005711)) (node (lf 17249018097) (lf 7674521149379438624776) (lf 17249018097) (lf 17249018097))) (node (node (lf 11879456905) (lf 981890281211904064) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1008892084881031196) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 123151745466426) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7305604284502109274124) (lf 3260715) (lf 3260715))) (node (node (lf 120407194820755) (lf 1026943867054456843) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 8412580083304722071596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1603336999258325028) (lf 119852807848008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454623) (lf 1008906378532012056) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 8265006135112823734324) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1974385) (lf 119855223881814) (lf 1974385) (lf 1974385)) (node (lf 9060319256) (lf 7305631313796454940698) (lf 9060319256) (lf 9060319256))))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 8781650062872800903194) (lf 286739)) (node (lf 12013854883) (lf 1035933474257109016) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1080962874132234292) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811059) (lf 8855464095949909688410) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 98964502642699) (lf 13289062470) (lf 42334217805837)) (node (lf 11745452195) (lf 8486313007608072929308) (lf 11745452195) (lf 11745452195)) (node (lf 53331750395977) (lf 100064014549046) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 8191120055436793167880) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 136348502523976) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 9150593952646429409308) (lf 16174817457) (lf 16174817457)) (node (lf 69825498701911) (lf 125352782102586) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506487) (lf 999900281742016524) (lf 3506487) (lf 3506487))) (node (node (lf 86322065875085) (lf 774704900767711256) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 981879282807259180) (lf 12953526453) (lf 12953526453)) (node (lf 127008828350631) (lf 1035951066443415624) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539313) (lf 108861583835156) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 7674737335355692335136) (lf 1597587)) (node (lf 12148056227) (lf 131948912148504) (lf 12148056227) (lf 12148056227)) (node (lf 126457663250566) (lf 8412724202890844700724) (lf 126457663250566) (lf 126457663250566)) (node (lf 8523800663) (lf 9150621013826612281444) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 108864805060676) (lf 1187975)) (node (lf 103915728511141) (lf 85766739279900) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 1116992771602710582) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 108860778528776) (lf 3227925) (lf 3227925))) (node (node (lf 47830433718291) (lf 136347495530507) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 1026926274868248640) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 828744804740546580) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 94561892663320) (lf 6375596059) (lf 6375596059)) (node (lf 864795044384964764) (lf 8855464070661142249516) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040878251) (lf 126450683002956) (lf 16040878251) (lf 16040878251)) (node (lf 3359103) (lf 7305658333195195957270) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 94567328825388) (lf 891813892429758502) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 123153758814232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 981884780365168694) (lf 14698537163) (lf 14698537163)) (node (lf 16712130745) (lf 7305577260705321746440) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473613) (lf 131948912001035) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 9150449837458353291292) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 126450682888250) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293473) (lf 8781316788803793485836) (lf 3293473) (lf 3293473))) (node (node (lf 18143619768329) (lf 9060728918) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571364) (lf 981879282807029804) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1876195) (lf 9150566950839874437184) (lf 1876195) (lf 1876195)) (node (lf 3227987) (lf 8781343814799604269076) (lf 3227987) (lf 3227987))) (node (node (lf 35736342732825) (lf 981883680853491736) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 98960878813236) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574799) (lf 1117018059967332428) (lf 69826572574799) (lf 69826572574799)) (node (lf 98965106622488) (lf 7305793441184017317910) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 1122313) (lf 98960878764039) (lf 12349472816) (lf 1122313)) (node (lf 12416491657) (lf 774704903586414620) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 1008906378532159542) (lf 7449731143) (lf 7449731143)) (node (lf 17248952513) (lf 5903651732698609958920) (lf 17248952513) (lf 17248952513))) (node (node (lf 14027202705) (lf 105561572507659) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 1116978477548535836) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410684874907) (lf 136347495612474) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 84671790792716) (lf 3440941) (lf 3440941))) (node (node (lf 981871590588432522) (lf 1117015860944044043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 100617327796375) (lf 94563100852268) (lf 100617327796375) (lf 100617327796375)) (node (lf 129757741859012) (lf 131948912148552) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457381) (lf 855777397621211156) (lf 3457381) (lf 3457381))) (node (node (lf 123708011454609) (lf 4832313368) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 9150449850652492824628) (lf 5033746499) (lf 5033746499)) (node (lf 1657386792661942320) (lf 1117015860944044118) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 123154362794008) (lf 6493992588950267789338) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1106053) (lf 85771235573788) (lf 8781415878990712094752) (lf 1106053)) (node (lf 8338730055520019054755) (lf 119852807815192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1008905279020646452) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 1035947769519194202) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 100064618414134) (lf 14899675230) (lf 95118293082253)) (node (lf 26941055131661) (lf 819740897981153308) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 8855419040162426601526) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 882806691161735176) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 9060401228) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9150611967044938924060) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 136347898544186) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 999903580276899852) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638221) (lf 864776894657298456) (lf 103914654638221) (lf 103914654638221)) (node (lf 1116998273120780468) (lf 1080958476085805100) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135805189808295) (lf 1035953265466703944) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539315) (lf 8781587009179482718228) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409359877) (lf 85770362912779) (lf 122056528871456) (lf 1409359877)) (node (lf 15369347237) (lf 123151745466392) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 1008905281033994292) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 1117018060370149476) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 9060286522) (lf 114362497499206) (lf 1302667)) (node (lf 130303739076749) (lf 1026906483658801180) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 981890277923356730) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 114358336749576) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 119852807929867) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 810742499382820908) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101321425) (lf 105561572606016) (lf 15101321425) (lf 15101321425)) (node (lf 3375433) (lf 7674521155976508391444) (lf 3375433) (lf 3375433))) (node (node (lf 12819112095) (lf 981879282806915096) (lf 12819112095) (lf 12819112095)) (node (lf 105565935550638) (lf 1035922480751755308) (lf 105565935550638) (lf 105565935550638)) (node (lf 130857723248810) (lf 1008926169741606988) (lf 130857723248810) (lf 130857723248810)) (node (lf 3473791) (lf 828759098526138390) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 1008900883859898412) (lf 12752044070) (lf 11074183301)) (node (lf 12282355879) (lf 125352782102552) (lf 12282355879) (lf 12282355879)) (node (lf 5167996941) (lf 1116992771199549494) (lf 5167996941) (lf 5167996941)) (node (lf 2105533) (lf 5682272789415183171592) (lf 2105533) (lf 2105533))) (node (node (lf 5435957257) (lf 8456192011) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 981870486714122268) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 5771984954) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162407) (lf 855766401967898636) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 1080958476085575724) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15504007363) (lf 8855464081656258527296) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 855771900062990356) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293657) (lf 1080962874132037656) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695665) (lf 1026919677798334516) (lf 141300197695665) (lf 141300197695665)) (node (lf 13503521126143398363182) (lf 1117024657037197388) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3892510731) (lf 108861718052886) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 9731907717) (lf 98961147199495) (lf 107764891713604) (lf 9731907717)) (node (lf 96768164659336) (lf 8486276978811053899804) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 1116992771199664182) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 7305604282303086018568) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 9060401224) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 1026906483659030556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410617757850) (lf 1035947767908483130) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 7305631306099873546252) (lf 3211569) (lf 3211569))) (node (node (lf 2214830107) (lf 1080989262411497479) (lf 2214830107) (lf 2214830107)) (node (lf 135801968320663) (lf 1035922479140896812) (lf 135801968320663) (lf 135801968320663)) (node (lf 129757741613220) (lf 123151745466440) (lf 129757741613220) (lf 129757741613220)) (node (lf 3424615) (lf 855780696156143636) (lf 3424615) (lf 3424615))) (node (node (lf 1008911880453079184) (lf 123151745237016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 981883680853655604) (lf 13624713411) (lf 13624713411)) (node (lf 141303419363505) (lf 125352782102614) (lf 141303419363505) (lf 141303419363505)) (node (lf 126452897726488) (lf 93468823470106) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1597573) (lf 85767007469579) (lf 936849888300892192) (lf 1597573)) (node (lf 29140078338053) (lf 131948912115736) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687899719) (lf 1116991671688151092) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 8486529217773582450784) (lf 1728691) (lf 1728691))) (node (node (lf 774698310208405636) (lf 100061329932299) (lf 936856487383924804) (lf 774698310208405636)) (node (lf 1351106279510458380) (lf 8043600157037493141532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 131956429430990) (lf 8855446061760190873654) (lf 131956429430990) (lf 131956429430990)) (node (lf 3326221) (lf 999900281473581064) (lf 3326221) (lf 3326221))) (node (node (lf 10182728842672787832836) (lf 123151745384459) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959873587) (lf 1035913684658733084) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 1008911876090298432) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 108861046964236) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413228684) (lf 981870486713761816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414162721943142426) (lf 8412697176895033917484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108012517094375590) (lf 1117019159478976584) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 7231844335302459260950) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 819749693805658119) (lf 855780697229885476) (lf 2483134469)) (node (lf 99517413499013) (lf 8456421400) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477220814650114056) (lf 1026919679543509044) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136356019617974) (lf 5460866824533992112136) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1433735) (lf 5771837451) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 85770363158556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1080969471201902650) (lf 14698569875) (lf 14698569875)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 125353386082390) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347742228) (lf 819749695282135084) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821457) (lf 1035933474257289280) (lf 17248821457) (lf 17248821457)) (node (lf 3490121) (lf 6051225691885624573972) (lf 3490121) (lf 3490121))) (node (node (lf 14966579355) (lf 1080958476085461016) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 819754093060210740) (lf 105015575691422) (lf 105015575691422)) (node (lf 1974509) (lf 1117012562409111628) (lf 1974509) (lf 1974509)) (node (lf 9060286475) (lf 882806692101259286) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 999900283755282474) (lf 73735)) (node (lf 11879637157) (lf 1117024657037197336) (lf 11879637157) (lf 11879637157)) (node (lf 5167947789) (lf 8043645207327418089526) (lf 5167947789) (lf 5167947789)) (node (lf 210015244697710) (lf 855766401699463176) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10805715085) (lf 105558217064459) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1080949679992668188) (lf 16040452267) (lf 16040452267)) (node (lf 6376087635) (lf 126450682921018) (lf 6376087635) (lf 6376087635)) (node (lf 3309863) (lf 6272586616372495335436) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1396180759362289702) (lf 864785691555921964) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1876069) (lf 1035933475868033088) (lf 1876069) (lf 1876069)) (node (lf 3211615) (lf 87970862596116) (lf 3211615) (lf 3211615))) (node (node (lf 87046201075363972919787536) (lf 864791188308672536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545776) (lf 864790089333997620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175194287) (lf 1026940568519524438) (lf 16175194287) (lf 16175194287)) (node (lf 4832034823) (lf 6272613645666841002010) (lf 4832034823) (lf 4832034823)))) (node (node (node (lf 221195) (lf 1008905279020367879) (lf 130854635896942) (lf 221195)) (node (lf 1400875) (lf 810733698726395932) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1026920777310109750) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 7231844327605877866504) (lf 3252619) (lf 3252619))) (node (node (lf 5570224147) (lf 123154362794056) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 8265123215508996046876) (lf 12953460911) (lf 12953460911)) (node (lf 794701) (lf 1026943867054456890) (lf 794701) (lf 794701)) (node (lf 3391797) (lf 91268860657676) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 1117019159478976523) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 94563771973676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 136347495612488) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 936849887495585812) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 136347495383064) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1080962874132201524) (lf 14161600707) (lf 14161600707)) (node (lf 1153054011731837136) (lf 1117024657037197398) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 136348502523928) (lf 936849887898239002) (lf 136348502523928) (lf 136348502523928)))))) (node (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 12751945754) (lf 548869)) (node (lf 12013838499) (lf 981890277923356696) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1008905279020564532) (lf 1613893) (lf 1613893)) (node (lf 1153054011597390000) (lf 8855446081551400173658) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1400971) (lf 1116991672695062580) (lf 909835988728627270) (lf 1400971)) (node (lf 10994520702000933650442) (lf 8043591149838238384156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523156041) (lf 1035927976699150390) (lf 44535523156041) (lf 44535523156041)) (node (lf 3514795) (lf 828753600028393480) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 126453166161992) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 8412724189696705167388) (lf 16174686381) (lf 16174686381)) (node (lf 53332690034775) (lf 1035953265466703930) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 855780695619272716) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 136347898544135) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 1080958476085723180) (lf 12953526455) (lf 12953526455)) (node (lf 108203214782563297027211302) (lf 1117012562409111624) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457393) (lf 12751896596) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335435) (lf 1008892084880637963) (lf 12751994912) (lf 1335435)) (node (lf 10773348923200854310916) (lf 123151745384472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113263053914246) (lf 8855419039062914973748) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147479) (lf 1035951068054077536) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 1080963975187660854) (lf 13960200272) (lf 385055)) (node (lf 103915460059301) (lf 9150404801462079504412) (lf 103915460059301) (lf 103915460059301)) (node (lf 131956429430928) (lf 1026920779055136822) (lf 131956429430928) (lf 131956429430928)) (node (lf 3293455) (lf 107761266884616) (lf 3293455) (lf 3293455))) (node (node (lf 12147925125) (lf 131950724382796) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 810742495758942252) (lf 12282405043) (lf 12282405043)) (node (lf 1008928926708908190) (lf 105558888251456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1116978477548142616) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 8855446056262632734764) (lf 12685058221) (lf 12685058221)) (node (lf 16040960171) (lf 119852807929932) (lf 16040960171) (lf 16040960171)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 94562832187399) (lf 108862657576996) (lf 9463472261)) (node (lf 56628540203047) (lf 1035951066443415576) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1116991672091082804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3080313) (lf 5682263782215928414216) (lf 3080313) (lf 3080313))) (node (node (lf 7600842271574581133446) (lf 125351036928011) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 8265006121918684200988) (lf 3288719399) (lf 3288719399)) (node (lf 14094467220) (lf 119852807815226) (lf 14094467220) (lf 14094467220)) (node (lf 3211553) (lf 7305577262904345001996) (lf 3211553) (lf 3211553))) (node (node (lf 819742003734659206) (lf 136347495612423) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 864785690750566444) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 8412697187890150195264) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7674539170375017906196) (lf 3178833) (lf 3178833))) (node (node (lf 18144022470681) (lf 864790088797028376) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421873) (lf 8855256909476329340980) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676909) (lf 123153758814284) (lf 15906676909) (lf 15906676909)) (node (lf 94560952975371) (lf 1071957876451164182) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1237127) (lf 819754091852234763) (lf 891813893100847152) (lf 1237127)) (node (lf 12416508041) (lf 7084324429206577840156) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 100060658991158) (lf 7449747535) (lf 7449747535)) (node (lf 17249018081) (lf 8191029983444245594120) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 1008911876090232843) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 1026906483658948636) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066955) (lf 125351037157434) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 1035951066443415563) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 135802505339063) (lf 8486367059599694495788) (lf 135802505339063) (lf 135802505339063)) (node (lf 195719848296484) (lf 123151745384520) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375461) (lf 7305658332095684329492) (lf 3375461) (lf 3375461))) (node (node (lf 106113677893777) (lf 1026920777309929496) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 8412580087702768582708) (lf 1597507) (lf 1597507)) (node (lf 62129856716849) (lf 1026943867054456918) (lf 62129856716849) (lf 62129856716849)) (node (lf 5100470283) (lf 7674566195271317061658) (lf 5100470283) (lf 5100470283))))) (node (node (node (node (lf 548883) (lf 819740903148535836) (lf 828753601639006240) (lf 548883)) (node (lf 15235080355) (lf 1116998268757737496) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 1116991671688069172) (lf 15369543875) (lf 15369543875)) (node (lf 679987) (lf 9150612001129799385178) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 100059450884107) (lf 936859785516154954) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 8855247889082935050268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843418185) (lf 8265123229802647207990) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 93467615510536) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 136348770959432) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 1008892086894460956) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701903) (lf 1117019159478976570) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 12349177868) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 810733698323546136) (lf 103914386186389) (lf 103914386186389)) (node (lf 136902151184565) (lf 1008900880974135340) (lf 136902151184565) (lf 136902151184565)) (node (lf 135805726941383) (lf 1080987063388209224) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 8781541973183208931348) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 8191246169420499304480) (lf 1597603)) (node (lf 15369281699) (lf 136347495530520) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 8486511179185817124916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523800631) (lf 1035953267077333092) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 1116992771199516683) (lf 114362363281476) (lf 1302673)) (node (lf 97318390243469) (lf 85767007715356) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 105557948629050) (lf 5839151123) (lf 5839151123)) (node (lf 3162391) (lf 8191264170624869285896) (lf 3162391) (lf 3162391))) (node (node (lf 30238650343447) (lf 136348770959436) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 8412526040109193527340) (lf 12282388627) (lf 12282388627)) (node (lf 6510338081) (lf 1035933474257207360) (lf 6510338081) (lf 6510338081)) (node (lf 3227975) (lf 855766402504769556) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 94562832187416) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 9150611975841031946284) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040681643) (lf 131948912230476) (lf 16040681643) (lf 16040681643)) (node (lf 3383707) (lf 91269531746326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 981879282806915079) (lf 936849888703545382) (lf 10000375941)) (node (lf 11745419427) (lf 1035953265466703896) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 1008906378532044854) (lf 14698504387) (lf 14698504387)) (node (lf 17249018041) (lf 7453151213295266594824) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957261) (lf 136347495383047) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 864776898818342940) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672326) (lf 131948912115770) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178789) (lf 5682272791614206427148) (lf 3178789) (lf 3178789))) (node (node (lf 18143619751945) (lf 8456421387) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571348) (lf 1008900880973905964) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15369789635) (lf 9150593972437638709312) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 6051252713483388846100) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777241) (lf 1008905279020367896) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557171377) (lf 98961147248692) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826572574767) (lf 125352782102604) (lf 69826572574767) (lf 69826572574767)) (node (lf 98959536357387) (lf 107762206408726) (lf 98959536357387) (lf 98959536357387)))) (node (node (node (lf 40133852274697) (lf 98965106786356) (lf 12752126000) (lf 40133852274697)) (node (lf 12416589961) (lf 8043555121041219354652) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 1026920777310076982) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 6272586614173472079880) (lf 17248821441) (lf 17248821441))) (node (node (lf 7674638256168252833928) (lf 9060319304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 85770363306012) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489244874) (lf 8456421434) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457325) (lf 8781343810401557757964) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 94563771940908) (lf 105015642742935) (lf 105015642742935)) (node (lf 129757741858980) (lf 136347495530568) (lf 129757741858980) (lf 129757741858980)) (node (lf 3506533) (lf 7453250299084138692628) (lf 3506533) (lf 3506533))) (node (node (lf 864779649745649808) (lf 5100748824) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5570617411) (lf 864790092957876276) (lf 5570617411) (lf 5570617411)) (node (lf 202317723467824) (lf 123153758814294) (lf 202317723467824) (lf 202317723467824)) (node (lf 123151744958475) (lf 828755800259641370) (lf 123151744958475) (lf 123151744958475))))) (node (node (node (node (lf 1138821) (lf 864776894657298443) (lf 104465953980448) (lf 1138821)) (node (lf 1351717) (lf 123151745351704) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 1026919677798563892) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023603) (lf 9150666044325327929434) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 100064618446902) (lf 1071978769453793374) (lf 95118293049477)) (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 9150566945342316298294) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195149) (lf 891813890416492552) (lf 3195149) (lf 3195149))) (node (node (lf 29138736029715) (lf 5771984907) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 1026906485403975708) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418591) (lf 105558217130048) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473723) (lf 12751831052) (lf 3473723) (lf 3473723))) (node (node (lf 103914386137229) (lf 85766739034136) (lf 103914386137229) (lf 103914386137229)) (node (lf 172627285393450) (lf 1116987273641639980) (lf 172627285393450) (lf 172627285393450)) (node (lf 1108016365720846534) (lf 1080989262411497544) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 122055723565076) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 810742494416699399) (lf 130852622024736) (lf 2483101701)) (node (lf 12148056197) (lf 125351037157400) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 8486529193584326639668) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130791) (lf 9150666050922397696102) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 4832313355) (lf 8781587036667273412678) (lf 1433739)) (node (lf 6936768500368374268044) (lf 1035913683047759900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 1008911876090232890) (lf 1728707) (lf 1728707)) (node (lf 3408153) (lf 122054918258696) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 119856096297046) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347856932) (lf 819749694074175532) (lf 169328347856932) (lf 169328347856932)) (node (lf 17248821471) (lf 981890277923536960) (lf 17248821471) (lf 17248821471)) (node (lf 3408201) (lf 8191029990041315360788) (lf 3408201) (lf 3408201))) (node (node (lf 14966595743) (lf 1008900880973791256) (lf 14966595743) (lf 14966595743)) (node (lf 105565935550622) (lf 9150666019036560490540) (lf 105565935550622) (lf 105565935550622)) (node (lf 130857723052202) (lf 1026940568519524428) (lf 130857723052202) (lf 130857723052202)) (node (lf 3506559) (lf 7674638250666331865110) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 1026915279751708679) (lf 108862791794726) (lf 13221666949)) (node (lf 15503581351) (lf 1080990361923141656) (lf 15503581351) (lf 15503581351)) (node (lf 5436448837) (lf 864791188845625398) (lf 5436448837) (lf 5436448837)) (node (lf 1941693) (lf 6272568599774962565128) (lf 1941693) (lf 1941693))) (node (node (lf 3288604689) (lf 105562176553024) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1008892084880998428) (lf 16040468655) (lf 16040468655)) (node (lf 2040033) (lf 119852807847994) (lf 2040033) (lf 2040033)) (node (lf 3211559) (lf 82472767504396) (lf 3211559) (lf 3211559))) (node (node (lf 32437539397651) (lf 1008926172627337306) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 9150611986836148224064) (lf 15504007331) (lf 15504007331)) (node (lf 3178845) (lf 7231844334202947633172) (lf 3178845) (lf 3178845))) (node (node (lf 87045020344130017658339344) (lf 1116991671687872536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197695649) (lf 1035926877187293236) (lf 141300197695649) (lf 141300197695649)) (node (lf 13503584176538181550126) (lf 131949851967564) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 9328607256) (lf 114359276273686) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 79174032212100) (lf 98961147199499) (lf 108864403341382) (lf 79174032212100)) (node (lf 101166211170440) (lf 9150359765465805717532) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040730831) (lf 100064014434358) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 7453178234893030866952) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 5771952139) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 1035913683047989276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 794715) (lf 1080983764853276730) (lf 794715) (lf 794715)) (node (lf 3244337) (lf 7674566187574735667212) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 1117018059967332363) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 1080958476085690412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 125351037157448) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 96766955749396) (lf 3457383) (lf 3457383))) (node (node (lf 1008911880453062800) (lf 125351036928024) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161584323) (lf 1008905279020531764) (lf 14161584323) (lf 14161584323)) (node (lf 132507191877809) (lf 1080990361923141718) (lf 132507191877809) (lf 132507191877809)) (node (lf 131950455947288) (lf 8191147086930162090010) (lf 131950455947288) (lf 131950455947288))))) (node (node (node (node (lf 1204359) (lf 85771235721244) (lf 999900283084193824) (lf 1204359)) (node (lf 55528894341157) (lf 136347495497752) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 98964502921268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135255098540210) (lf 8855464099248444571744) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 774704907479523466) (lf 981884783653765174) (lf 13154893892) (lf 774704907479523466)) (node (lf 1351104630041640972) (lf 8264961085922410414108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123159329751184) (lf 9150593966940080570422) (lf 123159329751184) (lf 123159329751184)) (node (lf 3162383) (lf 12349145096) (lf 3162383) (lf 3162383))) (node (node (lf 10537312403) (lf 123154631229516) (lf 10537312403) (lf 10537312403)) (node (lf 3691405347) (lf 9150666010240467468316) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195679) (lf 1026926274868215872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 111060070252556) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 1008892084880637976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 8486484153190006341676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720617126) (lf 126452293746760) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3449251) (lf 7305631311597431685142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 819749693805658123) (lf 891813892295540772) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1008926169741606936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477224663142154248) (lf 9150620987438333214772) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2039929) (lf 5682227753418909384712) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 119852807700491) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 864776895194464284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728709) (lf 1116998268757737530) (lf 1728709) (lf 1728709)) (node (lf 3277083) (lf 6272559594774731063308) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 125353654517846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447603) (lf 8264961094718503436332) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101206689) (lf 1080969471202082880) (lf 15101206689) (lf 15101206689)) (node (lf 3539273) (lf 6272586620770541846548) (lf 3539273) (lf 3539273))) (node (node (lf 12819095703) (lf 1116987273641295896) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 819754093328646196) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 119855223881804) (lf 1941733) (lf 1941733)) (node (lf 9060401163) (lf 891813891356016662) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 188423) (lf 1116987273641295883) (lf 12349423658) (lf 188423)) (node (lf 12416508069) (lf 136347898544152) (lf 12416508069) (lf 12416508069)) (node (lf 12248998395249496195084) (lf 8265006136212335362102) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 210015244697694) (lf 7231799291609604079624) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 11879456909) (lf 105562445021248) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1116978477548503068) (lf 12819226791) (lf 12819226791)) (node (lf 6376087579) (lf 131948912148538) (lf 6376087579) (lf 6376087579)) (node (lf 3326247) (lf 6493947545257412608012) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 119855223881735) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396180759362289686) (lf 864785692227010604) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 195719848542276) (lf 9150666030031676768320) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244383) (lf 7305649324896429572116) (lf 3244383) (lf 3244383))) (node (node (lf 87046201075363972785569808) (lf 100060390408216) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9445602264933595545760) (lf 864790089602433076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911055) (lf 1035947767908483158) (lf 16040911055) (lf 16040911055)) (node (lf 9060286488) (lf 6493974574551758274586) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 352267) (lf 1008905279020367883) (lf 891820490707484740) (lf 352267)) (node (lf 25841543503907) (lf 7084360458003596869660) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972615) (lf 1035927976699068470) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 7305631303900850290696) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 123154631229512) (lf 5570256915) (lf 5570256915)) (node (lf 16174686383) (lf 8412697168098940895260) (lf 16174686383) (lf 16174686383)) (node (lf 794653) (lf 1035951066443415610) (lf 794653) (lf 794653)) (node (lf 3424565) (lf 855777397084340236) (lf 3424565) (lf 3424565))) (node (node (lf 2214830101) (lf 126452293746699) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651826838) (lf 981879282807177260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427854647335) (lf 8456421448) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309935) (lf 999900282278887444) (lf 3309935) (lf 3309935))) (node (node (lf 2886000675) (lf 8456192024) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1116991671688036404) (lf 15235342531) (lf 15235342531)) (node (lf 1153054011731837104) (lf 131949851967574) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 136347495104523) (lf 999900282681540634) (lf 136347495104523) (lf 136347495104523)))))))
set_option maxRecDepth 524288 in
private def p30809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9e04382a6a1bb01ac86e445181121142050c0830141096e034825a851f021c147420b810e082a0a3c067028d02660418098813f020c04f414180ce05020b4c08502d1059e0428166885701ac215442d80d610b2877c3fb21dd430e026875a832701a4861409b8326026a8edc1010287019c0a146ab8d1e1ea4355811ca3b306cc0a2c0670289075e0eb8070a2bb019c8ae51d780fa03d40b8815aa3ab156401851a3853e1c04377c7890ddd45ee069917aa29f0e8c15c4047808e036c03b46bf808e036c8b3409b8106037404d442f80d610ba1f1d1a30d7d0f6e1f1865507b51a6e16380cd229e0a5434d51d380f6033414c803d011d4386079814902711bce02690e0815302a42f386f2a3a30a648a6c0cd2299092e030824a8d4b1a9405451cf808e036c8b551cd81da11cc06351cb81da11d406346818d02024a8e4c2fd018d471e17f80c68e571cac346478d8f1a1c9c39283c4a34b46940ee51c58596453a3a0c7a90e81470e07481f0a2df02a48b7813aa3830dbc1de51bf86ae0ef28dec53f093d1aa635480a8a37701740a6813a8d3f1a7c05446f38de60be28a8d15104951e4609284c68dbb1eac3c886108d37023c34d86dca373017401b8070a36f01748a451b585aa46428d9c6b30d79458e00980a922c619da373c7630dcd46c606284a4a35f019c0e08140a35b081415e47338e361cca340c68101511a8635080a8a3570b5c2fe41d7a30e075a8d4c2d507710a0e03f8282a34f1ec4389c7ab0e25469635986c8a3471df437251a183760b7c1dc519f8dce1a6e3b1869aa22f1e743904711a22e1c423cec79f0f391a9e35380a8a33b1d543b287b6a337052419c519986320ce288ec3c1223a1c428cbd135066d4656316850d0cbd464e18c8336a32306ec1de518f8e061c9c3d290caa31b0c741cc514581ba45123d6c7af0f5a44ea899c319073244cc388518b974214445cb5189877a06d41f2518588ee031a09fc067037e0d9409f46db86324612126c0610d4a1b6c05485d104991b8614280a922c61b8236cc7970db1461e36486918f2e1a428bdc06122f504f602f80a922de04f28c2c337041e0e628c1c7af0e21460606183bca2ff44d432146f58dc21bd417b517d80921d6a8bdc03500e11a5e3d48696a297452c17b409d81060272345c68b0f5a197a8bcd0cf0ecd455e30891570ecd45d603f806103fe45d414287318dae1ea437046d583d60f9204ec0e101391a0634f87a70d2919d653a8a8d043e2c42003c6d50dba19d4340868d0e62001a351c6a30151001e00380728e5f1e5c39751778dba1d8c398517583fe092a879c0f921e50bd604782f50d2e1bd63d486f4a2e702248b8c471018d43ce87980a88d671e5c359516f8d661e5c35150f38d4a43cc09c46f98d021be2003c007084145b6028916b810602728a2c08303264512357c7a70d5d19e602f8678a29301c405491490d1945a63be86bea2cf020c04d51658f4e1b5235dc7a90d751cae3d3872aa2c71ea43505161836a0b541e683b8a2bf1b140ec416b810a05aa33ec3bd05aa0f9233cc0f901521a7c35086a30cea19e433e86c50d761acc0ec815d0a0e04ea8aec101027d1ad635a877d0db5456e35787a70d19456636387a90d55455e3d7878ea2ab1a0436e515383d6150a8a8c6dd01521a04353416d810a05b28a7c1ff049105b6084816ca29b0bd48a5c0a90de71bcc8a4c7a70d3d451e1fa856ca28b013c04c5143815e443e05883bc8f0f0e2c32846858d0a1e1a868c23921f91c3e042816c876f188c86843b5876e03041da46898d121c3a107d10f0e210836106820f0c3d450620a85450b4144fe88d913da2661eb289dc6230cbd44268848710a2730c6489bc645067244d63cd86fd8f561bf2341c79d0d061c841e0474f8e9e44ce34587990c8944c617283c0a25f18c420e84cea25b0c9c1a7512b898a0662894c1c30772449e0628528a24b045419c51238cca1942890c6230c89447e1038030a23b1a2c38e511b8c5e197a88cc1d50785445e345871d078544561e1835f22271c74382c7af0e091bfe37f83c30d061c82888c7ad221f1ebc37d510d862e0ce285bc5cb083a42da885c13306bd1e4e3c986108d730444087861e8d0f1a1c35c51098f5e1e62883c6830e120d7a882c7af0e9d0c463cf86fe86030c4418080c6a20704cc268510185b60a3a394c2f303a60f12206c40d00261ca43d38672894f196c2f487ad0f5e1e0224ec49d0166129a87fc62f06b90a9e10282a7051d0d0e1a181050251439e1fd90e6a1fb0e3487dc3a1069943e60808128a1ef0e8c32c50f58166030c0f8442780d6109a879c77d0d6943c605c80bf0061081e10382090c3d43be0358479084d43b624180c68eb7038c03bc06500ed07de3d3875a83e707dc05781f2a1d703a41894747892a1cac3d38746a1d30b5c2f150e7811211e4228453b8a761962872c2390ae9438e3378658a1bf02241fa90de8a4b11cc214c06b07e610a2290c52501861482870c06501ce01da86fc47108a143762398426a1b70eac32c50d9874a1962105c20b051d435e321856121ab1e6c3b4c7ab0ed1434e083811103354346321865d0f32433e3d787aca19b189c32250cb8c521912864c4b7097200c2863c2ef0bdd431618e8396a187082c16c825aa183123485e50bf85de0a6a85ec41d0871) (ReplayFast.packedGroup 6 0x21479f8833074a0e3444592e725c621849708089010e3fac10f91fd12f13fae0418087010a3b6c7f582951fd94b9e1c6888b042e1b6a972d21f12b94b8e1d28083010e021415b92e187a6067279fd2e125c605bc0418025002e021c042838d100204a444581191d763cf414b8f3ea5c705bc0418025002e021c0428269071a2004094888b02323aec7a082951e7d4b864308083010e4b7c43083a30106021c1349132a5bf0c0c15b52db874e4b6a96ec6850bd10af62e282bc9fbb020c04380851dba3f740be8f3ea5b708c415f4147816a00940a352d98c524b62883d1070f654b5e96b835ea5b30d7c32292d78d121e9296ac7a906bd4b4e041808503394b460be81711dd14b3e3b587b2a50f0e8c94352cd8422084c30f52cb813a0eac8b352c98a7214a2963c06103f619ca234c08108d21a7a962c62b0cb94b0e0da80c6a58313c486f52bf81d24af60db80c6a577120421652b985a20a8c1d9c205051d0b5680d906720ee06d416a83cd07654ade86492a0a56b172c6d047ad8f5a1e62959c56721aa190a958c5eb255f1a143d052ada49e432a955c4510b75467e16382c91ed10a0e14a808f233e0a0a8dcc0d523714aa604382db018d4a9e07980f91d754a9633b868ea2df017c8b752a380b200c2950c555253f18ec30f529d858a07f4149828485f3179c17c529b837204240a3529988fe10b293ec47924f94a5e19383a9069d0ac615880df22d54a5629c84f0a5270c44390529185aa0ef2947c48321d14a362a38560a517160c944c7490ecd4a1e18183e4a50b08c41a652838cd219624bec10302cd248616e82a69197248446584d712f94a062de8658a4ff0384251527d87f610ba93dc6650cb149e62e18606a4cb1c0c19b497f896a131a465c97f0f361c4c93288caa4ef19b418685fea4eb0c341ed5273874208e41aa52718cd61962937c31706bd25fe890897ea4db0c9c1a8526b87420d3a934c71506224662933c54d0b65499603e807f0735498e0f583dea4c3195c32a85fca4bf19b418683e4a4bb0b6c1dc525b8f36191292cc66d0cb1495e203855e92cf12d427749219242259a92ad24d0a85494e31392518c8a493e88b83c2a49b07a40f180c6a49704941a9429d85de0a72924c6ef0e2d491e2a6856ea48b0c641ce492189fa2482921c30307b9490623a849b018d464616d9190a47f0fcc213472d81c2014c8b3472b8d2e1cb2210c4210e5601ca91dc03b00be032c91d8777247b1abc34a523b82fa023a91cc5530b6548de0dc810902cd4806047920103b148d60878166a467033c01f8459012547f62df91fca463059c0b5811109dd48be14981fd0de948b606284a0a457014c8b55229836a07d2913c1bf028148960e18528a44747e42f151d58ab64752910c4750a5116262c4858f0c3d487e25a84f4a43b012403b521b87fe0ff430f43d987520d321e8c3d907a2196290cc6130ca1485e193834ca42b1a34232869ea4270f3c32c5211a2260f02907c01522cd17ee2a6856c8bf317ec2fc8658a41b151c2b2520b818a127a157c0df00a20abc8b550ed838643b23d3c1fd050a1e9c11352098bc6481e2a985b8883f0fa420f52058bb6031a901c1d90122480634b86c6a3ff120c8f150ed85c643b28fec54d0b7147ee3568698a3f3154c2ce51f78b7a16e28fac1010281461e8c381d8a3e711fc21351f186320e5a8f7c177023947b619b91eb8dfa1c7c1e051e9816202bc1dc51e7805e104a8afc69f22bd4796015823ea3c70b8c2f151b3827646cc0ae51e1836a0ee28efc1bf02894776103823e8d231a440394429890210a2025c04b00ed47461f5855e85770fa421042b78576195c15b51cd8b820ae237ac2c50dea0a128ddc2e3077145de06e916aa2eb1a44038515b87e6104a8a8c04f01411aae01a86ab00e144ce2e082bca1c3456c03847af8e4a0f0a1fbc3f907ee187a15ac051056a45aa3d5c35d0f531c1437d47a78da61b8a3cfc2c705eb033401e829905e91e5e075849e8f2b13e4048479389f2057204dc04f01350dfe36c824886ef0ddc30b837e8f1f45dc2104679835a19e217ac07b05e91a6e03d869a8f1301ec8e8468180f61a023bfc06122a11df63149132849b0b3c126400780c6001a3bbc1a721c11dd603591cc8ee7069c8dd476d859645d2039c05d00e501c602e807082b701f40ad424980c20922049c07b01250a1603f828482bb01f40ae442180c61082047c07b011d107e031841e8847018c211413b80be04ea09cc05f0271111e0408446812301ec048428780fe0a1a224c08108911dae3cf87928ecb1e7c3ba47538f3e1d4a39cc79f0e711c263cf87088e871e7c3b547278f561d0a375c7ab0dd512ce3cb84b28cf71e5c33d46d38f2e1b4a356c7970d5919fe3d3867e8d3f1e9c34f46738f4e19ca392c7270e491c6639387188e071c9c38146f18e4e1bc23aac7650ea91cf63b2873c8ec71e243bb47458f121d1239dc7890e751d863c4876c8e9b1ebc3a647498f5e1dca38dc71b0e911d663b1877e8eaf1df43b046cb8efa1b2a3a5c7a90e9519de3d486768da31ea436846118f2a18423a6c78f0c21140e3ab85028e971d6428144b38e9a12ca33fc74b0965004e33f80128cf719ec00946778cee004a339c6730025075e068805d03ad471603091c4a3af06948eb5101810e44021a1c0550685)) (q (ReplayFast.packedGroup 6 0x542e184129c831bf419b4e3f8a8e157a3e4c7c90c8d38f671f8e491c7a05cc7234e3f9c7e39040bb8e6c9c7f05f40b88e3ea3f7087c2b34fa1812247ec08e4ebb8dfe4662759c0651d3d1f360328e5288431f3475984211d7604cc44a838b25d53aee75988f488433acc05d8ebb015a07d497180bf0176019c2948fa0800b004400284209d6702ec75980bf0a524bf298cc06700ca39a2981c0651d053aee1c993031d761f7a98bc5c30ad94c561d1830907c94c4e3f69311891a1f92977c06700ca4bba987c4c51ef54c3620984c6a61704bc0959162a61310d421b907ea6074c0c1c4c63907122032981d30307263aea97ec06b00ca4c1c85c4ebb9d66019497e8ebb260f10d475b5305886a422a981c8952602019c1c992fd1f854c0609988f4a5ff1fb424987f6a3db0c5c8f64825904a4a3297ec0bf017614a297dc62b0b96129a759c0bf017614a475952ef9ea64bbc725806700ca4bc60a48e5aa5df019c7a980651cf53d4e7a9814d029e3cb27a9cf5302963e6a81ac14b1f813ace05d80ad25f64bbc3e68065206a4bd47595035a5e2053481a52fba5ea424297cc14d203d4bde05d80ad03ea0e940f852f5817e4bce056849ea5e3019c7ec52ef872607d2976ce9d1f86052c7bf4ebb80d6422a3e6c0bf017a02ec3e68ebb25d702f405d806900ce0ddc31c880d07711f36401864d0f994ba688d92e587821f6639287b88f9b01a403283911d8a0e2c3e687d90fa60c5c317865f0f621ee437e8725066e4b941e052e789fa1f92972c21705ca09d2971c8fd0fbe075446b52e1829a053c79a470d8eaa1c3296fc06b00ce01947df8e97029a406a932c7f50fbe10743f4520780d2019c193837ca383019c0328fc11d36053480e51b380d601a48c7c54b0b3944562d785b10b2d43de163877e800f001c125506b8356445282cd113078540f60dc8140a0770b3c1254fffa1e210ba7f6c481085d3fae2ef85530b2d3f7e16f91c09fbb0fd42284fdb81ea05dc0ae44e989d21c3a141c2c505051816201861e8c03180432986049eeb06ac07c8171029246ca7b6c41100aa15ca7a7d24f0c8d3d0e0c7897c9e0f019c0a08025018d3be63cd87690abd3bc631286409db719bc87b433b8c1a0cea76cc40b0abd3b3e0da92a89d8b0e4c40649218a9a47f449085b29d7b152c2b6495d865604841a9493b80a6028249bc089010e481a497c2e50bd521863a18784909b18dc4064825a4ca1dc240ac083010e4b7a291c5230106021c1818231056d148e291884d118620b440a84fb1049213627b88259e7e2302411d05f1e1e0a5483647d1a20a1342291c52309ae1f4240fc0b9016e022404386130c6e21023e8c523105a1f440a388611066020c042892f011a3cfc4ae81591dc1148e0a388251276207c1d280b9016a020c04380851e7e067442685231e1a417414a9079079a41aa40fc93b104a051c79f8823017202d404289370a46207a49dc089010a141427988251275254624785e8927724dc49d850b12a1209675e8505104a3afe044808509e53af60a380b9016e02d475dc3bd0a5241e24b1c6370ca1209641289570a1a258a412c5070a2225ca40fc1591ffd203633486508fa31f44406881f1e7e3aea40fcf3f104a13e440f48a3a19e1972406c82d101a228a469c5c30cb12036314882d074a020c042819f022a049489c88808fa313fc4068f3f0fa213dc41247d19e7e020c04283a5033e045409284f70fa221ea42ac5c90b7521062dc85bb0b7a178a41dc5c90cb920462ec85fe8fd73d4c7a181731d851f263cd86fd2331051e1c988d3028e1fac75e88411e7e21443e4882d09ee21523e4c38d10761f2418e8811100d3af618189789d77140427d891a92f30e8c0418087226525662b0889f8ec21c023f5c3930fd6234a15ec3a30106021c18482bc91230c5c08c833890d7020c042819e828f0e4c46981470fd71fac448482d874a020c0428fec8fd70e343eb886b062e1fac40a88118232463c19c47eb90d60c5c0418085074a432c3cd86fd12f20ce20a3c7eb028d203679f84f7113d1fae1c683a525a60f4c1e587eb101a020c043905905323bfa406c38d074a4b4c1e983cb0fd6021c81d8089010e0a4400b802710211fae14880890106005c04380271e0e20447784147871a0a440448017010e009c0a383d3079620344ac882d004a005c094808302b21fac76282951ee925661e58025002e04a404380851fe205647b687eb9e7e1fac08c887a905b3be47f58811a3fa08fa406c089010e47f440682910106005c0438027047e20b410f8ef12075051e1c6839311a602240438147102220348fe882d043e463c8c947d1a31e46620a3c025002e0e340948291028e02240418087004e021475f89591d763f6c7678ed902921f448fe823f0fe6087c76d4959871a056479f887b02b2009400b8129052202240418087004e1fac8fe8119047e256410f8f4f02e63af27edc295052e05f47ef82691fb53aee04180851d760a5414b8f4104d23cf2783c29705263c1a7a8c79b0dfa464a77cc083010a0a5c1498ede9de33be414a903c9d7f021c7ee8ebf02e605dc7a84ebf9fba020c0438ebf02e23bc27f6c1eb033925e608a819e92df18d488548d391a625e44b7883302b2257479fc089010a487a4b7c3a50112021496981eb12de13dc97249798106) (ReplayFast.packedGroup 6 0xfc033806b07963efc814814b0d5200d4992908901aa08a41e59029007e019c0358fbf029603cc3549325211203544258539211606bc2328943038a1abc09c835705aa01ac034904d00ca016c01082e5058e1a7c03f807b20b63c2c13882a92201250e0359076909740a401f806700d60f2c7df814b0d524c9498990888d57137c0ae43cb807e40a4354932510961aac0a587bb12860f2c7e68539029601ac034805b20ae42d483890b9058e03548bd81af2429250e03590a292470bbc1e2484b90960f4c0359325124624f685684372169248e05e80ad0046005472483130b8e104a425c84b07a602f405d80ad00423f340f785410cb20eac147826900d6019c7ea904720ca3c740a582970f8921e605d80ad1f9a07bc2a08195832a1962425c0ad002a459c158916b07560f4c32c85411f991aa603590310d5223848148879007e034401a884b0d55238629689228d5701ac0338fd48d5321e43549029007e019c0358fd101e6053c06886aa90f300fc0b7817d00d63e8478e484b834e1b423a7c6270e9e133a3e6c1a701a21b42397c0bb003e06440b346a98d52069c033806b03521cbc7e946a9817e02b424f9029007e053c06880350d521efe8ba86c88d5314b4814803f029e034405d806b003e07640b786a902ce3b92399c53d0cb11aa60b78fa0884705f4065809087e300ec8f742b3880e25fa0cbc17d240504d630c84c6807f02fc056803f093e108c09a806b00ca3ab409ecea708623ad201fc135084601ac032803f1d5a01947538065027a14fc741413d886242ca01fc13500ca3a7c09a806b00ca3ab41f8813d0a0a07143298543007e194c05f80ad1fca128201fc13500ca00fc721413d87e2108c09a81970cb214f415984cb02790ace03380651cbe10c4732413d884604d41f887cd032e1964335866f0c9e25344a488e10c4619143d0868512861efc1f8846b0352016c48a848f0fd217a40e9835a81f74abc2f4403f89ae108c09a80651d4e032c03d83f1084604d43e681a92632132c235806500b60fa401f82b304d23a4416386a901f61ccc09e42b38862065c05f80ad00d2019475a930904e9065e03380651cd2132c05e8065004221e40cb8e531c8609a497e8e91051e212c14a8e8e832f019415981971ca521e6265865700ca394c7428575068e4bf44258879043e24f23e6c13500d20194744413580d601a49099057264600e490983f1017601ac03381350f9a461c296853f0a7a4bac06881a9264e3dec7df865925e64ca41d38f43032e1b447fd81731e154ca600f801502514bce033806b1f7e0344979532781a214f4296806b00ce007c00a8f8d1faa19641a3812925e705bc36852eb80d640c28c3c0bf25e61f323e9c18f09e11f36991843724261f32368c14d0557461c0384135a4261b44975813503fe07ec03580150042419482382ab069216fc11f46d1884601ac73642298d1a01c209ad323007210dc90983f100d6019c02d801f002a3f5485a81af25ea4c94296903101a205343dd80710d1e1a4c36886cb03b205bc094833306920e143f490470fa604d411484090ced024e14c8092a64b14fc97a53238846484c03590aca6431e843235213886a10cc1f88423017e02b403390af1f9e127c265853f205605343f4442387e202fc05680672642131421184351e723e4c265849f0a7e1fa40a68f5c884701942628e52827b108c006824502790f561ea9212a6431314975531f83f6092298ec5cb0b014c462e592c48af715ec21c530f898a3e02985ce4b1ef610d47be53098bf2128297ec01f002a0e9c1d58128a41f07fc3bf5155913e159a84dc0bf015a392425047ad8f5a44827f2c0ad002a4b2c04e86818b8a196220dc2c703f60a6420d4197815a00540cb441b8d02024c20d86990db2092a73fc62922fe44321f8ce7f00ca3f941f885351d6d0fc61f88fe5213645542188065098a3a9a8aacfe52167019475a509b9fca40a6032806b1d593f9673f806b00ce3f9421b843309ae40a48598fd10a7240b40a687fd0fd2189c3208799219e197c401502980d614d485c4fe587e239fc7f28535098a42bc03584352159406680e843520353f9626290b08f9b01ac85a43f180d60fc47c6472f817e02ec29a852887e302fc05687cd086a3e4c7cb8535093d0fbe2758fdc86b715f416786a30e5e108c00783f107de04f41ad83590d4f19043a687988aff152c2b7457b8e7a1e8a07dc2c700b61a8435390f70cee45542bf857b01f603f4124874d26161e6432087fc8b3f1bf419e459b8b3e184c2cd4fcd817602b40fa4fbd9f7a053480c4e6da10a10cc8464197832e0262491c06b00ca39b44918e9726124c3c736806500d6248c74b80671f7e052c9884fa1815a483a77ac17d1f413b967728fe502ee3bd2772c17d02e23b9273fc42109b1248e73f84371cda1234249806b00ce4c4497e8923098a3f340a69028924702ec056806b0046005497b81f507ae0f2c49184132135248e32c85c312454bf69888e7f1cda01ac03392fd2637052c7ea52fd9cda4bae0358f8c9d43188c32d4e7f80d639b403280bb015a14cc73f81f507963a82971c1fb21ed39b62498e6d091a248a736c43500ca10c475384c51ca64c6405d80ad25c619b40fa8e6ca5c7019421a84311d4e392498c84c51ca6196497b8e6da60605249894e498046))) (q (q (ReplayFast.packedGroup 6 0x4cc4e0534b883a4d2c322534d8e921e629a5c7a10ec616029a4c5470c4a435a9a3c3170c661d329a2c30f0c0d4d0e18683dca683227c19e51aba356181a99fc63b06f94c8e31d9322a67b087c8cbd19721954cee18780c6a67319943c351c7861e471a3c3c6390f0d4cde24285c90c054cd602880a0a667087c998c317066d18162008604a65f19942fe532d842e15fa995c21f06794c6618b9318a65309642d0532788de452a992c2e505714c8e12c859ca1ab157c86a9120a63b189c6a15319842e0cda98ac47108fa180a989c7af0f714c2611a82b8a32f0c5c8cb5307a3320ce418b8c50a0cb0e8c832530382b22b6289ed13d0c8944d689a86469d23022401881291d214bf606183baa5ef073495652f3a09e1c52975c38706ed4b9e1d19282a59700fc48852c9807e243246bc03f11ad4a2e0e892aca4e706ec1dc52678cce1962932c62f0cb9083e10791f0a42b448488491f0a28f466489a91208807100c8a35213842608142b75175a2ea480e82787b2a403444432e51ef8b960eda8dec0eb094946ce8cb8646a30f1bfc886517b8a9644fa8bac62b0b96196a151c279054609da89fc6370b2d44f62cf879aa1c314446f450b38a221eb2858d10d25260f1284dd0cf223542263358542a0e303040fa5069a48a083c8c9506586060b0282bc6230c5a3072827c79d224141360d880c6a08f0c24293503d807e21ba81dc2350add40d601f8818a053463480ed1a70cb93f96311862917953f7e317913e9fb3032c900469b80c21a6a425c62b26390a0e066828285f3036417c43f1890a212a049c0f507e100f601e80929243195c4904fd1836e4b22232c1bd08c905a60de8168884700ec2114fcd8cda4c527d0c1b302813d0e0df8fde9e33042481e4ef981c24b2a75bc5c3248d3ace1c6927285b316fc9334111837a0442153c2db054d082e16c820a923313dc27e89189d63014411f4e9187ea131a463ce85118d3a3e1378600800b15f40024e8580fa01fc9224e6d89060b740634e5f88fe48fa72dc21f053d253648e84d712592236446807d00fe253444491210f361c4c721494d929a135c43f4e43873621a24a6c4fd10ed250e30d859c927b15342df856e922b17bc957864691c318741be400781c2027a002c005000d21e631886270c5a38e2425c435127913a62a585968223044427447ed896a13c23f4c1bd12f91eee30f83f70eef155c018435b8c460d6a3b9d06720d214f61f990dc8a4f19b430144cd822213b4387446588f613ac293442187560f5e3358680879706fc1dd437f8406096a155c5cb0cba1ecc384876506ba18342c142438a8e4a342e5928a845318942a38ef90c8504f62be903a807f00fc09e822906fe019c21a92f51fad00fe09e8229007e090c1bf8433055614f4033865921363f3a155c5350a7e019c15583cb03523f621e5c0671f450aae29f80671f460aac0568067002a4b2c76b42ab829e034401a852d02fa0aaa1bfc06700ca04f473442d589ca398a121c13d263208a409e8067086a3f5a09ec229027a10cc21a8243215e4c9401f813d029608a416a803f027a052c1148433006a090c079852d0a6a40ac0688465079504f601f822904860dfc0a48065027a1214210437f84520dfc16ac2d509b10dfe121822900ca04f43f4853509963ada121c243007e0f5c1bf814b0843019475a93251d050dfe114837f09ae0b5616a842086ff0dfc26c43d787ae00fc0a492e687af00fc0a487ed007e05241bfc22900d601a426b87e924ca1ff426584cd0b361724401835ba27a196a121c243045200fc0118015090a0d6c0a488e10fda104c3f284d724ca123c2a587f71c9219ac30391b30ade0f5432c863b068a0e520cbc03b032d0d6e114843504860d6c1bf9303015a0194011801525ee0f5c20986590b8e45ac721437f86b608a43b98229086a019401180150826390c05680151f4245ac0f585c710f10d6e1148435007e090c01d835b06fe4c0c29c843500ca3ac49838453099624521bfc023002a1dcc7e692f707ae0f4c32c93130826033c21a806900ca016c2b58e891d623a44742845306fd1dce21a930286b71cbc1ad8229048610d43b9865926060f5e1eb8fcc8ee710d497b93028e5f008c00a841b8b7e104a1adc229019e01ec2318435017e01a4032805b004614b426b93031d1214e498381af099625241ad8eb908a2136c2d785191d1e1d5c16586a486ff07ec163809308361a64097837e8da317642cd416989d605a2354c1a701ae45ba1e5c1a701e60f2c35986c903b205f478c446581a2119487083cb879642c2349c1a701a200d43684243807e045412192ef00ca08a403386931cb610d499290348d27090c01f814b1d65090e1218eb288cb426c05f80ad002a127c25092cb24e1090e11480bf015a10d412180d1212646f48104243807e00d40388229086a02fc056806b1cda424c8de824285ab132c3f4424385aa00fc03387bb0d1a1abc3478229086a00d4034805b203a3f048278777034e03cc09d84170832090c33b42d5817e02b484d849f0d261b2c01f80670a5a14f429a865905aa3e6c7e181a903b205f40b88ed30e5e3e6216ac03f0f761a34357822901e60b5480f83cb835e132c09d42d5807e03cc34686af0d1e00d4114806900b61dcc3bb81a7082e132c20c867720a2090e121869e8453) (ReplayFast.packedGroup 6 0x4bc60d8870ea4030cbc3874f538a9a15ca43cc879288139ee9009192852f410c787829720bd392e7a98e7b25e2392a8acd159023952b620e8e00a9570a4c1e054a9881e12dc26354a7a94e33c427c8cd8a94f13dc27e8cd6a94b2d2c27e8b4ea94717642da54a1852647c2a4fd44d0db6464c13e81550df616d427890cf0b9214143305483a8f6520c9a98205290d2d8e5ae84fd16c552661059498a93b19540d0548981125222a4dc6550bfd488691084f2a93343bc2cd544382c6510aa4bc2d105ae16d2a4ac54d0b8615fc2ec9493a57216d2a48c2d1051d4fbe05793eea91f01642b6548d8b862042a45c1bb0e1d52261fa8030a90f0314147548581e604eaa41c54d0b8616d42dc85db26a74d4c228440188021142a40c4c70c2a187425c90c90406489e1be922706f11bfe37f83368a5702bc295547f8e261b742718398a86b21e4a1a53c7a78e13d20afc15f033606cc089547d8c5e49baa3dc54d0b860b642dc820528d551e622782d8a033406473d47a9a6621ea4937547782c213c2a33c60728ce17fa96bc62325ae4482a3ac63b28ca187aa39c3f328d151c62e1946b05b151be1be810d821a187aa36c16322ed51ae2dc85dd051d51a6194832b006151961969464a88b01a405e9444a8cf11dc24f5465865e00c2a31c65f234e0e6a897c4ab0a2244ba80ed01d0735518624790bc946728cc51f85111469517e521945d8a0e28f2a2dc16109e951661cb91a70cc1515e6d1848d1bad515638487b2a8a318e4a284105820a041c30f4c8b8c46322aa29c0b3018607d2a28c32f06f1513e0db8528a89b083c8c9544b86320c5c62754498a9a40ee2e0903aa88f3d44890544580ce02ec1dc8376a88712f427854418c4a37ea9e5c64322424f2aa1fcc0d091a2ff2a1ec5c11db545568aa8336a8772fd427c8bf09c83087c720543989f23032a1bc0e12455290652084f9145d50d63158df8a86702c405783baa8632ecc10f8c3ea85f0fcc215542d84f2012c13951038a22440aa15c38d24bd4c8610f91b3a36618349905429a83e0d32881c4ab22052ede5db821f1885184610f862f26664ffc18b870309ba1842378c6f10541322e316862f1915509e3ec865c8a5702cc295468b8a0a1a2aa12c4fd1b99508e27b9402a84313f463c4777896e4e622aac5550eed46763168133223613468ce84d0a6434c842b053438cda4d0a901d20323291f463e88798878b0bbc8638533078915963a18311067a0cdc08a860d0aca131a8d1c3172345507e11682370061435e86b821721f9507617182df0b35506e18b862f0ed55066375871ea82f13e46e653218ec24c8206cc0d90bce0b248a546a78c521a9aa0ac27d0535504e2058228a82318bc31a8dee9147228c3c0540f8d4a1d5c28c540d89f236a2a05c5111b514fd610f93f4a81305540cd54078e7a1dbaa02c3931099500e27e8b7e8acb101c2b254018a1614346f053ffa236444499851a3843e468a519c50b0a1a28ca378c6f10ee11e363c685eea7fb0bbc86393fba7e20f02949d11925260ce235bc6fd0d6d4fe609281a0a7ef13f46b453f5862e20929f9d21b085d0a0e0ff8282a7e31a1439153ef8186127a4dac1d513694fb608681428947030c25153eb8726497a9f4d17700a6067a9f3c62b1af14f9617785eaa7c71d243c053e185da0b9c35253df8b9617aa9eec1a926d14f6e3d88660a7b34e6c9578ef0a7af152c2b853d58b92141475053d383aa0f128bbc19b22ee067a94fc54b253d4f4611d8574a79f0bbc34151a3a3460cda155c62f05554f3618b862906b94f2e3128c40a79315f487b53c788f614a29e2c03f0fbd4f0e31186290c4a32aa9e0c14106ed4efe01f88ef09fa23f29dec49109262fc29ddc4fd1821304e6098c2b0a0e307a609c50d0a16304a9dbc3770c794df69db937ca77306d40cd53b789fa13dc60252d3815602d40fa92d298b718a43138c5aa76b13f451153b38336067c06e81f4a76313f427b8c78a75f0bbc1e053ad89f2381a9d5c11d22b207629d4c4fd1bb14e9e3119136a74b097c32850f380be43ca9d1c4fd1b4d4e8631d82590a961662892c4a90c1e4492972d2e50cb94b763d0848f25b94e7e2888ea0a73b4ac4890539b8b9617a29ccc59d0b324e5e240842681f7124c07d9120a24b449426350b7891e42da9cacb9b09f22e029c9cc8f09f231ea9c8d1fb10c2431a9c7c41d10954e36249862b0b961434253538b843e188c720538982660e4c7e1534f85de4d3a720d12121ae1e6c3068e40a70f17242ff538589fa13dc6db538389fe2dc28c3c119039a461a9c0cc2909f2303a704ce0909f213dc6e24e099c1213f46de537f8c76155c30f537d980e13e46105379a6f213dc9bdc4fd1b7d4de66e384f91c154dde9bb8d2b09f235129bbc4f709fa34a29bacdc109f2380a9b9c05708254dc62a8822f0add4dbe31186251ba54db658a85011b994dae9b58aed09fa2c329b5c50109fe37129b4c0d725c54d969b284fd09fe2b9a9b3c4fd09fe2b029b2cdc10a022c1a3ddc63b0f754d8e9b18dc70a022c3a9b1c4fd09fe2bba9b0ce2309fa373a9aed35d26bf301c2808a88a6bb13f427f8a82a6b730242808a8aa6b312d49abc05926ab015426353538b86100a9a8c393061a09ca823c5c5208d1a0e3418642a69f087c8f646a7862e1a9a5cccb451732)) (q (ReplayFast.packedGroup 6 0x5ac0b384eb005600b414791fd082504e60d38138934b052477a817d132e26944cd89a9216e268a09cd1a502713b0e0a48ec2aa27013403b551195c22b5c2858ad4aa1f4ecc0d9819aa1f3012487c550d81c607d2a85c145028602bc00c8076940b143450281d503a2266a502ca05039e2b0aa84d5091aa228440e78aceaa13542458781cd149954260ea81d1135153de2e19276a6a316fca7b436180be01841b05343808e09c28a7c5c5229d4b3e359867b095a521292fc217232d486602c823ea1fb194c75e4e41872208e4720834d0cae195490c856e9c83185c30d86510ca615ba586c5530c3d2c2611c854b069a195c2b74ac7824a4a5a544d2cf0cbd218628c815d0d761d722c3c48f081614962f488610abd117656385250cae11745448e41161a2c242c38b0a96130e4c18693eb268609ec0da8b0781c607c22c3cae50ca6195c584858705ca172c2df8b070a8e17ac3c187690abe102c56b458787260f9498887b50b0e2c1c406827b0c26430c2b84e418a4a16fc563852508ba2c1c31f90fc9513149422e8657158e50145868a890b8a0c342e18a71160e542492f934304e606d412b825907792a265638525280a2c34311950b071a2a242df8b071c824d42a85cb0b15ca2b5ca83c49d091e424a87ed0fd26a3170453850fd961a44843cd87130c46390454490fd105218745598a9f231a1eb40aa84df0a0a4d4222ecac7042e16fc5839507161250145868623256617045388ae51c822a241c68237014211747875509870e0e3454f933d1511541e8bc85bd161553fe12c863b26a7154c2cc535189e22bf2868c27d23e1416e1d883da8af715ec3204829874253fa2c3c5cb0a8e18ac3b18583048209ca292cac70a4a1e6c3d087990dfa1d8c8678829280a2c24315905b160e151c868858726222c2a2c3d405161219a418693510bfe09042e4858715ae107457950d18a4a1e6c37e905b160e50145848769042e4a3282dc3930712203454f86170c2643442b79319151120a65598829160e2b1c292879b0dfa491c10b82392a1920a65638b0d0c4614943cc90cf1052416c32e50d7889e13ba82dcb0d0c46416c5858a711c822a2486b85250f361c4c2e485cb1612154c2da8ab3250b09f41cb50d78c1a0c5486b4829958e416c5858b0d0c4614943cc8705219e1e6c38986fd105223f41d1830326a6419415c827d05162acc1db931123e217245848a890aa648e41c69285242e0d5418a861706562a7c027835d006209041fd85a0a99709641395353842e08c4a87505b861a19b458686230a4a1e64867883b0bfd14969a98a710a4a54241c9880d0c2e184c87e856f15122c1c10f90428ee71c0c8c94525a6a6541ca858b0b2a120c343368b09042e29c41c99339101a181c2ff8a9f0c2612142e48af329962c1c11c856d1512101ca1b8525062e2b5c19b841d0e021dcc785873b052a10ec82d806d032609e2a65c62b0a8e532c1d08ab315120c648c986fb219e1c143a6866309920d7aa85d5071612085ca859179160d543e559950da3262a22a85c21704722a24a8587b12621542e37e91931565541ea029508a6a70e8c1819353160e541c10b94cb2a13448458654cb905223f4a0283930cd22c241ee83e5036a45e458586070bfe0b8ca655179a62245e4946550786060e8c15c9121161a5416a0283930712540e0c98272aa030e0c89654ff8706485aa7ec05929111ea631787a8a9f715f484651078c5e441c88d5171836202140759170a9f303d40d2815c84270a3c10985b2a9ef15342da54f5a9d21c7aa79c627227153c61d294ea8e5f1cbc26354ef826653b6316910723294be67e192f91d391e3e23681fb0f1d53ae3369280a9d31c4ca7354c3862e530aa73c319073153960aa918ca9c710cc85754e1874a059a47ec03f11f94abe9578642a9bf05241e154dd8296052474154db8c36184c1be54d986321d32a6bc6fd063244943a652a580724a9403954d5863a0d72a69c5c50cda0c242ff54d18c3e13041a952078c76481a121c62b04850be616482f8a99f0524a6754a38b7a528aa15c3a12855454e3379152807b033401e4fa182023e8295bc02f256d41ae0d2906a8cf301f433c4ef580763bd23c7c57d0f1e04f2a67c1a729094a161d39284a99b0e9c32c54cb81d64612a64c2170acd531e2e1856ea98b0c64a61c119226d530616b92be9df3170c77c83a9047215bc30d924aa9771954303549f86321bfaa36c6150c2e044a9e8c2ff0bba180277cc5c31df24d4e11a9246a5eb152c965c63b04b24e6292cc54f081e15b277cc5c30bf612fc77c4e59829e052472c4ef9a7a23be4a4f85c30cd6181c04e849b093217fc9b8854d28d617742b793532976085c9654ef9a7a2527c2e1937124b219542ff860728ce1534a358ef925ea03ac2b690df291213140b18198a4b3170c92c92d328d94f462e1841127a151b62e1854d0ada15bc2078411042e08bca4184b5259600c4262946ca97f186c309837aa97b094410a549f85fe0c3c2e1854d0ada15bc208922b042e08bca41947b096a1134a5d92cba07a00fc965949f116952ee79f9489018e1314a218163036e0662a5cc6bb0d1d50d63119434a96f164430f54b5874a07ac0d054b383860ee292cc3a524b152c631d859ca95f40f4964803f232e2252a20c4b509721c3a838c0b120e1) (ReplayFast.packedGroup 6 0x7142a1853d097e056c0658009030200ec29683bf03ae01ec78c92c101e206940ed86c70d8a1aec34b94f923ae0244047813f02ce018c34f811d1d32139474e41679d561394754413f888a3abc2358ea8823b0a441618281023a3a342728e8a823b0a3c01592cd06d2050a078c0cb00123c640ad81d70076060403d83bf0a5a39e473a8e711cee06a403183ed03b61b2436386c50d2e11a404782c3052203c433d81f904fe0a3c73740f19e3203c409f8e728127032c0048181011652d40ad803b0a5a0efc36681d7038a19bc0ef86c90d8e1ab434b811d0126024407881690a86059c0a08143037e1be41c3927482cf39540b381bb1cb905a629a91af1cca395422981691cc5075e29683bf0196056c01d8181029e1efc0ef415b838a032c00481810cde0efc29681f70a86135c72f84470a3600cc17c81db0d8e1a5c048866f038a150c72f803305f2032c1df852d03b61b1c34b808f03ae106c089815b090e0e1c7be42f9834a069c17c8f1906e63cd20adc2910066017433781c50a86397c065807b077e14b40ed86c70d8a1aec34f82c303ae106c78c91af05f200ac078815b051e0574140869b09b611520ebc3bf03ad146e06580091ca5111e33781c50a86141404594b5088e2b7a22ac47b1fb9111e3d68ae083ef14d40fb81a50352269478c8f4883ef032c0048181011652d40fb844700660efc29681db0d221b22223c5351ca212fc29e8ad31c9a132c7228f191c8e1fb49608b1915a907de24280cb0012022ca5a8181077e101c29684471e32135c29a8455134a076c3c986c51c8a39440fb846b0996146c57d86230c8a1e8439d84408f273c643c9899b0f77053479c47939e3214f43dd8f3888ab3c6429e8e4d1e6200cc3e644478a7a032c0048181077e14b47a581a503b61b1c34b84471c9a00cc04885350fda437c22a8f88888f0efc06581810a5a00247a581a503b61b1c3a087930a6a1fb472890df08d6393c1f684e508aa111a3c9cf87077e032c0c0852d1e9606940ed86c70d2e1aec01980910a6a1fb486f87931d1e06fc52b814101e20572747c4551e651e4e0d280f90f252c662728e4e94af3e5c2728f90934b06a40d38f368f773e5c2658f8c8f3f0fe4209477fa59a44020eec7bf03b90f3e1e785f901da128237cc0af0186128220dc14d25c20dce21a8f3082d700640b5436f805a006420d42f99e8a3d1c21a8e4684230c541cc41c7837a059a089c1c10289036e97787c281530164018840f243100260e2866f2a2602bc07280092a1605041c3832f00560f941ed83a107460dcc1b7946f001a09ca053c07f00fa3b72006c569243100260e2866f2a26039c06d84c5296a150c72f80e5077e14b4004826704da044c74782f9001a3ddc3668fb8801b029c0e38061058e003410880a91f1d08460be86cd0f3e3ea2054cf951ec6118c3c4400d858e018403d86f90afa11b487b80a90f1200347d382111ec11be616380610df205f4366879f1f491be67af8f8b08ce1e220e3c1c70df23d9c3668fac8df30b2403d806308da1e240549038838f3ec43668f6881530b2405440a78b36069c3bf80a71faa071c7d740a7834e029c7d386f91e691dfe0d380a71f523cec37cc17d05e9071e2be85e71632071c52b42f98b363c2477e8f1d1d963c8479185e70afa295c0a48ed682270714337951300120e1c06d84c5296a039405780b102260ef417c46cd81e6084234dcf7108a63dba17cc04d04da0f8432b924702ce05ae016841282270714337951301ce150c25f81130a56169427a4113838a19bca8980e7009a00242a1826d097e03943038112827300bc0168f24822702cc058852b0bc613d42bf844f082500260e2866f2a26039c02680db098a52d425f84d70a86039405780b10a5a0f941ed8657074205ac00481390d360ef4197811282730efc76981a71d864a9c0ee81390d921b3435686f90f761dfc7608ec905f23b323bfc1710efd1eee7748edf05f23bba3bfc9a7131e047402091968013544c07281c507b602bc05891bf001108460d3814902fa00ec8ac81dc801301ec026951301ce036c072866f038a150c72f84bf098a05ac1f283a30742195c1ed94b500ca0844078800d0d363c9c3dd820b040a00243bf80f51f310026004807b13493c9e74890b69e4b0cc41fb47bb809a01943dd49a5834e03cc07c8f411e8e3d3479e8467053203623ddc52b2a2a13d234dc0e501ce02bc05880ab009a019429583bd09ea0fd4a44946526fe1a6a108c04d2a26039c06d80e50cde07142a184bf098a05ac1f2865707b602bc05880ab00ca46941fa8211077a519408987bb0d37181c8ff4211aa26039c06d80e5038a19bc25f84c5009a150c72f816b234a01ec1f283a30cae0f6ca5a80af016202ac03285270d364404105821103f20ef49bf89a51f6a3e647df8fc71f823eac0d2846327911dfe79a8f311e563c9479d8f2708c6467c0d2877e934b01ec0d389a51ee63df47bd8f831eca467c231877f8afa1dfa34dc3f500f60ef4a3281130f765224128869b00be069c4d28f731ed63df47bd8f83052a118c06c469b80f61a6c79a8f311e563c947948f3b00c6118c0d2829501b11a6e0be803b1f6a3ecc34d8faaaa2b16d430d855b02263a428d2c1c50cde150c85bc4f50a553bd654e84f9153505ae0e2866f07ca0e8ca5a80af0162)))) (q (q (q (ReplayFast.packedGroup 6 0x188c3138de49f4f4fec2f54fa5874e08c41b94f99891e36d27cbcafd0a0236d27cac02d003a04a27c8c08908f64af27c7cb1f0232310a7bec6530cae0f7274dcfc11efa052c74d4f898a0e37fa7c1cddf0a1a38127bbce0728023862583c1b1160d3dce50a84f7142d3dc61d281a09edf19bc1d292629ed70f7433784d89ed30b2417a4f6786120f72292c5470a491e7e2de82d90f3e16ca794c2cb1e513d962e493509ec70ea49254f6181ae452a7afd0c5231a0a141f1c3e302b93d6618e8f4d82664b5a7a5c3a90c2e185409284c706a6101ca64492f8b82121c15c85c9125d3d2631b84d8847b08f4093835281c3038404c4f458c36184c1bc4f418b8e08d42bf4f3d85c64b0a79ac0d71e690f861d283e08bef0b5c2fb83129e770e84a804f3980a6522279bc5e308fa16e279ac2c90d450aee231843105753cce373929c9e63170416046b581da1ad2795c47b09d611422c6c58d0b2a187a2c5c58b296d1ad616b9184883f007403b424b8862107a086c63f09b10046085810c801f003c008813b0d6a092a1fbc3f725453ca603f920e9e4f0a4c3b64f25a4d2539a790c3ab012a0682784c30f0c0e039c13d4ef389f636da777cb1709f6384276fcef1269a3b7a3f5d16b0331076e0ed87ea9dd30dfc13d4ee5a196329a76fc5470b093a567de8e949dbb035c9174ea98bb24d4a32dc0e7243911d632d847509ae4fbc7544e8f8b7a525c2ee85fe963311d49f785288cb7135c2de8b191d1e19942fe85d90b92141429084b5098e196c757cd9309fa35c232dc1151d1a196c3d886fd1d5e359c2808ad7024a3b1e5fb919919913abe08a84ff09fa2b440928bf12332330a746c62d27cd2c662de86650bfa176c8d586071cf22c6474681bd26753a3626b85211d5e39e42de86650bfa176c8d5860716324afc74785051d1a16ac27384c51d5202bc0e08ec71daf392c764ca1309fa285a763c4c50b7a49ec172864d07aa187c19f9339060e48ac0cc8ec91d8e4ba4766cc670a022a62764cd252a122b8463b8c01144204648584ec7a6ce3472757c5bd0cca3b0c3034e8f8cca16f43038eaf1d1e3b0e07295129d1f39e42de86650bfa181c2ec92991d1e2c6476184351d4a0c3c8764ec39cf216f433285fd16323b0c87690a69d8719942de93449d5f19942de85fd0bb24a647478eaf1d8242bc2198eb49d8310d42188ea69d5f19942de86070bfa176494c8e8f04de424c21890849d1f39e42de86650bfa176c8d5860716323a3c99d4ea989ae14a2747c1c321453a3625f84f49d1708bc49e4e7989ae4efa73bc25904f139d6044808723ed255e86591092189247e041808725b5246e79f8957123e13dc48d495789f213f44ab4e73875204944354e6fa626446a735c65525a5399618385fe9cc7170449b4e618c2e186c2cb4e59a02e05347dd4e5782963de272ac63502664b520fbcee503ed394625f861e9287185c4a14e4f802e02ac03b4e4d8c7609648fc4e47816e02d41dc4841817202dc044808710813916014801708252c6626b8a57817202d42944a338746490a0a3c387028d269690485b6933700bc01683308fd3096418385c504ea011c160865510211f362e2927a838f13d40e384ee8f832f3c670919718951efe27e850115651e56043808923f91e4e06f91668eff509c1e146cd8c5a04cc1e0827f0e411b1ea7a83c28d8b038c025420183f6080419b46bb8c1a0cda356c0e108e2128234ed1570abd117622e8b0e8d370b1c125449588c61252348c547268d146e07482c089a7275c10f8a5286cf0d9c2fe44d181be068224bca3328be29321c0c63b0701121e2e084698aa616d222ac1b12385114e86283c104fa4c92223c6fd080e4492222c40729ad106e1bc837d037e51bc0a043ef89ea1fa427743cf8036479a1b3c4832981065e241847b2471032e31684d10cbd0026004852d01960d9c0d48196801314b40be803b019601ec00487c113360f3c1b381a91fb10d9e3d6836687db03cc0d393aa879f14b426b83cf134e1b2c0ec81a90f590f3e26b89a7219a1eb43d281a90a2a1c949f083c086cf05f426b89a6801305f408a8995133a00244bf419789f2065a0efc5532945076e1b381db03bd00f6280803c820f040c08384f086e70e1490b43698bb248e21b3c17d03bd0be603f807d1fe90016236800485ab032403942c388e610b2140c387299509fe384875306be07e630784d283ef3b1c7ac81731e89077e77981711dc1076e0bb8fe083af05f40bb8fe882d34abc2f74167898a00220adc02b025104fe27c8a6e81e315342df80f0820b0414094411d8bc20a342da40f1a92e472a049c3a50339022e966828e8013056c04980cb0012060401d852d077e1b340eb80f10a6a397c0458f19022604740d281db0d8e1aec34b879529f1047673883651ce5022e065808b038a0efc2968e651cc2392c231811d034a397472a83c9010a03bc72c813f1cc6114c211869d0e36125424b803f0bce43b4735413f88f60fba08ec03b0196076c36386bb0d2e02442298e6308f63f7426d84eb1fb63952078c4bf02b6024c06580090302022ca5a803b0a5a0efc36681d7038a19bc2a180f11cce392c0d481db0d8e1aec34b808f023a395409f8e5d037648c209fc29108e20f3c72c82951cba395c8c883670efd0476733815529f24b0416a40f18cde) (ReplayFast.packedGroup 6 0x1a4035859b0b920eda44bd4ab21891f961d582b88f871f9428087c2901f203c2808896aa3719aca715445a88a045401f88f529e622d2a8cc1250752545e263861d069d545610b934912013a5603380651d29511603380651c964f121ddd445077554062a985a0a513151c20e855f2512212a1ddc0bd01760eec83d54e38b8a533244dc6270c52226a760c3f11d6a538c85a408b8b6616e416e808a87e30fc47608eaca993140455a4f5b89fa330a77bc31d06322f0a2a8d0ef05b105de09987a882e71544101856e82e305c40bb81731eb505c676581711ded413657e8af30a222c3a610c0852099304e60994c9184153e655f81591a353b9e03d80811dcd43ce03e90f289cf139c23d8400a683189c9a054f5a192131a81bc4bd097600c2808d037206215f480854ed8a9a4e0c8ff54cb89fa140422e54b99b42368c5fe9215199d21e60ff82cb050901c643c94b900e148ce29b9149816602bc2944e578b82156c14585b49617395c74942b5856a0682395cb0b15d613fc6e1424b84961cac9194e6d810e39b2064c0d300ba0b242369148800b032400244a3815e128aa64cc350a223052a60c50b0a0e35faa5ecf510c8152de6b4850115b1528e2ac844f0b7551be226851d09e501c601a80d1029e01c2252c0ed09493c0603f807b1e014a5e1c29296a8bf187425b84b9283e3d8a58ad313262120ce30b861b0b3118c610b919287c70eac1f1863128be131a318c3ab15da0e9c5488abb15f604548cc86fb09f251bc58243e387562bb427c83a707560e8c58289a715222aec18c8acd15f651bc37d871d23320cdc3188aa712de1c1c38983e28c630eac5768b05096a2b7c3b394a3162a2c6c31d861f0c620cbc0e3463187562bb458284b515be1d9ca518b1516360964417883307ea51d400c8630962b3a4481d8b14a94715342a98b151d222c6a318c3ab160a12d41fa83a715222aec18c86fb066e085c3b38adf15da20bc419863108222c547488b1b0c764e62748c5471db118c61d583a728ca18c474854738516156ca5e546fa306433ca7381550fda2c8c282946b8c5a197aa2fcaed096a4cde27c8b048c630a2c10a4581883a18c432a86570ece1dbc3a4873d0b024cdc85e5113a2260f0a388c7112319509e27f9426a80f13eca03542789ee13f4571540789f22b929f3caad023227b27bad0df0b65142618e90cb255a4b643cd87a5029206a407994cf0e261c9435990c5231a0f04364807f058a05c47ba80d70d5214240ec53c988fa11429d5c083056d34a613e8486958b34a456284f9158134a627d85011a514e9655584fb19694e0e2f09238a6ff08ac1198030a49f07349274ebb82323aea9b3c5050f593b7e3128ede8f7f1efc66c84ff155d3e3e7c78a5c961713f42808b0aa6a707441e1534da19e4b127d1cf5d29ba3e8a75dc1cd1d75469e8c691a722354d2e0c9825b05c24d421b1c36307690f8ea7383c1078606941f1534782e20f0a9a2c1bb2469133e2558511099d4d0631486231919453e645863519593e6604585ba9e7b124c7cc46ab9c06102c6da40eb81d63cf2340c1d5222d17de0d686aa861319b4340424b88c6092a11ec3a70479082607685f6823b155c08e400d8412003216ac309229d00ce01982d4a4ff11c493f487982e253e22fdc63f10f10da62df85fa837316f41b440a780f6029a0b6c1b902d94ade01492b6a6770cbca3753258b7a51aa233c5bd24f5036623380d8a613189c9a551038c5a440a43cc62310f14b9e196937ea5c335cc6c4850d1b013ba67748278a23f015488f52db80a60fd420952a983764aa2470c61511c14b36309861b1fb51556091811f0aa9445e1e1911722414306a0390c0a5870ed483d52c18b8a436a95fc70906b94af61d2830b03ce0f92958c6e1072d4abe09992a2a54f18dc2bf825f231d4a8e18e94ec8f9b0eac3e6529d863a25ba3ecc62d07821f6432f47d18fa2190293ad2b10c8549a608a9408a4c707341e152538886117a925c6370a9615fc9d293988263172c31591f6825b04c409691629e7b11dc79e52478eda4312921c1cd24a516062a38580a42f171c1d1830326113d9e1d1866d1ecd483e3128229080e3bc43cd94d70f31481610f88249cb33964749403d8dae1a5c01e91d2a3ff16e42d991f985ba178a8fbc8a30bd114962e5852486cf0d9c30346e180fe1b828f3c0e903e9475e4cd921aa39709041728272a37f135c807cb7109fa2db27d5d34125193a1e8078fab029a3a1a8d2c2df04b5467e1da81331f7546469c18a68a30b135c5b851678a0a1fb2889d11306b93d4e2df8f52a2b30c7436e43e3866a0e6407a91f107320f8c94e433b843e0cea35dc21f0ed21bf435d8560a2af1514304883b0b691ebe89087ad0f4a14bc3d75155843e511a180c3010cda0f82888d1d523ed083612c85910b160834198510986160f922fac1a703b117c62fa85f10cb139963328e64a1ef0c648aa50b780d651ca858d21b084d037606e809ea07333240ea8cae9feb0674027819a9fd30154028819e9fc31704973468187461a0235bc11902a21adc8864fdba43610aa7ecd33919413f1e33592809f7b16f42e083129f73147ca3b46f18de2158219dc7690dfa0cec2b04fb1a66244449324faf8cda171418486069f5b17749024f4f839a3d3a7d4c3ab0335158e44f85629bcb)) (q (ReplayFast.packedGroup 6 0x432c956879b0f321e947ef81a90e261c14392846f218a0d741e080d71e5148d669490c4a4634c0c6c152118c8644843148c76a16731dc63a911718ad31ae63b8c7518d642cc634520f8bbe178406352078bbe3fac23c9238a3ab0d3491c46b7839a1ada8e4c16b0009471e2808d6ea38314046b1517389fe2fda568c0db15a145c62a3920ea23f265c2808a129ea32ef459d8c49223e087c7a8511f98ea43346345111a4224a72876c1cd12452b4656a84f915a1435e0088376a19313fc6c8505995b213fc6c5504b89ae40f681e850109fe359a81ecad709fa2b4281bcaad060b140466142fb85f60c1406350359ade140456f4abf957e140468b4021a11a3c3c84a90931f8a008484241ef8166030c0f7501183d613627d6c06b0b753e4600d828e8047008c0cf4f6d8e1e024a356c6ad12cd3d966b78f6389f2361a6b6cd8509f235b27aecc6d09fa319a7adcf5b19913ce626b8e6c9d9f345c27e8d1c9d87075482c929c9d671e8c1be4d8f9ada13f46c740998132363274acd6f09fa3642743cbf709fa2fc2736d3f71b1524ae4958bfe8497332c6cc8d971a3e31bc1258bf881cb09dc07282729ccb09dc761827281cb039403b4d659e32543a610c125252d266e4cd90b092934d245fd492b843e2de2488d0c3008e068215ac0c1056924360dd93b89213362c27b8d828fe30c2c3f848fd81be027a002c00529e923d60028e6c91df001461048ad800a40da453c005223d226e002945e912b00149bf4555800a1552075c00501d5221e00292a886cf00141b3486f800a471a42ec005222120be0028f909033001492a4301800a0c02407c0051f59200e00291728ffb001479c43f7800a0fda3fbc00529f91ad600286b48feb0014a3a47f1800a4722078c00501e102a600280a88fbf00148b847c5800a52223e1c00529011ef600294688f470014a32478f800a507a3b9c0051d9d1cbe00292b68de300149264687800a4902252c00521d9031e00280c68063001401843e9800a43221ddc4f91b010d663b98770869b43bc2d0432187524a0218fd23109e50ad600280c30df24952125c629063244dc3be8683255a04540aa82ef038a3ea45b941d7a6722cea0e5d3391891060613e85b482a7171473240db8a0213ec6b240bf88223db426340a1814224ec02784c6817b525c06f83128177001481b90d7006102b6035861e813313f46b5406b800a4752034c0052851019e49193f127c9019613e8f6480b7170432c403f87562d22011d2f103410086265824a803f4b74320401180220502002d3bf09ae001200ac66907420d3430b8650800b0eec00283a5015a007c33781eb0cb200540108125056a0d52010c0150776001400f81eb259200fca22886e802b0eec1c6903d007e0e1c44a8317259218a44888005074a007c337865903d60054010401f800a4b241dd83a51222005400f838d07a60e1c1ea803f207a22543148317004344dc08a82b10341007e964891107760c34172801f0fee1f7c97f85ef0f0a1e748908802803f00fc48880bf07760c3425288fd121200841e6801f23810086964800500d2019c0328377112a18a47dd904b1d262c2c1ac814b024a44dc81e401f892223ba002c02100b6019c04c80690776244400a801f000a04a49e292ef079a0ddc44d830d00d6229a010c3bb000a026400a801f0252019448880690606008430c84c7001a09da010c05b00ce026403483bb1222005400f800502524f1497783cd06ee226c18182e5017e02f40118021017612d414792ab0b9249d205dc00501320eec4888015003e04a49e292ef0e5e0f4204cc7c300b60eec1c3889b007e001444a806b807e2064a61903c80b7005400f8005025202b448883bb060602643fe885d105e221c08c81531d95001648883bb071a0e84002835500d201ac9358943017648d410b8eb300b60f3483d405b92220eec18182e525de036c3e287f10fea151c37881d703023d72002c3bb071a244418680bf017a016c90385e32132016c1dd806900ce4bac1c68911079a481c00a80ad12220eec1818099061a243403281cb007e4b7c78780051d3d072e034806700ca3a1a002c2cf0009016e00a83bb071a02b448883030132019c02d87fd10ba20bc4a488ad02663b4c0a9c08d1255016e44d86450f321e8c3828687101e016c3e1415187d21e3a02dc03f022a0eec1c6815100b620620a8c03f038a4c040a8405b807e045402d92df098a1ef447a8e9512de04cc1f48321063e05440a981cb2549244648883bb00d2019413a8279042e0e1ca574e498cda49e2488c3bb00d201941c682788dab19bc1d286d4921b1ff43fb880323de1fd2482ce7906a504be09792d89203053480848d78b8216d245ac3bd1ef90eee1dd803f11ae4f1445a838507222254486890125ee40d2480c3bb007e22d41c8890d295624141d4890112224efc724866b0c321874469951529a1244601f94ab120a22d41dd803f070a22541c8890d21961e6486789092622244273cc61d098d24061dd803f072224341c2889521961e6c3b486171ec6085c11c928d120139261d484d9024a131c7249270916b52ac01f8905207a39e401f890d0c4a19143cc879b0dfa1da445a91930632085c49e8625007e24042a3874d24ae4492a55d4ab1cf24b22a8fc2311ec552ae01f94ab1221547611c893ca957) (ReplayFast.packedGroup 6 0x4ee618186d49db7171c76d537f847608bc0185353847624f28d8c3af06ed1ede05891b08eab1d543db865ea607152c2089108a6030ea49384db989f614046dc4faf8a022a022edc5db1fb93d9e0dd91ba879319b41e49387076d03aea698faf01d63d9a724c30d1c914bfe546850118154bc689087a50e4a1e6c389944729420f02977cb110a023722975c4fd19b54b7e27e8a2aa5bb13f46d652d5803245aa964c5bd0c0d4ade0f083a502c24aae7fa916b01254aa60f083dea54b19b47be85fe8427084c2db528b893e1e5c07683da87df12d41f7410182020df292bcb17176202346e7525587620f7a918c4b50c3d484632b94baa3d730448eec4fd186944261f487f4a09b0464826472f8cae526a1b2c01d0e5d04061938365028204041a750c98f4a44827a5c1271e9542ce29481bd09e93aa631d82591d51285625a8a14a07311cc85850118dee0bda7efc51d018d3d46288913a87070e0c5634f4b824200c2797caff09f22b9a766cc3d14aa53146864ec7a3d6464a739c15529d1360627c8dce9aeb147422684ee9adb154c3fa4d6389fa372a50ad35923b924ae080837c8e1b14341ad46ad83da44221f6c09708250c16534850116d908460a483ec81b7036c0958c75025e084456f90c919a20c746d2862f1b320c2450f8b791afa04cc1828bff25aa4cca182c3a11f8d08466b1812f82563a540958da5025e2b7c1088cd0825f036c0958da51b3231d40978bff0cd6287c960892b02ee35f2097c12b1b4a33440978adf042313ec1088d86825f04ac6918cd1076a1c34356412b825e35b409591210f361e643898d75060a46341258159142a3d646b94305860a35d655689971eb22b4a095cd6d01b604ac0978ae11ce6334c570831d144235fc4b787070dfa1c4c448918d180205540ac8d890fda14e4a154d6d825e3b32095c12f1d9a2b5409591210f5a35d43cd87990f4a1c4c1258725231a54440ac8d1b26a63602095cecd22421e6c3cc87131ada092c8c694f922421e6c389918d0f32092c956812b039a056450a4e7389fe364a6c2c71302ea46326baccaf155a4a2c6644d6d995e2ab497b89ec825f04bc6b1d4f101b531ce1d28fc68cf3113c2d9412f98e635b46c2812f0cf234748908fdf0f32142c1258d1a91374b8428585111ae91a06739889a8cf30c740b790cb222e19e496c879b038a052434086fd0e263b1c1cc83a9024a5022097cc731b0a35b40978a011eb23462097c16f025714b418e90cb1fbe0edc33c92d90f3604bc2378f5902561c4c1cc8d6309f221826c2c0db18e635b46578d8513da40e49564d858cd627b486587990e0a3314099947d06422f326b6ccd314420c7496c81331afd19e618e90cb1fbe0edc88b92d90f361e9423787130e4a43141cc83c1058a19e2639c0db18ee31bc62b8c7318da1a044ef4c7398e210847a84c718cd60c82635c133063a31ac4b7421198ea348c48481cd143d036e06d8c751b4a33441088c711b0d092e86791830496446a638c31d143e35f44b7813318d71c1c88387130497141412542118422334256ec1330a22441a484ce6f0e221df628281550fd91c3650f8125096a131c1d48c751f7224446be8145253a04cc3848f2f1cba1c840a783c28d5b33446d28d8718ea084650f8d7d22061c3494e40db8422036c356877d12120c7463592110f5a1e6c2828713231a05543f68add0f5a1414908879b0e2646340aa87ed0dfa0c7463884fb02f20ce45fa4c6b8c522b84600913702322882484c6ad18ee2ef454c91470232277a3becd9b18de2fe43be87ad02aa459c91846ad98922f34314831727ce44da125d4e50fd908460b780db0422092c356890918d61eb4638850517fa1df40aa87ed1ad931c618e862924220edc3d6879b0f32173c28287130e0a43148c6835f06ba05540d680f903fe3612635cc6b12132ef463b9211271645c41db879b167631c42e487131a5247c2356c3a51b3631bc5fc877d228e1eb40aa81150a0a066c3f681eb1211092e6658bcd19a64e2c92b8b48842305bc06d824b24221e6c3cc87130e0a08443568629063a46341cb835f06ba055416581ab01f207fc63987ad0a0a36163f68d848cf3035c33c4d858f5a463426f8bf527163d7a639c6291802349489b9321255a04545bd81c51f511ab6908879b0e2631dc5de90b32716451ca7381c5167604541a6c1551f51084690887990e0a433c66788b718922f346698caf076e18a48d993cd0f5a4c4495686830b9a4f7206dc6ad0422036c1a64ad595c214046b840db98d618a432087ad0f361414389918d02aa137c3f680db15a931ae51092110f321c1494e8d7e95bb2b740ac8d848d5b3b34108c211069a1ab43148125075219043cd8713231a0554808819a8d5b08441a68125075218a4320879b0e2646340aa819b038a4ab469287ad0a0a1fb426f8d1a84230d34639821118ee1eb42828f5d024a52d48a986ad18d5084663b91210f4a1c943cd871318ae04941d490b307820714177819b16760554108951e869b40dc6248ccb199e334c890879b0ed23d2c92a91ef198e333425a85530c3e0c541a6529786064d0c83252758cde07ac1f052578f5a170476d8cc90a1a33121a6d1210f321c1431483b70f5a0d742e4850504820d344b352558f5a1444662524d84fa455a920c76d27993ca618e8623076e))) (q (q (ReplayFast.packedGroup 6 0xe36252852686cb3f748ff434f8d8a4b8200ac01506ca0e3c1a7951886cb00541d0838d09b207ac36a8f6f024a2b1c8da819a802b0e3400a4355a9ba39a2080ca1d1426124450b40699fae10dc7e7401587420054aa2830b01c61ab4a6084d8802b0e84a7583a100d2557403482391c8a0e84034822d0202005413c94e9103e1ef42ac83551216507c1d985b90ca646247be41b5836a0ef21aac559005a0e84193836507ee0dc41ed83dd1efa19bc87a91fe820353a404483f50f79005611c801500d20bf418581010a460e8411694e90f7a0fcc01680db25723e2437c8fac820301a42628f3a80d3207c00a83a106d201a441490fb06aa09ec13b85230c3a0ca406d812705fa0c2c3de825b145a43bc22584a11d8101a600a83a1042e08dc116810104f23e644858f3b064e164c090808900d601a430f83711ed5242e13c95491dd2469433795428b2709e412083690b2600a405580b908561284760890a8b273cec0908327074201a43de806b080a187c2c983711efa16ca7ccc10104f208b411b881f074239dca0f852300d21ef451690ef0896113caaa8ec115a128b62a984050b2a164c7cc4101845a08dc1b4801507420c2c080808921de1ef422584a11d82036c08083a1045a08dc04487bd08960da4877830b09423b0400a825d05fa031c516802d1e760ec495c83772a9613647d091af1c83194c2a14a2daaae036a080c30b05fa09741168237103e00541d081010a4601a43de8559080a28b4a48954c945b156420283a10eea10940638a2d0ca613640f294e50a8528b6a4885b882030e8479d810102424ae4aa58653145a3e8492a8140945b0c9c1be88e10c262104aa684050f79207e1189488802b0e8400a84d7101a21347208389069e085c11b822d093a1854309881f24d6545caa787bd0242557c877844f1d82148444d8a2d25f20f3483c555f880a10b494c90f50176557c44d92f91459557e24e9546aabb13141aa4a2d943a286c50c91791441289e5168a49091e289aaa6d0ef2a99556e0f6920e81d703ac7e65559a1de4aec16c434f8742203430b84c5069d555e12c81009217240c48589130486241a8c5d18b1775550e0f883da8f7b1ef4aa14a2d891a124c516540b9eee3cf4249940aaaab127435684a0a0cb17048325553a1de4e5c2dd55518256287aaa7c66907125014aa44fad894211dc40180b91f591dd625086f90eea11dc2cd554da57616ea79bcf370b690b7616e828eaa9716dc8748f370ab243c22dbc5b50b6e022403554c187420e3c33483e4a5c345f41aa4015871e00522c9c593257503ae15e80eaa21f443c25041f1816203040f8410187420c9c31d837907620c9c31d81009137226c97094c11b25552613c91a507b9551e8498e9f086e4212aa2c04b00ee049c1aa46ad8cde1ab234dc1fb007a1a6a7c4ce9f212610d48464f779f123ddaaa1cf4b069d50063ba85429eef37ac71485111eed3e26a008f891eed46060629180a60b070c91280c507793fd698290909b731044091897e95d336e45744b7f8de23fd209fcb7f0a0204fa5bfca6b09f62dfaa64d4c919b54d1ea739347233155068c98c4caa7f085c8d942b3822a0acaa8fc08701060afa57ec50109f213f457e54a1a9421404a8f4137826e0d7a8b9d173150147068e08ad2aa7b13e44e5553b89f227caa9cc27d21892b965728a96a7274ec49c95537a33651f2a9ac4931b81526e32d84331d3d0b4e169825a8fd7025406341b3828a4a6c8ed80af03661faa77ad49b1de954ce4e7879189fa272a340c6810f21267e4cf84fd133154c64c78501139554be1208e64aa5b49c426c5343842e0ae416081932685057e0a181450216057aa95d25908552b962808c5895c72b945715529883a42328a7c627229d133e31684ce9dcf01f4773412d80be04b2967c0fd259d09fe31a827e90c306b443054c38c52530a078c79501e1549e0a184b9098d549637c8144aa4710242a4855eaa43123c863551f89f63012a8ad085211a10c4849526ba3b6050c195926aaa23428c7528433213d543e378819a8eef18543bb54fd808e0b02a7cc5c9003d288e2808a22a9eb2b3c2808d34a9d308dc02b835483f304cc0fc896e80d30e341d0861d097212dc0345489860609ea049c1eb296a040c0495375a70a4dd295bcbcf1eb23042952c0af256d3cbe329865505713bce79785011de52c866eb850116412b9627b8ae4a1c30edc9b14f839f06142c8704a9ba9122a6a170c30d04f609e41bf82e105be4a92a72c1c307bd534e5c584fd175120662828818a903147c4374301816202bc05981e7077a0c0254dd481153613f454f4dbb8e261c9444b412b8c7e04aa575cdbb15d613e45814dbb8a0213ec6dd4acb9a62140456554bb8a56150aa57c0df077a49d2552cc810a022a92a55cdcf0a022c5aa50ca8309f22a1aa4dc50109f631e2a40c4ff290152268cb935ca903140463d547598fa13e4648546997061404539545fa8be2682975d2eb19f9519664c84fd18f9517e2808a28a88b2a842808c7ca857188c32e54298df61c1487f4f61878206a47b0541f8162095ca16540997ca13f45ef4f458ad23942008cf4500214fde0598312a7e3014402a81a0a7cf152c8c783f327314c0e2079302a5eb4bd49eec5bf24b128ae2808a2aa79b19bc86c53c5915a13ba9dfc23906e5) (ReplayFast.packedGroup 6 0x34cc2808acc80135474004413d8ba2452a066cfb9018d015e55d850119c1010e870936a807b05347e54009871e00f41d48009008e04940d081e900ee01343404009871e00f41d48fad0722002400a804301b6015c09e8231019904f606d83a906a6186c06685c104ea1ccc19f40cd876a50bc9fb94370a7e068202bc6810079010e092803d9f5a002400a833300ae064c023826f04da099c1da8043009a50bc03b90a3208a3c5c8379055143a07ec01e813d2155010e1da90451f0e3c5c8379055213e010c14c80cd03f6089436986990306023a13ad27d085216ca0c9c0151f5a0e44004805703260e3c20380db076a3a947c3942f27ee1cb429f8f17204e05f40a789a3134e08a44d041939f5a0e4406d8009002a064c1da82c32a21064e1da8ea5213e10dc85340579f5a0e44004834906820d1c02b804900ee02ac4ae806b0c7a534202bcfad0722002400a805701b6131407183a11ca65442071c193259a553202bcfad069209d402b804f0f25015e7d6839100120d2413a834706820e3c00a80e30b82247c15f812f05160a5402b895d1e96168c3e283f30b6647fc23b83a0852b170415f828b025e1ccc760895d024e18f487840e381b6038c1d0873301da48b47de40e381c602cc21640e3a4fa0b5c18980c505a2284c2174009871e3eb4004826d04ce038c1d48047024a06841a9886b03c607a4907883281c73eb4004826704da0e3c1c8801501c5095e7c38fcb0292409a071c25701c6185c1948943052a01348ad42958aa64e64014801d0009038e1a98655052a0134379807701c612fc2a1858b0a550a562a98777098d095e024917d06820d1c32d8077098a04bca19895d09824c940598589084e43bc91c865325c1002612b823100120ea419583530c2e00547d68391025e0e3c14a85c1240e1ccc91f833e84af00547d68009071e0ea4195886b052a05bc29683b504ae08dc12f915b0b3617842ef950f0de24a6c3494257802a3eb41c8812f00120e3c1d4832b10d60a541a9895d0c2e0ca48c58257216e02ec29a833f876a4fda12bc55310d6007402993990342095c10586f12aa63faa195c12500110a56340800884a7163c2d941efa82e383a004cfad07de07bc396800904620e9c2e08e63057e0b04144826301da1dd2004c3ef03de1cb41c780091f5a0e4400a83b50a7a094c30e832b067e250c730873304c6082c29a85a5038e0a52129c3ef03de0e3c7d682530a7a00541c88009076a1cb425f8535080208b411b826904be0d142cd873306de169c72280bb0529100600a83530cae10042c842538aa600541a48341024e0484261915b04a6187a0f7c3ef071e00247d68391002a40d41da81ef07de3eb400a83910012241481a458ba34a104a200c5530416162c2da43ef8aa60e3c7d68391002a0ed409784012a220d241a0834707de4374877802f096e1ccc2c4858d0b8216eca488274801300547d68391071e16549a080db0c861e8439d84011c821cb42428407076a14fc2208f87204e3c5c0a7817d001226a2720c015076a521c0f7c61727ee0fcc72f842703de39049035487802a24161da93f70aa60fcc8ad84272aa6006c11e94868803154c4bf84c70c2a12dc9cc825f04ae241432b83a7240e082c2da840124111656262859484a7094c2c8d48904e9094e2a98253041616443e285baa91308242cd45959f5a0d0400a9341068e0d241c880db071e0fbc39985350c8a17043d286f90e4a25f43f6948887df154c00a8ec129a2130487785890b2a0fbc2d985bb04ea194c2e082d1062643aca5d4e5d829e3972aa2caa70a02320a97ece0125fa297aa44c13f15d64ebc56252fd826632b2729d43325fa12821c7cfad072213621aac38f06aa394a8c5c3a92316014c01152bba5760b0c2fe4feda4fa3fb40179488aa33012c1359518aa87487416955198936181a1a8c351098e08b411b93c68b47156c2d15517a92e0c4a73cd29b02261fb21a8ce7906a14e0e2a99383076616e2a22d3410c823bcca2294c9295653a61258798a9cb486ca4cd3c7098d486e209816b0f8a1564a4c45a380d6168c04385b6a1e3486c87893f2a9bb3afc45684f0869f55141a7865b2975462e195802322ee45ac057870e852b0a548c590a88d273a948138fcb0d263e1a97ec0c525f9389671284fd1ba14c968519325214d530678b90a708b2427aa4cd1ff018a3daa50ec0b10166178a2d1c06b0b5a168c05b8a1ca91315648d742d785ae0c4aa0fc3f90f3d4afe1308f888a4f18bc32e92bf0f65148e2938522880b113c20253f79d4a429c21a90a285a709ec1698276937726ec4de89b922f227029e3c61910820fa214ad06320de0a5478b53258862427a970c5431e7614aa935c7332a29495606293f69fdb10bc7f6927d018a084a8dac1df03721764a4c51af8b7a4c942d9479f8f8a4c943cf51a5805a3cea8c4cd55091e34b287dc0c1015e0c4a7d6c01525853e8e21694872a993e8622783ee9f3337642808b229f074ae4aa54f6b851e3cda79dc44f038d39a657684fb1b792c2e23c85ba945b269c2808a2e943b15642db90f10bc5284e2ac85ba92174f1c278481fa44a0f6a3ddcdd10a022c6a2c9ce9f204205347e245279f0638542838dfa8a473e0c71344a580ee112e8a183da87ef2c2c7dd43a1898a3b021c7cfa3029e1eea034c0691cd1)) (q (ReplayFast.packedGroup 6 0x5282430c5d90b7a49da42ec4b52349210657e8ae28f3f16fc3cf483389ee501a0fcc63503f10836004820c8fa3017c96740bb9d7e02ea3dec1ab21e51e7e06294ec8eef1da43cf86bb0eed1e7e6088c411d2230023c9c3cf06611dde5da877716f51e3e2de85fe8eef3a445c540cd905a35d406640079276001c06e9151013e25fc2ab4775a2421e843428bab17062dcc3af8bad18e651a23afc5cb12a1089623782248eb7227c8fd47318d761cb62808a928d2729842808b288b17162c2c446819e7e12d43fa467988de457a30bc7c52789177e8e781988a3b147422689668bb7052c7cf45a79806140454245a58822103c3d18e508b2b2a34a738ab68b231314a36458f8a9a16fc2dc85db26a1163600c81230045162ea458093a5aa024a2c4c1eb074a4aaa2acd3e727ad155e33794ba8a573c24a33409383d6024c7b644fb83821fb2261cbbf09fa2f0a259d42327290e861d08c34880b13f459444019822548460043fb896a4a9426394b5245602c4a5743efa9f216821ecd14324550e861258bd28723123c9de8bf6870b3274680824b1c510de624983739b26123c6e3436f89060b621a7c2cb0f4d0d2e55c850119bd0d2604a8097241e0b5a19fcb4b0657140453242d1a6a20b6414780c51fb90a5631387d084874714398887883a3154c8ea41bf9fd245da097ccb109fa32da02bc1d10e21002600480570c760c9c097825906f24cfc0df8b090836489c8fa8557004a00648e44237a95a3692116d08d210a526ca8a4057825e015c6108fac842b49cc8f0819c83f70b8c19541939b9a13f47104127891e54d2090c6130c2a07ec195405780ae04bc11b8121024e3cfc7d682950429015e0978fad00ae08dc11685bd2672064c1a5927126d5064e0978fad06e619547d2822d267216f47f68237024e005409082d100d6064c3cf84d904860cfc56892c904ca3b02121c34904ee45f403b852b211108b611b8127002a04bc7d6812105a201ac7d2951d064e0dbc1168fa3278e187c31c83910ca613640978fad0c720d2c10b8fa5024e048402b8015069e0e8412083751482164c1c28da11b3236941218d9c874309e487d91a927810e461a88f6b0162525ca16436f9f5a3e941b9865701ca0d4612882551ed508de0978fad1f4a5474896926d0cae08b411b835106de486a1a9c35300610e3e30c855926190e1629f875b07410d1e7348501266d08e600d825a80af015c7d280088203289c080405780ae00249df865721ca015c11c8009070a13149364057825e015c1a38ea91f590d1e1a3822d046e015c2de863f06de52641a5952c86df104c0b5941e86a722b42024347801204bc9368057002a049c0908347067e0d2632d8276867f16f410585b70cb60cfa10ad26d0242049c035832707b2005425a91a51e96094410a828d06910d1e004812f24da049c0c9834686930cac9e08377038248dc3f64347801204bc9368121024e0054168806b00ae0c9c1ec8031235e3e841fa83fb2a2a2b421a0c25506550cfe104827a865749cca5984f0865300c4227885c85af16dc043806b0cf200c2168c0b51c8e21040a094be852b08b44568f3b0f1d07ee17182db0b69015e0048327025e015c31d82590aa6106a02bc12f001207ec00a8295042e2b1c56285fb0c821e6486787a10d0a1e6c3b4805705a23bba02bc567251a2bac09f805715d10b46168931116263d3c52842d19622293c9218df0852b12d479f81fb046e08b4004812f158e46943de8f4b0cae5392118c4071c7d07ee00483730cae04bc9368121024e2b1c00a81fb0bf619043d0868515d62b1409f93e50b9216dc10580e483f700241b9812f24da048432b81270b4621045638fa11e96064e12880e482eb189c3128df082af120c8ff412f870a002202bc457218d0026a8e812f00120e3c3358057064207ea02bc38f001231c47d68391025e55140c981751f5a04bc004838f072216f402b815715da13e45828c6b15f5055e18e862f0a5a07341e187111cde1dfc38f87210e3a41ac0ab815908de1da43898709219e431494e827d0a32455c3af8df30abe45641f584b283270e3c0048c711f5a0e44516812f80120e3c33594e300120e3c2de930102ea46d4097819313d632ac554924f1de1064e1188193052a4bdc53c8b1d1de24d243cd8dbb0f490a5697b8b16832726a40c98a5a846327fc97b8abc825f00241c791b50b7a4c040ba8fad025e08c414a9117039a2a8c11484071f8e0d1c4bf8ef4852b05e45504231932214044f0412f802a3eb41c88009071e05d42de9301236a04bc9e1852d063a08c49798f59231a4bdc57a8f291de2151c3cd83b70f5a4564a3f846f01fe2182118c2311346266477884f90f32092c4ce42319456064e778879b1b0a4ab20bdc2e5270d04be09789db152a05e60e69116825f05e40bd92ad039a2adc778879b0ed22abc748812e82f74bdc55a4179932614044f74175871e00242de930102ea00547d68391032505d61c78009002a16f498094f500120e3ca8d8009071e00542de930115ca00547d68009071e16f498091b504620a547ac8ac3002a3eb4004838f0b7a46d4118930125e646341da817502f205ec7e383471eaa03747654295932a277450684fb1de253a45034231a60232e465d8229080e49c49d2834712fd089607c886083f73eb41c88f988327) (ReplayFast.packedGroup 6 0x191c3d086850f361c4c37e91712326374c10b90d1125d04e627e82b505c605a415991dd0c8e1e6c37e855d1a0a45c48c991991c4e085c08a93791e9225fc09c83ed20c905a617185c1074218fc14891210f361e843428169067613f437e855d025620a424984f70bd2172425982f519ba335c91c87c107f64432259c5c118fe312c63c9239288e46641fdc217022a419496d897e874344840b48799219e13f41c2d19518050cee4ae82e305220cec6068c8119be0bd689087990e0a1e6c38982f4867713f40b4c2b522421e64382879b0e260b8c148833b02d231ec17a8cd882d3257415a82e302d20e1217ad171248247c20b4d1210f421a143cd87270ed2188c1df82b302de15742e0812b08163b642478951256615140b485c90b9e0bd492985b2870b44843cc8dc3070a4eb219dc2b512ba0b8c1488c31178644843cc87050f361c4c3118bd3063a1efa171c2b505c60cec9dd932129a50cee19d8c3485c70ad4171937d264212ca171c2e307f64c84890879909fa0e821fdd1210f32130c27e883287432d2c1258b3c85c744843cc82e326422d3c1258b3e85c744843cc83a109850ad6a1e82b3105a19bc4ae82e306160bf42c482b5018e147404942b5837a0ad2066c4b50199024e2c480930e1d0b8e159882d12ba49d44c681c3077a02c416d82e30b12162c27583fb2946058c2dd81230ab600c24c6d181105a19bc8a982b5221d2576a7882b292873bf42be8f1c920b428c2be905490d7151c98447bfa18a47bc3b6835c8567157400482b28e5b4a349a6876685671654159872d17be2efc54187bf25591cb69ae82b3177e18a409f82172566101c09f943d29424d64396897e856704fc10b91b30a020acc5494809898e1dd602a872da3ca04a235fc3cf24311656a9f813e856704fc10b91210f361da42b3840b23662a0209fc009027e24f4a55813f127a16541598d2d18122b9c890844529911656004813f127a52ac49e813f0a022bd431385950c8519d6108835e8b2b1e64867879b0e262a2c57a8ab529ce3d4489d815522ce2bfa222c79b0f4a1bf43898725268d05e613e8774827f002409f817918222bbc6718319088a189c6d94445a26e04645184179856604fc222867522421e94392879b0e261bf42ca934702f227ba33acbdf1962451c08c8a02888b44843cc90cf0f361da43118a830cea17045578693088a157a33ac6bf150516567a789ca827f002409f432b82321f2209fc32b027e165433a872c8eeb1724243472d8b2a45c428085c10eea191c3cd87990ed2433c2af86090d262c7431d82590fd2074459085c9003e2b52349d24d242919d6280840708162b444bf811529e62b4a2cac5010b821dd455e91210f421a142ca8229156e18ec12c87e9155a074448f8ab88b2b102c556432b827e21ac14889050a0252844058809152612d489091170f361e843d287ad076e1c4c34287250a0a11bc0d485c9078213c406b82c901b205548a5939b0b2a34a41cd413f8eea24f434991b326420cac8b884fd0a0204fc53886750a3a217431d855304b2109c2ce469390d60acc1d6872d0c4614049ae8693279e3f1c54749058a0229f2435c2b30eea21ac48285c10a0229fc8b88ac90c760964a7a91210f421fa455f81d10d0a2b2c48fc5c912a124162808aaa90d70acc2808a7f2642299a420d4d522e2491a419c24b179d20a689087a10d0a1d8c2a38229273610c442548118446035c10847bf839a272a3bbc5bd10211dd615987318c7e00241ca92c28d5b25fc678430580124d72159c305127a0acc9b2433ba6422ea2159c30526c61ab418283bf22421e6c38994cb05660e8c18185c10f7e434415c42b390661da419d84ff10820acc535433b8ed22e046da82b386760acc8fd46bfa64229aa356c009060a4d722d3c547271d0fbe2478ed9067f18ec12c85c9228210e2182c7310d5a0c1419f8731105224f42d3863b04b24d6c779945f295652dca64885d0a3a188ca628553084e2c4c1f78ae68b4f24f43988387060a001c8218f0f24ae1dd414b829920da5244105801b01c90c1639886ad067e1cc41c388290b4e0c1435f93211716140453c46bf8e6220a435f886a860b17ec821821f0c861e6c3bb830512ba2e1c5c28b7d0a8e1dce2e593088b4f1cc4414833f0b4e528435fc85d0aa64b2a2d3c007070e4f2c3cd87a10ed21ddc34285a705ca4bfc48293df18191ab61c3830304f61afc832433f927a1cc441486ad070e0c3419f935b128617ec0038ef328be4bbca5b94c9298a29cc57a841d0a3a10b448f903e867f1dcc398882912861ab42fd833f0eee496a19fd38b060a25745c29171067d2576890879b0ed24e2c2808e9114e91dce3988829070e0c343568943000e1dcc2d3d1210f361da443585a70d25250e18682808b4f169c97f82292692101c4bf8f95085624145f8841d123f3c2c14c9066920b14047488a808ee730445498b35011a3c3a356c3870cde0af416a83a314663f3435683b10ee6203c24c9046913f0024a504731927a5114398943d127a4c849a089050c861e6c3b486fd123e227c095491f93622cf44488a6a913f140476c898d14c6227c5364905968a29e4a6189c08e6350f400485a70d2624f4095873113964adc5df47319fca190c3cd87690a021cc476c898f14f6227e3068f4c90d744843cd813f0d76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195424e82511aca05441fe897f1f1205ac1a080a704f603342408894814f19546b28151096a3b5ca2991e71fa251da02ec49d000e017426280a680bb127406f83fd00b9037e24e80df14ea034a0a8c49d0a42003474d92ed11363ddc535837881a707cc24e8521001a034c44d8e9d1efe053c80f40ef84ca0984a7e40df83e61484810889b1d3a3dfc0a78f7281a714840f99019261654240698c13092e281482640d39fea3a72049c25909b218e412880070ca21954049804701a600dc8be8123023e13140ce8077015e02cc216806b0e1d034e26c863901a63e5487c80490f460dec8f4807681a7136431c849d01a625fc26385210c3a3f6ca8a889b2129034e26c86390ca2194c026816b082601dc3e283f9016647fa049c25909b218e4328865504aa094404980d30f7e048c08f84c5098209ec87d90eb062602cc06f842d033a01ac90080ac81a718e432886550b1a1342049c49d01263e549b980a7aa8e40f2049c25909b218e4328865304a2024c26386191455024e24e942f00bb3e2481e40378caa52740cf81b12a1900ce5d384fd170d0036290849d0202125c8484007870e003400c8a71000e19bc2e18eb7061a546413c400794e2006476d92f5127a001c02580b1143a0ecc9a84007870e003400c8a711db64bd449e905304760d5c13c8e9f2572417c8e291650d1a024c0038f0f006600dc3e189a1045900de2b5816707a24082006c019001a098449e400d80320e241c384d91db6024c1c380190712096426c8edb0416003412a893d04ba079401b846114f2031c2e192710936484201bce9f00ba417c1df835703ca41b48fa897d01a60b147e2900103561ef401b91450b2501d62df8a12801b0e1c00c825100ea00341b5837104f608ec7a2800480eb097449e400d870e00645388edb04b252a433782511efa0f6c13d823b000a1e8c7a2800d0a7e0dd493c8a2680ab41448209097211605448414037a0da029c411914d1e1d008626989be803b4c848f54019870e29cc1d8802104b2015401b830b00ee006400e814129b64b2a01bc05514e60e1c0108a71006e09641d880ef267e23841c386d5285a01d407384fb234a1e8a077c66f070e4a1c31d83ed0282006411f828080ab29cc1c380210c760fb4538866f006e4a1c880825907620ebc1c480550616268a02ac3870cde4a1c31d83ed04b20f9436a8271042e08fc758801900aa0504a708e4b03b6269c4c989a9288e263a01bc02104b229cc538838703da0f34a16402194e60ec4538866f070e0d5c010928701de011c01b830b04d601dc8108f0f00360064024910102823e0414b923b1f8900de0778037070e19bc1d883af12160f940ee838d01ce48420eec047285a414c13980b3143a0a9c216909920be208ca7d876c81df00dc1d8838706ae09e43f8846120a609dc74f902100c24ae4068905f00fe471416586d90d46069c0d28fc51e32400201bc3870cde4a1c1d883af077e3d0c1058037008e0994130890b01de3c241c640ef9e1e408482f8a7920da3f1482182c500be069c3c44037870e3d0c29680ef077e09748108e9f1f8a164c82180d1006e069c0ee40ef870e19bc943820b1e8609441d883af12161b5414c838d0936001c077429984f6164c10b8eb1104626ea010ca7114e607b41c383cd285a29cc53881ed14fa011c3628077009a00742158f43079a0e1c29c853f20da410c7878299004129f65398f4306e20dac1e68a7107120e1c29c853f1fb609ec84a8f891f8a423410b84cb17e635dc8d98d7c94f700ac00c823e94f3118421685e3211a11b484c4a75a85e551a539c38720f529c61c484d894db11fc2a14a6b9eee123ca0541ff83fe0b2c3704a67822a3c820b8c1711fce05c49688f46893306c48f3438d818e12641c6908894cb18e4333865087fb4a6493e842b07fa13ba531c6670f0d298639c8784946716fc9e64a2b9ed60d44a4b8278944f0d448d88f6a9427153479b45ad8b5a16bca384a0d8f463d12503cbe703aa27421f9c6390ca2194c75e857f0a9609648c7933b07e64dfa1a0c61906a652fc1a094da93c318e41f6841b047e48649aa458d8c7228541f6823f1d6216322d2c6390b4926c6a4b8f8289031704227815705e90f763dc9194842712041d283e507ba079c1d782129347154c90780c7161616824d0cf950855266699d8030842716f4063880f262a084a485c6530cae0f922f0d4350cbd0cb6196890a8aaf51449e044fb83da155a240c3a507624aa2066c12326b225fc026827a812719bc36a8f6f257a0bf41d880cd0125106e31c86190c3a106a1a9cf1909f620a2035c97f0246047c0358352854718e499c87870ca6195412c85530b32178420d861d2962120491f8009259643bc263801d1f2a022c90480e505460aa40258215015e435a4cac40b21823a42451c8a327c926465bd821f1801014602880e092bb195c2da490b845651ca477c2371c7120ce6d8841d1ba120a625a890a8f834ea471547bf80aa08fa33ec6232639134613b827b04aa0c4c87584d08b170a2c17a44c3812e16320f2c1e520b512ce2e485c103a10fee04393aa87db00ac1968251244d0e8607488ee86771bf4389816882af055c2d94139801204e217ad44301750b8e33692c0856b19f41ef4169a33249a4a73413992ba05a417182b3074a04e46088dd719c6) (ReplayFast.packedGroup 6 0x52e2128c2af1b420024128420f841e4662163c62f06ba515488d42bb862e4a4a157c4d71b1d0a8e007827ba6264652128cbfd1b2e368c9c58b770c46190c3cc90cf04a2333c2e086931b450946321879b0ed21e642af840729ae333a079d2b51b39003e00780f281c30a3c8cb400f84f634641288d771afe0a8c1578ad329ee3adc10b80e118d24cc437d90cf230617240078e8d198a4634331815502b214143f68d7281c30a8c13d8d19061a09446bb866d24f20abc15d8eb7047603842e1937129ee2dbc1c385ad10450aee12894491aed0abe1288d771df20a8a156d4831d6d0a8e13d8d1904a235dc8e082a30cd216fc86c42a39af635fc6be800f23de35e213dcd7f198a003c74682511aee0c6413d8e7b0cba085c3d887b90e261c940ee839707822b4c13e82e505262dbc2e387e484f709446bb800f1af217242e58d7b0a9a4d4413e944d042e531a128c00f1af223dc4798d7f1d1a331412882771afa0a8c6bd866504f6087c73d8ec70b920a9e172878e84f7003c6bc8d7f1d1a331412882a31af609ec5b742a38632151c9888b1502621ec43dc85330ed21bf438986dd03ba157c8cc94e701ee0fac22b84e10cfe140a13dc8f311ee003c6bc8d7f1d1a331412882771afa4ce42e2815318d217247d89265042e1ec43dc87130e4a077422983ab15a509de88b921526420edc3d6868301ae06a416685cb264d09466628319001e35fc7468d791a3209446be8643288e4e2c3cd821716de1c4c8f78d7b250a0b52128ccc50632003c6bc8825043e3f845b740eb872603aa007c2a3001e501468c400f854609ec47c800f18d2002414c400f84ee35ec13d8d7f1aee09442e4857711ee23cc00780f380122fca007d2650f721c943d987090f621bf47d88317221a51f41e083c30436088c87f919b034e533c07982eb0d62003c33b42a39afe09442e483b71af90a661c58a65001909ee97a8f4116de09dc6bd827b1afa501468c8c69127a0bbc0048bf3042e47b213dcc69001224f492f8bf284ef1764128c2511afa00245f9827716de09ec9908d7684f74e840048bf318d20c5c13d879b0dfa0cdc147c217127909ee1288d7d224235fa13bc5c11e8209446be812b0c7609c612c81d084cb154c0dc8255a1de44fa128c2031aee18dc2a9800917e6501489f85991a3243bc12c9239037231a42e08d7b269e2dba116c6650bfd080e2a8917a83db2ef410f8b3a83bb1c943818719268d03a632191210c4a367a026cec719a1010e2e180f10806010c2288369127a11f42c792b90c01010e078804d24f219943008ef90b920164021404da92a24f412e81dd00b2119407880890b8607b432a926108fa16ac98b842904d6013486c83d507a248dc2628e4b1f12447a026c26b0b8619548d582ad25724d640aa822f06520bd4083816502120eb4063834501d20ddc7258f89009907b60f6893c83ef14343ec41dd8b8615342b785c3080602240f6865503ba07da0f6c5f10b8607b20fbc4f1097a4dfa0f6c54d2925077618684eb127a170c07888d30bfa16ac1568089262e0fd40048367055e0eb49bf811f0331016607880890b8619ac93c85fd235611f42d593170ade3f7402c81dd09d60e8484441dda90213c411788ac81e30224238854d06d224f40788fdd07ea0774335849b1d1e1fb4401816526fd079695c85fe83bb0da449e84711fba03c42a68089096a1fb40d581dd040607947a4934a83cb169426c41dd8a9a0da449e84711fba12d407887ed0356077431c84d883bb0da41fa84710a9a24f47ee84b501e21fb40d584270da2127c07680e700aa18f43268ee88357187c103810f0fed03c649e80890a9a06ac0f284751df2170c0788505207601540ee872f0b924dac1ad936283cb19ac747868683bb4a042f983b30b6906ae23883691fba147c9f7419f858e4c7a0b8cd8b03aa347a0b3cea902a304e439840ef9d323a742728e7081bf03bc33580de81df081414780b1018a127c9e840df840a0a3c95c85dd0f1d0356306928522ad034e8fe879f0765033610f920c815b266c21340a788b21d1c15d409ba16240e45364093a8a61e5a047c1a10932067a039c60508a1015ea2991bc80ab02c4905404d93be285c50089ed00ae265a024ce3d02e210d40fb4039885a10ac059841e801b001c26c82a300721364003800d009a01cc024805480e7011c26c8639006e1942026c00d09b218e401c8007009a43e40248f951d65013626c841b098e013402ac077015e47a42ab400d800e00e426c863907da4ce400680550136048c08f92270c3601743298279136209da02ec3ab00b5015631c83ed0836131c02a83ab1aca0ddca6d837d121a4cec9d99129235248044b387f704e1015699c89e101250036003803909b2106c03993390c7207cc047805d098a3e5404d800d112a0d0c495400d8a4209c424e800d2a2a226c02a92f921d2030c8fa409b8c720fb499c87bf012709c487d91a90aad023e31c835306ee0df49a2912909e10176003803909b20174039c42d018a030c1dc855680bb4ce4069403980724ce426c40398126136431c86510ca61954077825909b218e424e829104a2001c02e816f014e13142608123023e551c01c83fd00d500e624e8521001a226c0568e9d210642441b6803901aa01cc97c868f01361a5c0478f0c814f096426c86390ca2)) (q (ReplayFast.packedGroup 6 0x188c9e7461186d24d7c6038c350c4618449a885c917ee3be400f8c308c2318442a68407186a037c6188c070c462fdc1c893d90af630bc20a8f4922291846603854d0b7e30d431191fd0b66037c2e48c31003e2fda2f9d3111869084e33682128bb7157444080188a7f03142284213870e0c3410940578a7e015a2acc3ab05bf19c402d428382963a7a0fcc4d905be332446181f90f0e0e2c32983f32a5633fca948ce483f307e40048bd305be34046648c4f2896184431b94051e8232dc4fa8b4f19b21274177848f19ca0a0c09985f31f6e09a4131855883f307e416fc00917a6176c68182df0bb6340c6648cd926720e2ca838d0085bf1844a0282de8bb7002467e85db199218fc66c840b17a63414890938b04521e6c5a78cff0ed217042b38217027e436c0b382590ce20e1c94b461193ea339467f8c4f1992107403441f983f227d2302ce3f0ece180686793108bb72f4c664855d189e336473f840b022a08a427c8cff294e1ab47a48553246205ac3c942dfa89627d46278ce50266176c300428393ea0a0c16f4601876a3f2a2f9cce513ea313c2edc3531a0a2b746784069826601a20fccce51992170c332933924b2313c9258cff083a00245e981f90df64c6475b41f999ca313c382910503f10b7e6728c4f02660b7c0898fba85bf339462781331a0a339416f8cf10a2241e216fc3531f750a0ea2589f5189e339409988c323be25bc38386fd11222acc9828fc31a0a450c8c083b50a2219a41d28cf1096a1fb4a3b85db110e031c94882b51e5a3ecc16f8fb50312046c82982831da517c62e5939c8bb70e940b081870569171e4a18f228b7714044c945ad99da27f40998c548b5740c481584331d05169610b813e8b1f13f44f7458d80120d9a2b7c4fd14950b4616e82d086cf54cc26b836689a7172c2d393e30bd10d9e4eb84d313a215bc1b389d48adf15bc4e5458b8bb209922b7c4fd139e01644e884d309ae275a269c63f09a6162c4ec44d393b2134c31f89c70f9e1f2c2b791210f5a445c3d2846f03521c941e089cb0592035c27e850122bd134e269830913a9134e2c6879109a5163631f89c30c52190c3cd879913b21c4c867858b076e4c442e489c5246a274a269c9d9139e54f44e6863f0f9e1f2c89087a50e4a009c4e3856f138a17342e787ad222e0f040d480d709a605bc8af458b93ae162c4e38139139613f401389ce8b1726ac4eb86230b16274c0b393cf13a9162e4e589d7282627222b7c3b713ad0d9ea9889c90c8e1e8434289cb091e24f42f7856f06ce271a2b7c2ef046a26aa1b3ca3306cd15a6379804b0ae9155e0a785da8aa300245ff454fa91e15ba28dc3b527ee003a27dc62b25c913862a7857280b319ac49e928100b224820f2c5bd03ca4d42269d1210f361c4c3b483b70b921eb4282813f042e1fb40aa83990736183413e856126a24d6a268d495291906062a9818082bf476c9f6815e893f172c2c3449980122f1a0e1c1c30779040e62291210f361c4ca1c8c2702060edc3d685c90a0a1fb40aa935104fa0e6c5ec41039872191c3cd87690e263114a1c8c27181a040c3068bd90f5a1df41cc41039db20942027c04f0206063409444978a9615b491f92a689032bec20e8ade88c718642b484c688c314446a3403d9d4a00f481340a788c6029a22cd3330dfa1c7c31783170df61d3438286111f6247b43d493ff21fe0f0c16782ed035e1324237852f281d10a68598520884f19944b1441f89b6437a1fcc317285244320bdd1ed02f63ec21e6c6330b964b921d8c7b1038a0cea115c22b05e90ebe2e083ab0582473404b858a8743085c1c6c2ef23d9050668781411c710de632983ab012a146c790437585ca09f41a242b98db6539c10b871305721c7c898414186ea05048c986db0df6055486783a082830f3419983791ab60e340a08bb328620bbc7168ef91c6d05061bc8d5b07f247c4389871f07620f341e180d7038a1c5418891990082045410b816f0756066c6e884f90422384c1d7816102c625fc92e814114b2244472e43f9842e0f3413e8293075e2eca1e6c3791ab60f0439283cc875f0ccc1bc8d5b071a0eac1d783f90e4a1c641e1841b838a05a21fcc38d07560f3417291cc871b0ccc1c643cd8f720de46ad83c10e3e1c4ca73815507430e846e843b186f2356c88c8a58875f374461f86fb219e460ca738155074313e4709838fa2ce17821c6c3791ab630fc58d8ebb14b10de61bc943d1c490de63dd837906e90dee384896e86f30dec6fc8e2d06f232a418b8bb314b23954999437d8e0a25ba1bdca331c490de60138e2486eb002461f436d89ae12721b5c937241d01a61b58039285e10ac161802d028601a21b5cfd523b2476ca8590311f1a053c756436789fa273a1a2c5c50fc90d0e5f28c3105de2cb214bcc0f09fa30ca0adc01b02b50a0626d8520847f48ac4bf41db8f2a04d60048006804f00240038a730012005c0128029105a1e5409481db12f2009c73a84130269009e539882d0f2a005c00480250252076c01383af047e0a0404480870b76005c01281290f2a0e3a140c0b90502178a0edc083002e021c0138085070e00241819161047e076c14b880686831ad4241854281bf037ca63415782ae13ba194c66d0f1d0b2e9a19178855f085c8e542519b4609441578da1076e17249a8800904fa) (ReplayFast.packedGroup 6 0x49ec1d2911e827b04f44d780f9140200541b38a212716287a09ec0f9140200541b38a2101e6094409e8a1f22420a8c4f6413d81f2280407980eb04a103e600480f9042a287c51080f304a21f843ee8367027a26bc2c58a1b0a8e1164165413d81f22884148813d13d90b2e99c89de827b0d9c07982510fc21f7418c8ec72326513436d86ff0df609f416281a501ae433c0ef8a1b027a4b1207cc215143e288407982510fba00241b3821f043626bc0a9933913da17244ef83190c5e1dfc07c92e501ae1bd4a2c421581e608542c68a2122421e9439289ed222e0f0476e9214842b00248d9836681e716340798a1f042a05c451091210f4a1c943cd87130dfa4e2c4d785c12aa246cc10b89ed228e04541658a0123de0e1c94b825914350b2e1e1934729ce07141a68996842b0a3c0798a1f226a464c4f640f381e619a410a878713bd0856510835701e60e4ca028a1b079a26bc2e0821507460c0c1658170879b03cca028a1b002a0d9c18b920502e224f410b93310c021bea079ca0101e6288400483670d6a05c41e68a1b2622151c3d887b32836111c30243cd8aee2804004836701e6288435a8171269e26bc1e6862f062e0d5c3ee89ed0d9a3ec407c94591e4e0b1a366c6370b82481c2a985c9015a44fa1e6c5c10c5e0f3497283c11436172438f85530b6a1c4ca9c89ec8d6b51244d783a1874224f2079c9df00120d9c3f180f305311ace26b8ec88cff152c33f46b18c6e1934a958f888d5b0d64946469783aa09ea349c62924dd130e1d584c28d1f040c62146878cd6546230bcebf0c2d168e2a985a28c6b16f47f641378c6a04da180c0ab060118cea77860f233918460af8fba8c0f05c407982d487eb348c1778b7881e717c407943f38f0e194c9b8838b0c7215343ca9449127a0da42a783f306a2034c1fa89988be31e1c329863924b215343ca893d06d2153c50640f381e6076c49e82350c8e0d14128879b0f421bf4342844519a632bc5a482ef27ca17c42e493a119991116147919281e73d941a291c7121e0ccc00384b519a2369469180f3022a466479286fb02aa433c278850528d6003a079c4b515be36e4487825129521e8c007929f0c5a0504079877f26224b940e287b105de0cec1f18b78868b3be402c903c85ab319c0b882d5127a085c63b8c750c46496c37e919318910b5627e84d718d9084e1d2928282e3332c30881711b36084c68f82d51b32188c3219447242a1a0c222821704fa0b941498ad9068a2dca16acd9b02e24ce4637800f1ad213e46c18c6b1431084e0b8821301d6084c0b88d9b1b32188c32182a3a88e1e6c10b871321a20b52109cf3901b605c44818027042641620b8c2a318de05c468f8015120600622ecd29d001d0a8e1ab812b1e7236620b8c2511b3605c41518d99076e172c3038d94854717640b8c6331b160efc6cd8a1902e20a8a319c4d701b518460048bf88c0f366c2ec8d990be70edc2edc5c929fd17665318e6c8a27009c06d41e583ca24f21c8c349186601a413294490bb630b21a4c2651fc201a210ac303242e08d4a8241ff82963f5a034d35d04ca01a461781ff04ca170409d8c31180e2fdc1c8849d08160d2461a82150bde1e0c3c087690e26433c2af80d503f1085613283ab05ca44cc1448215214d0d2609d82650b82436c3388265180e2fdc205855d00d230bc44086370a264df404b85530b8212d4918868125ce0cbc227945b0691144e61a813b093a30c4603839104ca17040348c2f178618bc8fb85c924720ed496d909c83ff3d04616413b827630b477c935c827704ec619806902ce30ba09dd35d0f9a099207cd2650f621c4c8c681ad218a1ecc38492e529aa1dfc1af80d710f203e40ff86e30dca145428986b322d205740e6813a80d309942ec857700d230cc9e587a50e4a1e648678c3517ca0a4443e887f076e44ec2e885d31ec20f0a2ecc57700d230cc9e58799219e17ca034c069186230d45fb85d90f6a1a143af8c068bb301a42f98c308b03151c2e587b10f661ed43b487650d0a38fc42584310bd101a699c8bf7182a10745e1857700d115a631985cb114509965fb834317ca30542b48369080e095c6188265185e2cb4603839128c2298486343439102001c1a1456997ee09946178c2d0a8e095c6188c350b96161c6034343978609946178bf7182a1074034c069139d095e1a18be504ae2fdc1328c2f0c2230cc61a866526722f0c2b480f105ca305420e86cd139d03c62de80f10c0d15a612b8353a8f624f21a1c6111866199412b854d1d1e24f42de826507120dfc18683931c9209e4073856884af09946178bf7185a151c3088c3308ea16f43329281182a4aec20e90b9182612d43f68c0726ba3b6420590d928ee063c0c5858106ce0d4c8d4825684cb1844619834304ca2fdc3438be518622cb49fe848f180d0d0e3438be5165a17242ec8c3106864fec9f244d18cca1342343c611280a30ca24bc6370b7e481c24b467f8c6e4f9c2b8466387160fca312c6430f361e84375868500cb42fc03293e48c2318446178c350c4a30c49ae91750be20d0c2ed8c2d0a0a24f411d822f05ea4df2312c62526b9176e2ed81388c4b184461786250c861e6c3b48ef9185a2fdc7488c068c232cb43088c2d0cc62f0c09c862917ca4f3c0b38c308cc72cb43088c2d1d5230c42ed8be5186a))) (q (q (ReplayFast.packedGroup 6 0x16c400d8eeb201a023c804932f017a3fdc2f38985119a518c3168944811f16c493f809d0cca3a3c7c8401b85f216a4017807d00f6023c08e949100360274776411d823a08b493f411d80fa01ec776408f80fa402c17c85a9005e06dc08e810f03ca023a08ec11d0bfa05b20dbc665021e04740b6c9850a1a251208ec5310922212446e807b00fe14aa087c07d00f601fc47381f910a625a41cd92490539023e03e807b00fe239c0fc885312ca0e6c38b86ef053a396c4b4832104ad01ce03e807b00fe239c4b881f910a640741cd862b0e2e232c377858b053a25a2027c07f00fa0e2c7f7402f80e600bc0278ee700f6020403f8f031e2647a44434073805e013c03d8081018a3b9c9398f12809f023c027802f00e6031406184790772043a039c08f009e00bc03986390c6e0ed493e810f821e05b408e410f805e01f403d8ee280e7023c027802f21ce1144039802d021e05b4a45811d80f63c547888ed5099624e44a7850b1269043e017807d00f63b8c1b18ee0811f1484027c7cd005e0eac03c84b5021e05840b1811d09de113c226808f03ea4fe4027408f896a0474277805d0b820eac0878163016206dc263808f06f21e3c3fb41b7896a13bc22785c10f9a0eac09180bb0b460a2c15f8f370c6e229a027c5c1075607d406381a10246013c2d19496823b17041d5810f02c6058425a914908ca10a424181f51cae068409182d6821f06743f681b7105100be3e6810f005e047411587ab00fa01fc1bd8ff3200a0aa415282db29660eba1bdc493092223c2115d27f09464882103c4fd11b90476017809712d225c490f807900fa01fc0fc839b0e321ee498888cb089e154c08e94dd115a14143fa911b114104762e0807d00fe0a2c08e8ff129661fb2017c05d0ca61994017810f02c2058c04ac095012e168c2d985b9051623d417a410f92320dea018c71907b900be0178465012e08ac48c805d005e0aa42328653012e24744b887cf00fa01fca2184ed05ea16dc0fc82070b92188480e402f927a025c01892db00f206340178004806301e402e893d25b611943328653031a025c0188f2f021e0bd43b685532931043e04a855b1cae0584226836b21d100c60c4809707560a2c15285b10062434c087861f0c7218dc32595028f9f13e44aa47cb9d22232a3e1c83f0f7f18bca31452b853a5064491409f813e135c29546878a022532295c52b0b8f1a1c418452b8a5650f404f452b90be027c03d807f146625dc00480271112468c457439f89f224b21bfce850f3d0dee4aa84f91239027e25c8009013e0dec0fc88d5117a22dc9c6940511950dee1bf839f0692228477b8e850e2a24e41bd87ee873f0dfc446831909fa24cc3f3891729de22621bfc079000d027e03c809f130a25a4466837f026a22a21bfc07d00fe0c741cf87190f7246544a2409f8cd216f486c80eb07120e4c213880d013e18d43098e8f01ba0dfc186852a81bb232c06e807b00fe3c142d785c681bb020403d8f1e813f037447e844b013d1ef627f87bb89fa20723d5c4fd124912e625c896c8f3f002444446878a0224b225cc4fd12590af615e8792893712e425a84b70f06130c018438380122f82194ce57060b0eac1d78273a7e20bd2097c2fb075d0076004801d025e04e413983830aba246c00c412f860a0024097830522aa5022182c00927161ebc1c84273a7160c1211cc79f004e21842de830d0cda4b2419482e10d0e126c2ee8077047209ca3cfc4d910c20c3433693392246185496482e10cb61bcc263479789fe202a2ddc5bb07211e4e0438089016e02e44d247918c0e2ffa094cd631c3d013e091811f009e04a43c7d1ad05811e0e017855b8b82156c3c14789810e1db23c1c28b0edb16d49e485b8825300c496981288e9f07841f047479916453c700470f8eb64cca37ac367041e0a8a372d199221a2cda368c13301e51b3627e8b848d6b002460c46b3a2fa131a305c63b03a11806004868e8b7746640fc458f80120e422c6c4b512fe4b6c27a45819f3a39f40a58f5689d7464c0fc44e989fa0e42223c3170f5644321e2c6bb0e3e1e0c1e241e58cca0792151c27109ae0a8a138c9f113fe09c44f985110b0109c62c689fb13fe13ac2e589f9088e18ec4fe84e913ee154c2e49231064e0d9c9c589ad0b8209c22c0c9fd13fe111c2c689fb09d6172c4fc85530b9227c4255863b0e9e1054994444793fa13a44fb84470f32433c4f889ff13b604e41da911b0a0a14444f98e7912ce16041cac009072916067dd84cb21de41da275c58f09d227dc4fe89ff0c464acc27585808b1f13a44fb89ef081603ca275c9fd0b1a27ec22389ff0f32433c4f8939f13e61e8434285eb05ca3a842828217075e04fa274c0f3088e1e84342858d13f627bc4a885c905b243bca9d893d0b1a27ec22387a10d0a27bc4a885c926a2081416c89ff0ebe27e42df854d0fae51e49ac910905ae39e4274858f09d651b408f85ba8b1f27bc17a85ba8b1b163402c82a28b1b163415145818b0226b22c6c5bd0cd627dc4fe8581135a53341b389fd21b616522c0d3210b1911660f282d90cda0ed4021444793fe44844fe43cd8c16190a165c28f26610a8e2c781f8842b0e2c09ec009001903e62c0931081e703cc00483670c0e00240798171127a085c1b386b3232e287a079c13d01f2280407982510b7a) (ReplayFast.packedGroup 6 0x25fc09f818f26ce1fb20c6cf51180106268d980091f8e06340b38188832b3aa410b80090b7a49c40c491b3031b002459383ab287a2a047a78bdc83134c844a4418588c235620b6d3bd287d04ee2348140806300c48f8411d92c6194c2bf411b96c226d45cd410f843e256499840dd80124df2065d3312a8102f657f85011b6d02ee17294148147380c27e8db6813f08f41f440819b12020470d80091bca19143cd86fd1856027c708893d042e464c67d409f800600246158a43013e045c08d80811c363794322879b0ed2257c6df91b31d22102ca91821b1c2a19ec0b3877b1c32123c00f89150af60b2423685d6813f020470d80091bca19143cd8769185644f489b82170c1a24f47088ed91b7d027624e8fc08103135c9bd8e0a8033002400c407f8cd24a1c040807e811f183c065408181020c0c3629505056d0206023807f8712213433483a306063ba4aa4824f04f101f67448ead0afa3ae203cc62f20510086517802114a616fc03c402194be28bc004836700f217044df8021141e15bc01389e914820a8c12586fb266501e60108a0f0a0213f44d393cd149500865208a5f04e2000c00483670ff60c6403c89bf145a05bc03e8a5d1df2008476386db2326513437f82e705da1bec13e81a5219e077c0a08a2f0c564b1427e86790cbd01f64df800906ce0bbc7638217127a008203cca2d0012200451784fd00f2292a03dc3b10efd01e625a8fb906ce1474039827d05121bd43788a67018d01ce02e85c1075612d415c81550a6e13c200dc4c506d1000e001801b009f1e6c323401b80361c4c03e807f0012390a00dc7131d0a000c199804f108601cc8d99449003501ce3898e851176013c421800306661c9c03c808100f6085c49e813f0036126c27c88bf00e6101c114845f1196059c466848f116d01ce02e8003098e0454091811f1cfe13f444781f9065a14dc05d404f86661c4c375807b00fe396c027828f0035013e03d807f053d00be013801c8037231c4414003813e000c01780728007000c0278073014613fc4294003814601cc047800309fe1fba001c0a30012000c00d87970721006e03981cd0146006c03e807b023206143618311112213fc4b493391141023e051807300f601fc14e86ef0e4613fc87687ee80e7006c26b800300e5013e027808f0a0224ca047c04f000620d2039c7bd104d013e02784ff00061eec027c003013e013c0018073013a204a039c5c100fa01fc1cd807300fa01fc1cd87190f724c4446585530036000c34388210c5a40742e482550b6501ce38a87430b82006c04f8073017a037404780090275023e38a87430036546c047858b10e21f2c43b40dda99a221205ec01b017a135c4b440bd8036000c05e882700b220ac2c5881b0f96207205ecebb0fde028e26b801a813b140445d408f800622143cb888300b20e42039c6650cce25a2027c817005f140446e401b8b8e000e00d86e92306000c03e807f0736234200dc003005e217c00d809f11d201ec03f829d130601644bb8e5b0f3d00be00188d10006252c001801b06fe00bc4ad898900fa01fc04f88e90c5a518c28287130e3e1c643dc816f07c612d41eb87ff13060f0c1e08c6b2622071417288af11964b9c182402f80060e7a00dc4b90007027c26b809d00e600bc00d804f076a01f4040807b00fe000c43288b1231a400c789871703221bbc14e84671309000e017801b009e0ed403e808100f601fc1cd87170e32400c78986ef0f7206340c48f852046000c88d865f017a18ac14e88cb0b1622a2001c07d00fe0e6c38c87b9000622848ca889c800701f403f839b0e2a1c240b7862f063a028c001852f0ce9013e03e88b311da239c449918d0e321ee48ca88e2803701f400d850501ba027402788b3234e224a027c009013a037400d850500fa01fc02788690f7e219a027c02f0036141406e809d017a013c08781f9111e023c737410f80fa01fca3190690c5618bc10b821f119616a42bf88a4817b01f403f87c310850276017807d0012043c04e8843107202f4363410f840e239a04ec02f013a4ce4087409d805e047438f9339013a233417793d30fa9047603e807b00fe1bac389829d07364ce446640dd805e013c00d846512e223b443288d501ba01f403d807f07361c5c377829d2672261206ec8d510ca23b403e807b00fe0ed4458918d1dc61c5c2d486ef053a2614332819502da3f8a027c01b08ca01f403f804f076a3fc2047c1d50fa9006e00d807f011e03741c5905c81bb01fc1da9060817b214c42281d50f8d006e00d807383f213f445d401b8036232c047802f00e6077c087407380fa01fc1cd87130e3e01ca04ec07d00fe0e6c389871f07860f040ea811c80e714bc27e83c311b9006e2bb808f003600bc03d807f24fa02f403980dd129e141c4b084ed036e027478041b78a0e2584476807f031206dc0fd852f202906de03f901302db075440240dd80fa01fc286862b203a22f205ec08f017a01fc83140bd811e006c2bb927d017a063401791e9037648ac26684c6817b01ec03f8f010afa3bec8d08efe813b132c78c8ed0811f00bc04785b10b5e082c04e86370b310276105927d01b9023e2d4802f0036064404786590b5216c42d7932f017a082c04e411d8f8e1f6c17787f8813b193c023827880370be42d782f9005e01f403d807f0b52)) (q (ReplayFast.packedGroup 6 0x31e757812b070e05c412880090c8e1e6c743801d0e260d5c8f78f5b0132025612c9053048647c2048c04d00e604ac013804d007e191c3d2872504a2002406d809118022f741db87ad275e445c1e085c90a0a2c9c0e282e51cae0c14a1d409181b601340398171264246cc10b809112262dec2e08d7109f2020428e84b521b63ee429b812e812301340398171007e191c3cd932101b61c4c37e809501222d6c0639215076e05e42a9827d0b92257204ac251025605c48f791b3042e191c3d086850f361c4c37e85c107561e4c04a8caf1a424664497811504fa0a249228d1702aa13e4a87851d1a3502562e08793075609448f791b3042e191c3cd87a10d0a1c4c37e81791986333427c849b04b218ec2a9892f198e182c9188fb90a3a16bc19782fb012a3cc20bcc41b222d036e0268073007e002412880db04be2b845408aad23de48541db817915b5097e004850117e216540b840db809a01cc32387a502e2002404880db0a02097c59381dd16b5097e9908bf081b729a49908a80807f01cc026803f0255031e0048171009a211c5938b7b16ea02445ad8623000500fe026807309b205c401f80f280e701342ae800900e60d5c06d80c704a23be430380c704a201648b940c78c8e1e84342879b0dd6097c49e821700ca031a06dc07306ae1574303800928922c9a063c1db17b901ce1a28009009a094403980c701b618a49e742d5a622093a06dc04d0012031c49e8217046a465c59340c78aba0b52039c0090aba0b54039879b0dfa031c49e821726623a1a063c55d05aa24f410b933117ba2fc45198fae80e70134004855d21960b52026c5511ade3d8c1c781710702348c06d825100e62de41fa821f009901ce8e38adf1ade13f46c883811a46243c66884b51f72017428e807304fa0a24a26820f06fe031a1c7c55d1ade0ccc27c8d8701e6003c6688da518d61e421c0d0351d2a28cc28940db9eca15441c08b79073e05c410f8cd123261bec86780db1b4a1b6c0aa8ea9071d0e7e77c90348703171481a83ab1ade13f49388d9086ff085c08a8378869f255c44b834f29a90dee06b828a83ff07fc75a4363a942465c77a43539f2a52a2195c6470f361bf42d29192864304e49b24269874a0f841ef81470fe103c623a80f08413241485540f18cca03c475b82690ca218541049339061a0ed402184ee86373aac7e9814d205d082633280f10b86512418684d11d6e09a43288613262e082413592bb0636016484586b1113508261048f7486370c6c078830d26720ed218dd4490b864dc4078907b04de0bfc99c84d104b60c3402c804312ce105418d93f7041242ac482852321510c6e44d90a881e30c6c33280f0863751241a942f9876a010ca3d42f189d60e4216ac2d517790b6e19e9193156e04644fc429982f60a64a248df085330b6c51c82990282191c3cd86fd001230642ae817b128217041968ce92332045408c8af721b636b424d84fd09f2131c6f48ddf02d614dc2a089670ffa527214cc2db001215744a0829885b737ec64392dd1b5a37a41788d3d0012306416d87b10f661ee437e87090e4a4cc4886850128fa0f0440883c285b70bc469e80091832093c3d284d722420502127d265223611bc18b87250e061a241e083c3266243fc06b81a9049d05ee35a82db1be22e4c10f82f11a7a05ec6fb82ef1d8e33a20bdcb9305b637c417c80091832087c99c8c870cca0bc469e85bd02f637ea17cc2db1be22e4c0a080092642306216dc2db05d3135c17442f185d2135c35a814105b637c409c86470f364b746f486bb17260e1c2fd93b919d228e4a628af685b7050400482db18310ba696e8de884730e4c11c42db8c8e1e6c37e828f232633a20cfc62b0b96151c3b08763251a067c2c1429f912e4cc214dc40f09c10a1e12c8f19070109de2008bee84bf00ec49e409196920024668817119a64e2c5e6403b842e09dc376878500ca0a4412f827d05360a7c17482f1050e076c10b82770f6619f4321879b0dfa0cdc19e860d0636060c01d8090850f076c10b82770f0a17a42e493a104ee1e1433e86430f361bf48c98cbb27363302048c1db0cfa190c3d08763045e0d5c2f3845b01221a6436c82490b060b749d0942b1ab9097e10b82770dda1e1403281db06ae4d442e485eb0bd20ba4178867d0c861e6c37e8337067a0c6c143829f08b6060c01d80910d321b64124905f04be4122143c21704ee1bb43c2806523fa4d442e482db0bd60ba414342db8b7e100a143c1db047608bc2a68795042e09dc3d983570cfa190c3cd87a10dfa1d8c8c983370c1a0c6c14386e30db247142c1942b2212357213bc3110f3a0f3419b4003800609da16bc00308190afe001915e8193000c06442b980064da2096c00302590ade0018f348553000c8db42a58006503a14ec0030fa10a2e001916281b3000c06c425580064f82127c00325c5093600186a8847b000c963422d800645ba115c0030ced081e001867283f7000c35241e580061a820e6c0030d3d06de00186a28027000c0094195800619ea0c6c00304990626001914a81d3392c010403f81d206243358009007e26449608cd306562b8201fc5bd24e20624074821f1d52009c0ca866b027e000c311805d007e211c5ba827716b503a675480e90f32433c2de8195001230045fd92710452101c007818d17ea) (ReplayFast.packedGroup 6 0x2e6a06ec0dd007e04e4065801881bb00fc0048081017a20b443d88c1003a511c42882171029032e05e80cb14660372065c03f03b60204311893d042e45fc06540eb8816003a01fc02101d6325c67c8081017a06046f183ab001230a418c8e09007e1c1c384833b0e4207140f583c31a9903ae0408181001e33e40e5874901d6075c0a040eb817a378c1d58e090276383c2d380ea83af33e40c081cb219e378c316863b04b2170441d81d08397003c0048c291b7a04ec70787670df61e0474891930282085c3f482591c2e123c2f485c90b82182a0cfc62f223600fc8c6865d044a0d7a0c0c00f1b7a04ec707840b001230a45d0821f21ee33e209dd4490302385c6de81771742060470b80bd1c1228cc6a682ef01024fec17785bf0bda04ec1b4921305a1060602c8e08827717242e5813a82ef123c00741718f4a1c943cd871307860f0476e8396817b02f44ce8501144a02f605e800e81c332440788c94817b05c41a380bd113e04646f285a5227902f60708171160a002454380bd25ea165457f4131a272140c08b820681c305c45788b05160202f41ab841d026214b46f286450f361bf43b48009150e038457f85471db221ac76f82cf040209243a586d681c302f40048a8702620164581893d046a00ec53740bd80122a1c07080bc82e3135c098416981ae0622098d4271f2d03fe2e4818081c3038454e40bd856602f2079cddd01e23782075cfc71c2d03960048c3c81b700241ab82b3027e085c8cb935a81a3188c1db9147288e1a0c2e7804105261e9a063c0d70352062204cce1d003a2e92048d4cf247a108a026c0d1055101167a985bf0f2a0a6c20884bf1ad900fe316910a801f036c0268045007e003c0488d21120e04d201fc0910132003c01f838911b2085204cc0eb001d02460228099012200fc00780eb11720852048c00f06ae00fc06382170716181c2ae809104b2039400b8214818f464c37e871f018e446407940c7801e01146c680c701fe05c475e854b0822103c6b38681077503fe47f800f007e157410a40eb8aba00241ab803f0cc6181c439400f807e0244a028ecf1d5e00fc7ae80eb001e2b5c0048349230e03ca007cf5d007e03ac0048349062e03fc0b788fb0122031c00781370dfa04c4998932d02e104de383871f0f6243fc4b781370782446c93282cf01ae145415f41319eba00fc0758009069203fc0e286fd0e264ccc5b883ab02d207e207fc0eb1eba00fc1e187210e1200241a4947d0da2003a075cf5d01e60754737850d001d0246022809880e713241264045808a01cc01f8669018e436457084ff012101ce0228073018e00fc757926707562b52039c073008a334c0228b7b0012300418c8357240a181a039c04518ee2dec02280091802349401f807302e203c412880f305de003c8888cd280e74ccc37d870501e617646694045808a01cc004837f177901160758073007e0114078825126221ecc3848176808b0c7403981ed0c5600fc0b88045001e002459380f302a604cc2e4835f28aa4b12022c5470c5609442e5931122f20aac09880790f62018412291590c0a0fac07f804505ad01ce0f6803f00e603ac0cf80f102e203cc0078547062e18ac94e8add02661c1c34491070dfa1c4c8ac87b90a2e4cc444891f1095e4b1410d82cd1ebd067e121807281d707b401f91bf206e3d6c01f866700b901ce01f807304a2072c0f6807304a2067c01f862b267203ac0a980f318ae17243bf92c51d7607143d88a9907560cea0cfc1d7007d01ce0f6803f00e6067c5ad821309ae4642109c0c7042600fa0cfc19f0c0d01ce12f805d00e5097e01f8667207a00fc33486670caa3d6c767807b8b9618ac03d419f8a8e172c9628b151f4e04c43d887b30f6a035c0cf85330ed21d9436f8e3f10961c6c22b849483db0e040f6825104be181c10f9178870300240f682510b96097c3158bbd11462f74439800686ff00fc5318e8683db097c01f800926722ef40f68319189107b601f933900120a44078817103da2ef419b86fb219e135c007919518d9097e1bf825f02e2151c004862b070209442e593f510da2f34962917902620c7403c800f0f62088410c86dd01fe12b43b48e3f05af115c16b4381801200fc11c93f517b90dfe01f856904a219941df83570522031c1bf85c90bfe15dc1da863520f6098c482437f84be05c42a3810f001218ac93292e50e5a1ec41498713218a2f3212fc03f01e2090e12882430d121ee4988424382ee03cc007831712dd05de0048bcd001e4a7407940c781b6002474380c70b7e05c2063c5c102ee2dec0638d25048631dc2de934f04a1090e329824282ef031c0bb8d1704be16f4128425f82ee170412f8b6c868b4c440ee87b880f701ec988425f843e0e340bb8653007e1e1c63342438f0e00fa0bbc5c1007e090c128933909fa03cc00780db16e231b410f81768487090c27e8653007e1e1c2e0803f230a0bbc10f8ec723da3122121c4fd018e00fc26b8d1c82570e2c00640c78b8200540638bf109d2036e26b803e818f00fca02812b0b7e05c406380db04a200541218c7703da45e2121c5bf02e200fc18b9205237d04ae6b584fd09ae363206dc239007d031e1c4803e8123135c6c94073a09600fa026c0091d0d00fe026807302e200fc0048091003a3a1c8d98217018e19c409f805d201d)))) (q (q (q (ReplayFast.packedGroup 6 0xc7a0803f927a16fc2a6854f24b21a043ca937f270643bc01f816520f650741de403f927a16fc2a6854f24b24dc43ca937f270643bc22691b500760da4a6e803f231e097429b8fd1103e19c201fd4dd007e14a40e08590807f14dca6e403b8b7e1954933803b0caa16fc93380f10a9a153c9b8849d001e5124334836904ea0fcc7b583b5016201dc9fb403b81e218dc2df9207001e0da449e93e7247e127495f4003800600fc01d9376800702f41d280670196000c01f815f0146003c0408c8f1bb604cc04e848f0472381a04ec03f00060e4c11c809c8103020401f85210146003c001848d01b2038428683930472127484840e1800600fc6ee80f1093a0e4c84940d98146003c24680810006102c06c940504720ba42928de081b3028c0078003010200fc29080670a1a265406c94051925036605e83a500ce032c001815f2711028e00184d701450346a8a800e8147019c63c8cd71b6a28946d392af0101019e0018389007634dc001838b0c72448c6a580671a92003c26b8d45271a0202033c03b11ca000c03386631a8d019e01d800300ce298c6a240678006157400480d9017900ee004803b0006135c9be403b8076028c03380cb01a207540408003062e18bc08d911329de085c120867f1bb900ee051803b28420342051c0cb01a20754051821f02364ec42ae8333017a000c1df80d101b314b43c3838b1cd60032033c0a30196019c06881d5043e527c06c811b19ee000c99c8c4c81b3034405183c500cf032c06881d501460a44040800300ce0c5c1e194ef0e3a433c0bd931101e5019e065803b01a2075405180810006038464985cb00cd034600180d10076036426b8c8e81b3028c0688003007e380c07883a11c0d034601f80a3043e034470382ef1d8e07e2068c0a30196020410f8333000602f40b781f905e20c6437d90cf0e0a460c99c819f191d028e01f83bf017a03441d592d30146000c10a80d882370c5c37f40d981b24e8c06c80cb03aa02042868e6f2841036601f80a30102032c7018ddb12a6046c6478317026625bc3d491070e0e1c2c3448709001e086c11185150a2e1bf439d87b90e42443493283c30782045c15b86ab029e03640ca84170875046e001803f077e02f406883ab25a6028c10a40d1807e02041df8b9b023609ec5c640a3807e032c2ae808101a20c5c05194ef2745034601d93928197289400184fd09ae28fa01dc03f0075028e5cd94491c0500ee01d80a3289204ea01dc03f0076003c79e93fc807700ec70683f3000500fe26b800280774ce4001c081007600fc00180cb05220ab40d691208197000c0658cf32892072a065c1cb0006032c0c6944901a1032e00180cb2892351a0e5c00300760ab45ce418d807e188c01d80bd288e48543418181842e0dd2001c03b007e032c2de8623017a0434210930103022d844278b4d1656000c8da8b9e8303063405e803b007e032c0c085bd021a4c040e58bc1063a2f8c21085e5236a309477881712691072e990803e831b00fc0c0803b017a04342de9301189a4cf45e841818396063401d80cb007e02f42de818116c24e2c00e930117c5060601d85bd007e02f40e58167031a188c0658181109e2d345cf911700062cac980811a830300ec2de803f017a072c0b386470f4a1c943cc90cf0f421d8c3cd871306ae188c2f2816f271600749808bd1184a0d9c88b83c1076e44ec2e8934903a648bc0d482e70301072e0e5803f035a191a0e5c03b1df202f20d6c79b0dfa00ec2f280cb1a8e0024679805b1845063601f86470f32433c01d80bd075651240c68ddd1f8e4654701418d807602f41d58fc7007e191c3cd8769031a00fc01d81671b6a3814748800e831b191c3cc90cf09fa46546d34181872e0e6c30683250646057436091690eb206340fd85d500c61612068c0091845019617582f30bce07340f286950e82474c224845e8077002401d8c270196352c01f86470f3633dc37e805b863205c419b403b817a032c01f803b01a24c840c08b610756020489087a10d0a1e6c389806523de32d46a49147125e045413e805b248a4ddc0aa85411f51060601f803b01a24c8404081810436072c4278b4d22421e943928799219e1e6c38994e7242a445c89d83c1076e06b416680d708de1b820e5c03f0102034489087a10d0a1e6c38986fd017a0eac2e08179039647bc66b8cf504b218ec007891f03a1072e01f808122421e6c38986fd01a202f41d581790f4a1e6486782d51899034601f808122421e94392879b0e26019400480cb017a2f8c06883ab0b82072c5e0845317a1072e0408009007e47bc2f98c2481a3032c0048be3007e44843d28725275e2caa01dc0810076002461180cb1a8e00fc67980d12429019610b8065030300fc01d91b30c8e1e6c37e919319e5019610b80810012301401d8c23007e188c07592b280770024065803f289201946a58be316c224f410b803b232e3172032c93d007e0194323879b0dfa00246138217232633da032c93d042e00fc03280810c46189401f9449288e2d32032d44900122cac323879b0f421bac342828f00c9037e2a685bf0eda037c1d9853f01a503763b682d1051a0eca065c0cb01ba060470180bd03d6032c06e8cf30012308c01f80810c460e9419d925a8303032c06e938481ff44843cd8713076e03fc862413ba806) (ReplayFast.packedGroup 6 0x45425a897f296a35d41ec826881bf329418b86fb0e0a25bc6f940dd804e355a06dd425175e355c7108dcd09f2000c25a8df30c5a002461d80d9022a25fc0b583cf013a055436386db01a6071414980cb28c6014c2828616813b12d494a809c81b33c948cc81550df61a2c27840cb9a1605547b881a11aae0ea41d58c3b175e032c71882ef01a74474a7340cb83423dc41d4949d1c6a30ec6ab8d0b02aa539c38c87130f721c7c1e082e50eee050496285c90e5d02f668586fd233204540aa809d8b1a0662046c4f900050206841908109ca3fe2034c0691a4e135c27e8d3880d3350404080691a750206323879b0dfa00245f0893d042e464c65940698c7e0e0c6a0932116be32cc0048be10aba35048b8829902ce34fc693867d001e01a400f80518c76096425940499e4a07e2021cfc9204a0534751403f843e3eaa01dc4b524fa259c23f84288037307408c8afa800b001403b805104d609b402586c508960da40588009011a0d4c1178235008616fc2a683ad1ed6020401f8658800b01dc00d863f00ee010c028809d001202341a9803b046a16fc069823b266a15343ca8217001e4d048778005010212d428e8e79017a4d442e48049035618f406583550362556a065c63f06ce52f413840498fda141429a8fd106b60d5402489a8817b43bc00782050766440405884a127ed02062df854d01b900ee03b8009011a0d4c028821700764d641b1403b810218fc1ca80770b7e15343ca808d00a2010c004800f019600141d6865901a600ec87784db01790016002897f040a1db2065c08d00ee00242a68105010218fc1ca807700120144046809d0b7e010c1d6865901a616fc007863d21de00fc93580bda1be3e2204ec051011a085c0048a9a811b01dc2df80510012020404e83a5011a4dc4054c40f0f2a02a408f81bf02c6037a04ec63f09b218fc1ca808100ee1e540288009011a103c208809d0152047c05e935125720ecc10580b1285902f62df854d001e0b749cb91fd0eda11f40b182f50a6a3f442ef8f88813b3a2c03b408d86d201da040d44900ed014649e8076808701dca24807700860be449e404380ee170c93b8e4908ee0c34336805928ce020403b80591df239249f7800900a24d8c2e192770b920f241ad84f70086141418f800280a33adc10b8e4900a20efc02c839108ba02745268dc717520464046801b1d950276a2381f88103450c945407780ee1cc2034c07718b60024034864118ca28445f787991a860c5c1be40698c7e01a4890879b0e2601dc1ca83b50f5a141473c89670fda3eec877815520ee132c5f094e7196501a6001806900ee027405e82b3024a020205ec0690566027431f8077072a04342e084210f26126c091811f0b461e0c1d58125001e0cc430f863d098a1ccca8a90ef04a50276004807700d2000c0868c5b056618fc1ca86410f361c4c04085c100ba0eac210879302be126c26385411222066c725815513ba4634138408198b619043cd86fd09f231645ef933316b901a603b806918c232e469d8d59219a1eb43cc824b030901a600480cb00d230f4314809d232e39fc3cd87990f4a010438987050e4a0d3c6864069819601dc004808100d20c5c04e92ad1cfe4b643cc87a50292433c38280bc80d301a450392ac8103032c06d816f0012020407080d917aa0d9c7ac8c1681b314b486592f1118a0362070cb2f16a226e418b8f59274e14243d640d9862e1e6c3cc87a50dfa433c3828725049e499488d869307820f0c2e885d3233606bc17682be819700240408ca716822f149788c508103511400483ab013a1e6c37e871301022f14653817918a102069a083ab0012190c3cd87990f4a433c3929251038a0f0417280cb01b2020461e40d9a2360edc28285110b920ca400140cb982e0cec67340bd9cfe465c02083170c520d8439292ad076e1eb496b824f078243fc23782c9035215e412280d7036e0a743534077827201dc0018d8100ee04e489080bd00061e6488284f91b56440c51440bd827251d203bc13900ee02743cc936102724bac1259464813b4484772407780ee027409c866f096a005405183a51aea3ee40f58269228616240aa80bd022a08fc0d040bda60e3c9438190c91a19028e25a813f0d7e202204ed43d064250f409c936105c650f409c8129001e50f409c809d18fa370407d85c10b96372407f92ea813b44843d086850ebe13f464c8e1d0b8203fc0fc40818676343203bc01502722f1431486410f321c141b38c17253a2f52033c5bf02e64d2a01dc00300ce16fc9b885bf096a00ec2a6854f06d21f140ab8ef9038d00ee2df84b500ee13c4084854d09de24f41b481ab005600ec32a8081013a438c09093b6813b16fc25a854d00ee13bc49e836909e2153ca21827500760274051866d00863d9c22c40a3801e19c424e8f8904d62c1c252409d805616fc25a807709de0da42a6893d09e206ac040810906ee076c09040818b7e15349a583712076010c1a840778a9a16fc1b48275001e195449e807704c23e2429d8b1880ef15342df854f096a028c040928f143a01dc13c4081813a016491280430101028ea24802b0b7e153401d85b50b6614dc05191010085028e2df854d127a153c1b48275001e127433881db1f121b1413584a4813b11341b740818f2a0b648fe84f523f20594919880e80cf)) (q (ReplayFast.packedGroup 6 0x179431f87930ce214b401184db0a3a3ee404c803319c62f3c31191ef236644dc66e8217022a0bec01740338c8e1e84342879b0e261bf40198c11020a03ea04cc8db17be19f40708cb08047004c2e0805b064e0cbc30d861d0c8e1e64867879b0dfa0eac2ae80030132349c69a8bdf19624e7c8cc85c9022a16cc26392db0045026601d85e5002617043c9805b09861e8c1f3800300ba18fc3388327062a191c3d287250f32433c3d086850f361c4c37e83ab013204140848cd5179e0a8c9cf8511095646cc111821b0e5217342e7812d052904267a8817918050416009805d075600ec6088ce32366466410b8115125e09f42a0834d2489026600186470f32433c3cd936f0132151c8f786dd095636ca04cc1091ba5016e3238799219e004c01d85e5013247bc2e087930936016c26d84c3020a04267a88dac820b4a846b6405b8c8e0264082803b0bca002429686230f361da43cc816f0006016c01988db17be038650191b30446086c0708130820b004c1d5863f0076179416f4099802600ec2f2863f0ab2191c3cd876900260eac2ae8009182246cc10b8099001e548c10d82230a5a1bf40b7849b1b6624c46718a310c4e46648b88131022a374c26d84c72542130c2094099815602dca8f8fbd07f502564bf8002807702540098099075604142e2816705c6237c69a8d271a5e44843cd876924e234ac38685c91cae4ddc01d823100d5041604a855d124e34c400c8138813318fc04c8cdf0656180204cc013012a0c242e2813f042e34d46588ac1288e2f7c1d3927109fe34aa04ac099012a338a04cc0950132375c0b380fba2e2374a04cc0950012304204ac01322421e643d290cf0e4a025404c80fb00120e141c840fb8c7e002434784211506498c1b34099a2420c640b89446812b44843cd801319be02541eb8421074e04fc5578bcf042e167c08c82a2812b07e49018cd480b7337c8f78cdd0aa618ec30f8013075617043c986470f32433c31f84bd0cb212ec338805b28de025427380990b92395c46b88ad05122dfa04cc013273a0b9444a83ae812b48e49ea84f280b7154c31d861f02c2133491c91bb050d00ce00985c10c8e1e943928799219e1e6c389876922760f0c1e083b701aa14140e282e50b92158472b8217060a04fa017c3ab00ba24bc1d783790512147c7ef401d99ba464c6054013802604e40178009003a009c019840504ad00ce01780130272191c3cd80270b7a002433686fd21b204fc318805a805f0074009802f0272009c019404f89de000a017c02f002604e4004801d0c8e1e6c01380fb013202540fc8491009d02561c3871306ae03fc04a8ba481ff124c00740fb803a47bc8b88b588133004c09c86470f421a142f485c9003a009c2ae80fb0d9a026207dc01329fe04e2017c0130272002400e86470f421a1459a91ef166200bc032c5db0bd100be004802706861244594401d802600bc09c401380260074990806481bb539c89d81550a0a137c00f40db82aa007e3f680028027004c5ae801d002600245928b4701b6191c3cd87a10e761da45b4917101d62d9c33e855f001e03ec00f40db8026157406d8b3880270074032801d0c8e1e6c38987a50e4a03745ac86fd233203fc3b481052366088c10d8bb90212218c18c80130dce0a141cb410985d60f02082d523001d03fe08b89c081c315248e894d881bb007407080dd0c8e1e6c3898799219e1e9439291b301ea2d548f785f316a503d60b79147242a539c89d83c101ea17dc79986c081bb03fc00e80652366086c32192510d061e6c3cc87a501ae1bf438990cf0dca0cd408287ad076e06a423782c901ba2cdc41e92b081bb0b5406e8b54820b007407f86430f321c143cd871300ca2d644208b4481ff188c3148b4480b707e427e804e803b0074070404f96961aec5e7401d81fe0074a5280ff0212191c027805b0012007459a87af04ad03fe00785bd2602191c027876901fe1aec082805b16963a440b38b5280b71bf42f2805a820b04149908b4702ce45c45b34109803a2d8a082c00901ff059c1b3810901fe2f7c0828be882133044620810581d608a207fc0ff001e102c323822921aa1e6c3cc8bd70b7a1c4c86780d481ff17945948875179e302c77893490452445c3d683b7044208640e481d308de174c007817103ca1024192822a80cb038400486470f421a14081806504ee2cd2032c1510c8e1e6c08187a10e761da40b7862323de003c0328bdf17d2007c07583ee81f7123c19f40658c8e1e6c3b495230f4a1c943cc90cf0e4e44ec1e083b7222e4ebc23781a9106e2ca427c80eb00ca159a070c0090c8e1e6c3b4813f042e0384079c0eb0acd0386159813f042e191c3cd86fd0ed215742b0928d0c1a0cdc605863b142a528206ed04f0e2a1ecc06e918d2276137c00140dd8e2a1ecc8c6877d2275036e1ab80768197017c455898712d6251c95188ce817b07bc9b68e351be6342c31680dd1aae002461d83190196197c3d887b90e261c941cc83c3038a02f2065c00918760c6406e816f09b6145c06586fd0e260ce419b8397073203d402081fd02ba1af436982270522036a065c50501ba355c0048c3b0e3e0f0c0e2877d1e4a04544bf87ed12ce4b6c06540dd8012064c1df80dd287a064a06fc115041d03766ab80dd1876329418b81eb0cde008495280df0672) (ReplayFast.packedGroup 6 0x884112850102520024011821f01d60d6406642258012084c0ab8221028202f40a8821f0d590866004809c825b04b4280813a8427084c10ac05b0a0203ca109c00f0442084c0d5821500123b6c10c4221818a1404043421982820864280813b02a20d1409f4219828218ac097812d0b96123c8fb4215801e074c0a080bd0a8e0ff410a8501093e04b210ac00f028204ec0a681d70b964a2426990bb080e0fc450e921d12fd084e0d5820faa360c240c0850102a204fc06580c483ef16ac00741c1a43a131a0d6c319062e027a024c049072106060e083d682c7054410f815682731234007413789b606b2081c1630005001627c8003000a13f4081400582de0c5c00284fd03f224240e2833b026d00c60798151027204fc062814d02ba14349ff81f7030200c2105c13f09fa059a0bac14d09fa05d2065cebb0041001600280ca817b001405e401b800a006a074c00501d100860028020840f00143a34205800a0a5a100c005270107f600285ac83df00142404141800a05020f6c00511dd079600287c083b700145db41d7800a20ca0e9c005068d074600282368397001497e41c1800a0f8a0dfc0051f1d06b60028e08835700149b5419f800a222a0cac00510b5064e0028980831b00144754185800a262a0bdc0051bf905e60028cec82eb00146f64173800a30720b8c005197d059e0028d4e82cb00146af415d800a320a0abc005171105460028c0e829b00146d8413f800a34ca09dc0051ba904e60028dc482630014494412f800a2bb2096c005163d04a60028a76824f00145f64125800a2f6a090c005179104360028c62821300145b54105800a2eea081c005193d03ee0028d6081eb001471d40f3800a3762072c0051a2903860028e0081bb001465640c5800a3382054c00516ad028e0028d12813f001462a409d800a311a04cc0051599021e0028aba80b70014591403b800a2e5a019c0051665008e0028a908033001457d4013954e0016086800500b2002404380190026028c7794005800a191c3cd86fd010e00640048013027e085c0198023142a18ec02d91932991008e00c80228067006409f82170c8e1e6c37e800925ea003c019805b088a00ec16d833d066e04643068ab10ee62af202dc6470f32433c00c800900b6040a043c019027e08d40098ef3000a021c00c813f04663cfc25a801910ba35b2043c019027e08d400981750c8e1e64867879b0e26002404394c901ba4d6a046c4f10005021e009801900123b3458b4077a00e42a427290a480d7510c001402f896a000a00cc00900d60064a24893d045e02a41b44019821a01ac7e3801900ee00bc04f8002805f04340358fc70b821e4c002832d00ba007401785370a8209ca03bc013021a01ac7e386470f361bf44bd8dcf01ca343407084f9232600740018217005d01ae08680050c8e1e8439d800f00260eac03580191d5218d403b8dcf01ca34346fa8e2f14aa13e43e4841d000604544bf809d080e3c640c58557087901de0028ea9001e0eac32a86570c8e1e6488287a10e7603cc043808d083a44bc00184b51e7e3ee428e809910de101c03b84850871026632a8657096a3cfc7dc851d10de031403b408d813200240098d53011a30da043c0990012004c60b8087172103ce0028ea9001e004c32a86570c8e1e6488287a10e7623246738d07225e000c25a8fb90a3a21bc03b8485217a101c062c97f0a6a1f4a03bc6470f32433c30185c90bba206433040198026026432387a10d0a003c0708019018a01dc65c8b512a423422062c6470f421a1400780990012004c0818b2f2a422f9a03bc0990c8e1e6c009809f00061e8434287130dfa003c3e49193011a04548c48d5516ca03d404e40198c8e1e943928799219e1e6c38986fd013200240098d2d1812006466d406b821a0eac32b8005127a153477c92f526a608bc4908f6b2ab202c4062916b00d60d941b4406b927a08bc3ca8077089e01ac79585392255038632387a10d0a003c04c80131c66373c5d895211ab1027e009800909f230243238799219e1e6c38980dd19b502660098099013e03841d280f329d603ec0fc8e1f0c8e1e6c37e80090b7604540098ba304ca0bc4389937512fe4fa40aa924505262454093800e81f7027c07083a529d6004c04c800901e6191c3d086850f361c4c37e84f709fa000c6e592eb170630248c99199022a25fc07f93e901eb17bc0aa8293248903ce0ed800481c3027c002801303b64d9204fc0270009026600280090b820af4003408d8c8e1e6c37e87a50e4a1e6486787130031021e0098d3b25e2339a03bd3531d160bd202dc05b25fe14049888a9280b7302c9888c108077191c3cd86fd23260d2a019c63f04e2464c1b3402380263bca00cc0f52325004e00c8013096a023200ec4b5096e18642e087890935004e00c8013003a008c09f863f09f2000c26c802f80ba14dc28e8fb9025d008e00c8f3f0119007600c82170c8e1e6c3b480f28033004c00e85c1057a04e42ae8018803b008c09f82170c8e1e6c3b485610a8a46cc00985c1003a187425b84b50eda1e0ca508087013d0076011813f042e0acc323879b0ed2159c20385610a8a46cc9a49357098e0024323879b0dfa04fc10b801d29423e5434040238aba01dc009805d0b82016c19383150c3a191c3d086850f361da43cc816f0076))) (q (q (ReplayFast.packedGroup 6 0x4160bc8161020a03640a04161800e006c00c83ab076a006c1ca81fd0c21041620a8e4c8033011420a80bd020a087c00c80e502f203640a081610c7606940c180eb037e0c5458641bf843e1d6c19b41a58c324c8a0c1c0190189058604f81fd0f5100660b081050306074400d80fb008a02f410f91930e021a1437780f505de0f1415085ef003243da0c1c161236a07b20b0c045017a041410f91930dfa1c7c37d90cf0e021d840b086db275e05540a3817b236a4a340a04161820a011405e821f003643dc075813e828f18b432f85050a22007a082c01b008a02f408480a900760414010812181b618b403181610306045c32f865d0a0a144428b82c9003e055436d86c71e4a086c11180d7028d036e3ec80d30a0a144406d41178f621ee437e87130e4a464c8cc91f129ce0f0c10d8041022e0b140d2837a808b00240b9812502a213e406c8141008a054405e80eb0042006c0b983b502420e5483a813302d6050c7dd41bd820a02f410f82188037006c26c419f805e061c0f3801f019e067c4174197805e075c0cb8428837300bc2b241ad81b205d20cfc0c1224d066e2e083ab0e260cec8f881e903c609f41b58486828f045c145413581b2074a088c4f7012903be0f48f20804f13040c38027009d0206040810701dd03a6077812921163fec2729086819b07bc74f40a181420232053c3170c5e444a045d0171d2639640a7915d1ef1021e7eb84c51f2607fc0a490c32065020e07590ae808b05440098033010606e4022808681070544754868f010613a2043c4e90d1e00bc2a9863b0c3e0c5404e8083009e033c282815502e60e740bb862d04fa21542534083833e004c019802f0aa618ec30f832f25ce029c6b68177000e048c26387fd296a4ff40934075805e4b9c31d85530b7e02fc04580a72211011638c87b9005e1a3c04e8045009e141482b865e808b027401787190f721c5c34287450e2a1d0c0cf8443014e35b49ab817302ee011431680bd0cba03ac280856727fa17bc7b4845e80b70224067403f81061faa013c215211d008e9f6808c8037089400d83a51f8e008c36a8387131a49d200dc4d70012008c282803f070e001c00d92752286021c0aa8027013a04848d38124804f009c79286fb01ca426c04f403f8046135c36a8006804f06b419c402389ae008c01f82fd0616001c0438f6f037a016c1de4023845200fc013830b061a19bc2a184a10df211c405c8023026a0ad432b9238807f135c1868027061619bc13183d3028e00fc06180750942150a03ac1bd010e001a01fc2fd0cde1fc4011859b08fe5002013c03f09ae0bf41858303061a002451980270b7e0da403a83d507a2544c0669490807f135c0a0830d05ca002405e8547007e027434780e902e61e143b280d9109500fe181830d05ca002426b801b007e0444380932b233202a2088c7610d0a4a349ef81da807f00fc08240e9813a4f7c347408f811e441a02dc82d0269014e347817702a1006e08a866f00360c2411294b503d60e940cd8053211250dc26394410bf206ec3a740538036045411281eb00a60e940cd94b5061204442638387060248aa00dc11509ae006c003805389ae52d40f583a5008e066c78c80e8803708a433780530a860e1ca92866f00a6150c24284d7022a0084004822f098e185430c861d005e40e411981bf00b6006c0e182670b3a4bec0a0423389ae0084a5a804706a908c627c80f2845f014c26b80210cde150c379811506a9006e00d851100b5070e18d81c31cce052474041c3822a04b40a7858080a7014c1c38112813740cc81881291d05014e337811500a6131c30e86150136135c0108535038605247e78fd702ba3f520e1d033205605748184053822a0894a5a8053287a19bc86c82b122d649d40588387038508a60f5822589ae001a02dc09d0232016a110d0f703f1085684884e51ff9084e77c8006841f143431942059c4e3b0c688420187260b820f7c1292125077e0a8805901d602f20ebc02f009d003e21e800e83a710e400741c7887e003a0d5c441001d060e20b800e82c31064007415d8862003a097c489001d04b6219800e825310d40074107886e003a037c06f001d03e6204800e81b31074007400389e6000a067c4f50005032e22680028177058400140a7889e000a050c51f0005008e0618022803310c400c4087a87a1622011c0b90681006606780a680270814009820f0d1d004ea2480bd0032172400981508033080404e9449017a0494010817318d6003c07c812129fe0502009c00f013a123c2c3860923ed001e0098501001205441108007019604fa003c0090032074c79f80068033004c280800902a208540e9815d0442092c37d88910041004e00480230142021c009825903a612d405092e70c7602ec0968215003218b40978f3f0442036408a897f2606003c0b5848f038e47dc87785c92a01021e00c81d3042a008463580868177074c25a80a10356060409480090046016405e821f0cd6159437681df01761dda066c02b02b6050c07440a1819a0da40e984b507fa041c00781d7042604bc0508f1d030613147c641078356033402c812d03a6003c0a082150b9618ac2808019091e1d7c25387850a0a1ce43b281ef0a8a041c2039460820f259c22785bf1e7e25fc2b9810726fd07be0a081ef109503361098141017a) (ReplayFast.packedGroup 6 0xdcc24e8def0bde1e1439c813503a606ac713806d0c6e4f9c066826320e501960758dc680b3135c002405587160012029d3390009009e00284272576423200ac0050726014c0138015127601fc0024015800a014c00a86f309ae1274002933900b100560028389000a014c2628027002a135c1df805504723e04395935d0232117407f909280b700ac53d82d280ab0014013805309ae015487a90c31fa20164080899f000a014c861802709ae07c4a028ee908aa007c151801b02b2402202cc005280a080202ac005004e014ca02942f098a135c02a93eb061a484202ac101133e015402c80d91445016696f8a4680ab3e2c78d817d2059014e0028027002a0e241c994051d8a1854309805300aa016448583db0ada131c8a1877502b6550a02cc0051d8a185418581c1000a3b1430a84c7000a01641e3838900a60e4ca028027002a056c16992830b7e1dd202cc00500aa014c76286130c2a50141c98389004e005433483df0cae131c2b6815b0eea0b4a02ac0050726501401384d721ea10b402a91c3061a128c0684055800a009c26b81f11d8a1854a02839307121acc77440539fc20012028d1db2a4d009e0028393004d00fe01f8ea702ba3ab2022d0b5025a3ad201fc107025242b2013c005007e19a43288615098e048c1d28659004e07841ef83e503760ac40ce4027800a19a41d28389056a0014022803f0cd2194430a84c709ae45f40cf8281004d011600283a50cd219641c484d7008a17e402a93ef116901161b68004804f034487781870102009a01fc0050726001426b8389109a19a495e951305c21274a17803b819a4232019cc1b188a083c5e34031800a18dc4b193e721f900865238a5b0a1a0a6200dc01b28ba293200dc5110035007614c8c9b0a1a32aa00dc50b1469001e0fc83911d762bca002c0072892001200cc0d90a220c6a003c0090036001c09f80050426001c00d8501013213e40178165000a05dc03480fb0c5a06342df854d017e006403a81410b9647da00cc021003601a408681b3072a467a003c007000a24f400293dd000a006401780311df2006c00e809508c615ac019802b020601ac067847b1fa206648e7916d016202bc8f48f6b00ea00841ca808a8067001400c802f00624dfa00ec019005e0074018c08500b5007608f937f0009006611884f902ae13e406284f9000e001400c8137029a016403d4019800a05cc2888ef90fb20bbc3474005800a1362009c5c1032d00160048019003a004c7e391b5003a001c0108009003205cc0ef8151013a00c400280bd028238fc3b3876f0ee2433c39e8725028e003c0e983c3031e06440a7845b1d95006605e801901e603ac019801d000e05bc0c081bd21ed0066019801d000e05bc05e803f029a03ac0c08019007500fe019801d000e05bc00480050c5a00fc02285110eaa133a022c0bd00ca06040b1403f80660074003803101b600842f28005017a13e42108065043e065401f815529ce1c4c028403f8c5a007c0a385050f621ecc3dc86fd0ea61c948cc94df09a900ce00e8007001200c405e80e502f20314092862d084213e4054802f043e159439087b30782197417285c90e5e3f1a00ec009003a00cc01f8053008a001a029c0bd01e606f407590f6806700c4019805327fa1a3a022c01d006200fc022814d02ae01ee09d82ef01b5011605e804502f6076c27c80658db606e40aa87b3028d011605e80eb000a05dc27c81d30e6e1cd43b487130142433c2af865701a900fe01880bd0152031405180eb02ee4e4200ec031000a02f40098007004200fc00e80c5014603ac0bb852503a6050439a873f0e7a433c127878b00ca027a00ec3ab002600c405e8045029a04c409d862d01b601ec0a080bb080e03e406591f70b92121c00e827d01be131a065c12f0bce045c32e40bb800a066c39b87b103a6179c32e4045802600c41d5829109f201140bd819301b60144050c7130676539c0aa8539003d0146316871f0f620f0c32e865f01ae072416485150311011605e80eb00620eac002817700f6011201fc3ab000a02f407980bb01ea03ac0bb81d30e6e1cf43b4878b1c7e17a402881408063001c00d8031007e05c405e813f01f600140758009024e10840b281770a4a01160e9814103361cda01fc01b041500c600d813f017a002409380eb003605c40848019843e43da002c01b007e00640228333000e0284002803101b9001601f81e50142032c00380190756006c02284fd000a059a050c0a11d52037600d803f000e156400c40cb807e05d2050c03f035a050201fc00700320eac01f80a10177006c1da81cb072a1842050c03f01e613e40038019007e032c06e81ed04b2105431d80ef030a154c2d0920f0176028206ec007007e03840c28021020a011420a80bd022a466438086fb0ec21c1494e80dd01e603ac71f81410aaa4c8a065c03f046200ba01fc03f020a001c00c83ab008a04840658141003617843d887b906761c940e283c301b201a2090c01b040e0ed41ca865f20f21ec429c833a819700fc082800700320114a7f819b0b924f6a01fc019000e00842358505020a0eac00d804500c602f40b0851103ae007c04480bb024204fc07590f7042e032c17d8f31239a0a2401f41618a0a14b40b7801b00d2053427c801f030205540bd86c701a6035c0e482eb0549)) (q (ReplayFast.packedGroup 6 0x35c37e910d23360a7436486f7036e076417b848b25f5003601f804480070164001801504b2005c73b800d023e0042006c003001202d40064011800603940088376802f005400180091c9e0036092800c802b000c029849d212600542ae800301ca00241f68027001a00ac0428017004a00a40448e4f1ffe03a200ac015025a000a00ac0150fe604f400140158006039400a812100c9005600a800301ca00241f680270056003400b8025005202ac05a80b70172393c49f8fff1e0e02fc00c402b8006002400f80850019009e001800914ae003200ac2991c3a02847178697149d000e00a812f01e2000c004950b028a050c02d80c1060e3ba200ac003028600b408593ed01de187c2a98003028600ac0a280c1005a03bc8ef80c30216068c8ec91db002a096c2f193f3004d00b60018143005a00ac0a281a3018603048ec91df23b6005404f80e104b6178c2178027a0a641f47498f7920ee405c23682cf006a053c0264015aa16000e00a80f100b2127400a8037024e194c2a5856d01c2019c01380590062397c877923f084a02e49bf86b90006047484a4031802a00dc033803104c200ea01bc01500ce08d407880590072012c01d87b7006d012e00a8067046a03c4071842d00ea09e201cc05900ce005407886c50072012c07391432126051c076907680cf0054049806b26e215d416980671cc901ae00a80930ca6027c3098571285e0164078849d2126040426280cf023203b40544037818a3ba2013c069002a03c402c802701c2049c2a580930ca615b426293e7028e3f147c082610505009e03580150532009c03685bf006d01b627b8009002a03c46448c1b1476054415d406b802a03c402c806480cf096c0589512806f005407885cb21322874a24854d00ce048ca164027802a03c402c8deb0b9641ec09f9098802b01640358147001201ac1b3808b00b2005451b89e70176291428680ea802b0054004806b06ce00dc02c806d148e28d44f2854701b2043c01389b680db01b4810852f212901b6982907a802b00dc02c8103085a01ac00a810d2126034403680cd0201034602c810d006e040c216803a802b131400a80d080d700dc02c80ff020601ac216810d023213140684119a126040c21683f72186050483a40cd885a037c09092c90c2a0c3c26384072a26033409d410d80b2005207fd0211f8a164c07f865b02923e02054cfbf0152406a07fc0370b2600e4849908d01db05747e29021210a052498740a982923dea045c0a9011600dc02c80130232075407f80d9204203b484640ff80b2043407f406580261274032909281ff004c07f8dfe821b022c02c80130232075408680a901be32346fa8547021e3f148108b99258202f208cca3d021a016405480d914aa27ac2a3810f1382051c013c0df0b8a009a086c0a9011600dc02c800917960d9c009800903aa307c06c81331f7e3e6c076c103085902a6054803714b502a6045803700b232ac1028298811701a405480ed011503fe07f810c81db00dc02c80ec821b127484940ed8266021c04184f7005e03640278fbe81d70c5c9ff92e9055e0b1a01bc03700b204bc24e80eb212604e407f813719020c5c0a394ef1b5d031607680c48213043408440eb801212740b69092806f0164097814d006e03ac7e2849d2126051c09981771b5103ae02c8c991f02131484280eb18f500de02c80090722038404f811502a6279408c8a9f1f8a052c74f8047006d054e02c812f028e0164009800907220544140940d026604747e141518c5e0c5c08a80951f8a04cc0a480690236085ca979112829b01640978c9d149237ac09980cf1f75051e24e8101212505060ae908c827f46048f1413ba0fe544c74b406ba28601aa027d0ef2532013a09bc0650025047628385110025011602290ae800b162c00240f181e20012049c11d0009005600a8092826b00548384131892e001202bc01500ad04be2138004825b17c4002412b802a146a094c203000900de00a8036824f258c00241258cc60012091c0152a2d04868918004823f00548d4411782a60012086c0151409042600a9508820b0054a864103802a514a07dc467000903e600a83ca81eb199c00240f38c9a0012077c6490009039631c800481c318dc00240df8cca001206ec015152d035600a8ace80d3005403440cf802a0ed2065c0151aa9031600a8312817f00540fa40bd802a07ca05dc015141502be00a8a088153005450840a3802a2faa050c0151aa5027e3288004813b00545b24099802a2da204bc01518bd022e00a8c64810f00546ae4083802a3542040c64f000901fe00a8aaa80f7005465e4075802a4952035c0152451008e002838b2536044c011406581fe515a009c005002603c47118065000a00241c880131fb2001400a8a4d1bde03c471186651aa21c3c0998ba90d6e171486d8b0e802700241c8806b1c4601d42038221002a00149b18075080e01ac7118e291aa20e441b9939117520eac24e82170026048c04b81a1038a1e3417282c10ca61e1c0af80871499004e0fc801500ea01ac1c88e231c520f3c0b587c5080e35441b993911752371c03d87691c7e13e40098e2680f700145268def12e61c1c94e812b194101d60358e231c5212741b980831b8d01ae035840706d101ae1b480151c52354403582ef28922ea2035c0051c52) (q (ReplayFast.packedGroup 6 0x544a005c2990a5a1434010801d1a223b0c04340078076033c01684c5001a00e40e080058062011c01f80b101664b249118209005500060008059000d0006078800500160a6402c800900d207e46428def07223bdc6f39411000213ec962877f1cf600543dc81dd0021001e00580691bde3214a088009072200b46f58025001e001c011865d0b9204a402e8de7269e2e3a012cdeb1bde321403482992622008c51a401788e602b2009c53d21462c64854811d0996000c7e5400b80b2163c02c8017289607e406780130c5a00cc06d800b023a42a2005c013066607e4067801f0006055401280490d8e539c38a87190e121ee432e865f08de002c0d482b929aa27940a48fca8067025c0578add12de007c7398706802f1414a2580170106025c8838133015d005e0fc85050666033c009862d01b6197c3d887b90dfa1c940ee82f10b760f0c02080d70422044c7e5400f80b24ed451a400b801e000400c85cb001612642e49351127a09f410b944d18a5003e00080190b96002c651800f16862a942e08054801f00042a380190b96002c24c821f0ac21dc4381919318a5002e00c800a8003002400b80010b96003c0514017800200241b383570b9615dc007803318360e4409980d901ea023c13f85050a221c841e181c50a86000c1618fd4801f0d5c005c5770b92037c2de85fd0bfe4aec01b8905252201649f74001800201142be800b009a12a42a3857700d212ac25684af00a6101c71f804b0ede1dc4111823d0e7a1c0c346910d009e003c00b80032635014e25584a906ae449426386fb23b6433c0278fd50992446a026c547062e18ac34886dd0d3a1bec3a88407221a045404a84cf00d1012e2b19330802f074c8dc800e80170114030800b0002151c18b85d10b96174c315804d28fa015c025871f0dba132400b404580020c5c2e9804521fe0fe405387070e121bf43909331078205fc00840458002151c18b862b00d203642c287790d120d72005d3f500030d5c2e585770b92000400580cb01be16f42ff85fd05fe00e401b80bb008a15f4029807d120a03e40da89011fa9014e239927d085e0ffc2d94045801600042e485cb019602ec06f85bd0bfe00dc01c82ff0c560d5c2239055022a03e40da8354801700042e580f10b924d4413e82cb0df6460c862807a8003002c16583170df60c4438290ff0c56174c2e8800100c215e4122804528fa1c843d983c30782446c17681a9062e14bc029910d0df61d3426484dd0549014e0a4817f057d011618b87070d121c2437e86dd0f721c84998910d01ee446c1e183c1043a06a4176825505161d5c25684b10a5e1462005c001062e172c2e4804521fe1c2400587211a120f0406f82a6808b0c5c2e885d30c5615e402987150e260c44384871f28fa0f0c8cd804480a718ac2e985d1000201842bc805300b60a8c862805f05264ba202dc62b0ba6174400080610af2014c1208357019e0a442e580232236016c02fc505062e463444b81550e3e1b74a3f84a90119016e2bb8d090c6a2412029c317066e046c3d493ff23da1bec0d482ed23061d3407e84c9045a075415284e3231a339a022c3170e2a1c6438983110ed61ee438f910d01ee446c1e180730781002e38387090dfa1c4c390829e8003172c2e480010016032c08b809c801703c4a24809880030c5c2e585d30c56011402f8001001602941b087a90e12089c39086d320220f02022c5cb008a0c5c2e885d30c56013487f947d0af209142be8057035e012c38f87210dfa1b7439c8339266203dc02082270d9e1abc0e6823d290a01bc1f5800e80970f0c02983c0808b0c5c2e885cb0ba618ac2e480450095015e737805325d1011607881171372215c022404b809651244de88590089012e4ba8a51008b01344b7401780d218ac9fa83170ba2172c2e985c9009601842be804d28fa005c1e0871f0e421bf439c833900ae011406f814b0b7a17f424281c680af01a45ca85c11476461c57c8055805a436a00bc0690c56174c2e585d127ea012c030804d28fa09142a3831700a60f0c737871f035e1bf438986dd067203dc00b8ceb147651fc75d8f5e802f1744034862b27ea174c2e5804b00c20134a3e80531cde0c5c1e1871f0dfa0ce42a386dd0236172400b811709fa2df2029c1a702d1013634487090f721c8432f83c3018e0f02025c547062e18ac053835d058e06a438587090ec61c842c283c100c605a2022c0f101be01a4004811706ce28dc4d985bd043e17fc17291ec80470c5c3d887b30f721bf438487250672537ca3e40038046000a01fc267000500ee0798002807309bc001403784c6000a018c26d000500b60408002804f0164013402ba0aa3c5c822869b20dd00a684f90a7020e3a92013c003000a015c2a98103026a0154004802701c202b42cb922304ce003425f816b0419009e0988002804b0e4436d81f880330154001401788de13240d780f70ed2088c10d84dd1c7e14641f5822b0eb9005612382c90a4d00462a380110436088c06b8015043e0c5c317801700c2018c1b0870b0ec6161200bc0d7002206a418b818903f64c44365852f0f621ecc0ec86fd0e1254da00ac1a9062e18bc237850f24ca1ec43d986fd0dba1c24886947d02920a7436485f48023151c18b862f27fe446c1639107151239bc10d821f04461ec40308247034e) (ReplayFast.packedGroup 4 0x32033c000852d0006009c0818135289e10b400290a90a1a142c00f81d703621f7c082812a800b000c000852d017a040ca278135004e033c21680052152141c005801f03ae03640c587df01f604dc8504005800214b40018103289e07140348c8d19de1c440aa84f7003d000e000800500061bcc32d81108007001c00280cf001a1314004835500064a6c20f807680130014006853d098a001c00480010a5a033c1518367002642a485190271f0e3a9403489e3147a006c0d4803500e2034c0648078801b001c00280cf001e004485480010a5a006c0068108802300140078007000214b406781d5039e01a4008800d00a2141c021401180fe035495780dc801f00ec004801703ed003600f8095031e03ec24e4007800a00042968b18800b000429680050502452401780072a260702003c03b000a000400380cf013614cc85340078012475c8f94005800214b40678005097e13049f6802f0052011c78b94c12152409c7e58f87023a0242002c005000e15dc00080cf001a00e40238031007e00aa003c03b0012000406790ef03ae02b405980c3028a001ca89852d007a006c8544007838200a2002c03b001200148eb842a800b00040678007098e0014006c09b214e14c485440058076033c0168039000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30809 : (runProg 6 (evenMask 217) (s30809,get4 s30809 0) p30809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h84 h93 h100 h102 h106 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4044 u76 76),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R Z4826 u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R (R Z5362 u100 100) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2927 u116 116),(R (R Z5816 u107 107) u127 127),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4288,(R Z7742 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z4940 u100 100),Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R Z5461 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6790,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4490 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z5031,Z1217,Z1217⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5569 u93 93),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3568,Z6975,Z3568,Z3568⟩⟩,⟨⟨(R u46 Z667 46),Z4721,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1393,(R Z5261 u102 102),Z1393,Z1393⟩,⟨(R Z2634 u52 52),(R Z5680 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3826,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4087 u107 107),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z883,(R (R (R Z4848 u76 76) u100 100) u127 127),Z883,Z883⟩,⟨Z1788,Z5390,Z1788,Z1788⟩,⟨Z3018,Z5841,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u102 102),Z4343,(R Z7777 u31 31),(R Z298 u102 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4960,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5493 u127 127),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3384,(R Z6849 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u106 Z476 106),(R Z4535 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1251 57),(R Z5055 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5593 u100 100),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3616,(R (R Z7029 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z704 u110 110),(R Z4745 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1539 126),Z5290,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2665,(R Z5705 u100 100),Z2665,Z2665⟩,⟨Z3862,Z7199,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4196,(R Z7528 u28 28),(R u1 Z43 1)⟩,⟨Z917,(R Z4881 u76 76),Z917,Z917⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5411 u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6716,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4392 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z4980 u102 102),Z1128,Z1128⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5520 u93 93) u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3447,Z6890,Z3447,Z3447⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4604 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1317,Z5216,Z1317,Z1317⟩,⟨(R u108 Z2499 108),(R Z5623 u107 107),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3663,Z7057,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4783 u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5319,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z5732 u102 102),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨(R Z3973 u76 76),(R Z7252 u28 28),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R Z7657 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z4921,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z5437,Z1977,Z1977⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6757,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4434 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5001 u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2302 46),(R (R Z5540 u93 93) u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3519,(R Z6922 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z629,(R Z4647 u127 127),Z629,Z629⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5652 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3754,Z7090,Z3754,Z3754⟩⟩,⟨⟨Z787,(R (R Z4802 u76 76) u102 102),Z787,Z787⟩,⟨Z1656,(R Z5343 u107 107),Z1656,Z1656⟩,⟨(R u117 Z2864 117),(R Z5793 u107 107),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨(R (R Z4003 u76 76) u100 100),(R Z7297 u28 28),(R (R Z4003 u76 76) u100 100),(R (R Z4003 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4057,Z7389,(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R Z4831 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,(R Z5367 u102 102),Z1715,Z1715⟩,⟨(R u57 Z2939 57),Z5821,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4307,(R Z7749 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),Z4945,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2036,(R Z5478 u107 107),Z2036,Z2036⟩,⟨Z3339,(R (R Z6816 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4502 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z5037,Z1223,Z1223⟩,⟨Z2403,(R Z5574 u93 93),Z2403,Z2403⟩,⟨Z3575,(R (R Z6990 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z680,(R Z4731 u127 127),Z680,Z680⟩,⟨Z1427,(R Z5266 u102 102),Z1427,Z1427⟩,⟨Z2651,(R (R Z5686 u100 100) u127 127),Z2651,Z2651⟩,⟨Z3830,Z7152,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4096,Z7461,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),(R (R Z4853 u76 76) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1814 u100 100),Z5395,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3022 57),(R Z5851 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4359,(R (R (R Z7794 u31 31) u52 52) u116 116),(R u7 Z317 7)⟩,⟨Z1108,(R Z4965 u127 127),Z1108,Z1108⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,⟨Z3390,Z6863,Z3390,Z3390⟩⟩,⟨⟨(R Z487 u76 76),(R Z4545 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5197 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5600 u102 102),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3632,Z7041,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4750 u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),(R Z5297 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u117 Z2755 117),(R (R Z5718 u102 102) u107 107),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3868,Z7214,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4211 u102 102),(R (R Z7576 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z4886 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),(R (R Z5419 u93 93) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u108 Z3103 108),Z6733,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4400 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R (R Z5525 u93 93) u100 100),Z2202,Z2202⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩,⟨⟨Z547,(R Z4614 u107 107),Z547,Z547⟩,⟨Z1328,(R (R Z5223 u93 93) u100 100),Z1328,Z1328⟩,⟨(R u57 Z2515 57),Z5627,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,Z7065,Z3696,Z3696⟩⟩,⟨⟨Z764,(R (R Z4787 u76 76) u100 100),Z764,Z764⟩,⟨Z1637,Z5325,Z1637,Z1637⟩,⟨Z2825,(R Z5738 u102 102),Z2825,Z2825⟩,⟨(R Z3984 u76 76),(R Z7262 u31 31),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4259 u93 93),(R Z7692 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4925 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1992 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R (R Z6762 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4463,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1186,(R Z5007 u102 102),Z1186,Z1186⟩,⟨Z2334,(R (R Z5554 u93 93) u107 107),Z2334,Z2334⟩,⟨Z3527,Z6927,Z3527,Z3527⟩⟩,⟨⟨Z647,Z4663,Z647,Z647⟩,⟨Z1377,Z5244,Z1377,Z1377⟩,⟨Z2596,(R (R Z5657 u100 100) u102 102),Z2596,Z2596⟩,⟨Z3776,Z7106,Z3776,Z3776⟩⟩,⟨⟨Z799,(R Z4811 u76 76),Z799,Z799⟩,⟨(R u1 Z1663 1),Z5347,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5797 u107 107),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7305 u52 52) u116 116),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R (R Z7421 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4837 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),(R (R Z5372 u102 102) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5827 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R Z4316 u93 93),(R Z7760 u28 28),Z269⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨Z2044,Z5482,Z2044,Z2044⟩,⟨Z3353,(R (R Z6837 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4510 u100 100) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z5042,Z1228,Z1228⟩,⟨Z2413,(R (R Z5580 u93 93) u127 127),Z2413,Z2413⟩,⟨Z3589,(R Z7002 u31 31),Z3589,Z3589⟩⟩,⟨⟨Z686,(R Z4736 u76 76),Z686,Z686⟩,⟨(R u84 Z1435 84),(R Z5279 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2657,(R Z5691 u100 100),Z2657,Z2657⟩,⟨Z3835,(R (R Z7161 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R (R Z7472 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4858 u76 76) u102 102) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,Z5400,Z1819,Z1819⟩,⟨(R u57 Z3032 57),Z5860,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4367 u127 127),(R (R Z7815 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z4970 u93 93) u107 107),Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R (R Z5510 u93 93) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,(R (R Z6872 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z500,(R (R Z4549 u102 102) u127 127),Z500,Z500⟩,⟨(R Z1282 u93 93),Z5203,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2463,(R Z5605 u102 102),Z2463,Z2463⟩,⟨Z3649,Z7046,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4773 u76 76) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,(R Z5302 u127 127),Z1585,Z1585⟩,⟨(R u117 Z2764 117),(R (R Z5723 u102 102) u107 107),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3882,Z7226,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4224,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R Z4891 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u102 102),(R Z5425 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6745,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4415 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z4991 u100 100) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),(R (R Z5530 u93 93) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4620 u107 107) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),(R Z5229 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2542 121),(R Z5637 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,Z7070,Z3718,Z3718⟩⟩,⟨⟨Z774,(R Z4793 u76 76),Z774,Z774⟩,⟨Z1646,(R Z5332 u93 93),Z1646,Z1646⟩,⟨Z2842,(R Z5745 u102 102),Z2842,Z2842⟩,⟨(R Z3988 u76 76),Z7273,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4267 u100 100),(R (R Z7716 u52 52) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),Z4930,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2007 71),(R Z5449 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3315 u127 127),(R Z6769 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z387,(R (R Z4471 u100 100) u102 102),Z387,Z387⟩,⟨Z1198,(R Z5021 u107 107),Z1198,Z1198⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5559 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3534,Z6934,Z3534,Z3534⟩⟩,⟨⟨Z653,(R Z4671 u127 127),Z653,Z653⟩,⟨Z1385,(R Z5251 u100 100),Z1385,Z1385⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z5662 u100 100) u102 102) u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3783,Z7113,Z3783,Z3783⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4817 u76 76) u93 93) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1675 1),(R (R Z5352 u100 100) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2908,(R Z5802 u107 107),Z2908,Z2908⟩,⟨(R Z4026 u76 76),(R Z7334 u31 31),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u100 100),(R Z7445 u28 28),(R u65 Z21 65)⟩,⟨Z871,(R (R Z4843 u76 76) u100 100),Z871,Z871⟩,⟨Z1770,(R Z5385 u107 107),Z1770,Z1770⟩,⟨(R u121 Z2961 121),(R Z5836 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4327 u102 102),(R (R (R Z7768 u28 28) u52 52) u116 116),Z294⟩,⟨Z1088,(R Z4954 u100 100),Z1088,Z1088⟩,⟨Z2064,Z5488,Z2064,Z2064⟩,⟨Z3375,(R Z6842 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z452,(R Z4523 u102 102),Z452,Z452⟩,⟨(R u57 Z1242 57),Z5048,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,(R (R Z5589 u100 100) u107 107),Z2423,Z2423⟩,⟨Z3596,(R (R Z7014 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4740 u76 76) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5284 u107 107) u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2661 u116 116),(R Z5696 u100 100),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,(R Z7178 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4191,Z7496,(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R (R Z4871 u76 76) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5405,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3048 121),(R Z5868 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4376 u93 93) u100 100),(R (R Z7830 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1124,(R Z4976 u93 93),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5515 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3437,(R (R Z6883 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z514,(R Z4595 u107 107),Z514,Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2487 108),(R Z5618 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3654,(R (R Z7051 u52 52) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z742 71),(R Z4778 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5311 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z5727 u102 102),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3886,(R (R Z7246 u52 52) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4241,(R Z7634 u31 31),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z4896 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R Z5432 u102 102),Z1937,Z1937⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6753,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4424 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z4996 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R (R Z5535 u93 93) u102 102),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3501,Z6917,Z3501,Z3501⟩⟩,⟨⟨Z609,Z4628,Z609,Z609⟩,⟨Z1355,(R (R Z5234 u93 93) u127 127),Z1355,Z1355⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5642 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3743,Z7075,Z3743,Z3743⟩⟩,⟨⟨Z780,(R (R Z4798 u76 76) u127 127),Z780,Z780⟩,⟨Z1652,(R Z5337 u93 93),Z1652,Z1652⟩,⟨(R u117 Z2852 117),(R (R Z5752 u102 102) u127 127),(R u117 Z2852 117),(R u117 Z2852 117)⟩,⟨(R Z3998 u76 76),(R (R Z7290 u52 52) u116 116),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4278 u107 107),(R (R Z7738 u28 28) u31 31),Z194⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4936 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z5456 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,Z6776,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4480 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z5026 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5564 u93 93),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3550,(R Z6950 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u46 Z659 46),Z4688,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1389,(R Z5256 u100 100),Z1389,Z1389⟩,⟨Z2626,(R (R Z5675 u100 100) u107 107),Z2626,Z2626⟩,⟨Z3792,(R (R Z7128 u28 28) u31 31),Z3792,Z3792⟩⟩,⟨⟨Z811,(R (R Z4821 u76 76) u93 93),Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5357 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2920,(R Z5809 u107 107),Z2920,Z2920⟩,⟨(R Z4039 u76 76),(R Z7354 u28 28),(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4046 u76 76) u127 127),(R Z7364 u31 31),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4827 u76 76) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R (R Z5364 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2928,Z5817,Z2928,Z2928⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4291,(R Z7745 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z4941 u102 102),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z5462 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,(R (R Z6791 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R Z4492 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z5033,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5570 u93 93),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3570,Z6976,Z3570,Z3570⟩⟩,⟨⟨(R u46 Z670 46),Z4723,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1421,(R Z5262 u102 102),Z1421,Z1421⟩,⟨(R Z2635 u52 52),(R Z5681 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3827,(R Z7136 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4088 u107 107),(R Z7455 u31 31),(R u65 Z27 65)⟩,⟨Z884,(R (R (R Z4850 u76 76) u102 102) u107 107),Z884,Z884⟩,⟨Z1791,Z5391,Z1791,Z1791⟩,⟨(R u57 Z3019 57),(R Z5842 u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4344,(R (R (R Z7780 u31 31) u52 52) u116 116),(R u7 Z302 7)⟩,⟨Z1103,Z4961,Z1103,Z1103⟩,⟨(R Z2080 u102 102),Z5496,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3385,(R Z6853 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z484 106),(R Z4542 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1253 57),(R Z5056 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2449 u107 107),(R Z5596 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3617,(R (R Z7036 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z705,(R Z4746 u76 76),Z705,Z705⟩,⟨(R u126 Z1541 126),Z5292,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u117 Z2746 117),(R (R Z5706 u100 100) u127 127),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3863,(R (R Z7200 u52 52) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4199 u93 93),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z928,(R (R Z4882 u76 76) u127 127),Z928,Z928⟩,⟨Z1871,Z5415,Z1871,Z1871⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6729 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4396 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z4982 u107 107),Z1129,Z1129⟩,⟨(R u106 Z2171 106),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3454,(R Z6891 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4610 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1322,Z5219,Z1322,Z1322⟩,⟨(R Z2504 u110 110),(R (R Z5624 u107 107) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3672,(R Z7058 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z751 71),(R Z4784 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5320,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2809 126),(R Z5735 u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3974 u76 76),(R Z7254 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4249 u127 127),(R (R (R Z7658 u31 31) u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z4922,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1984 7),Z5441,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3237 u31 31) u61 61),Z6758,(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4435 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R Z5004 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2308,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2308,Z2308⟩,⟨Z3521,(R Z6923 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z632,(R Z4648 u127 127),Z632,Z632⟩,⟨Z1368,Z5240,Z1368,Z1368⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3756,Z7094,Z3756,Z3756⟩⟩,⟨⟨Z788,(R (R Z4804 u76 76) u107 107),Z788,Z788⟩,⟨Z1657,Z5344,Z1657,Z1657⟩,⟨(R Z2876 u127 127),(R Z5794 u107 107),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7298 u31 31),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4059,(R (R Z7390 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z4832 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5368 u102 102),Z1724,Z1724⟩,⟨(R u57 Z2941 57),(R Z5822 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,Z4308,(R Z7751 u28 28),Z247⟩,⟨(R u117 Z1056 117),Z4946,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2038,(R Z5479 u107 107),Z2038,Z2038⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R Z4504 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z5039,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2404,(R Z5575 u93 93),Z2404,Z2404⟩,⟨Z3577,(R Z6994 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z681,(R Z4732 u127 127),Z681,Z681⟩,⟨(R u84 Z1429 84),(R (R Z5267 u102 102) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2652,(R Z5687 u100 100),Z2652,Z2652⟩,⟨Z3831,Z7153,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R (R Z7466 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R (R Z4854 u76 76) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5396 u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3029 57),(R Z5852 u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4361,(R (R (R Z7796 u31 31) u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1109,(R Z4966 u93 93),Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R Z5502 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z6866,Z3413,Z3413⟩⟩,⟨⟨Z496,(R Z4546 u102 102),Z496,Z496⟩,⟨(R u121 Z1271 121),Z5200,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5601 u102 102),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3642,Z7042,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4768 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),Z5298,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u117 Z2757 117),(R (R Z5719 u102 102) u107 107),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3875,(R Z7217 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4218 u107 107),(R (R Z7588 u28 28) u31 31),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z4887 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),(R (R Z5420 u93 93) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3104,(R Z6738 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z336 7),(R Z4403 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z4988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R (R Z5526 u93 93) u100 100),Z2207,Z2207⟩,⟨Z3472,(R (R Z6899 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z548,(R Z4615 u107 107),Z548,Z548⟩,⟨Z1331,(R (R Z5224 u93 93) u102 102),Z1331,Z1331⟩,⟨(R u121 Z2535 121),Z5629,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3697,(R (R Z7066 u52 52) u116 116),Z3697,Z3697⟩⟩,⟨⟨Z769,(R (R Z4788 u76 76) u102 102),Z769,Z769⟩,⟨Z1638,(R Z5326 u127 127),Z1638,Z1638⟩,⟨Z2830,(R Z5740 u102 102),Z2830,Z2830⟩,⟨(R Z3985 u76 76),(R (R (R Z7263 u31 31) u52 52) u116 116),(R Z3985 u76 76),(R Z3985 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4260 u93 93),(R Z7694 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4926 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),(R Z5446 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3304 126),Z6763,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4464,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1191,(R Z5009 u102 102),Z1191,Z1191⟩,⟨Z2336,(R (R Z5556 u93 93) u107 107),Z2336,Z2336⟩,⟨Z3528,Z6929,Z3528,Z3528⟩⟩,⟨⟨(R Z649 u93 93),Z4665,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨Z2605,(R (R Z5658 u100 100) u102 102),Z2605,Z2605⟩,⟨Z3778,(R Z7108 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z800,(R (R Z4812 u76 76) u127 127),Z800,Z800⟩,⟨(R u1 Z1668 1),Z5349,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5799 u107 107),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4020 u76 76),Z7308,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4067 u93 93),(R Z7425 u31 31),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5382 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),Z5830,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4319,(R (R (R Z7761 u28 28) u52 52) u116 116),Z270⟩,⟨Z1077,(R Z4951 u127 127),Z1077,Z1077⟩,⟨Z2047,Z5483,Z2047,Z2047⟩,⟨Z3355,(R (R Z6839 u28 28) u31 31),Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R Z4512 u100 100) u127 127),Z436,Z436⟩,⟨Z1232,Z5044,Z1232,Z1232⟩,⟨Z2415,(R Z5584 u93 93),Z2415,Z2415⟩,⟨Z3591,(R Z7003 u31 31),Z3591,Z3591⟩⟩,⟨⟨Z689,(R (R Z4737 u76 76) u93 93),Z689,Z689⟩,⟨(R u84 Z1438 84),(R Z5280 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2658,(R (R Z5692 u100 100) u127 127),Z2658,Z2658⟩,⟨Z3837,(R (R Z7165 u52 52) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R (R Z7481 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R Z4868 u76 76) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,Z5401,Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z5861 u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4371 u93 93),Z7824,(R u71 Z322 71)⟩,⟨Z1119,(R Z4972 u93 93),Z1119,Z1119⟩,⟨(R Z2105 u42 42),(R (R Z5512 u93 93) u107 107),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3425,Z6875,Z3425,Z3425⟩⟩,⟨⟨Z503,(R (R Z4551 u102 102) u127 127),Z503,Z503⟩,⟨Z1288,Z5206,Z1288,Z1288⟩,⟨(R u46 Z2469 46),(R Z5606 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3651,Z7047,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4775 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u93 93),Z5305,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R (R Z5724 u102 102) u107 107) u127 127),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3883,(R Z7228 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R Z4892 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,(R Z5428 u93 93),Z1928,Z1928⟩,⟨(R u126 Z3201 126),(R (R Z6746 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R (R (R Z5531 u93 93) u100 100) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3491,(R Z6907 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4621,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1339 u122 122),(R Z5230 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5638,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3719,(R Z7072 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z775,(R Z4794 u76 76),Z775,Z775⟩,⟨Z1649,(R Z5333 u93 93),Z1649,Z1649⟩,⟨Z2843,(R (R Z5746 u102 102) u127 127),Z2843,Z2843⟩,⟨(R Z3990 u76 76),Z7275,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4268 u100 100),(R (R Z7725 u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4931,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2010 71),(R Z5451 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,(R Z6770 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4477 u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,(R Z5022 u107 107),Z1202,Z1202⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5560 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,(R Z6936 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z654,(R Z4672 u127 127),Z654,Z654⟩,⟨Z1386,(R Z5252 u100 100),Z1386,Z1386⟩,⟨(R Z2611 u122 122),(R (R Z5672 u100 100) u107 107),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3784,(R Z7118 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4818 u76 76) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1689 65),(R (R Z5354 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2912,(R Z5805 u107 107),Z2912,Z2912⟩,⟨(R Z4028 u76 76),Z7338,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4075 u100 100),(R Z7446 u28 28),(R u65 Z22 65)⟩,⟨Z873,(R (R Z4844 u76 76) u100 100),Z873,Z873⟩,⟨Z1771,(R Z5387 u107 107),Z1771,Z1771⟩,⟨(R u121 Z2962 121),(R Z5837 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u107 107),(R Z7769 u31 31),(R Z295 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4955 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2076,Z5489,Z2076,Z2076⟩,⟨Z3378,(R Z6843 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z454,(R Z4524 u102 102),Z454,Z454⟩,⟨(R u57 Z1244 57),Z5049,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2426,(R Z5590 u100 100),Z2426,Z2426⟩,⟨Z3613,Z7017,Z3613,Z3613⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4742 u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5285,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2662 u116 116),(R (R Z5697 u100 100) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3859,(R Z7192 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R Z7503 u31 31),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R (R Z4873 u76 76) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1840 u44 44),Z5406,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z3059 121),(R Z5872 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4379 u93 93) u102 102),(R (R Z7832 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1125,(R Z4977 u93 93),Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R Z5516 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨Z515,(R Z4596 u107 107),Z515,Z515⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5210 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2488,(R Z5619 u107 107),Z2488,Z2488⟩,⟨Z3656,Z7052,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),(R Z4779 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),(R Z5312 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5729 u102 102),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨(R Z3895 u76 76),(R (R Z7248 u28 28) u31 31),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4245,(R Z7645 u28 28),Z88⟩,⟨Z969,(R (R Z4897 u76 76) u127 127),Z969,Z969⟩,⟨(R u46 Z1939 46),(R Z5434 u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6754 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4425 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z4997 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R (R Z5536 u93 93) u102 102),Z2295,Z2295⟩,⟨Z3503,Z6918,Z3503,Z3503⟩⟩,⟨⟨Z620,Z4643,Z620,Z620⟩,⟨Z1361,(R Z5235 u100 100),Z1361,Z1361⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5645,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3750,Z7077,Z3750,Z3750⟩⟩,⟨⟨Z782,(R (R Z4799 u76 76) u93 93),Z782,Z782⟩,⟨Z1653,(R Z5338 u93 93),Z1653,Z1653⟩,⟨(R u117 Z2854 117),(R Z5789 u107 107),(R u117 Z2854 117),(R u117 Z2854 117)⟩,⟨(R Z3999 u76 76),Z7293,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4284,(R (R (R (R Z7739 u28 28) u31 31) u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4937,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5457 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z6783 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z401 1),(R Z4485 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),(R Z5027 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5565 u93 93) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3563,Z6959,Z3563,Z3563⟩⟩,⟨⟨(R u46 Z661 46),(R Z4692 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1390,(R (R Z5257 u100 100) u127 127),Z1390,Z1390⟩,⟨Z2629,(R (R Z5677 u100 100) u107 107),Z2629,Z2629⟩,⟨Z3821,(R Z7130 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4823 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5358 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2924,(R (R Z5810 u107 107) u127 127),Z2924,Z2924⟩,⟨(R Z4041 u76 76),(R Z7355 u28 28),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4047 u76 76) u127 127),(R Z7365 u31 31),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4829 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5365 u102 102),Z1706,Z1706⟩,⟨(R Z2929 u116 116),Z5818,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4303,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4943 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2030,(R Z5474 u107 107),Z2030,Z2030⟩,⟨Z3335,(R (R Z6804 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R Z4494 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5034,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2401,(R (R Z5571 u93 93) u127 127),Z2401,Z2401⟩,⟨Z3572,(R (R Z6980 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z673 u30 30),(R Z4727 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1422 84),(R Z5263 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2637 u52 52),(R Z5684 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3828,(R Z7139 u31 31),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,(R Z7458 u31 31),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R (R Z4851 u76 76) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,Z5392,Z1803,Z1803⟩,⟨(R u57 Z3020 57),Z5845,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4347,(R (R (R Z7785 u31 31) u52 52) u116 116),(R u7 Z303 7)⟩,⟨Z1105,Z4963,Z1105,Z1105⟩,⟨(R Z2081 u100 100),Z5497,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3386,(R (R (R Z6854 u31 31) u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z485 106),(R Z4543 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1254 57),Z5195,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5597 u100 100) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3619,Z7037,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R Z4748 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),Z5293,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u117 Z2748 117),(R (R Z5707 u100 100) u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3864,Z7208,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4203,(R (R (R Z7537 u31 31) u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z932,(R Z4883 u76 76),Z932,Z932⟩,⟨Z1873,(R Z5416 u127 127),Z1873,Z1873⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6731,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4397 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3469,(R Z6892 u31 31),Z3469,Z3469⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4611 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1325,(R Z5221 u127 127),Z1325,Z1325⟩,⟨Z2507,Z5625,Z2507,Z2507⟩,⟨Z3675,Z7061,Z3675,Z3675⟩⟩,⟨⟨Z758,(R (R Z4785 u76 76) u93 93),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5321,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2813 126),(R Z5736 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3982 u76 76),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4251 u127 127),(R (R Z7671 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4923 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),(R Z5442 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3301 126),Z6759,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4440,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5005 u102 102),Z1182,Z1182⟩,⟨Z2310,(R (R Z5552 u93 93) u107 107),Z2310,Z2310⟩,⟨Z3522,Z6925,Z3522,Z3522⟩⟩,⟨⟨Z638,Z4651,Z638,Z638⟩,⟨Z1373,Z5241,Z1373,Z1373⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5655 u100 100) u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,(R Z7097 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z794,(R Z4806 u76 76),Z794,Z794⟩,⟨Z1658,Z5345,Z1658,Z1658⟩,⟨Z2878,(R (R Z5795 u107 107) u127 127),Z2878,Z2878⟩,⟨(R (R Z4006 u76 76) u102 102),Z7300,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,Z7396,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4833 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R Z5370 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2946 57),Z5825,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4311 u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),Z267⟩,⟨(R u117 Z1062 117),Z4947,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2041,(R (R Z5480 u107 107) u127 127),Z2041,Z2041⟩,⟨Z3351,Z6826,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z4506 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),Z5040,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2407,(R (R Z5576 u93 93) u127 127),Z2407,Z2407⟩,⟨Z3578,(R Z6998 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z683,(R Z4734 u76 76),Z683,Z683⟩,⟨(R u84 Z1431 84),(R Z5277 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2655,(R Z5688 u100 100),Z2655,Z2655⟩,⟨Z3832,(R (R Z7156 u52 52) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,Z7469,(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R (R Z4856 u76 76) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5397,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3030 57),Z5855,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R (R Z7801 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1113,(R (R Z4967 u93 93) u100 100),Z1113,Z1113⟩,⟨(R u57 Z2097 57),(R Z5508 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,(R (R Z6867 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z497,(R Z4547 u102 102),Z497,Z497⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R Z5602 u102 102),Z2454,Z2454⟩,⟨Z3644,(R Z7043 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4770 u76 76) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1547 u93 93),Z5300,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u117 Z2758 117),(R (R Z5720 u102 102) u107 107),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3880,Z7220,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u107 107),(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨Z943,(R (R Z4888 u76 76) u127 127),Z943,Z943⟩,⟨(R u117 Z1911 117),(R Z5423 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u108 Z3107 108),Z6741,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4411 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z4989,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,(R (R Z5527 u93 93) u100 100),Z2209,Z2209⟩,⟨Z3473,Z6900,Z3473,Z3473⟩⟩,⟨⟨Z551,(R (R Z4618 u107 107) u127 127),Z551,Z551⟩,⟨(R Z1336 u122 122),(R Z5227 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5630,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3701,Z7067,Z3701,Z3701⟩⟩,⟨⟨Z770,(R Z4791 u76 76),Z770,Z770⟩,⟨Z1640,(R (R Z5328 u93 93) u100 100),Z1640,Z1640⟩,⟨Z2833,(R Z5741 u102 102),Z2833,Z2833⟩,⟨(R Z3986 u76 76),Z7265,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4265 u100 100),(R (R (R Z7695 u28 28) u52 52) u116 116),Z141⟩,⟨(R u84 Z1010 84),(R Z4928 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),(R Z5447 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3305 126),Z6764,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4467 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,(R Z5010 u102 102),Z1196,Z1196⟩,⟨Z2339,(R (R Z5557 u93 93) u107 107),Z2339,Z2339⟩,⟨Z3530,(R (R Z6930 u52 52) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R Z651 u93 93),Z4667,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1381,(R (R Z5247 u100 100) u102 102),Z1381,Z1381⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5660 u100 100) u102 102),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3780,(R Z7109 u31 31),Z3780,Z3780⟩⟩,⟨⟨Z804,(R (R (R Z4814 u76 76) u93 93) u100 100),Z804,Z804⟩,⟨(R u1 Z1672 1),Z5350,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5800 u107 107),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4022 u76 76),Z7309,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u93 93),Z7433,(R u65 Z19 65)⟩,⟨Z859,(R (R Z4841 u76 76) u100 100),Z859,Z859⟩,⟨Z1765,(R Z5383 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2956 121),(R Z5831 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,(R Z4322 u100 100),(R (R (R Z7766 u28 28) u52 52) u116 116),Z287⟩,⟨Z1079,(R Z4952 u93 93),Z1079,Z1079⟩,⟨Z2052,Z5485,Z2052,Z2052⟩,⟨Z3372,(R Z6840 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z440,(R (R Z4518 u102 102) u107 107),Z440,Z440⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨Z2418,(R (R Z5586 u93 93) u127 127),Z2418,Z2418⟩,⟨Z3593,(R Z7006 u31 31),Z3593,Z3593⟩⟩,⟨⟨Z692,(R Z4738 u76 76),Z692,Z692⟩,⟨(R Z1443 u76 76),(R Z5282 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2659,(R Z5693 u100 100),Z2659,Z2659⟩,⟨Z3841,Z7166,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4119 u127 127),(R (R Z7486 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R (R Z4869 u76 76) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,(R Z5402 u127 127),Z1825,Z1825⟩,⟨(R u57 Z3034 57),(R Z5862 u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4374 u93 93) u100 100),(R (R Z7825 u52 52) u116 116),(R u71 Z324 71)⟩,⟨Z1121,(R Z4973 u93 93),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5513 u93 93),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3427,(R (R Z6876 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z509,(R Z4591 u107 107),Z509,Z509⟩,⟨Z1296,(R Z5207 u127 127),Z1296,Z1296⟩,⟨(R u108 Z2485 108),(R (R Z5607 u102 102) u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3652,Z7048,Z3652,Z3652⟩⟩,⟨⟨(R u71 Z739 71),(R Z4776 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5306 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z5725 u102 102),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3884,(R Z7238 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4228,(R (R (R Z7603 u31 31) u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R (R Z4893 u76 76) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1933 46),(R Z5429 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3203 126),Z6748,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4419 u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z4994 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2214 u44 44),(R (R (R Z5533 u93 93) u102 102) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3498,(R Z6908 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨(R Z1340 u122 122),(R Z5232 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2547 121),Z5640,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,(R Z7073 u31 31),Z3722,Z3722⟩⟩,⟨⟨Z777,(R Z4796 u76 76),Z777,Z777⟩,⟨Z1650,(R Z5334 u93 93),Z1650,Z1650⟩,⟨(R Z2848 u53 53),(R Z5750 u102 102),(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z7276 u52 52) u116 116),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4269 u102 102),(R (R Z7733 u28 28) u31 31),(R u84 Z179 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4932,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2012 71),(R Z5452 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,Z6772,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4478 u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5023 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5561 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,Z6939,Z3546,Z3546⟩⟩,⟨⟨(R u46 Z656 46),Z4681,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1387,(R Z5253 u100 100),Z1387,Z1387⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5673 u100 100) u107 107),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3787,(R Z7119 u31 31),Z3787,Z3787⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4819 u76 76) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5355 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2913,(R (R Z5806 u107 107) u127 127),Z2913,Z2913⟩,⟨(R Z4030 u76 76),(R (R Z7341 u52 52) u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u102 102),(R Z7448 u28 28),(R u65 Z23 65)⟩,⟨Z881,(R (R Z4846 u76 76) u100 100),Z881,Z881⟩,⟨Z1773,(R Z5388 u107 107),Z1773,Z1773⟩,⟨(R u121 Z2963 121),Z5838,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4335 u107 107),(R Z7771 u31 31),(R Z296 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4958,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5491,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3380,(R Z6845 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z462 u42 42),(R Z4527 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1248 57),(R Z5050 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,(R Z5591 u100 100),Z2429,Z2429⟩,⟨Z3614,(R (R Z7020 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z702 u110 110),(R Z4743 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5286,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2663 u116 116),(R Z5700 u100 100),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3860,Z7194,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4193,(R Z7513 u31 31),(R u1 Z41 1)⟩,⟨Z907,(R (R (R Z4875 u76 76) u107 107) u127 127),Z907,Z907⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5407 u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6713,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4387 u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R (R Z4978 u93 93) u127 127),Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R Z5518 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨Z519,(R Z4598 u107 107),Z519,Z519⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5211 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2497 108),(R Z5620 u107 107),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3658,Z7054,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z746 71),(R Z4781 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5315 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z5730 u102 102),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨(R Z3927 u100 100),(R Z7249 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R Z7649 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z4901 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 Z1942 46),Z5435,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6755 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4427 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z4999 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2296 46),(R (R Z5537 u93 93) u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5236 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2560,(R Z5646 u127 127),Z2560,Z2560⟩,⟨Z3752,(R (R Z7080 u52 52) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z783,(R Z4800 u76 76),Z783,Z783⟩,⟨Z1654,(R Z5340 u100 100),Z1654,Z1654⟩,⟨(R u117 Z2855 117),(R Z5790 u107 107),(R u117 Z2855 117),(R u117 Z2855 117)⟩,⟨(R (R Z4001 u76 76) u100 100),Z7295,(R (R Z4001 u76 76) u100 100),(R (R Z4001 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4285,(R (R Z7740 u28 28) u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z4938 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5458 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z6785,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z402 1),(R Z4486 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1213 84),Z5029,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5566 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3564,(R (R Z6969 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z663,Z4703,Z663,Z663⟩,⟨Z1391,(R (R Z5259 u102 102) u107 107),Z1391,Z1391⟩,⟨Z2632,(R (R Z5678 u100 100) u107 107),Z2632,Z2632⟩,⟨Z3823,(R Z7132 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4824 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5360 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2925 u116 116),(R Z5814 u107 107),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4042 u76 76),(R Z7357 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R (R (R Z7368 u31 31) u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4830 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5366 u102 102),Z1712,Z1712⟩,⟨(R Z2930 u116 116),Z5820,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4306,(R Z7748 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),Z4944,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2031,(R Z5476 u107 107),Z2031,Z2031⟩,⟨Z3337,(R Z6808 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4496 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),Z5036,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2402,(R Z5572 u93 93),Z2402,Z2402⟩,⟨Z3574,(R Z6983 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z4729 u127 127),Z679,Z679⟩,⟨(R u84 Z1425 84),(R Z5265 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2639,(R Z5685 u100 100),Z2639,Z2639⟩,⟨Z3829,(R (R (R Z7143 u31 31) u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4095,(R (R (R Z7459 u31 31) u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R Z4852 u76 76) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5394,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3021 57),(R Z5846 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4358,(R (R (R Z7789 u31 31) u52 52) u116 116),(R u7 Z314 7)⟩,⟨Z1107,Z4964,Z1107,Z1107⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5498 u127 127),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3388,(R (R Z6861 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u106 Z486 106),(R Z4544 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1265 121),(R Z5196 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2451 u127 127),(R (R Z5599 u102 102) u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3620,Z7040,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z4749 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z5295,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u117 Z2749 117),(R (R Z5717 u102 102) u107 107),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3866,Z7210,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4205 u100 100),(R (R Z7550 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z935,(R Z4884 u76 76),Z935,Z935⟩,⟨Z1893,(R Z5417 u127 127),Z1893,Z1893⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6732,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4399 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z4984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5524 u93 93) u100 100),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3470,Z6894,Z3470,Z3470⟩⟩,⟨⟨(R Z545 u107 107),(R Z4613 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1326,(R Z5222 u93 93),Z1326,Z1326⟩,⟨(R u57 Z2509 57),Z5626,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7063,Z3689,Z3689⟩⟩,⟨⟨Z759,(R Z4786 u76 76),Z759,Z759⟩,⟨Z1634,Z5324,Z1634,Z1634⟩,⟨(R u126 Z2816 126),(R (R Z5737 u102 102) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3983 u76 76),(R Z7256 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4255,(R Z7690 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z4924,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),(R (R Z5443 u100 100) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3302 126),Z6761,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4443,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,(R Z5006 u102 102),Z1184,Z1184⟩,⟨Z2332,(R (R Z5553 u93 93) u107 107),Z2332,Z2332⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩,⟨⟨(R Z646 u93 93),Z4655,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1374,Z5242,Z1374,Z1374⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5656 u100 100) u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3775,Z7100,Z3775,Z3775⟩⟩,⟨⟨Z798,(R Z4807 u76 76),Z798,Z798⟩,⟨Z1659,Z5346,Z1659,Z1659⟩,⟨Z2888,(R Z5796 u107 107),Z2888,Z2888⟩,⟨(R (R Z4007 u76 76) u102 102),Z7302,(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R Z7413 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4836 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),(R Z5371 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2947 57),Z5826,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4315 u93 93),(R Z7754 u28 28),Z268⟩,⟨(R Z1070 u93 93),Z4949,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2042,Z5481,Z2042,Z2042⟩,⟨Z3352,(R (R Z6827 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4508 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z5041 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2409,(R Z5579 u93 93),Z2409,Z2409⟩,⟨Z3579,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z684,(R Z4735 u76 76),Z684,Z684⟩,⟨Z1433,(R Z5278 u107 107),Z1433,Z1433⟩,⟨Z2656,(R Z5690 u100 100),Z2656,Z2656⟩,⟨Z3833,Z7157,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,Z7471,(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R (R Z4857 u76 76) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),Z5398,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3031 57),(R Z5856 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4363,(R (R Z7810 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z1114,(R (R Z4968 u93 93) u102 102),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R (R Z5509 u93 93) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3422,Z6871,Z3422,Z3422⟩⟩,⟨⟨Z499,(R Z4548 u102 102),Z499,Z499⟩,⟨(R u121 Z1277 121),Z5202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2458 46),(R Z5603 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3645,(R Z7044 u31 31),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4772 u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5301,Z1584,Z1584⟩,⟨(R u117 Z2761 117),(R (R Z5722 u102 102) u107 107),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3881,(R (R Z7225 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4221,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),(R Z4889 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1914 117),(R Z5424 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u108 Z3116 108),Z6742,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4413 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z4990 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u44 44),(R (R Z5529 u93 93) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3488,Z6901,Z3488,Z3488⟩⟩,⟨⟨Z557,(R (R Z4619 u107 107) u127 127),Z557,Z557⟩,⟨(R Z1337 u122 122),(R Z5228 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2541 121),Z5636,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7068,Z3716,Z3716⟩⟩,⟨⟨Z771,(R Z4792 u76 76),Z771,Z771⟩,⟨Z1643,(R (R Z5329 u93 93) u102 102),Z1643,Z1643⟩,⟨Z2834,(R (R Z5742 u102 102) u127 127),Z2834,Z2834⟩,⟨(R Z3987 u76 76),(R (R Z7270 u52 52) u116 116),(R Z3987 u76 76),(R Z3987 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4266 u100 100),(R (R (R Z7703 u31 31) u52 52) u116 116),Z159⟩,⟨(R u84 Z1013 84),Z4929,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),(R Z5448 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),Z6767,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z386,(R (R Z4470 u100 100) u102 102),Z386,Z386⟩,⟨Z1197,(R (R Z5011 u102 102) u127 127),Z1197,Z1197⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3531,Z6931,Z3531,Z3531⟩⟩,⟨⟨Z652,Z4668,Z652,Z652⟩,⟨Z1384,(R (R Z5249 u100 100) u107 107),Z1384,Z1384⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5661 u100 100) u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3782,Z7112,Z3782,Z3782⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1674 1),(R Z5351 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5801 u107 107) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4023 u76 76),(R Z7333 u28 28),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4071,(R (R Z7444 u28 28) u31 31),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4842 u76 76) u100 100),Z864,Z864⟩,⟨Z1767,(R Z5384 u107 107),Z1767,Z1767⟩,⟨(R u121 Z2957 121),Z5835,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,(R Z4326 u102 102),(R Z7767 u28 28),Z290⟩,⟨Z1082,Z4953,Z1082,Z1082⟩,⟨Z2054,Z5486,Z2054,Z2054⟩,⟨Z3373,(R Z6841 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z443,(R (R Z4519 u102 102) u107 107),Z443,Z443⟩,⟨(R u57 Z1239 57),(R Z5046 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2420,(R (R Z5587 u100 100) u102 102),Z2420,Z2420⟩,⟨Z3594,(R (R (R Z7007 u31 31) u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z695,(R (R Z4739 u76 76) u100 100),Z695,Z695⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5283 u107 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2660 u116 116),(R Z5695 u100 100),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3854,(R (R Z7170 u52 52) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4189,(R (R Z7488 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z4870 u76 76) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z5403,Z1831,Z1831⟩,⟨(R u121 Z3046 121),Z5866,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4375 u93 93) u100 100),Z7826,(R u71 Z325 71)⟩,⟨Z1123,(R Z4974 u93 93),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5514 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3433,(R (R Z6881 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z512,(R Z4592 u107 107),Z512,Z512⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5208 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),(R Z5617 u107 107),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3653,Z7050,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z740 71),(R Z4777 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5310,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z5726 u102 102),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3885,Z7243,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4229,(R (R Z7616 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),(R Z4895 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u46 Z1935 46),(R Z5431 u100 100),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3208 126),Z6752,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4422 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z4995 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5534 u93 93) u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3500,(R (R Z6915 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z5641,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3742,Z7074,Z3742,Z3742⟩⟩,⟨⟨Z779,(R Z4797 u76 76),Z779,Z779⟩,⟨Z1651,(R Z5335 u93 93),Z1651,Z1651⟩,⟨(R Z2851 u53 53),(R (R Z5751 u102 102) u127 127),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R (R Z3996 u76 76) u93 93),(R (R Z7285 u52 52) u116 116),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4271 u102 102),(R (R Z7734 u28 28) u31 31),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4935,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2013 71),(R (R Z5453 u100 100) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z6773,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4479 u100 100) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1205 u20 20),(R Z5024 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5563 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3547,Z6941,Z3547,Z3547⟩⟩,⟨⟨Z657,Z4687,Z657,Z657⟩,⟨Z1388,(R Z5255 u100 100),Z1388,Z1388⟩,⟨Z2613,(R (R Z5674 u100 100) u107 107),Z2613,Z2613⟩,⟨Z3789,(R (R Z7126 u52 52) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4820 u76 76) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5356 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2914,(R Z5808 u107 107),Z2914,Z2914⟩,⟨(R Z4038 u76 76),Z7350,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u102 102),(R Z7450 u28 28),(R u65 Z25 65)⟩,⟨Z882,(R (R Z4847 u76 76) u100 100),Z882,Z882⟩,⟨Z1787,(R (R Z5389 u107 107) u127 127),Z1787,Z1787⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5840,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4340,(R (R (R Z7774 u31 31) u52 52) u116 116),(R Z297 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4959,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5492,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3382,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z473 106),(R Z4528 u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1250 57),Z5054,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2431,(R Z5592 u100 100),Z2431,Z2431⟩,⟨Z3615,(R (R Z7025 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z703 u110 110),(R Z4744 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5287,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2664 u116 116),(R (R Z5701 u100 100) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3861,Z7195,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4195,(R Z7524 u28 28),(R u1 Z42 1)⟩,⟨Z915,(R Z4876 u76 76),Z915,Z915⟩,⟨(R (R Z1843 u44 44) u52 52),Z5410,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3071,Z6715,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4391 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R Z4979 u100 100),Z1127,Z1127⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5519 u93 93),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩,⟨⟨(R Z540 u76 76),(R Z4600 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1315,Z5215,Z1315,Z1315⟩,⟨(R u108 Z2498 108),(R Z5622 u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3660,Z7056,Z3660,Z3660⟩⟩,⟨⟨(R u71 Z748 71),(R Z4782 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5316 u102 102),Z1606,Z1606⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z5731 u102 102) u127 127),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨(R Z3939 u107 107),(R Z7250 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4247,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4903 u76 76) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1947 u54 54),Z5436,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6756,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4428 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5000 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2299 46),(R (R Z5539 u93 93) u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3506,Z6921,Z3506,Z3506⟩⟩,⟨⟨Z626,(R Z4645 u127 127),Z626,Z626⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5238 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5650,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3753,Z7088,Z3753,Z3753⟩⟩,⟨⟨Z784,(R (R Z4801 u76 76) u100 100),Z784,Z784⟩,⟨Z1655,(R Z5341 u102 102),Z1655,Z1655⟩,⟨(R u117 Z2863 117),(R Z5791 u107 107),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7296,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4287,(R Z7741 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1024,Z4939,Z1024,Z1024⟩,⟨(R u71 Z2021 71),(R Z5459 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z6786,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z405 1),(R Z4488 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1215 84),Z5030,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5567 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3566,(R Z6973 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z665 46),(R Z4707 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1392,(R Z5260 u102 102),Z1392,Z1392⟩,⟨Z2633,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2633,Z2633⟩,⟨Z3824,(R Z7134 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5361 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2926 u116 116),(R (R Z5815 u107 107) u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4043 u76 76),(R Z7359 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30809 ok30809)
