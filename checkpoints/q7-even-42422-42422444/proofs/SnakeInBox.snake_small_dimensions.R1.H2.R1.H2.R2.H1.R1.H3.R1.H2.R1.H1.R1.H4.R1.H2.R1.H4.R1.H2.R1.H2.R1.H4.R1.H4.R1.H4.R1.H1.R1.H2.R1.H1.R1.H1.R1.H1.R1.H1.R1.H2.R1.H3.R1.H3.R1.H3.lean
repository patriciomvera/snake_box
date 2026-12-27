import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13690830859) (lf 90117) (lf 90117)) (node (lf 810742502202319010) (lf 810740298614734888) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 963883583311200390) (lf 972854491232059404) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040681643)) (node (node (lf 614411) (lf 918833285130780683) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 8265096207105371308084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 7674566195271317061658) (lf 14966989007) (lf 14966989007)) (lf 974935)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 1044909888193232904) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 8560262118987189125158) (lf 119311441748119) (lf 119311441748119)) (lf 3162411)) (node (node (lf 720662262378037388) (lf 16107044954) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455804051482) (lf 972852292208803848) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1008928926440472734) (lf 3375457))) (node (node (node (lf 1204359) (lf 1106020) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 8855355982071061905448) (lf 12282290339) (lf 12282290339)) (node (lf 7046995977) (lf 720657308400746516) (lf 7046995977) (lf 7046995977)) (lf 1974511)) (node (node (lf 7527046286980775231620) (lf 1116998268757737483) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 8264979114614571089974) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965201) (lf 8191147090228696973344) (lf 7583965201) (lf 7583965201)) (lf 1121531563521933528)) (node (node (lf 99516339626131) (lf 12080332852) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 1103509466550960216) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 7674737344151785357360) (lf 1777753) (lf 1777753)) (lf 3506485)) (node (node (lf 10805829783) (lf 8264898035527627112476) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 8560226073697495678984) (lf 4362592315) (lf 4362592315)) (lf 123709890961569) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1008892087766876188) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 810742497637990444) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 693636810148102166) (lf 44535388921869) (lf 44535388921869)) (lf 132507191877809)) (node (node (lf 1433739) (lf 123152013983755) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 7822284280641524072506) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7305703376888051138596) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 10256777044239291965446) (lf 116560715481146) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134152566636692) (lf 675614715057192968) (lf 134152566636692) (lf 134152566636692)) (node (lf 123159866687700) (lf 7969885260326791331908) (lf 123159866687700) (lf 123159866687700)) (lf 3211591)) (node (node (lf 123708011454609) (lf 7822230220953321111580) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953452704) (lf 7969660049559096819724) (lf 12953452704) (lf 12953452704)) (lf 16577847529) (lf 3375485))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 1116987273641754668) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 999881586957074454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007219)) (node (node (lf 5436088337) (lf 131951865233436) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 1117004865827799116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 882796790993633318) (lf 121510599237781) (lf 121510599237781)) (lf 3195163)) (node (node (lf 711654513434574986) (lf 13691027532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362526761) (lf 7305658325498614562824) (lf 4362526761) (lf 4362526761)) (node (lf 14832738461) (lf 8560289168072744091736) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 11476983971) (lf 7896071240443822080028) (lf 11476983971) (lf 11476983971)) (node (lf 6778691653) (lf 7231844329804901122060) (lf 6778691653) (lf 6778691653)) (lf 7584161893) (lf 11275427880)))) (node (node (node (node (lf 155659) (lf 14228217940) (lf 155659) (lf 155659)) (node (lf 810742502202318980) (lf 7084387486198430908456) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4765294601) (lf 7674728317161321299980) (lf 4765294601) (lf 4765294601)) (lf 15839346858)) (node (node (lf 1663115) (lf 1080962874132037643) (lf 1663115) (lf 1663115)) (node (lf 33538124898341) (lf 9150548929844295155764) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 8191102050933888303130) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 738667312554737676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441649815) (lf 999892582073352234) (lf 119311441649815) (lf 119311441649815)) (lf 3440941)) (node (node (lf 990879889489035404) (lf 136354475212896) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12550750362) (lf 7453367386077380771848) (lf 12550750362) (lf 12550750362)) (lf 53332689952801) (lf 3490145))) (node (node (node (lf 1335435) (lf 16643981319) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 8855401018067335692328) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159817) (lf 6272631656766815633428) (lf 7047159817) (lf 7047159817)) (lf 1958063)) (node (node (lf 647185) (lf 1008918476045942860) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 7969930276531855818784) (lf 123709085556881) (lf 123709085556881)) (lf 16376496348)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 7231754255613330292744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288983) (lf 891820483057057854) (lf 6510288983) (lf 6510288983)) (lf 3277113)) (node (node (lf 14966579351) (lf 6862963500321660567580) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 5534689831825006821388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1013431976714764448) (lf 3539313))) (node (node (node (lf 13221568645) (lf 810740295393411083) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 7084369473998944649260) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104460) (lf 738672806421889046) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132506789224625)) (node (node (lf 1695879) (lf 136347495727115) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 9150539925943575281722) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8191147092427720228900) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691307031) (lf 8191029983444245594120) (lf 3691307031) (lf 3691307031)) (node (lf 136354476007636) (lf 8191291225207982391364) (lf 136354476007636) (lf 136354476007636)) (lf 3342663)) (node (node (lf 8265006124671624773776) (lf 8855247889082935050268) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 5682272791614206427148) (lf 5033746499) (lf 5033746499)) (lf 16577798311) (lf 3473789))) (node (node (node (lf 2751602697) (lf 94564040146955) (lf 2751602697) (lf 2751602697)) (node (lf 1044928033423917192) (lf 7822257255745224917044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465227) (lf 7969876227838769135638) (lf 5436465227) (lf 5436465227)) (lf 135256306499762)) (node (node (lf 11879456909) (lf 100066832859176) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1008922871475208276) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406036) (lf 1044926379994890278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522845)) (node (node (lf 18143888236565) (lf 14227816532) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705077) (lf 8560036922513145774088) (lf 8120705077) (lf 8120705077)) (lf 6510338139) (lf 3424597)) (node (node (lf 29140078370853) (lf 1116978477548732444) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366530) (lf 7453223273088327909388) (lf 116561924366530) (lf 116561924366530)) (lf 7047258153) (lf 12080734260)))) (node (node (node (node (lf 548883) (lf 1106010) (lf 548883) (lf 548883)) (node (lf 10846928735012546469894) (lf 8855274917277769089064) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7047159879) (lf 8191327223218675843084) (lf 7047159879) (lf 7047159879)) (lf 1941677)) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124849165) (lf 9150593965840568942644) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 1044919782925123610) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 12013756563) (lf 131952938975276) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1103509461987557396) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 972874282441359408) (lf 118211661586583) (lf 118211661586583)) (lf 3178801)) (node (node (lf 4228128799) (lf 6346436651858344083484) (lf 4228128799) (lf 4228128799)) (node (lf 4094124077) (lf 8560172030501967134728) (lf 4094124077) (lf 4094124077)) (lf 1585320401457250336) (lf 3457381))) (node (node (node (lf 1597603) (lf 774704900767711239) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1116985074618499112) (lf 3288670247) (lf 3288670247)) (node (lf 12175202411205714526218) (lf 7674728321559367811092) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129856716849)) (node (node (lf 647215) (lf 1008922874092453972) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 7822338321638029361206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898670224) (lf 7231871364596804927524) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 210014640521278)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074901) (lf 5682263782215928414216) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769429) (lf 936857579513495614) (lf 66526963769429) (lf 66526963769429)) (lf 3162431)) (node (node (lf 10625756950164884652048) (lf 774704903854850076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592289) (lf 6124985642184786214924) (lf 4362592289) (lf 4362592289)) (lf 6778806339) (lf 3375481))) (node (node (node (lf 11074183301) (lf 864783491727163403) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 9150422824656682041388) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 7969741119849947774998) (lf 130306155323595) (lf 130306155323595)) (lf 1085498367650955440)) (node (node (lf 7600842271574581133446) (lf 100066027552796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8855392024062220468288) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623764) (lf 7674728330355460833316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260687)) (node (node (lf 963870386419851398) (lf 12885639232) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617260679318) (lf 6493992579054663139336) (lf 100617260679318) (lf 100617260679318)) (node (lf 1558297154224209946) (lf 8191291226307494019142) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490121)) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 6125012663782550487052) (lf 13624729795) (lf 13624729795)) (lf 16577519783) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 1116987273641295883) (lf 79174032212100) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 8855274923874838855732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 8191291199919214952470) (lf 5302214727) (lf 5302214727)) (lf 958517)) (node (node (lf 14026940553) (lf 116559507521576) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 1117010363385856086) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 8191237165519779430438) (lf 1761367) (lf 1761367)) (lf 3293473)) (node (node (lf 10477894764999764770828) (lf 136353669906516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11511308769138041061416) (lf 7674638242969750470664) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 6376087639) (lf 3424599)) (node (node (lf 88255274378863047984037892) (lf 774711501595705384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954875284410613892) (lf 8560036924712169029644) (lf 954875284410613892) (lf 954875284410613892)) (lf 13282196226605860028456) (lf 12214951990)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 864783494143279144) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094341) (lf 693635710636474388) (lf 7047094341) (lf 7047094341)) (lf 1957999)) (node (node (lf 6346382602072256233604) (lf 100062269456395) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316684945203691532) (lf 7084387493895012302902) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510223437) (lf 8560027928508030550048) (lf 6510223437) (lf 6510223437)) (lf 136905775456473)) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550840499) (lf 936839989810561062) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 7453367408067613327408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309873)) (node (node (lf 4228112407) (lf 7084306414808068325404) (lf 4228112407) (lf 4228112407)) (node (lf 4362575901) (lf 8560181037701221892104) (lf 4362575901) (lf 4362575901)) (lf 123710025179345) (lf 3285391))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 7527082324569524437036) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 7674755343157132083220) (lf 13893198019) (lf 13893198019)) (lf 1657386792259289136)) (node (node (lf 1302673) (lf 1008923973604081750) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1008906378532306998) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7453250307880231714852) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 1237015) (lf 12214632502) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7674512142180183867400) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 1044949469739221054) (lf 136903762043093) (lf 136903762043093)) (lf 3350935)) (node (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806208975238779502624) (lf 7231790286609372577804) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 13134604255219359170628) (lf 3473785))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 9150539918246993887276) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 7231916392896497319958) (lf 130305886822541) (lf 130305886822541)) (lf 811091)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 9150539935839179931724) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 7305703377987562766374) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 136352327729216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252212498582) (lf 8560027915313891016712) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305037) (lf 8560289158177139441734) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 6644097059) (lf 8264979100320919928860) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 7305604284502109274124) (lf 1613893) (lf 1613893)) (lf 135255501095078) (lf 10469212171))) (node (node (node (lf 92368641532036) (lf 837768496066019380) (lf 92368641532036) (lf 92368641532036)) (node (lf 11611234467) (lf 864790090541957172) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 6125039693076896153626) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 11275108392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 1117015860944076896) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 8191291208715307974694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227943)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638710399019) (lf 8781442887394336833544) (lf 34638710399019) (lf 34638710399019)) (lf 123160269340878) (lf 3440987)) (node (node (lf 99517413531813) (lf 7822230227550390878248) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 8560054939110678544396) (lf 118211393151171) (lf 118211393151171)) (lf 136905372803241) (lf 12886007872))))) (node (node (node (node (node (lf 155653) (lf 13691347020) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 8855247895680004816936) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436399685) (lf 999876089398935564) (lf 5436399685) (lf 5436399685)) (lf 15973843146)) (node (node (lf 1155211) (lf 1008905279020367883) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 954862083760619572) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 6272631660065350516762) (lf 16040730831) (lf 16040730831)) (lf 974903)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 1103509461182251016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610110881991) (lf 7969786166841337839658) (lf 122610110881991) (lf 122610110881991)) (lf 3195179)) (node (node (lf 990879889489084564) (lf 16643981402) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11584825526706189451290) (lf 999873890375680008) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122609909481630) (lf 3408225))) (node (node (node (lf 1335431) (lf 819211) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 7896161319033439420456) (lf 12282355879) (lf 12282355879)) (node (lf 7047159889) (lf 7231844334202947633172) (lf 7047159889) (lf 7047159889)) (lf 16175194319)) (node (node (lf 139275) (lf 954875280248963148) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 837769592960401462) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 972865486348337184) (lf 123709085573325) (lf 123709085573325)) (lf 136905574121688)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 5460866824533992112136) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 7969930285327948841008) (lf 53332287348821) (lf 53332287348821)) (lf 3522869)) (node (node (lf 14966595743) (lf 9150341751067296202780) (lf 14966595743) (lf 14966595743)) (node (lf 4362592311) (lf 8191327221019652587528) (lf 4362592311) (lf 4362592311)) (lf 123709890896033) (lf 3457393))) (node (node (node (lf 9463472261) (lf 85768618082315) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 8855247897879028072492) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 8191048005539336503318) (lf 42336231399437) (lf 42336231399437)) (lf 132507057856721)) (node (node (lf 1695883) (lf 123154631262304) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 864793389747929146) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 7453277329477995986980) (lf 14430134467) (lf 14430134467)) (lf 3227913)) (node (node (lf 84023517546408279781031942) (lf 123157785346106) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 7231799291609604079624) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 8191246189211708604484) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227975)) (node (node (lf 864779649745649808) (lf 810733700873879580) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953452704) (lf 8191020978444014092300) (lf 12953452704) (lf 12953452704)) (lf 16040927431) (lf 3391869))) (node (node (node (lf 1368199) (lf 918828891312324652) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 8264961099116549947444) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854107422429315212) (lf 1044917583901868054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635)) (node (node (lf 5436219409) (lf 136349911810076) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191848) (lf 9150666036628746534988) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311307415701) (lf 891803990382592038) (lf 119311307415701) (lf 119311307415701)) (lf 3440925)) (node (node (lf 837755303000948874) (lf 131955086458956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120705079) (lf 7674593206973476683784) (lf 8120705079) (lf 8120705079)) (node (lf 1008927826794610844) (lf 8781695132953935151192) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539277)) (node (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 7305631306099873546252) (lf 55531042086981) (lf 55531042086981)) (lf 62129454227497) (lf 11543830572)))) (node (node (node (node (lf 286731) (lf 14362402902) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 7822257249148155150376) (lf 1368103) (lf 1368103)) (node (lf 5973352519) (lf 8560172032700990390284) (lf 5973352519) (lf 5973352519)) (lf 15973564586)) (node (node (lf 1155085) (lf 1116991672695062580) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1116991671688183860) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8560036932408750424090) (lf 14966972615) (lf 14966972615)) (lf 2023639)) (node (node (lf 10403111059) (lf 11543461932) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497287824) (lf 792710508083281932) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135804250415255) (lf 8560262121186212380714) (lf 135804250415255) (lf 135804250415255)) (lf 3457325)) (node (node (lf 1302559) (lf 16107044964) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 7674728314962298044424) (lf 102816283967642) (lf 102816283967642)) (lf 53332287299617) (lf 3514795))) (node (node (node (lf 1597579) (lf 16644104312) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1008898682219397160) (lf 2751782949) (lf 2751782949)) (node (lf 12101532535098593296452) (lf 6493992585651732906004) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1974385)) (node (node (lf 385035) (lf 112159246549068) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 864791190724673590) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 8191327234213792120864) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7449862207)) (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 7453115184498247565320) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 936856480001851454) (lf 66526963769431) (lf 66526963769431)) (lf 3359035)) (node (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 5682263784414951669772) (lf 1581121) (lf 1581121)) (lf 1013431976714698912) (lf 3359091))) (node (node (node (lf 10000375941) (lf 810740301231980584) (lf 10000375941) (lf 10000375941)) (node (lf 7046832169) (lf 7084387488397454164012) (lf 7046832169) (lf 7046832169)) (node (lf 1495237412451287052) (lf 7231862349700968775702) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1085498367919587536)) (node (node (lf 1433759) (lf 92369446043676) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1080966172667232314) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 8560081973902582349860) (lf 46734814781461) (lf 46734814781461)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 112163071557696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7986405399) (lf 8559964864919107715080) (lf 7986405399) (lf 7986405399)) (node (lf 52232909840411) (lf 8560226106682844512324) (lf 52232909840411) (lf 52232909840411)) (lf 3408201)) (node (node (lf 1008911880453079184) (lf 9150395794262824747036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 7231799293808627335180) (lf 13356277955) (lf 13356277955)) (lf 15637995687) (lf 3506557))) (node (node (node (lf 9740061023700435124228) (lf 1008900880973791243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044931881915957384) (lf 837768492777685044) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 8560172038198548529174) (lf 5436465223) (lf 5436465223)) (lf 991349)) (node (node (lf 14026940557) (lf 102265856147496) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 9150593983432754987092) (lf 97318524526761) (lf 97318524526761)) (node (lf 9002984002601856041108) (lf 7305793449980110340134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178785)) (node (node (lf 18143888236557) (lf 123159530176596) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 792708305369038856) (lf 8120606761) (lf 8120606761)) (lf 6510338135) (lf 3473749)) (node (node (lf 55528357437477) (lf 6641602578033813061672) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 7969732107153134878732) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121098345) (lf 12214255623)))) (node (node (node (node (lf 548899) (lf 737291) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 7527136365566029725736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973270537) (lf 5682272796012252938260) (lf 5973270537) (lf 5973270537)) (lf 16175177933)) (node (node (lf 112710479093893) (lf 918834388870463542) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068316686594672508964) (lf 1080962874132430900) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6510223439) (lf 8560172040397571784730) (lf 6510223439) (lf 6510223439)) (lf 8121147481)) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 936831193717538838) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 999895880608235568) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 6375612447) (lf 6641584557038233780252) (lf 6375612447) (lf 6375612447)) (node (lf 4094124061) (lf 7674737322161552801800) (lf 4094124061) (lf 4094124061)) (lf 12986944728738332016672) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 774704900767711243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 9150666016837537234984) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 8560172037099036901396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129454063665)) (node (node (lf 81605370723245044590002182) (lf 116557293060180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 918834386253217846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898653840) (lf 7674593222366639472676) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3187075)) (node (node (lf 954862087519248530) (lf 117659958689846) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557072917) (lf 5903624711100845686792) (lf 3557072917) (lf 3557072917)) (node (lf 8120901717) (lf 972886377069330494) (lf 8120901717) (lf 8120901717)) (lf 3244351)) (node (node (lf 10625756967207516225552) (lf 8264916049926136627228) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 6272559594774731063308) (lf 35738356162593) (lf 35738356162593)) (lf 6778806307) (lf 3408249))) (node (node (node (lf 13221666949) (lf 92368305684520) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 7822284272944942678060) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 8191102048734865047574) (lf 114912724082829) (lf 114912724082829)) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 8560262117887677497380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293455)) (node (node (lf 7896026205551422750854) (lf 123158187999296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135252212596902) (lf 7231862342004387381256) (lf 135252212596902) (lf 135252212596902)) (node (lf 1558295504352788506) (lf 8560226107782356140102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195211)) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 6272586616372495335436) (lf 14161600707) (lf 14161600707)) (lf 135255904026822) (lf 3408255))) (node (node (node (lf 756683911430455428) (lf 1116987274916986924) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994466657705893576714) (lf 9150422829054728552500) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 8560226081394077073430) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 11879587985) (lf 117659019165736) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766697) (lf 9150593984532266614870) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106488855) (lf 8560172046994641551398) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 10478020867438799962132) (lf 14362034262) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1405189058732671016) (lf 7969786148149640167432) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 6376087631) (lf 3490135)) (node (node (lf 95119098552483) (lf 6862999535715749363752) (lf 95119098552483) (lf 95119098552483)) (node (lf 116561924366468) (lf 7231889365801174908940) (lf 116561924366468) (lf 116561924366468)) (lf 16712081641) (lf 12483354682)))) (node (node (node (node (lf 1204357) (lf 15033171979) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 7822338313941447966760) (lf 11745435815) (lf 11745435815)) (node (lf 5436383241) (lf 7231817312605183361044) (lf 5436383241) (lf 5436383241)) (lf 7584211023)) (node (node (lf 7526974222789667537028) (lf 100064887078966) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316686594672459788) (lf 7527109351664846848054) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965261) (lf 8560036935707285307424) (lf 7583965261) (lf 7583965261)) (lf 1121531563521933528)) (node (node (lf 29139004465157) (lf 112162266251316) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170915) (lf 122053643190334) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 7674728336952530599984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391797)) (node (node (lf 6375596055) (lf 7527028272577902870556) (lf 6375596055) (lf 6375596055)) (node (lf 4094074925) (lf 7674755336560062316552) (lf 4094074925) (lf 4094074925)) (lf 123710025179297) (lf 3309935))) (node (node (node (lf 2483101701) (lf 954848888546885643) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 7822230229749414133804) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 8560226080294565445652) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507192107217)) (node (node (lf 1433745) (lf 117654455762955) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1008906378800791606) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 7969759141945038684196) (lf 6107619411) (lf 6107619411)) (lf 3416479)) (node (node (lf 10256632915856606773254) (lf 131953610063926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566751396) (lf 8191020976244990836744) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930391) (lf 999917870841004094) (lf 136904298930391) (lf 136904298930391)) (lf 3408193)) (node (node (lf 106113677893777) (lf 6862999529118679597084) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953452704) (lf 7305577262904345001996) (lf 12953452704) (lf 12953452704)) (lf 13134604255219359170596) (lf 3506553))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 9150548925446248644652) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 882787994900611094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059)) (node (node (lf 3288473609) (lf 10469720092) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 1008918473428697164) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785989) (lf 7674638259462424887334) (lf 121510330785989) (lf 121510330785989)) (lf 3277079)) (node (node (lf 102815008792731) (lf 116561923440716) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362526773) (lf 6494001586253917896712) (lf 4362526773) (lf 4362526773)) (node (lf 15101304989) (lf 8191327260602071187536) (lf 15101304989) (lf 15101304989)) (lf 3391821)) (node (node (lf 11208532131) (lf 837755299309240348) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 7453178237092054122508) (lf 6778560579) (lf 6778560579)) (lf 135255903748262) (lf 10470121500))) (node (node (node (lf 106507) (lf 864790088797028359) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 9150449850652492824628) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 720660606935629850) (lf 7449862223) (lf 7449862223)) (lf 991351)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 9150666047623862812768) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 8560226090190170095654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260711)) (node (node (lf 121506572230805) (lf 136353804124246) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638710399003) (lf 882780298319216648) (lf 34638710399003) (lf 34638710399003)) (lf 1008928926440472734) (lf 3490139)) (node (node (lf 95119098552453) (lf 7896017203845363302440) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165251) (lf 7969786150348663422988) (lf 13893165251) (lf 13893165251)) (lf 136355549880488) (lf 12885426187))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 7527091329569755938856) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973270597) (lf 1044912086343729164) (lf 5973270597) (lf 5973270597)) (lf 15973843114)) (node (node (lf 1269899) (lf 98962757812235) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 6493992588950267789338) (lf 13893198023) (lf 13893198023)) (lf 2040055)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320616) (lf 666609718516678668) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122610110881943) (lf 8560081977201117233194) (lf 122610110881943) (lf 122610110881943)) (lf 3244331)) (node (node (lf 990879889489084556) (lf 15033204832) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12550815914) (lf 1044909887320473608) (lf 12550815914) (lf 12550815914)) (lf 1843297) (lf 3440993))) (node (node (node (lf 1597575) (lf 1138788) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 954855486019764264) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352457) (lf 7305631310497920057364) (lf 5973352457) (lf 5973352457)) (lf 16175194287)) (node (node (lf 253969) (lf 954875280517398604) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 9150422830154240180278) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 999887084515213344) (lf 132506252353743) (lf 132506252353743)) (lf 25502318652)) (node (node (lf 117110136283283) (lf 12080414772) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 5682227753418909384712) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 8560262124484747264048) (lf 5973401685) (lf 5973401685)) (lf 3178809)) (node (node (lf 10671579287) (lf 6641602571436743295004) (lf 10671579287) (lf 10671579287)) (node (lf 4228341815) (lf 8560262102494514708488) (lf 4228341815) (lf 4228341815)) (lf 123709622460577) (lf 3482023))) (node (node (node (lf 10000343173) (lf 1080949681804935196) (lf 10000343173) (lf 10000343173)) (node (lf 7046766629) (lf 9150395803058917769260) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 6493974572352735019030) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856689)) (node (node (lf 1302663) (lf 131948912345099) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 9150449853951027707962) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 7674638258362913259556) (lf 14430134419) (lf 14430134419)) (lf 3260681)) (node (node (lf 100615985488019) (lf 12483067962) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309031) (lf 7305586267904576503816) (lf 4228309031) (lf 4228309031)) (node (lf 136354006221012) (lf 8560181070686570725444) (lf 136354006221012) (lf 136354006221012)) (lf 3260743)) (node (node (lf 1008894837821505680) (lf 8264952078723155656732) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 8559955859918876213260) (lf 4765294659) (lf 4765294659)) (lf 16040927399) (lf 3416479))) (node (node (node (lf 1630343) (lf 954857684640038923) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 7084387492795500675124) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898083468) (lf 7305793441184017317910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603)) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 8265105231896812109908) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 972868784883220518) (lf 121510330671253) (lf 121510330671253)) (lf 3473693)) (node (node (lf 837756402512576650) (lf 136353133035596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120623145) (lf 7969741112153366380552) (lf 8120623145) (lf 8120623145)) (lf 1826911) (lf 3375445)) (node (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 7674566187574735667212) (lf 117111747289283) (lf 117111747289283)) (lf 8121032805) (lf 11543863340)))) (node (node (node (node (lf 548875) (lf 14362001419) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 837761895707918376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094343) (lf 7674737324360576057356) (lf 7047094343) (lf 7047094343)) (lf 1974509)) (node (node (lf 42334217805837) (lf 1116991671687872523) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350181) (lf 1008905279289163828) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 972862187813453850) (lf 16040714439) (lf 16040714439)) (lf 2023607)) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827363070096) (lf 1044912087216488460) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976631495) (lf 891809487940730928) (lf 122609976631495) (lf 122609976631495)) (lf 3506477)) (node (node (lf 2214846491) (lf 16643981412) (lf 2214846491) (lf 2214846491)) (node (lf 4362575931) (lf 7969876220142187741192) (lf 4362575931) (lf 4362575931)) (lf 1585320401457315920) (lf 3391845))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8855446054063609479208) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098593280008) (lf 8560036929110215540756) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 62129856913489)) (node (node (lf 385055) (lf 112156897542155) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 8855301946572114755638) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 6494001601647080685604) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 210014640652382)) (node (node (lf 117110136283269) (lf 105565330604086) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187621) (lf 7674476113383164837896) (lf 3557187621) (lf 3557187621)) (node (lf 8120901719) (lf 972885277557686334) (lf 8120901719) (lf 8120901719)) (lf 3391803)) (node (node (lf 53330676293661) (lf 7527046286976412385308) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356260913) (lf 5903624713299868942348) (lf 35738356260913) (lf 35738356260913)) (lf 1013431976446263456) (lf 3424627))) (node (node (node (lf 11074117765) (lf 819747500218302504) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 8264979109117012951084) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495239061920055308) (lf 8560027923010472411158) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1085498367919587504)) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1116994970223149114) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 972867685371592740) (lf 48933972254741) (lf 48933972254741)) (lf 3211535)) (node (node (lf 963857191810515078) (lf 116561118134336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 5903651732698609958920) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 8560262135479863541828) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424585)) (node (node (lf 1008911880453062800) (lf 6863008536317934354460) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713411) (lf 7674521151578461880332) (lf 13624713411) (lf 13624713411)) (lf 16577847495) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 94564711235595) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915941000) (lf 8264979113515059462196) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6376005711) (lf 7674737329858134196246) (lf 6376005711) (lf 6376005711)) (lf 958565)) (node (node (lf 10805715081) (lf 105564391079976) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 1080980466318475348) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 7674728331454972461094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244321)) (node (node (lf 15944730714125) (lf 14227898452) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705065) (lf 7231916385199915925512) (lf 8120705065) (lf 8120705065)) (lf 6510338127) (lf 3490133)) (node (node (lf 55528894308389) (lf 7084324435803647606824) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163408068740) (lf 8560027917512914272268) (lf 112163408068740) (lf 112163408068740)) (lf 7584161833) (lf 12214919222)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138778) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707747) (lf 7896071247040891846696) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047012361) (lf 8191029990041315360788) (lf 7047012361) (lf 7047012361)) (lf 16175177901)) (node (node (lf 112711552835717) (lf 963870384875814966) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 1116991671688265780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7583965263) (lf 8191327230915257237530) (lf 7583965263) (lf 7583965263)) (lf 8121032793)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 792723702222815268) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1044931877553029168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244337)) (node (node (lf 2080595991) (lf 6715371533333206204444) (lf 2080595991) (lf 2080595991)) (node (lf 4362575925) (lf 7969885227341442498568) (lf 4362575925) (lf 4362575925)) (lf 1585320401054597152) (lf 3539301))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 6862999537914772619308) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 7674737328758622568468) (lf 13893214411) (lf 13893214411)) (lf 1657386792662138960)) (node (node (lf 1187979) (lf 116554944118795) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 8265096208204882935862) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8191102056431446442020) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 954862087049461892) (lf 12214550582) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661720085) (lf 7231790284410349322248) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967257) (lf 1044943972181000254) (lf 8120967257) (lf 8120967257)) (lf 3277119)) (node (node (lf 106113677910173) (lf 774704904525938716) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575905) (lf 6493920523659648335884) (lf 4362575905) (lf 4362575905)) (lf 55531981545509) (lf 3424633))) (node (node (node (lf 13221798021) (lf 1080956278606266408) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 8265006130714777223212) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 8560036930209727168534) (lf 130305886871693) (lf 130305886871693)) (lf 974947)) (node (node (lf 1140957193) (lf 105563585773596) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8265105220901695832128) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 792724798043455526) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227925)) (node (node (lf 1269787) (lf 12885721152) (lf 1269787) (lf 1269787)) (node (lf 135252212596886) (lf 7674584199774221926408) (lf 135252212596886) (lf 135252212596886)) (node (lf 12765570287405265141786) (lf 8191327255104513048646) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244363)) (node (node (lf 2886000675) (lf 7084387479601361141788) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 693631312589963276) (lf 14161633475) (lf 14161633475)) (lf 135255904026790) (lf 3506559))) (node (node (node (lf 92368171745412) (lf 819754097288069172) (lf 92368171745412) (lf 92368171745412)) (node (lf 10994520702000933650442) (lf 7822284277342989189172) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 8191327228716233981974) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 14027071633) (lf 11275026472) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 1117015860944044122) (lf 97318390276241) (lf 97318390276241)) (node (lf 47834326425623) (lf 7674737338654227218470) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 10478020867438799962124) (lf 123159664394326) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1405189058732654632) (lf 8191147077034557440008) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 123710025162959) (lf 3359067)) (node (node (lf 99517145063587) (lf 7084360464600666636328) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 7674611223571009454092) (lf 1630279) (lf 1630279)) (lf 16175145129) (lf 12482723851)))) (node (node (node (node (lf 1335429) (lf 15033524320) (lf 1335429) (lf 1335429)) (node (lf 12282306727) (lf 8265060171711282511912) (lf 12282306727) (lf 12282306727)) (node (lf 7047159877) (lf 7305604288900155785236) (lf 7047159877) (lf 7047159877)) (lf 7584210991)) (node (node (lf 7527046280383705464964) (lf 1080963975187660854) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 7822257256844736544822) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 7305703374689027883040) (lf 62128917192781) (lf 62128917192781)) (lf 136905708437736)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1103509465208782916) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 8191237171017337569328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424565)) (node (node (lf 6375858207) (lf 7822176177757792567324) (lf 6375858207) (lf 6375858207)) (node (lf 4094074909) (lf 7969930263337716285448) (lf 4094074909) (lf 4094074909)) (lf 123710025113761) (lf 3375473))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 4630585349) (lf 4630585349)) (node (lf 3288670245) (lf 810742496966901804) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 8191327227616722354196) (lf 1679437) (lf 1679437)) (lf 132507192074449)) (node (node (lf 1695889) (lf 123154631229530) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 9150593966940080570422) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8560054952304818077732) (lf 14430150867) (lf 14430150867)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 136351656640566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134152566751380) (lf 6124994647185017716744) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930389) (lf 1044953867785797694) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 123705863938193) (lf 7084360458003596869660) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581232) (lf 7453151215494289850380) (lf 1581232) (lf 1581232)) (lf 13134604253569890156580) (lf 3187075))) (node (node (node (lf 581639) (lf 837764098019508268) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 1116987273641672748) (lf 97318121808009) (lf 97318121808009)) (node (lf 8117504253868195217548) (lf 891795194289569814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987)) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 9150593979034708475980) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 7969786164642314584102) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 102814874558611) (lf 117661435084876) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421737) (lf 747672309095251976) (lf 3691421737) (lf 3691421737)) (node (lf 14832804045) (lf 8560262142076933308496) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 11476967587) (lf 8855274910680699322396) (lf 11476967587) (lf 11476967587)) (node (lf 5704884293) (lf 7674539165976971395084) (lf 5704884293) (lf 5704884293)) (lf 1908841) (lf 11275395112))) (node (node (node (lf 221195) (lf 864790093561856052) (lf 221195) (lf 221195)) (node (lf 12550791339) (lf 7896125296833490157620) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 7231844337501482516506) (lf 14027448523) (lf 14027448523)) (lf 8121147479)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (node (lf 106114751733905) (lf 1117024657037197412) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038389123694614) (lf 8781587019075087368230) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309863)) (node (node (lf 88521223348365) (lf 15033172058) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 891787497708175368) (lf 34638576050203) (lf 34638576050203)) (lf 123160269340830) (lf 3539291)) (node (node (lf 99517145063557) (lf 810740297943646248) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430036163) (lf 8560081960708442816524) (lf 14430036163) (lf 14430036163)) (lf 16040960203) (lf 12886040640))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 8264961092519480180776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047012421) (lf 7305793435686459179020) (lf 7047012421) (lf 7047012421)) (lf 130857723052202)) (node (node (lf 1400971) (lf 98965375451188) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 963869282344288308) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 747682204699901978) (lf 14966972619) (lf 14966972619)) (lf 16712130775)) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 8855234388183685070992) (lf 1103463281961631756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 972870983906476074) (lf 135804250415303) (lf 135804250415303)) (lf 3309867)) (node (node (lf 990878240020267148) (lf 131956428636256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12550815898) (lf 7305793433487435923464) (lf 12550815898) (lf 12550815898)) (lf 53332690018337) (lf 3473761))) (node (node (node (lf 1204363) (lf 16107233392) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 954855486690852904) (lf 1384489) (lf 1384489)) (node (lf 7047094281) (lf 7674566191972782178324) (lf 7047094281) (lf 7047094281)) (lf 1958095)) (node (node (lf 385041) (lf 112159514902604) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 7527136373262611120182) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 1044923081460006944) (lf 132506252353741) (lf 132506252353741)) (lf 1941725)) (node (node (lf 99516339626117) (lf 131953475846196) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 5903588682303826657288) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 8781623053369664536624) (lf 66526426882133) (lf 66526426882133)) (lf 3227961)) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 8560289124092278980616) (lf 4228341807) (lf 4228341807)) (lf 1013431976714764496) (lf 3506545))) (node (node (node (lf 11074084997) (lf 1116978478823964700) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 6863008545114027376684) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920104516) (lf 6125057705276382412822) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507057660081)) (node (node (lf 1433735) (lf 131950724382820) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8855392020763685584954) (lf 7449468967) (lf 7449468967)) (node (lf 963886882651390098) (lf 7969786163542802956324) (lf 963886882651390098) (lf 963886882651390098)) (lf 3293449)) (node (node (lf 118209782145171) (lf 131953878499386) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 7674521149379438624776) (lf 4228309015) (lf 4228309015)) (node (lf 136354476007638) (lf 7969930296323065118788) (lf 136354476007638) (lf 136354476007638)) (lf 3293511)) (node (node (lf 1008911880453079196) (lf 810733701544968220) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 8781316788803793485836) (lf 5033730115) (lf 5033730115)) (lf 16577798343) (lf 3441021))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957412) (lf 7527109350565335220276) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 7674728322658879438870) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 1008922871206723668) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 999890383050096678) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490077)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (node (lf 4362510377) (lf 8191102041038283653128) (lf 4362510377) (lf 4362510377)) (lf 53332690034775) (lf 3391829)) (node (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7231862344203410636812) (lf 117111747289221) (lf 117111747289221)) (lf 66527500738601) (lf 12080701492)))) (node (node (node (node (lf 286739) (lf 14362435670) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 8264979106917989695528) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436399625) (lf 8560226075896518934540) (lf 5436399625) (lf 5436399625)) (lf 1941709)) (node (node (lf 80999653353768227677749252) (lf 864791193073483830) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8855446060660679245876) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 999883785980330010) (lf 16040845519) (lf 16040845519)) (lf 16577650871)) (node (node (lf 14161207443) (lf 11543543852) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1103472078591655956) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 936845484885524528) (lf 122609976631447) (lf 122609976631447)) (lf 3522861)) (node (node (lf 2214846487) (lf 136355548954736) (lf 2214846487) (lf 2214846487)) (node (lf 4094124085) (lf 8191237149027105013768) (lf 4094124085) (lf 4094124085)) (lf 1585320401457315872) (lf 3424613))) (node (node (node (lf 1597587) (lf 16644137080) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1080956277062664232) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 7305793440084505690132) (lf 1663051) (lf 1663051)) (lf 62129856913457)) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 9150449851752004452406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823360118928) (lf 747687702258040868) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 210014640652350)) (node (node (lf 810733704834072708) (lf 112162400469046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074917) (lf 8559919828922833928200) (lf 4094074917) (lf 4094074917)) (node (lf 6510288981) (lf 1044942872669356094) (lf 6510288981) (lf 6510288981)) (lf 3522875)) (node (node (lf 10625612834976808796176) (lf 7822194192156302082076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592305) (lf 6051198665889813790732) (lf 4362592305) (lf 4362592305)) (lf 1013430876934635680) (lf 3252619))) (node (node (node (lf 13221601413) (lf 819747494782369803) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 837764095402262572) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082885) (lf 6494001593950499291158) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919390896)) (node (node (lf 1695919) (lf 98966515908636) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8265096213702441074752) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623812) (lf 999889283538468900) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244303)) (node (node (lf 963870385950048390) (lf 117660629778496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 6125057697579801018376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 7969930297422576746566) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457353)) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 6051225687487578062860) (lf 14161584323) (lf 14161584323)) (lf 16040648871) (lf 3359103))) (node (node (node (lf 756683911430455428) (lf 1080958476085461003) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 837768493448773684) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 7969930271034297679894) (lf 7449747535) (lf 7449747535)) (lf 958549)) (node (node (lf 11879456905) (lf 112161460944936) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783081) (lf 1117009263874310228) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002018649834291348) (lf 7969876236634862157862) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277089)) (node (node (lf 18143888187405) (lf 131955623329876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405158271735988264) (lf 7305703361494888349704) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 6510338079) (lf 3408215)) (node (node (lf 55528894341157) (lf 8264916056523206393896) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561454579844) (lf 7231871351402665394188) (lf 116561454579844) (lf 116561454579844)) (lf 8121032745) (lf 12214255627)))) (node (node (node (node (lf 1106053) (lf 15033171975) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 864783493472190504) (lf 11342766243) (lf 11342766243)) (node (lf 5973352517) (lf 6125012668180596998164) (lf 5973352517) (lf 5973352517)) (lf 15906480301)) (node (node (lf 112711552966797) (lf 1008906381149601846) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672508940) (lf 9150666023434607001652) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192783) (lf 8560262112390119358490) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1103509463061299236) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 7305793455477668479024) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260721)) (node (node (lf 4228112411) (lf 6862945485923151052828) (lf 4228112411) (lf 4228112411)) (node (lf 4362575917) (lf 8191246156226359771144) (lf 4362575917) (lf 4362575917)) (lf 123710025212113) (lf 3342697))) (node (node (node (lf 872488965) (lf 810733698323546123) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 7084360466799689891884) (lf 2751782921) (lf 2751782921)) (node (lf 13758980291) (lf 8191246162823429537812) (lf 13758980291) (lf 13758980291)) (lf 1657386792662138928)) (node (node (lf 1187975) (lf 117657073041494) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 9150539923744552026166) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8560036937906308562980) (lf 5839167571) (lf 5839167571)) (lf 3252619)) (node (node (lf 954862087519248516) (lf 123157516910646) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93091568025196665124454420) (lf 7305577260705321746440) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509781) (lf 972891874627551294) (lf 123709622509781) (lf 123709622509781)) (lf 3309887)) (node (node (lf 123705863954589) (lf 8855211860285916020764) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362477601) (lf 666609714825691148) (lf 4362477601) (lf 4362477601)) (lf 57731139018789) (lf 3449251))) (node (node (node (lf 73735) (lf 1116985074618007563) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 7896161321232462676012) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323589) (lf 792716001950433302) (lf 130306155323589) (lf 130306155323589)) (lf 974931)) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 121510599237843) (lf 7231916401692590342182) (lf 121510599237843) (lf 121510599237843)) (lf 3162391)) (node (node (lf 50031738724379) (lf 131954281152576) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 8191093033839028895752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 8560262136579375169606) (lf 15101305045) (lf 15101305045)) (lf 3293515)) (node (node (lf 3422871587) (lf 7527109337371195686940) (lf 3422871587) (lf 3422871587)) (node (lf 945866985711370435) (lf 7231817308207136849932) (lf 945866985711370435) (lf 945866985711370435)) (lf 130857454583974) (lf 10470088732))) (node (node (node (lf 92368641532038) (lf 819754091852234763) (lf 92368641532038) (lf 92368641532038)) (node (lf 11745468587) (lf 7896071253637961613364) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 8560262110191096102934) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 136347495727194) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 7969930279830390702118) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 10478020865789331144716) (lf 14362116182) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1531963) (lf 8560081958509419560968) (lf 1531963) (lf 1531963)) (lf 123710025162911) (lf 3391835)) (node (node (lf 99517413499043) (lf 7527082322370501181480) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664488512300269574) (lf 7969759128750899150860) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712016041) (lf 12483387450)))) (node (node (node (node (lf 1597573) (lf 819207) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 918826689671823400) (lf 11745419427) (lf 11745419427)) (node (lf 5973254153) (lf 7674539170375017906196) (lf 5973254153) (lf 5973254153)) (lf 1648379043718479918)) (node (node (lf 7527046286980976582794) (lf 1116992771199516683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 837769592289312822) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 7969786161343779700768) (lf 7584096337) (lf 7584096337)) (lf 136905708437720)) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 1103503968992739416) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 8781532981377116962864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473717)) (node (node (lf 10805829787) (lf 756690505345335324) (lf 10805829787) (lf 10805829787)) (node (lf 4094009373) (lf 8191291192222633558024) (lf 4094009373) (lf 4094009373)) (lf 123709890961617) (lf 3408241))) (node (node (node (lf 1409392645) (lf 963856091493089308) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 8264952087519248678956) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 5903651740395191353366) (lf 44535388921925) (lf 44535388921925)) (lf 132507192074417)) (node (node (lf 1302667) (lf 136348770959450) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 7527136375461634375738) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 7231916400593078714404) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 10256777044238822162438) (lf 105565599039546) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1098977826827436180) (lf 6493929528659879837704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454570708) (lf 7674737355146901635140) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 123708011454621) (lf 7527082315773431414812) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581216) (lf 7674512144379207122956) (lf 1581216) (lf 1581216)) (lf 13134604255219358924836) (lf 3219847))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 1008900881242652716) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 972859988790198294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13651122103079349665842)) (node (node (lf 3288604689) (lf 10469802012) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446953) (lf 1080976068271964236) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237829) (lf 8560081975002093977638) (lf 121510599237829) (lf 121510599237829)) (lf 3326231)) (node (node (lf 6862900449933387776138) (lf 123158993305676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623157) (lf 7231871349203642138632) (lf 8120623157) (lf 8120623157)) (node (lf 14832803997) (lf 8781623070961850581072) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 12013838499) (lf 7822284264148849655836) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 720652910354235404) (lf 6778626117) (lf 6778626117)) (lf 66528037642341) (lf 11274616843))) (node (node (node (lf 352267) (lf 864790088797028363) (lf 352267) (lf 352267)) (node (lf 12550758563) (lf 8265060178308352278580) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 7305631313796454940698) (lf 14027448519) (lf 14027448519)) (lf 8121147447)) (node (node (lf 1812111379) (lf 98967589650476) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607913) (lf 747672312786239496) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441748167) (lf 8191327237512327004198) (lf 119311441748167) (lf 119311441748167)) (lf 3326247)) (node (node (lf 121506840682645) (lf 819290) (lf 121506840682645) (lf 121506840682645)) (node (lf 11584834534455804051498) (lf 936823494652968968) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123160269275294) (lf 3318163)) (node (node (lf 99517413499013) (lf 8264952085320225423400) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430101703) (lf 936825693676224524) (lf 14430101703) (lf 14430101703)) (lf 15906463915) (lf 13691314252))))))
set_option maxRecDepth 524288 in
private def p27584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x367a09dc19700b60d3409d4ea38062081a750c1a30b360712739c59b038d39be0d185829bf708cc739473781ea12ba399c77f0e6d1be6162805b032e39bc37c8dfa8dfb0d2437e46f98df21ebc3994a478742291a74fc085034e3a3274ec0ef1c1d36660238d989d37095c079806300ed3a660d080d09d2f076c1014e9580923622749c58503651b460238d8881671b440594e9186ca2b12747c0f708fe0342746c0f71d1712040684e89939a0e8c4ea407384c601ca03cc04904c601e2743c59b0a351bb637681b29c1b38340594e85857e37ea741c0f71d011d063a087538f7e1d4a740c0870596034273fc0f30389386e0598e1b027939f603182cd01a139e60cb807d1cf139ee1a686fc9cf304041a68e3e9bfb37f40594e7780ae04f2365c6cb016539d617f83c08d9f02cc36787af0df2083a739c0db0df939c602b822d007601aa737c37d075139b636187149c4b036411982b90df938161d982e88dfb015c70c877f0dfa083400780051c09386602b86c70dba3892706ce1904211cd63cc87349c13192418346b5816638240d94015802a02cc70686b48e0f1dfc3834e6b8a12176a734c061035214140a647498e721d22366c6cd0165399e72081ae860702e4181413b820204ea138c37d04e1399625d85670a9d37c60318df09cc701fc138472d8f8a1cb2730c05701b2063c0d7813b0ddb38743764e37810603a41518e369cbf06ac1df4e5d859a089272dc0b9018a01ba72cc6190bb537c61668df08eef1f143bb47b58f6e1ed2369c6d30165395e3b9878b0fa91d9e3e287669cab1a042b586b09ca708741a94df3808603940384315862a0e941c0472b81ce37ca35fc6bf0e551f3e3e887cf1bc9394602380749c9f120c0684e4d891e15fa725c04500e938b60728e2c9c9309cc0598e0d0e051c063de87009b77011c6dd4e478b32146a722c0b31c3237ea721c7af0df1390637686c38f5e1b0a71fc0590166386c0a14e3d8e220ba271dc7d10e550b963818e2305c937de6fb82e49c731ac46bfc6a51afe1f3a6d1cda30b751f1e3e386a49c6f013404c4e2780fe016c0ea8e2704e61bdc71ac7bf0e05386670c86f89c6706fc1e14e3180b6389a717c3df1b4938b60418043013138ae0218045030d38a636780b28e871ebc3a14e2783aa083a38cc3c909ee0fda36cc0451b3d1ade02c87188d67016406d824901661b2c36786b30d6e1b0436c8e2580d6000c09d4d97808e365a173c2e70165388e3df871280df01140374e21808a03b403c4e1f811211f406847198e3202ca70ec7af0db1386e36c8e198f5e1b3a38cc6d11b5a04ea173c6d305ce1ae635c87189be7020c0be8df28daf1ef436b4e1780b200ec06c8df580d602cc6fa86c09c030ccc47346f59c021bd270ac1950275384e1db82e09c231ef437a4e0f80be01ba370c7bf0dc11cfe3de873e9c1b1efc3664e0b81be382a6fecdfd0da5382e0d780b31c1337d43754e078206052a36dc6db0f321bea702c13b00d6380e36b8e018f7a1b026ffc059027537f610682098d721bf2100c201003a08220b2c08502c937ee0ea820c82cb042c0b24df985c237de05987111beb1ef43654df3809602626f8c1db044901d602f80748f4718dc35ec6bd0f4535d66ba86969b1b01246c64def8a5a24226f6c08502c937ae24585a69b8714d424f85eb1b851a7e33a85390d3d37a60f186689bcf19d4354417382ae05ca6f2c67b0d61378e34b866b0d761eca38dc7c50e351f0e33b87c28d7f1afc3e0c7c10d4936866ee858c8f870c5c19e45918d4a16446d087c29bc31a246e94ddf8b1e37763c186bb8d761f0c352469b8ce61a6a6edc1df0065375e33984bd0a72375a6ecc6830d61375e09584e89bab16343b38da18f8a1e0a38ec6a51b421c726e9c6730d3d1eb63d6865e8ed31edc3b44dd18ce617cc342869c9b9f1d943bac7d10ee91a6e2f9869a9b9b06fc2d74dcb8f6e1c726e4c3c11b8f0c0417880d09b8b1ab431a87cf0fa21e726e1c6971b831634259c7b50f6e1e12255c4ab017a12ca6dfc66f0a4a12dc2674dbd803600bc1f54dbb80be098403a451d87a2147219dc677067536e66dc8b9d081a2e526dccdb3174210445c94db7825e00b410247318f7a1cc26dac0bd019a07126d9c42308162e626d8c0650d1610026d7c7451b5b1e6436d4dab8b8e19a26d4c3190675369e06180c90065369633685bf1b471a943c78da18f6e1f1a0efc1df0cd130de03284850801305661e8c1509e630da6cfc0ed00e3017c03841cd820604c20e3c1cd0172071a6cec6170d511a8e33986a29b3712042584d9980be03bc12e80729b2f017c13080729b2b03cc184451d8112121421d45178a3a198c28b4d938b461aa26c8c5970d51361e34585188afb02241e68d868af315f406685789b1f11fc2584d8d80be03c40394d8b83461674240857e9b13017c07880709b0f113c23e843a9b0b11fc2004d838ac21aa26c0c54d0d4a1dd46bfc7d10f8135f60f082809af71ecc3c6c7c50f190a4e149870b8d4a1c2c3d287c89af3185c6bbc5590d5115ce3338663034a0d522aac5730aaa11d43564d758f6235ce3e887ce9ae3044c0b04d6f8cc617642e982d5044935b625f84c1006535ae16e86389ad30e341bf4d678ace12ec2a64ad58a5a14d456a4d6585ba0a4a34bc66b0d2d2b7624d849f15b9) (q (ReplayFast.packedGroup 6 0x14ac2b387770f06163a7c8c07f056e1b4a3a0c47107920fdc3a084329f1f166c2c04f8d8202386a7c5c08108e61b2a7c4c2c5033a38a27c3c0f3034603427c2c64908fe12ba7c1c2cb053a3e060ee82809eff00bc7b58d6d02612dde7bf8b77046e337a7bfc24b046209245b447cf8f9e1ec2785c55b0a6e12f478548ab87ba0f844554f7d8d7a1ee27bdc60b0c1e10ea7bcc0f501ce2efa634c425083631a27bbc05102693dd628e8f738c1e18127b8c0fd02022eaa7b7c1111bd9386e02c8e1a9edb01540194f6b8d1a19a27b4c63105d1054e0d2810b02a51b961cf808d089a1b940bb4f67854e0c36074809c860b0c3405d83049ecb0efc0bf86a89ec70c7c1c24f618ac2025c0c44f5f8bc62a52628c34718a13d76332833c9eb7155c3544f598aae139a09bc10502bd04ce09b801b02653d5e30686a887e7198c6e943e987d2007c1f94f5588a612aa7a9c7ab1ea31af431c4f4f8eda1f227a6c6871ba53d2e3af84489e9315a42c74f4786320e2a7a2c7670f1a16e432c84ce9e870c6419f4f4186320cf279fc68f0a3d3cf625e84ea9e771c2c14c4f39897a13a279bc6770d513cd60df83be9e671e0c2c64f318ad21542797c07d01023c1c3bcc4b90ef23cb63b484d09e5719dc7844f298dd21a92793c12909d93c960de81b701a13c8e095833e9e4304740bb4f1f8bfa1aa278ec2fb07813c6e13d860487071f041898e3b07053c6613d83849e2f0c641c24f1586260e0a789c08100f63c32788c12b06813c3e17983bc9e1b12742244f0b825613a2784c6110d513c1e25c85528dcb1d7c3724e8b80b61d1c3a182091c52002c10741c981ea072262bc19d0336315a6d7c1a301ea3a2a38cc05909ee1c646d781429e0b0aec1d983a89e070aec1d98f018da61ccc1d44eff8ab60622021c04301353a9e0858ea69dfb185c2314e0984be382277dc3471bfd3be6088831902bd01e607780789def04140cf817902bd3bd6100820306360cf2139c28503a609ca702c307019e12ba6fec0531c09065e03e805b058a065c6fe4705857e07541be834d0e093bce2e686689de315746f34eef8abe1aa2776c3d30cd13bae07787cc9dd304d42af81848e0b1c1413a4db99b7201aa37ac1d11ce21bd41064ee7862e0cea38ec71d066d3b960d4814a9dc7183c3044ee1869237fa76fc01900e118fe167863f060d3a660308e988c8f191c35441c98b3a072276ec55d0d513b6e1be819702b13b6615286089daf0cf41024ed5826204dc083833a9da703bc03846238c460342768c4f102991b560a6802f08011b2674783ee823f0f2c200408f811e047c36a86c89c831b6c10841b19c8206c2767c48b08010b961728e849d9b1ca437d4ecb88fe12b2764c6430d513b1e1e5850308013b161e583ea9d8700c41f64ec183be080a75fc6730d513af627b81429c0b138c1f747059c0a1c12172c6fb0e520dba139c2b705ca09ca75dc02d021a0cf41034eb987960fb275bc3cb07dd3ad630882ae9d47011c7074e8f879e19a2154c04d0552116404e4e7985521aa273bc06b1c063852713cd7f0d5938963c4858c9c2f1d843e44e0d808e01c2702ce431d0936e63608e11042136de347835286b3089c03a435186a219941ac4db38d2a0dca6b2c01f1d451b3e02d86ce8fa3016c70647cd808a01c23e5c18f1c2d09c603f82708f8b0aec70247bf858a39e238cc4730e311ef62ee8db88f6f01446db407380ca01ca3d7c0651d1d1eb60c78e768f4b063c712479b857e389a3ccc4251b6501ae02b806a8b7b19b42de415980fa0562106c05b041909ce03f8272811f01ec0474431810210c21fbc05d07ed084e02d8212841f016c107421180b608420a1c059028504f602c813c827f016409f414180b205023cbc49d088d0cde338833689ab19bc26a44d38cde134a268c66f09a109d603f82748867020421944cf8cde133a3c7c3971ac916fe33685be8b7319b42dc45bb8cda16ea037c06100dd1e2e3db87ac8ee31edc3b8474d8f6e1d323adc7b70f1d1cf63e2875a8e4f1ebc39346d58f5e1b52365c7bd0d951cbe39e872e8e471cf4391470f8e7a1c3a374c73d0dd11e263c587888ef71e2c3bd47738f161dca3b6c78b0ed91d863c587608ea31e2c3a846e78f161b9a3afc7a50ebd1d3e3d2874e8f231e943c8465f8fa2197a39cc7390f2d1dfe3bf879a8e531e6439446ef8f321bba379c7bf0de51a963e686a48f931f2c35247ab8f921a9232fc7ab0cbd399e06c80571ccd3ace1be819705820ea2742c05b1d09385608080591c293ac607280431c1d39760318e5c9baf157c6eb469f8d0e1a7a6c2c0651b09363e0788d8e8877022421d40a18106028204ec08301390cfe33b833e844b018c1124281810e0a026bec0871af913a633a84e8829701840a5415180c205420a9c06102a501de02f80768137020c04d40998106026204fc083013d053e030814e829b01840a644ef8cea13ba275c67509d5139e33a84e689db19d4276433d8cee0cf21a0c67706811a76339869c8d4319cc3504d71810a35c20b0c08502c1057e042815e82c702140b1440180ca100234dc6850d3536a633b8da8986f0f4461b4eaf81e2365a756c0491b3d399e733806a9d570684703c0611c0d3aa630786a89d4f01840d0814a9c470aec06f83b305c11be61a286f88e07388c3814ea5808e) (ReplayFast.packedGroup 6 0x3f66204841508263532718c413081e10546ae4b9b83aa1b3a598c2bf1c612cb606480b708ae2cc425746f5845a1bd2459cb99080a2e42455c6150d51228e1148cae8e8b138c6ac47439736110c596465f9156228c1ef88b283b3076421284271aad07666a784291aa5075e0ec81d70cbd04f63a287431b5a38a4004813c9fab101c5c54f8d8cee360a63fc7510f752f8e1628e7a97b32f6463f816d17c52f660b7816917b130be36b8dfe969b19ec3564b338c2e025c2324b31804a005c30983ec964f06547c64b25964a2ccc591816b16612c965928b2702da2d32592c16f02d22c925d1c1ef0b7d225e7ea8896966f0d843ee45938b262cdc34e8ba3174d2cde2c985f31fa12cd60328b35081e106c6174b3580ca017c59b840316693f5e3408e389fab127c44e4d59804a005c1f74ba780ca017c5d38d59084e2e5a5d3c40f081a2e9a7e9c6870d393f4640c849f104d3f3e25b84ce9f9b1a247d34f9b8d0e019403084bd0a352e8e06480c50d0e16025a4c06500c2017c5d18b4909e62e5a2c9c5931069389610986db0285164e2c985210192031405b806300be17dc2f987dd09623e6c34f8581173e08dc67c47f38faa1ac22c9c521019203147e587ed1c4a1a7433286871016160440c806300c2339c1d287f3070e0efc0aa81ab0b261e0c40887771cc938963f688190a421fe41d18dd90fab38943ea4fcb8d121a727e0c0170046185c1034fbd85f6080a7ddc7ed0fba0d743f34fa780c6018418b83569f37209c40c8821100a3c164398f329bd3098c03b4de783223c12658c3af04620ba2657c2b90d9d322618f838698970744621c2c7041d2fbe024807497ab238c46a8369119d2f4631385d2979b37a41124bc9875e092c1744b19832a04040a14b13820e007418d812e917f0afc10948bd8332050a45cc6771b3922de0c28eff020a37b2458c92511be04744b648af8fae201408e87e6915312f43478668914f0f7c2f285b8914b19ec34b48738a5e17842dec3e11e89132e32c84cb0b79218e1cf886290cf1d843c94863811a214e3d5875f0899211e18e8125067d15362b4854c9083185c04b82ae907b0b5c31b48398eb61e82401c083010e0bcc0fc82aa8ecb0d1c65743eb8fee1fc41f587650fca304c3ed8fc118263e8440a8157100620d63428dd2900702140418bd1011a009c00c853d0262214c2d085a510060224041802b00323eea3b2c3eb18261fc47cd8873108e1d942ac860f1bce320a3b2cfa101060214457808d117e055c5e4834717a90fae7cd882f0fe23e8406180b5010600ac00c8fc1191222e441a8fcb107a1a1c7a6869d0a423ef425683eb107222c445e88a909720f742678bef0eca1dd42a68441179a0d246764839907a3e843f88fc1191220d47e5802b00321a1c34e8fbd07d6030c05a84ad10720e4443388a510c520e641e8fa10fe23f0464488b9106a3f2c01580191e9a1a1c34e8fbd07d6030c05a84ad0a42210445288a7097220e2452c49907ba2116676834918cd210645284990b1a1e0c35d8b1306922c6241fcc4b069232c241ecc89101d20e63378083010a377c3e481ab0eda060408b84d0906b22e46448fc10fe23e8441a869f116e20fa41ac8b91912030c05f80b5188620d4420883f07221a1c7a6869d038a148441c84b10c920f0a41cc83d0cde368404480830056006424f8499108a20e430983ef08bd310e7e087f11f4202fc05a8027003207140988fa710a522de06180bf010a22dc2bd8c4297df2f2c1a48bee9f971a7c4074fc98be61a7245cc8b90d4e3eb245ccc890ce622e43544fc7893618d245cc8b90d3a3f0c06080b5077a17dc1834fc38c8a0ef245cc687116e15a445c4c8999123f0a5e6cfc7179a10fc5e54fc78882110c6334fc39f861fc27dec5611f793f0e2788fc11f42030c05f85811f853f067e08fc58d0a1a727e1c3a519cf31841a48ce6991320542b3881c9887055c621834919113f0606080290bee08927dfc49d1b413ef606180b50112020c015801907de1174231864309613eee1f7845c9f730c1c1e14fb7893216327dac1c5077d3ece29d8f4c990b15646424fb19ae61aba641c089010600ac00c860f19053ebe32c8341022e134a7d6c089010e18227d5c3e30b712f465e4834917a13ea63b684ce88c315842304f9b8fe21f9433583910f8235cc33f8f9a9f4f055c40a4f9b8112021c3058619074a1aba774c2ff077932163098c8499070fbc231471f8f221c7a60cc083010e0bec7cd4c138106021464148878aae14dc79c4853810602146098c189097212c0f481ef10a5212e42581eb110d32160448083094e1182641c55b037e061263cc4b909a130fe3ed87e9023a202260bc083004e00640428ee903012f3e0418087010a2f3c64182871909304e60b834d182630fc0b78bc8806f00dc0354c178106021463c8c1702de2f427d2c7ab0d7a18d27cdc615055d1e8e3d187aa9aff1eac3c885b898f735fc3574c19810602145efcbdf183130862f28de297bf3e6c610816d17bd306660c8c7a9f4736641e14c8d89621182600cc8d194605ac6004fa1804e02fc0a54bdd82de05a45ee4f9f89723cb679687c69f3b3d3c2674c19983205bc5ea4f9b82d205ac5db4f999c0637fa7cbc2511d2d289e027809c9437289c1ef8a1a9f2b195432c84f883cb07943344f939ace))) (q (q (ReplayFast.packedGroup 6 0x1db426a50439e8a37ea7a7cf4f09a93cb625b8f2c9f9f0f8c7e750418bca38226efc56b1bbd40fe2b48e38a07b03dc1e0503b8d0a176a81cc68b0bb540de0448d6d09ce13a41e68123006540d629a89848967163c25986969e4f15741f38f26a06719ac3368a94911719ac338888aa06306fc45b4f338eee3cca817c01f040940b61b4894ca0570bcc1595029898600ca813c4d5099e0ccc265500b805e007c09a50038caa1a5a7fec5591d7d3fe634585149fb71db43c94fd98bd61a5a7eac355034a042c0b04f9b8bbe18da78acf1511493e3e3da88a49f1305541c347798a5e1de47834f85893e37727bdc79f0c693da634285d29e971a7435186870a813c1e25c854c89f3133c27c84030b191ef626286688f331ef43cc4dcf8972373c7834f3186ca298a6e7cdcf099d3c561f08f450f653c4e02a83ee870719c41c14efb87c236fa763c4010bb53aee2908dd29c6319c408e8f2c93b30e3c1ce89d89c2f14944ba4e13835a3772704c6bb1bf71ecc4524db993920e4c5384d7d86ca2452532c7b30d2d23064608a65072626f2658c35f06d623a24efccb1073a0e544ef4cb193820e6453a4c83893e3d4a5edc2fb07792f4e4b8852b12cd2f264948b3392320d8c48a4383871e0e0a464c38f073a0e544ea48c594de0e4c4e348c187320e344dd41b181b206c245bc55b116d22ee0818eba916b0aec65846fd846e1bf2456c2bb179122a60718f689113016c7c4488381be384a38cc19b0e31220615c8dfa8f9b03c43e64871892238c20b9c39302e521be3088ff890db10547ea486b9fb23f6a434c6751151219607b8f8490bf068c7c7484381ee382241dc1991df509c616082708f8b037c3e2483780aa402a3d4c1a71ff91d8e0d381608ebb158459947598ab2320a395c1a102991c361d18dd88393068c0e4407381de01ca225c38f08951b9e29c8f9a82e30b446be40fd8c1a05c446280fd106e01ec040807f0c221ea4437444b80fa01fc78a444989163b1a0bac49d0b1905c60b880fd02ea18442b2807d01020e6c22487590eea154443444498dce184441b808100f6112c22483e310c905d607e86711c2e03f441b817100f60204225844902ea201a224c08100f620dc224849108960f64789886b0c221a9c03e807f10e216bc2778f5903461cac8018bdb0bfe2f4a0b8c0fd02e220dc338808100f618443ae87ab0e1a3d2a3aec3950736217a386c49b106d05d61f1882282e303f40b8886b106e3c4c3af87590eea1844386839b02e91c3603e80811e6221a219ac671071e1eaa0bac6710f5505c607e88370d4e0cd42d385a9035603d40dc81bf0e1a05d4040807b106e124422487630e1e1ba421e86a700fa01fc308809f0eba045c0b8884310660e6c0f782988ebb01f4040807b09d213bc6b8857d17b51c3621e80fd099204cc308809f0e1a04743ec470d810201ec03f8bb30bfe2ef219ac87102ea0cd441146e78c2221b219ac521106e19c4040807b07c6112c3ae875f0eb61da426a84cf09960cd43d54175906e1a9c03e808100f601fc3088865116a0e6c0f782990e1a1b9c3b08449092216ac0d581bf02ea20ea438c521106e020403d853d0a6e220430885e109360f7c224875d0f6a1d6c2dc85bf0caa07bc34b88709103020403d88c91176126c2f5867d08921a5c3da875c90d720dc040807b00fe184443588c10f530e6c0f782990f521c3241bc8370c1e22b2430c31f06a520de41b86110c1e218242cc63903560b5c1e148378ce201ec03f81ef07363cea07ec0fd0c1e2202146c53d1ba503f630888590c1a222407e888507be020403d849b08921d743ad87610cda17842df828d0f9103f607e860d11111ea63b083df089503f644280fd0bba177c7e2888c81fb183c440888507be03f214bc7610f4d03f6308885900f601fc3d48297073e20dc1cb887f0c1e220444280fd0d4e0204225875d0ec21ed43ad87a70b7218e432a8491093a220c38481bf111a16bc29086968f53183c44088850e1e1ea46dc888d0bbe126c31c4db981fa1c262fb8fc481fb2124308860f01fa216444288810e1207ac2f1875b052b0f7c2df40fd80f601fc3088859110a07ac14a40a79ef6181201cc349046e03f401c80a71bfe02b40528db8814f00e411b86dd1b5a08243628211014e01aa812c66706ad408e18c83869be309446f8502181d6027a711c2851c45407e0e8822b041922fe0ea88bea03b0e3c1c68918a0370da448b5019873a0e7c52250178aae13a280ac98b12c60f8c4b7501381ee03cc2d64e31881e3f9a3dec1d90f791e660ec8ba10f322e920ecce3103b140462f685eb1461403e2df88390c6d403636d814081cb0744162820c80870394021500b84be0a74804c1dd040535d633d8d750d59401e1e58d84a00b14c46f1500382f235c2800c0ed00ed3ffe06c806a9ffb121c2bf4ffb8c1e10dc30148ab8ab622aa7fcc27b05593fde02480709feb03bc6f44ff380ee01d405e801f08013fc62b081889fdf15742764fed88062e7a7f5c4b9099d228e0e888a29bbb37742ca4fe98b3215ea2cfc59f0d513f9e7f3841b0842354a7f3cd3f084e35127f2c5490a8e3f8e2ae84bd09d92d1e2018b469fab10347ea4fe1869a1e920d8c1b100d531fe63f842a9fbf199c332851e9fbb104420e8b869fb73f6c6a084291a893f6e20f84211aad) (ReplayFast.packedGroup 6 0x2e928b6d13d2295045633186650229423e1b487e89a231a3410e908e993f327c68883b7194545ae29a881ca2d306fc77f5167874224aa85ac68d0bb12ade85a8ab6a27f0bfc89f81bb1ce941de0cf8dec9eef06240c281051eed2bd6029813495e341dc5788af4a25f130c1eb4d2199a62e941168d00991b348464650b38ad63682690cd21216644ba8b2d0d511d9330e0c481850242330a8adc3171ed5340e29a89fe998f188430247bd8d161ef2661c085006532e60b8916297d32fa46618287197132ee05a80bf21352fee6f6818497ef02248ad4beb97d6340c5fd828b198d2fae5f58285051e2fda5f5cbeb050e32ea523c3a3148d458e2eb8c67186d45861658280a1af02e486b515f834a0532181c0cb060545760d2810b0295456e1e68032949b0e6c1c78a4ca2b30f5421d515789da4556333833ca16b14d485a510581724412690d0b31231346e5b88d1b081234828a9c407172944fe329913f0c9944de346913d0cd12a965529136a2a30f2c8a250a18a6a42828a7c357229b043c334514b8d1e1ef28a4c6090c4a0a028a3c1210065451618d831d006544f6190913c916f018c45b51438a1645062808668a27f120c256513d864600ca89dc481095944e65b784f7167d44de56283a5155d2bc62b58af08c9f12b432751358d1e13141918668a267157c6b68033024613a2876d0b706d22b3a230c09708c12b5e3338352957b14b448f4ab7957a2ada567cacf15a614bc56b4acf8a662b3a64fc3af0762327a6b4c3a11ad125d6876897d0ae225d2867c52f219d44c689883af076e3292898cd1307623282646c929191a2562897c36d11cd44b64ac893d06c223f2560c36306da23a2554cac1074a2aa2552c3a307422a925bbcb77049e092c11c8b5aa257427447351298d124482893c55b1d7d44960839123821219a2890c32306a53bf62b08efc8ae715cc0c24dd58ad2375245bc06106a1024679280d1012222da53cca790ae229da88fc4b108c944760ad8388a237024417c82aea2332534292894ea22f14cc48351158a5a14cc4b35109804e442252bc5330a5a295a633c68b0ba931964b8852512f52d0e6338b43081e3192838c93d06ba23f228ac51b1dca1452599d0711665444e2ad86a8a22305e41c3510f8cca374a886c26b1c1a099a885d0f70675442600c8135213d441e2f08638a01f0f8480750d1a1a21f02882c0bd0b05128e25484a301a1440e2af84e8a20324e41af8924a1ff370c52150fd897e423a10bc2170bb143ee1f284ec9caf01541f6865d8062080a27dce5709f5153e32e854ea1f3045c87c4f898f661ddc7c4854ea1f30f6427750f783ea07f401950f587fe176a879c4c31ed53ec62b489828f3b3ec43ce4ff18a721a82049c0931fe13c162978f04a1e315a449047518ea21e4a7e7c5231f9d420e2b09082a01f178480750ef8bee09b2876c5690ad625ca84ed09d06b60d9c47450eb83d6239a874c8390c713c1624f8f049ef7127c2f088731ef5439e1cd8904a1cb079c6d450e39d1e0fb2870c3e31fd63f6e7ed85bea1bf146428d848b0afd437624d8446a1b70b545e650d9817a160286bc0cd095928161b68a04a1ab0d9449650cda19a1632869c3b11c711e8e16e87a2a1a31dd42a750cf8a52259a6eac3dd093214bc6ea8feaa19b1e243d348598d761e7c42c8ddca18b4314865c04f030d43261ee8f9ca18f076c2ec4dbf87ba36fa862c183030e039c04e50c38cae3e72860c49f217f0e6c85ec2db1ea52af62978abca1770d7c50350b99d56361a567c535159d42de5408a910a5e2a12540c5350a662a0285ac533156942ce1b4836b11d942664c4852f12e132361b388fc979342645e44bd385ba3d4a579c083011202d40618c8c95d70c9c1c24ae595ca14bc5e94ae595ca14cc5794ae595ca14b45754af38a4a2bca858c14d06a13cce73285671e6542be18c812b067942b6294891e950f15ac2b48a86a15727d41cb89eaa153248c295891ea14f0e1c1c48087064d429604280870711428e193803302ba0e1a850c52d12e90c9e19283270065427e0428083030d4276496835d11d9426e0e58184a13342641d5907106b624f284cd07112b1425e24f8d6aa12b060c0c380e70395424e1af8936a12317747e24d678ace3ccc6b343c183760f02847c5d90baa423624684008aa705542a9508b8bee1a8a844c1ef07363692843c5350bd63822842c1ef1b49354615e8df89a9335246a88409173d420e3098ebea10307bc0f689eea0ff372c83ec65b066d41ee1cd89b8a0f3012c0748098a0ef15c42b48af2a0eb1a2c2a350738aba024c1f38464936b0e741cd89b4a0e30da41af892ca0df35ec34b506d863e21a276ec6750c263b72835c423083a104469f50418d1619a27d4c66b208137066e088a4946f3ea43c949bd946e26941cb89bca0d30e541ce839b1355133e29783e1099d419e1e68f12a0cb12e47ce506387c63d12430c21d10c1414e3379052a0c31a1c334505f89ee2f0a82ec8a31761416e2b586ac8ee714d457444f98f121dcc3b68681096e15ac27c5059863e415e3468356a0ab032c0e14f9d8cde3e72829c5331c1141463468fc8a09f0134050504d8cca1a72825c3d50cd141262fc869c946f0e7c1cc8a3694a70e541cd8a5290c31a344305045822e411279dc08d1e75411e026809aa08b)) (q (ReplayFast.packedGroup 6 0x19a2523ca4714920e9452541af81b206ba90ac1490d1e1462909c907119a047447f445b8ac2116a80ed01d127e0e5448b4c3992ca246c1b4894a8887484c61c8443177d484e222843f1779484623d86caa41f239c478811d1195384e1cc8e12a41b18842ea4cb7a41a32dc1278b4ea41b090c1228b68a2cf459c496520b81de3fda904c40f08062e42903c4191a9d481625e9040a3ff0bfc13648798256481242ec0c1016a09a48ff826a90b7217443c839110b548162af909ea12312742ca508fa1221794412485d871e0e6c42e4f29a11e1ff20b9cf2902e5480e0a68354a403020c0438eb4a3ff07e41844c2b85160a1c61551fd8c223eb28fdc6171b05200e7a3880307d547e604480870c1547de33285d2a3eb08741354fe78bba10547f351f38b3e194a60ec0c3017e14f429c857a97b32f6460e51f18cca17627aecf5d0d393b7e05a8ede8b6f2ebc2db8bb8a3df12f429b851a9e8f021c0428f46a123424441751ed843a0bdc2fa8266a3d7185475f51e984f621bc15880e90135479e0fc82aca3cb36a47a080512395478e2ed8c370c0547862c48193036542064aa8369124938062468e98983330641f54b178bca23e2581cb171c0201dc5814f3186d623ca700c2431c012a361b58f3094bf27fc54681eb147d28ae8408a5f03d228aa14bc2970899219e22688670b7d477e299891ca3bb14cc8ba51db86d623da229c36b11f103ae22980eb08fa12ba8ecc1bf0b513d8e13d8f62a3af14d44b551d58d8201aa8e9caef0a5e2be23b9c5330ee547464c685e1131d473e49481ef1319319e2fd8c6698f71a0c1d2839318f547363088604a39709ec13f8202a39315745d351c7833e39fa777c6751ddd078e11281e3067547162818c36a38744940194ec3803a3b0a849d093124545b68b68032a383090c12490e9a1d216fa821c3dd0bca410a8dfc48f237b121c30151bb8d4e0612736d199047e39b25a6c569169946e62ad8160a36f1a9c15751b5910e155c29b91b380a6139a8d8c55f09d946be3108602a35b021c169917aa3572354471836311a146a6162821095af198c56b51a785060ddc14042178d16085c63a803299bf337c1258245047232b266fd1a7045608f466f51a7999608c465b4c7d843a099a5f0c5a701ea16a25ebc53d0d4105be0b7816d02d22f820b7cbd702de31f260ecc1d1775469660d816b18453076612816b18392bf65dc8405177528ce57e8a310bc228ca57ec5ed0bd22bf28d1c0d1005208928ccc03b2331468633a8f5aa33f08cc8c4519d80560fb28cdc1e5050139b673682e0a33308fc03551918d52115c8c851958dde06ca8c8c647231f03dc257518d81720334257515b8036456a8afc35f124d456e01783ec8ddb063c3768dfe9bf301fc15b82851bf1311e1a28c4699c70d24671513b81e201da84ac611224d413654389229f27078416882249cb7040c72d814a9d9b42540d081829d7b042c8af4d7b84023a5c6aac31700a20cf2009c00d00261b3a2c6c47b08de163267fc61b0ada1ab2650c103029d327602a8206992b413419d4c7f8436034263ac3fd0bb131c62ef8c538cda378c32a8da2988b04ac3e14c158cce199428c4a5794ae244a608c67722b52e9e3078ebe86e30d148c58ecd06e12e7e332833a9693177c1f085330b7e35ec7ec489d843a0d42447cc7f0d2d222e179886e8f0301545fb46b183b608922c7c08705a2034227dc19b1d7913d607885992275075e6508c9d09ee31120bec1d702fa1a442a341d789ea20620bec0c9018a160440c817d03ae13d68ca882a83af202c030806500c614ac8c78b4919fe31d401c8c1482fb202c8c88593019203142c0882b0042005c44787e70b26222c0108017025e1a0440c852b00c633fc0308c7500ca355427a84fb169205f40c7836906d639840018e6682fb1a0440c852b00c633fc0308c7500ca355427a84fb169232ac0bc817d192a304406a88110a561a047c9858f08e21e046b981d70d620dac0cb488f82ce04ba43ec3630fd92136426919890eb15ac40c484d909a018c030887d06d20d8c1a8887490fb018c030887d06be0d444474897885e180a426c89d231a314c3f3919906d60d7c06480c50b02206433c88b7109a225c3e785dd174e1fca44ec81923324634295880a912f0194031805f112e175c135861905fe35d42f5889c912f032405b806300c2017c2ee85f50d2e227425888970f7231c467c8b9f0d7a066444086389bcb0c4c1c7838098a746348c844fb98a637941a484fa99c70d1c6715199905646348cbc819232b463c2c951938812352a8c8c819231f15ac4054c5380c601841a3834518a54636343882b0fce1a3c1af87ec9f4f1a3c7d3518185ae0ef278dc6111e3541a63e1820491530af4454488186922202819c6872301331e3068cc69dfb025c77e49bda0d226f27bfc67120653c0e0188f7e9db30644781445f853a3b6209ec0590279117622f86a708b9462e1a280e4915b0aec36986b91159462637d86c500d600141074b2780fa2c9a8c3c2f703f209b28c2c66d0d750bb617c82ed01a1460e0298dbd0261460629d86a0a2ff07e419d517d863a0cf28bdc0f51c9d45e60f385bea2ef0e4c35d47cf8f9e22928bac91d06d623c28b9c5691bb145c630281710bb532ee0428083197545be041808908c5454e4358b8d22a6) (ReplayFast.packedGroup 6 0x38e0e9822701c62f14076824504333a8c5d741d38452074c74d8bb483a703b40718bc5211e08a41b9859b178e3ab45db862f043240041d781d284332f145dc847f0885074e1148253175e2edc15d81a101c62f1484780ed00be03442c7821917663a9c14281d317560b8c38182708b370b54700437384522edc0718bc5211e03b45d483731786068c2cd848b178239f45da85f1068e0ebc6d945f18452017c07681a301c62f1484780d105aa2f1c73e8bb5176e1c9c38a87250dae068c0cc8347075e22a40a08bbf09e216762ce858086e72edc1b983798d562f1a1b9c5cf045109062db82408453038c5e280ed1762400411383730be22f047568d8f177608a46cf8e0d1766007c01a8baf0b6e0754846850916622ea437b86f303e20a145da834906f1363e7568bb90e73038c2038bc48be3038c5e28ead083a2ee21b9cead01c62f145dc8373083a2f021b9cbc706e62ee40718bc51762400411380ed1d4a2ebc2db8c4b080e106437f8bbb177e1ce423f85a50be212b43488fe486e72ee40718bc50c5618b45df841d178216946c78e1881c70dcc5dd80e3176d0dce1b986d58b962ec21b9c3730b862f1a30dc01f00e10dce0768d97175e40041138bb723161bec3948dad04c62ed41d783450daa2ea430d837317811b560768d97175e40041138bb72316390c38a8263176a0ebc4548bbf08fe068490e86d486e72edc0cc83730a5a0502071d21f1762038c8004e63a03e2eba720d241177d38662038bba963310645dc46b39c8205021bcc379176d110e20c8bbe86f33ab46cc8ff5178a16dc5dc80ef02721acc5dd83791b3e01dc278801f04ae30dc6c2835108ba110c55946b39fea48a21bccff5178a36645d7824501de0de403b86dd04ae08240728bb08c37066415d83af16322c8c06d86fd04922ec470c87330d720ea417082e906ee0a0c0b88bb300fe1acc30d8e358b9e2f1a58cc2d701da166c706807717861aac5e385c30b9e099a1bcc199028108a624680ed00be021c1698bb701a23a64162819f17522eac1a682290dba082480f8baf1b322ed4118821084532c642788d9f003e4232071c0ed1b2e2ebc113918b1c861c5437d8dad0dee38d41318bb5075e0d1416281d104522f1c0718bb3010e0b4c1bc80cd033e068482f925b17550de6169808701da017c8d68bbf248a0342071c22901da365c5d785dd160a0a1473182e305c20de40718fa48eff0b545e380cf01961aac2c18bc28c3f2f1c318846f01c60ad406784f124422ea402c81991c4a2ec41688bb31f221dfc30f4e25833201641a6800b1c5238fc007ce43001e084a005c00900163892910c3fd244149d603f81d5114632bc5d7822704663a8c5915273856a0b345d88bb703aa0d34938c2130db62c62937cbc7019e11e45dd83fd014d49b62128b22a4d718ac318926989622efa933c191176d497e2e7925ea29b04348a6422d83a60afc116820ea4cb103c5df526382962ea2930cbad24823de292fcbbb0b8a497620a8bc4a4b72c645d452598dfa2ec292ac4f124aa495e37d8dad0692050292ac2c706920842929c00f041d488e11380f11d46488a928c05f01de0342927c40f08262efc2cc8bc0a4970ddc0b3815ea107064415d86ca858301fc1608e289d070ae415f8bb51d062eca7b6c4831fd13a3e7478f6c9d43018c583919900d62ebc01a81db007a00cc7478bb88b373ab45dc859b24962eec0768ea12106100c5df508389ea366c8418fe4a497140c7f987090a8d417602e846901020384201840b249a2ee45e08bc300f22ed43a3818d1c52390c82e418d8316063c0c68ba917561414085814ca0bb11a40408dbb175e41749258bbaa0bb172c82e524b9b762ebc925923b97de48ea925c22704b6492a926c081081a2f142018bb900f22ed43a39241175a0384235805d03261b4c104924c8e8f0ae415e8747176149362018bb9081a2f1402480751b76089c12d8baf24972ec4924d18b176d491605e8ff788063fdc5dc5243876e06ca120cbb3175e2ed41558285048227c2914d245178910462088bc4a43f08a43a3c5c5178d08a63a3822917691d1e1319000845303b41148d891c1e48a45df422981da3fdc5dc9243008e2ebc1148bb104b601da114c229243e1d1c1048c4aa48f3fd45da524389e2490c9248ba8a48713dc9238bc31fea12045da9243177d492607681a1029a006c6c48e0f177e48a41318bb4a48f13c427984f71782217c5e1505f81da017c74c80d11752068c82f52459d5a48f2921c40d178a48a48005241881e100c5918ead177148a6914923f881e2c8a91ec407177148ee2018bb8a47338545d54b9b80fe2e6a91bc18b0326063c5e18ba9090216642828580a46b47541a28bb6a3ab08443e88e1100024752919c3490fa148c611a822904662f145d78b23245e3abc5df522f881a2f142078dbb164548b611482850f3548ae2278bb8910322045d44e7b9cf62ea2914c2bd0c62089c071825b04c22ec45d78c4b0806390c5dc87151d5a489e17483b7175948966c48b22a44708ac5d75221a43a100290fc3c508f20fda90ec51324371aac5e14e879d0e147a2e0c5c10cd1486690c8b8d081e351a90cc40308122e7284cd09923af14cc8eb521786761f0c8f3c05102612b0e30a82f723cd2a8e5518aab074a2b0a551c3a307422a8a283c50709fe)))) (q (q (q (ReplayFast.packedGroup 6 0x38c5d6801117622c1c09d8bb50572037c06c413b819a02e406582630c920c1c2588d79231903660088bb102762f0c27f820d00fa00245d581a517522edc06c834d064d04ee09d81a9175104ee0d38bab176e00445d8834d02760c9e36d8011176200145918eaf1cc508360028b231d5e2ebc0088bb100b6062c369820900222ec45db8345203d03961068bb681b300445d8818b1dc100165db8005178a00445d8818b019a02e416280e5175206940d481a117562f0c5d6807d01b20c9c5da8649076217c437581b30b0a12c22f8c0111762016c0c586cb09ff11ec23b8bc708e7170c5dd432781ca2ea40d08bad01b206945d5807d03522f0c0028bc500222ec40c580cd017208cc1d9832703661614258801117620b1402d818b0c5618f43e28bc724221c42193c0e5175206845d680d900222ec416282bf8dde4622072c01117620d34162818b01ca1c0c5d680d90df903960088bb10dba082411b801117620d340028bc50316032c5f180e51d0a036c5d78bb3176a0a74421400580222ec411d800501b22eb40d08ba9176e0d3438186dd041246a20a2c641096100166d98473177a02040088bb1047617c45e181450316033406280bf160e10a45e086c3084239c40358bb9175e00d4002811f07961a2c27f86690d9e32bc19382bf176a3e0c5d946c3810200445d886c311122eda239cd8f186e113c86b888707d105160088bb10476033405c80a9028a2f1c2f88bc308e62ef42108bb9089e188425745f180222ec40c581a917522f8c5db4145815202c40088bb1031611ec5e181a91cf62eda080c6a70ca500460a2818b11061b5c0088bb504b2095c5e28b2320be015c6cf8bb717861b1436186ef0e022eb406c83b1036604042f8858517522efc0d28bab00fa1c5c3208bc71b2e11ec7144717819a02e425847018342074c38140118022028e06f80db00d32eb40718b22802300441d78bb68023220c36b81450316004438a87170d861bbc6cf8b2301c6096c5d68bc50366028c0348bba814716140718bad05ae062c06680b9176e0eec15b8bc30b12028c5df862b09610ade0d481a717523dc441d40a380ba11dc3fd88ac80d305142e78bc7014601a2008c2d7028a004415b870117761cc42e5826c8e6309542e78bc51c022f1a380c2b7164605145db870104aa4972380cb2305ae220c398814503162ebc1368701068e2ea40d485c506f22f0a15bc883028a0044071825b04a62eb45e28baf1c022f1c15b8bb30b9e2eec02e8bb70c022ef404084712105220e0a2818b0d821bac3888d9f1646038c12b8bad176a0edc06f81b30b0a3e6215bc2b7050a220a7ccc011028a096c5e28257176a038c5d68f9922971f145db4f99819a02e4315863324d1380615e8e009b3f05146cf8bc504b209545da8baf01b646626cfc145019a10845dc8429082a2f045dd85cf023e2f1c28480a317511c0e0d0819f24722ea2380c0db075e0aec73683a905060a145d9837702e105160a282718e062c8a0a2c1451b3e06845d680d900ae06a45e181a517562edc008818b0172032c03586c10d8a1b1c36187010dde1ae47cc82251f26073c0ed8bb3175e388c1608271176a11ec2368283060e2f1c3208bbe9f33367c0d08bad03522f0c5db80110316052447983b10ad606ca0a2cd9f0196031405f8b07007600f45d78bb903b60894346834f028a3a3a6cfc70317522c8c7cc8d9f178210a42098ff59d4e2f127cccbad176e068c5e180111fea0de26cfc0111b3e3fd45e34d9f96461f2c7cc803b1b3e2eba7ccc0111d5a03640c5914b00d600247cc514b80ae00440c580d91b2e37d2834c5cb17893a6e9238bc48023089c00882270e0702e403b46df88f22f1a008d069178a17145e3801100d32ea40d48246802341a45e285c5178e172c5dd847916461b7c0088bc3034601a236fcb23019608940ed870280d33a6c5d64011977613dc5e3818b0686050436f874907ee01a400680111b2e1ada834c24f16453fd62e28bc50b9e2eec05c8ff50e4d417e0d481a3175204045d64ff5978a383c5f780470b6e23e27f2c5c517893a662ab84ec8f9711e423d847517762f0c8e28bbc8147089c5db82c90146038c12d8257175a2f145da83b30c5e037c1a382e90e2a387470a8bab0d563a62051cbb7044e2c8c3e580010012028c0358f918d821b5c41d47cb976e1f2c5d681a324351f2e5db82c9044e04045e282550f962eba756c347176d1f2e59181010f962f1423c8ea78b962eea74dc22716461c0c6cfc101178a2c8c0ed8d9f0b962eec2048bb900aa41a270cc5cf177504060808e19178d3a660d38bc29c332c8c2e78db3882a2eea080cb2301b204045d581a7048f486c5db4101976e365c1238bbb08f20402123c0cd0c32091c01881e1014d091e5db8d971646040423a8bbd1b662ebc01d8247068e39da700c62f05d136ce1e880cd018a423c5918b071b3e10845dc805517ee44f48a584009b3f06ac5db8df1176a0eec1d9834712590406080807d03160d1c35b4d9785922eda6c7c42117711ce608f8bb88e4f1054591472581de095c7078bc50092011c2db8baf04ae091447c470384862eba2f8c0dd23c1166e2078bba86e7106c5dc42e384b608a62068bc4841b0d1c0e8822b058a083437d8e431b5a38a40048dfe83a70d1c5d440e39d5a2ee407187391775) (ReplayFast.packedGroup 6 0x3ec1948e3f09e62f0427b8bc300b21b4c39986cd0dc23b641d48159175a0eac0b38e7286fb04fc5dd810f175201f40ca80fb065238fc2798bc109ee2f0c02c86d30e661b343708edb06fa3acc0b38ed9075639cc5d640b3976e055409f8bbb021e008401380050bba1c0c16a80b308ce11ac2f880d08167043c09f81550bba1c0c16a864d1752065403e8059065203ec0598dad03a637fa381c1150ba504fe09f81d3176d1c06087834917511be611b8bb08d872f1c5e287cb0d851bce0878ba9004e001407b8bb71cfa0d345d846d186922ec209fc13f09162f0c0878ba908ce066c23f8bbf00d203ec1948485177a020435b413f80361bcc5df92250da22ed40178401098a13c40878ba901f604fc2818bc30336050c6d680a3021e2ea41948b07233e2ec427a85cf02222f1c5d5847b164d04fe3688bb5014600bc2008329178204fc6d6919f1762172c2148bc48da31bcc5df802f0802008401380050da203dc3d7811f1d0249ba379c02f08021bcc5e185031782036493646f79786140c0d446f380d200bc20084c509e2043c5d4832901f62c1c0cd846d1c7e01f40058bab1762044427a413f821e2ea407d84f1027d1b460878ba901f600bc36882cd05962ec45db8bb3080213c445e86db8db622fa368c10f17520ca407d8021004e001458380d10f5e494406980f3177e2c8c5d6818f0d6e01f45d581110226109c6d58bc483a7043c0e946cf8da22efa361c42917810c9e1938bbe8d67104c5e043c988ce1234247848917762f0c5de854b079210ca326c021004e0014069806901a2120c5df46419b322c8a087c005021e1a2c3468150821f043c0868b070cd1186e9208bac89eb17443344329804e0ad401080051b2e2f1c194862701a217145e284f5177610342f8cbbf01e21c9a2dbc2bb176d13d65db8329059238d2249c427177d0c9e5e18bbd081e0c9a221d25f164510466d98bc486532ec4162c2c5176d0c9e9268b2285830b1c5e3800509063a0a15bc2c709ee49c2120c46f08f211d45df8bbb177a02243d7422f8332016403486c100121b2c16282bb17622ed41178241164509c62138bc48483173c2cd422f8b8a1c92106c40f084e3fd20cbc19900b201a400080031bfe38742078bbb0b9e2f1c23782c91c51042e02d81d500fe01a411b8345032e3a145d58e4311120b045e181991752042c73481a9884a2f02039c48d000a0b3c9288019211e01cc5e2418b88162eea0a0c0f71bd1047e1678e4e80f303645dd80e3175a12040788079178206342cc84b1023e3abc3248baf176a08f40718bad0c922ed406f863d178e0af423c8eaf175e18ac078805d00be00140a08bb10b1e2ecc03f82851bed05063248bb50c7a2f1c15e8eaf175e03c40d4411f890203c406c8005178a423c08f8141176a39f42eb4141978a047c24080f100f22f042cc84b109ea184c16b864c823f017c24080f1000a423c0688079178216640718bad031a0b541698bb11766160408f8b3109e2141492b8ba880f303645dd841101b22eec0c58bb500f205020c5ceaf175e03c424080e3175a037c3a3818b1b1a089c12d8bb1076e06a45e3863d176e12c40c8918b0b0a465437d41a981c62eb41db81d101be310c37d8e430dde1c54174926b0b0a2edc0c881b28317036457e4141880a2ee206cc0d9003e05045e28d89003e01cc5da83d1177a02041e58bb9177e11a40c584171781062e3a380e3175a037c0c685c30b962f1c5d8863100b61b2c1db82311c79050606c83cb177205042214101820216ba0a0c0d901e2186a06cc48b00be00142008503178203645d885cb178a423c2118bbf01e231fc5e2908f00be00140788d8d1d46163c73e824081b3122c2008513175213c406c8bbf028201a40c58bc50b8608345e3418b81c62eb408f848b080213c42898ba9031e04ec5db414181b22efc0718bad091610042898ba9031e13c4058846f178e170c5e2811f06921aca09dc34d201a46a208fc22f046a2ebc6cc8bb481b3038c5d6848b0802144c5d4818f09e2017c00280f100222f1c2e18bc5176e423c1a680d102820b4c055c6dd1766082445f401181c62eb45d4818f24464952002c18b00222ec40028bbf00d2036459180e3175a02ac5e181a9034e2ea45db8bab1ee20b141a6807d0d6e124c09d40ab81b22c8c0028bbf00d200445d8818b017211b47068071175e01245dc84190156228c74d40d9800a2efc03480d9177600445d880cd084a106c2138bc117722f1408f84490b8613c42848bc3178e2ea427f820d858e07c67128bb682770ec437640ab800a2efc03480d9177600445d880cd010201f40558bbd17560f440d28ba9176e3894278840080d30374070806881b300145df923f000a2efc05c8ff6800b00445d880d9178a08e40f8813b176a00145918011176236649248bae83e3001459180e3175a00445d8818b160e1bec6d687290e6a07c45d4820d06922f0c6ff814101f613c427b8bb706a22eec16283b1075236141b7837700620f4c355832b06523bcc5e341f180222ec45db82c5034a2eac0028b2302762ed46cc8baf03a21bec39a86f70de603645e280e3175a062c05c80cb1d2a01c41a283b10df216dc00e803507522ecc8d381f0827700440028b2301b209c409d82d704cd09c605c8e0c841b0adc5db413b800a09c206cc0051646)) (q (ReplayFast.packedGroup 6 0x140a685090a262f0c2d6846d1036205c35a405d81c62eb482e8bbd0016100c5dc805f00922fdc235805d00d2001458383b708162f046dd8bef029a2ebc113850b0a0237e40f28bb28277038c5d6800b0b12162c09d41599776038c5d68195176248bc5d78c4b1c861c540ac419585c648ea0acc3b71151050e0c98bac8283093c7f2413f86ee379a09dcbc11cd22f0a08acba9033239ea008c0111761044e0898bb5178a12440028115016a02dc7bc80f1175a2c8c2e28bb1027605045d4813f1766050c0ac8193178614147b6415986860ae412483b7014618645828159177200f47ff8e670d8a1b1c39486b906de0ba41ce8fa482b30ae405183430dea2ebc0ee8249001601545fb8033177a0f2c5dd847123a9050e5da8bad16462ec40a08ba9001600140a5413f82262ed42488bc5022a3de45d680f1164617145d88141175204ec15c824900ae028c09f414186921e9209fc07f00160014734814b17860d0c27f81931c8904ee08a80f102762f0208acbb50906001408a8bc10282050c0688087176604fc2e28bb082872f0402f80651646104c5dd413f84622f04598813f076e2eb4071813a827f08c415c80a3027d050605182b505a60b545db8bb317620d141d782311d0a04fe721871505c20a145d78eaf02772c8c2098472822b18f424184b1176a16642d28bc3175a13fc0c985c5022a2ec208fc881164504560518005057208c493a923517662c8c04382d300be0342089cbc50c7a120c58380f70282170c5918bbb021e10248c88bb8821f12bc2ac84b081f71aac5db40a5964636cc59180a3176a0b3c5e38bb7014a002c002921d029902965d480a3176a0b345d8823b176e01a45df80a5027613c42109007177102ce3d78492815703dc08f40a9964602a42218bb0815302a405780b10df9002e0028027004200bc0878ba9027e2eec0598bab0016119c23c847708e211ac5e38bc3177a2efc21d8d8b0f522eb425182d5059e2ec45da8bb700f23f84591400b80162f0c05580b3175604fc5dd801b004203ec5da8e9f177e044c113840f1d3a2c8a089c0ab00162f0c01080b3175603ec5da8e9f177e04fc5dd8113176204540ac810f17520ca4009818f0c3503ee09f8bbb02262ec40058bc3015604540ac810f17520ca401080272462004c0c781d3175902ae0ac81131762043c5d4832903e2033c0ac81131762043c5d480fb014a01a40518bbf176a1bcc16580ab028505660058bc3027e2eec0878ba9000a13c42798bc102b201a408a8bbf019e3fa20acc13f1776043c5d484f3178213c40058bc30042009c0ac818f175a06540e9cdaf1c810656067885e82b3043c5d4811317620d24278815902262ec40058bc301662eac09f8bbb021e2ea402c83290042065471487d11c8648c41098bb503a23a7c5d78bbf081e19020cac00b17860084013800501022ef4243837c82b3002c5e18005019e160a089c00b1786044c1688bb300fe0ca41668bb50146043c5d48059176e066436586eb019e03ec0028159175a0ecc70d819909e23a4c2bd41598226043c5d480cf00162f0c09f8bbb02b213c4279885f1781056608982cd176a028c0878ba9176e06641688bb300fe0562089c19503a62c8c0598bab022604fc5dd802f00360084013802d160e0b8c89b822483a704fc5dd840f032b002c5e18115027e2eec0878ba90042009c0028bbf1b5e12045d680d1031e03c4591819509e213cc7f48bc0832b04fc5dd810f17520ca407d8e1b010210245de857d177104560108027000a034c03480d109022efa005c00b17622edc0e9811501462ed416682e6822b2edc09f8bbb01f6043c5d481d3033613dc1948e3f032a0de2005c701022a2ed409f8bbb056e043c5d4819b09ee0ca407d82e7001638fa15bc13f1776043c5d480fb05962ecc5db834d0db613ea0cac07f01022ecc3008bbc82b30ca407d8e1a822b028c0878ba9033604fc5dd84f7065248c4009ce8b00260fda059cbb7016604545da40b382b22f1c0598bb1021e2ea40ca8329004e0014167864d056e494437e8b22856f05645e3813f177612242478483064d045608a80a302b22f1c0598bb1021e2ea40ca807d027e2eec02c83290042009c00282b70d9a1efc3a984f109ee2f0c1e4837da20a034215bc13f1776043c5d48021004e0014233846b01a22efc0788f7916463f845d64115814605645e380b31762043c0aa8115175204fc5dd8005019e0b4c5db8bb3069a0df423b846b17862efc2c18e4d098a391a0acc0b31762043c5d48159176a028c2c041598be2033c09f8bbb01662ec40878ba9000a0b2c5d98bb703aa49cc1a682b709e213cc0ac8bc3178201a41d445f181662ec40878ba90be20d2417345f1821e2ea40598bb10b030d240acc13f177611e40ac42e7827e2eec0878ba901f60084013800501a601a40688bbf090211f45e18719177905660878ba9032a01f419480fb0d6d02ce0878155022a00b40598bc502b2028c173415981662f140878155022a00b40ac82e7976a096472e832306a905660878ba9176e02cc5e285c5178e074c09f8bbb08f20654194807d01f638fc278877f09e62f0427b8bc3005a0df45d9815906ee0a041418611237e04fc5dd8479021e2ea40ca807d00b20ca400283a105ce18c41d4c5810b322efa0acc13f1776043c5d4807d032a) (ReplayFast.packedGroup 6 0x44c84780d105a62ecc5cd800701662eea052c007177602cc0528bbd01022edc02e805900e62ec415c8011164608cc051800b000a1f441a1834d24c502ce5db847f000a06640ce819117522f0c5d685130b3902965e38bb7000e2eec61b805d00b2028c0398bb1057213c4712921d1751017602c807317620ae40518011164608cc02e8115176d01760038bbb00222c8c0058005029a14242898bc1178611b423d8bbf178e10a408940078016001400380af0149001e0058005000e0d0c931800700e61b42003c073176201745df80111646016411982b90422384436086ff0e9202cc05184131782002c002806b000e48dc1fb8bad09e205345d4819b1786120442f40b380160014052c0a51da203642388477177a02cc5e140d980b201cc5d882b900222c8c11980a3002502ce02e8bbf090200445918409249e48ac25640a580b201cc5d88011023d01ce0088b2300e62efc2cd85cb00e62efc0088271164501ce03982d117660b545e380590146004459180a5178a093431780b304e62eba059c0a5178a076c0088b2300e60304031800b08422ee402a8033079636ca052cea700e60b5416880cf00222c8c0528bbd01b2331c05940a5885e182a039c063000a01a45df8e1f177a02940398bba814b01a45df8063000a11fc068908f20d101ce0348bbf00c600142178073178612042c780d1014a12040088b23249e12c2052d08f02262f14321860680e701a45df80111646105408980fb178d01a6008820d164501665da8059178a01cc36a8011164608dc0528bbf176a01cc0328011164600140348baf02762ecc0ac813d177a022406882cf178e2edc237810a827b01a45d7813b176602945df8011164611a409e4159814a2efc0088b2308ce04f60858bb6827702945df8bb500b22f140088b2301cb20dc1b94069814a2efc5da807300ca0044591800500d21b04708822d18962ecc5e3848d1d0101a60088b2300d239c2052cbb500b22f1403985cb176201645e2864900e611fc0898bc7000a01947408bb30586043c432843d03aa03945db845108ae2ef45dc8475078e10c43aa87571c861c1c45f83a504e901ce02c8bc5177602940398649095e043c0088b2301ca115c06c40e5960e1aa2071c4af021e367206cc409177102ce22784ae80e701cc5df40a597760044591926500b2033c06480c3000a044c7468247178d01ce5dd805d802248fa02cc05900222c8c0328db280b30044591824f00b22f1c84785dd002200140398bb10bae017474080d11766029403f8b31176e390c0088b23084210a45dc8bc108921f2c4448bc280e702cc0398bba8167004459182cd211e0014059407380221c9a02ed08f00222c8c00280cf082a02cc5dd4059a11e004459180050156124a008c05d177601640088bc500e603645df4073827a01760088bc500ba2f1c0398bb501c603c45df908f00be002c2e78bb1057208d407287151c86083c0e781d1175e011c01983cb1631039602e8bc700e62ed40088bc50b9e2ec411a82b901c603c45df863301c9038e02e8bc700e62ed4246805900222f1484780e3175a017c00280d1056a0b541698bb117662edc11a81d5041e390c38a8e230431017602e82b7177d03666c6923c80bb04f406c824680b300445e2908f00be001402c8bb500ba01a45df80ab05c5017602c8bb504ae2ec40088bc500be04ec16082c7177e2f1c039805c827700445e2908f000a01645da805f02762f1c055807300ba2efa09dc011178a423c0028059176a04ec928846704ae2ec402d825d175e089c0718bad1896390c0ac8e2903262f0c240818d09162efc0c58bc082b318640408bbd090a175a09dc059176a095c5d8822701c62eb415a82cf05962f1c5db8bb303222e6c237847b03e22efa02cc059177e03c47068011178a04ec5e3908f00be01645df80f1000a056423f80d1044e2ebc0ca821b176106560088bc50c5e0ad40718bad03a2083c7218715229504ee0088bc5211e017c02c8bbf01e200140ac847f01a20b5c16a813b04cd04fe09f815e82b32eec02c8bbf00222f1474a923c82771b3c02cc22701c62eb41db813b1752063c02c813d827a2eea02cc011178a18cc05180e3175a01640d986f10d72452a02cc0e3175a162402c413d802208a209dc0e3175a0edc0088bc50276499c5db82bb03a60172072c0a301c6489a02ec40d1775016606c8bc28023038c5d6805d175201640c78011177e01a4072822704c6096c1308bb517622ebc3a383b70692407c37d8e43041236b437787151bfe084c1748009092e1b4a072c0e5178e11cc008923b177d039603c8bb501ca2eec0088bbf032a2ec4918815881cb00445df846f00f22ed43a3806901c62eb402e8ba9031e01641db80d91786162410986f10dd61ae436588a900fe00241188bb30dda2ec41a18f9280f303bc03b4011a48e17740898bc700ba2ea40718bad00f22f0c23d8eaf175e063c02c80a3027a004412d80e5176100462ee8113178e01740788e0f003e36142e58010827b1d1c05185dd02262f1c02e8ba901c62eb403c8bc308f6063c5dd8d8909ee012409e8bb9078a0fda02ec5dd00ba2efc08982e3978e0ade03c82468427028c92141f180f22f0a02ec0e3175a499c02e924683cb002c002814c80bb04ec3a380e3175a01745dd83b703a72eb403484910016))) (q (q (ReplayFast.packedGroup 6 0x385c4b542858aba139a106c4e3041901fe03f8e4884eb42e42d441cb81e6072a139c51b02061452138c05309c636f409a425786260e3c19b40b1863e02c4644424da21e0cea123c53d0d4509063078d82847707bc3c6871b20fa16ea11ac52f07c2409a0cbc3a11ca906560cb819484670d8448c422f8bce0d9449c422d8a52159c6d042298fa61cb43bb854f0701089611289ab071a26a2112c3970722275210cc39f07322952109c06522a108463378f4e841f2e2c2208b88841307941048a1e841b014c80583ee84173bb4200401d803a00b409841b1817641520c7c18f036108261ee8a1a83e3014c36441e587c2286a0f0c5f71f95076e0c2804b03050756028804d030d074e20d8ba483a3042481441cf8aea16b423f85168367184475f4173872605ca0d7c105033e058204dc04b013506a633b91450cd1066e06782cf0596029a0ccc60d0c220c220cbc239196d065665b823704562d620c6c0130bca41ba0c5c03105020b4c7fd4159805a006c10141438c2209ec1584141893a18d209fc6131aed04f625e84bf1a2104ee3128622823f0f9c7f741159aaa3b9a089c3fd0ba5042e30b82b281f70c5c77387c3077a0d4c0288f9681f3155c2d740e589363e9206cc02f003e04ba003c00717fa2fb41428bf881a70dac49340b3a432106c5ca40b18ce61a246f0835522823af2057c259077902b68e383bc8153185430b84ae80b3018c02c40a5873e3cea051c6191ee501ce1ec917880d318448e682ad0c3220f202ec39114d9004e2f285be80230e5c8c2400f8c2209ec304400d83fe04b419f400b8c2e1182004d16707460e9449f4007800e34141458cca800f0a3c1438cbc800b10d4001c60f0c0500060068ba91d5a00040018bb480032edc00380f7177e00245d88005001a2ea40088b23000202c405680d30592065c5e3806b0d8208bc6174009858a0002002c01116461be4000801116462edc1648141178d000e2db8001801a2ea400380d300222c8c00080af000a000c0098f78800b01745da8011164608cc0028bb0800700040088009177a2eb40078bbb001a2ea459180691762000c36086d71c2230dc27892530f5900260068ba9002211d40054003975a01a45d8800d17520044591805d000e03e45da8001001e2eec069806b0012000c5dc900709e2467c6d687ac80d300445918001001e2eec2e585cf0d850016002800080bb0004057800d1752001c0698011164603dc5df8013a4b2003c5dd846f1c69003e0068ba9002211e4005c0a9178d00160088b23000a2ed41268bc50b96171436f8bba800b001c05d800501ee09045df8bc708d63862000c00d1752001c06980111646015c5db819900022ed40058bb1069a2f8c11d86f5178a003c5d7400b80022ed40088b23000e03dc1068bbe8003004c0088b23000208fc1198073175e076c5d84001800e034c0088b23001a2ea45db819900022f8c5d84001802600345d48bb7033200445918057000e034c00086cb0d8200245dc805d006a00ec5d781db000e02ec05b80b500222c8c005822500660f2c12a841080bb00345d48bb7033200445918057000e034c0008df480130044591803d00d100060098bb7001a2ea403f800100122ecc02e8baf03ba01cc7c8806880e7001c05d80111646089c1198225176101a600380d3002201ac591405d976e00445918009001a2ea40cc800701a60d1c0514013976e004c5d8805d00d22ee4005807f176607840408bbd000e02dc3c08073175d028e6ff8e03233101ce0088b23043a090c3ef4069800e00445918069176a03dc20d8bbe80d3017403e8bab00120d0c0068ba90332001c0088b23001600140348f79175a0ecc6ff8e610dba059c399813e80d3004420d8b2280bb0d0c0068ba90332001c06980111646015c3658e290dd63874034800d1752066400380d300222c8c02b800b000a2efc7bc80f7175a2ed470a83b31db22eac92581ae80b3076c747400f80b238a400786b680b3001c07b8bbf00222c8c03f80e51765004e006820b06a10036003800d01ee2efc0f28011164610945e085090b3500360f28013177614245e08bb5001a2ec415c8011164608cc00380d3084a2efc15f81e500262eec2898bc30a122f045da800701ea2eb40c985870425004e0088b23176a00345d881e509e2004c5e185050d65004e15c8011164608cc00384770026064c9304013800e034c009400d976a079400380d3016a0044591800b000a052c347834f049200343608ea0801b01645dd8bb5000a002c0a58bb705760d3c0f2868f09e22c1c00686690a1e2f0a02cc0050016052c1a781e5160e144427a400d88ee1cfc00380d300222c8c02b83f7081e00347bc81430d95001e0058005000e2eec02c807309162f0c0cd8ba900ba0532039c05d014a2efc0038bbb00222c8c20d873880bb01640528bbf000e2eec0088b2300ba2ea40cd86f680bb02945df8007177600445918509035101660528bbf00222c8c1b9800717760f2c02e8bb3010e02945df80071776019402c800500e603442008bb705a6187a039cbb700b201cc5d882b9014600445918057000e2eec2428bbd09162f0c7c58711014a2efc2468bc70c6222d202ec05d00b201cc5d882b900222c8c11980a31735029602e80071776019402c807317620ae40088b230466028c002847f014a) (ReplayFast.packedGroup 6 0x1bf61548de11f9a1a2437e87190e361c4238cc2a91f9a164c3a4817c8047008c27882a90e1614f48cb470b906a0aa2011c72505521c2c3aa875705520a3c3d48dd30ce6032405b80170046080c07187dd077e0a3c15486730042005c0df85a102623cdc39886170e32209c24d87fe8f530aa414787a58d3a1e7612f83bc8eaf1d541478021002e199419e8f3502611d5627882a902fa1c6c34287108e370aa41478017224e156c0df8e331eee3f047b34711855235646e98017004204d433980c9016e008c45787390f3a1c6c38880e3040d1d1e2048cec8e4b0aa443a85928cfb0aa4312c52110690b063128c4718910aa614782c1016e1d1c33a855f0e4a06fc354867d02561bec15483408e4b20644158757051e1c9417f82d7104e3f442f585350c723e3c3d047478eaa15243ab80c9051e1c9417f85f100ca017c3a3475585823cd414742c190561c94147867d05823e9c3f6867f0eae0bcc3f187d7073e0bfc413806500be1d540f3825f10422d244028765103214dc2ab850b0f322cb479b47658a6a31c23aac725051e19f41608fa70fda19fc3ab82ff104e01940308021002e0d0419d81310cca1cb48f785651b86206233ec75510550b06031806106a220ac3eb87a50eca19f43da8757051e1c9417987e30cd60b023d2c757051e1c9417f88270bbe20823cec0c5016e16940e247878cda05ca392c7250fb91dfe30785591e6d1d96296880a8eaf0ef414747558eaa018c03083510fd91d561af87e68e9315941e247479ab202ca39fc54901651ce6032805f166a30d4618840916711c6638c806300be336c11b8b708e4b20ac031806106a21c9239ac12b1e46199c274467d8cfa1a5a399c243046e32d2398c0170d520a9477a472d80ca01847ef472787260c9a392c3650fd91c7e3098f368e37005c01182048e33018c02f86f784921bda38ac3c51f751c2e38587dd0be60a3c031805f002e008c5bb8fbd03291c4673a828e8e170a3c05b806305fe17e4886413f851e02dc00b9169115604fc04e47078cce405a381c12b23611c0604e81808dff04ac319410b812e042a1e2c06500c601841e28f3e8df704ac8aa91b08df319bc796428f80c601841a8828f0ff221f4415428f916e1fe47e287ed051e17e459b428f8fda1fe41d186fb0d063f142ee83610df217dc342840f10aa1bfc30c828e8df7019403180610df51bfe03280630bb51bf629e86e702f91bee6718c5c8df3018c030805f16ba0d245a046f784622d8a37ac23116a11bce1a3834518a9188e3118ce88de3014c86546ef936a29041cf89c68ddb26dc1ce8a428cfb19f433f88948dd70f7c433447388e62e848c98d528dc3015477a46df990e0d2462046dd8cca199c2ec90db23ed1b6e12a85da8daf180c30482d323351b561c88da48da70f7c0c6447390e211cc5cc46d1873e3692319c55f09dd137633a912509ba0fda0b6ca2b14bd05a60b4816d02d6309a0b4c00102d22f92316c62d0c66349a1c1c15707051b3e33a8ae516411b3607683c28d9728cc2f290110bde28ba203c407240d1b266a68d5708063572129c2531ca11b1e336866f15dd13b66b684ec8d8743cc8b646c1862e0d5235cc39907262a647488a08811f023c35c89cf06ca279235cc36106da274a047c99513460d8c4cc403f807e023a2d3c3d51821068e2d781a30b4d1ade00784891e351ace29689788c9b255c1b489268c8309ec75a462f83f20d02154c2a9031118961a487648c470d24631461f80be01148e1461b871e26a2303c35f12390c0e6af862f1a4503fe0d083bf0605023e07f816d011d17c607b84b08bcf199c25f84c121ee3c8a2dbc6650ba91676491852f1239140628087b28b37127431c458fa27a21a21d4c5e50751162e00c919c8b13127c70945878aee48522c0d01b1291153e2f28a188a4b18a430145138a263a2228dc1f303f600ca289c3a1074a273a01bc0d5006d14166c585048a1f25a408e89208a1712f47ac4505897a361a280c76718f113fe4b888e3023a24a21f3c09507ce447a27cc4f912a913ee4ab88fb06ce249a0d6c98712ae06b447044f991f20d9c49244f3a1022632262cdb9071e0e744ee44978a6a298a249c9d9138a27641c98a6c822304440b1448d874a3762243c5eb111d11ee29284f888f30d7411944778d02416a239c40d241111c633a9204828b03dc0a241138d16044a237c55d21f511b63458c74835f05e40d7446b8c1a46ba0d2c4bd236905960d2816488d300ac78144678646453a230c60d229111463428ec6889f157c81b4449873a3c82221c01b11751106794882e88634454632441386423daa208c3cb07a613b21fbc0511bb50f262ac85ae878b198c81240b381664864209840b080a2e2a059c0b3078a107c20b8b92878b34fc2128b86816702cc6a043b38aae14f42d343a98cd61f1c6f1875b0caa229a1bfc5351f6e1e0c3c2878d0f6a400c453437d892218e21bcc6bd02810d361a6859486ef15ac3f943738cda3d4a1a7c6871fe10d367a8878680ff01fc1bf43298cde3e7a193c15721a10ba630b8eee85cf156c6e642e381b20fb2168c55b23b10b1625b90c8858719ac70442c1873e1f1a15fc533208502ce0598d4e85732f8425785a6856f16ec38f8256828b120c0a24191832606443e742b5873e0234385829a851f1e7431a4287a19e)) (q (ReplayFast.packedGroup 6 0xf7c4ad4afd8cee00348714ab187c22ac2575c52d129d2b7e33b920480e701cc37d4a75863211c2538c3fd0bb520fe7a3883e902f21e4095881694db2134373834094cb0ff451a4a638636213408f871094bf19ac3e3875b0d761ecc34b86550cfe297c4988fab125d297e33f89388983199c2608a55897e0312529ca03071e2842527c391073629c24f6d0ab07360e544f6462d85e609b2181c62d060526ee1c78902934b294c51d839714e90c36151830c916b22d44d28391137523262ef91008b6f199c3328bcd0b6d230646488c094970a7478b46dd8cc21b724ccc3bd077e06d42c94991935626641cb899093d727ac520c39d073626424f5c993073e27aa09bc137067928de51981fd03ea287a51ac667063a1452519c33b0682049c3884a2b8ca237c42eb4995932a29bc1c88a408dfb02e405e81bb0df9287e38880630679286e19d833d141305648f344dd863613722a9d0c70aa522d61cf839314690ab645a82ac93cb0f7410849dd910e036428549d9a2be24ea436cfe710da2e1c20c8b9293ab23b41b188e893a723a41af88e693931c44426833c936f221c28589b587fa09ca45fc13300011bb637688bf073e27224d5c39f073227b24d4c39f073626ea117c22f10a922261b18954845f17944448ee9045d268e1ee8ade9113153c49c8363111126561c7839b149d08be2a7822f162d25e6892813092c30e3c50448bf86560e6c37648bd85e638ca45dc53312dd22e606580b9060d22de816891c8b0f12f429b8586916b411c1574843908625da457c8df12c20234487488f873a38c2112c225111e0e4c1cf8a4a915b00c400f8202914f3af41a84875897a147a2a7c87510aa1a342a78bdb114e0c5c7738d7b06a522ae0da83be915302e486c48a78bca114e2298924914719d42b2875488d3007c2344895804a0d52426c12d10990f1618f83c5070d1fce15687f3055d223e1cc82248a9f21d42a7836d162d142e0d2850a8bdf46cc274454f8bde153a444c5e512a9142e1f6850a90fb144485a487590aa21f443a8883843a219e346886691032474293891e90fb177417f8c7d23ea3a9473a48758bca4202438c70b06a5219e18b835290ab179442a4865820a058a27ec4bb0ae21c9a09cc3f5027213f242fc31f1faa322242ac5eb1315213609280329087149c4b64327897615c419344ed824613b2253c4a70216002c833875c907f3d0418c833b03ea07f433b81d1208120f685b835f156d20ee373883789864102415c1c1104f0bf41e14821870e3d04082813090330f6408b91b0902f179c274422987260e948b9856902ae08a213ac4bd0aae09d2408c5370a1509d6443853704e90f2625383c88d7f0e448c244ef9f26458a0c3c4ef012e061a18ac1570d7e0c52064c5610191202e3078f8c900b156445c47ff8c4e18a4068403b8076063a242c62717a2121430147f989c20cf23f9c04d04091fb63368d7e8fcf01542b247e387b2045c79e47dd83de095a3ebc2fd05de03423a1c2eb0de30bd40684445817a03340e1443f82b60bb20c3c55f09d2130405b402180421d0c21f8445165502de05b818689df157c27484ef098212fc1f686f1009e02da3e8c30b05551bc637883ec8f9710448f847c584d23b4c13347bf84d2482c13347b5a2ba3b323d6c12b22a9137600e833e81d303a404f4017802e1372276c01709d91b0e00b86c28b1f005c2c743f7802e0fda2f3c0170bcd146e00b851a83a3005c0e841a9802e06a209dc01702751ea600b8e1e8f03005c7474757802e1e02055c01701551d5600b9136842f005c10b4749802e46b23a2c01715d51ce600b91a285db005c1764731802e45ea396c01721451c6e00b8bf68e33005c6614715802e44ca388c0172289128e00b84a28e17005c89e4091802e024237ec0171b911b9e00b90f68cfb005c853444f802e113a234c01708d1197e00b8f868caf005c7924593802e371a068c01701a100ce00b80328acb005c6b64553802e35ba1e2cebd06a90aa62a08de0851f19dc7ab41718bbe0f8c0b8813e841f09245af417d8c2e3afa0b8c6550cae28dc2dc413fa0c62992064c0971dfa061c2178552818f185c04b82b0818b005c88540b7a0ee0622032c3e50509018e00b8127228d01867ec85eb1efa3f1a02fc103029900968a6814c804718443058171207500861078b28802f005c14782a9004600940108341049a14f479a8ed4804300941548fb3004a0a3c1548673018e02dc010801700be1c2c29e8599026a356439c88af224e38cc09f9169054e1c24183405f85521a1401282a90046018c02f8021002e374c29e81350fce202c03080650fba1ccc59d833316ad019638482a880c315c44084025851e0efc154802500460cec2c985650e5a09341a080c5016e1d142a086fb03890096154884d0d3a0aa42c985650046032405b806300c20094010801700ca17e4258817d0dce0f1409a83ef0e7220143f387ed10420f84199883e80cb0aa42c985650e2a05f2011c2a9004601947d9880a80cb1bf4011867d03ce0aa403280610b26159438c85dd0e221c6c343851f0e5a12d419e81170e62197c40284d10ed61e442df88208e631bf401080230e22005c15485930aca1c6c396833d02621c962b08ba68e37465c15447118e220aa238cc2a91e961c46373880a8dfb1bf415487091f75) (ReplayFast.packedGroup 6 0xdd418184ab07da2e941e581d89147228c63e4b6196c211ca451c317022a1f0c055867703ee47f423488a2968b2c4c1de4b4396862ff45a242d385a633e263ecd7b10cd31be7a383ea98ab25ec2b88982968f15e401b897515652d165a38b448c97315463e864a98ab36148a941df83be30262e380b2806f1d1c604803696df02d4060830696db1d1c1188c0916de346c2018b6c982330441df4c2f80aa138c77a4bc58cce3b9c12684e70bf6162c10986dc96cf15741f28af313912d962bc8d6092c7151c34e8ebf0ff319943fc4729854a0ef2362c499093e258a1bac4e507ca2bcc4264303a1422f12172d15509d50b4e5b3841b19e102ae33b80ab05a60cec62a834085a730c4055406b8cc60f5a01ec3e907de0f343078ffb005e18241698302806f0dd439486c505ca01ac01b803c8d8318448154303850204c47a041c586064052055c3bd0d820bcc0e28ee709ba2a6419d8da9068219948b08ed5003e1ea440182ef05fa0bfc38485450862454c0598259028a02ac3bf918c8f5330dc846860a838b33642a286c1197a200c12f82511c6e07d417782f305fa0bfc61783ab077e07143bf81b90f5e03443ff85d722c6180c1fd86a718dd07162188545065607140a28db5033e408c3cc840107960dbc213916117722d9420c8b9c828b12ac38b81450f52000a66cc7090d81330e2d28472997b1b0465ac25110cd32be61b8cad8b86182a504c3e90e363b8a241c4af09061ea430547af895e46343d784830bad1b065e083bd1412137436082fb1b5231d68b08cc694130ef45048f410d8231c67c18cc694131b041de82fb14111b0665686c109ba3b9c63884310a8a1b2c63a8a991a9a23c41f088f8995b17ec638c6c109ba3b9c1268da90682150476a8019077e16840e081b903661ffc5cb8c37077a2f2e8b0860a972f40ec72e83bc8d831b045c7c3191e820144098810523960e2a559cb8f1fda2e5a558cab1156500f601e834917951b063608cad086215140f386cb174a31c412482371a4a34045de8df098e323f447588cb11f623e41c98c708cff238446f88e311a2235c33f8b48995b1a8c34e8665067a01441df8541026216840d981588d830efc1de8f830bf61a146178dd301e6150434c85a10d8206cc6f8863f207630dc3054b8d8db20d02213cd4d1a8e109c5c64c879a4217a4117898c80a7014c4bc4c7f80a60fba63ed08d0f3131be2008deb1b6931a61f480b297eb42345f9c5cd1dd92d96172834918d231ba1b7c36f16c91ad60288ec086df33bc20d8cf685cb08dc172836f0e521b1401b8bf308362fd206bc0d70d692dce63e8231046e2dca63ecb6504923372628cc5106920d1462f4c5198a2339263cccd7081233625afc349068a316c5a0823704111d1e3a38b5e98eb2e946698d21047e39746924c6d8cf62d22632cba51aae10246a6465d8cba0fba631cdf107793156332804512f1312e1e58798989301541f483ef100a1972623c02f003e04c2621ced506812ee65d28d4d22a6106c6ae8717177225d46b04c41883636146ae4c358176032c0e24c319d4a3e8a617cb21062e073223fc47f0be102ae0558d850bb5309e3468352982303cc0e280cb060d082e2e38eed1b4e082a5dec6771779303e1f78472981b0924121823719592d865f085a507852d7e5b18b5f08062d82604c2370e8f1d1c20d840f19d51d1e3a38cf490db2db42018b6e88e721b4239406b86ea1ca4362806b006e0374606840918112ff620d840918d92fe63ce834097ef014c02a834097cb2f9420d842718152f96607842118112f8e24f8bba916721ac45945538cc6154a5f0c0f71c092f467068071025a0d025e3c4e3175b0f945d64bc5931214a44bd42858aba130414284e907ca04945e1ca6301892f067258e51068118c625580b286070c0c6b18d250c6235725dfc0cf017a36d47dc4b139be2397419d8b1306812c8e33b831916463d025dec7c3166a1a348924ae389322b8a5ddd0cd0c712ee6245857a839b0cec19e805103992ede1f08fdb1df52ed60298dfd005e04c2591c4d90cd12a665918340939f19bc3d5879107c216e432c8f9c92c325844fa485387b2214a4e6c9cd1531269e4d389ce855f020c05a80c106160aba5d9c5b91763196426942bd893a050484881750c72163415e81931c152ebe0438083056104de77c813694270d945094bad94c60cf25d5c3d9022e18ca5d4c395072e23fa5d3c39713652e6e296895c91b314b446c407380e63c425ccc3fd172b152428a4b938cca2e262a48a34970f43941754b3b9f263c5a59cc75d0e36002a4dbcf1102561b8437d47018d1612f429b89b682a7127c56d415182a2054c65080b903421c024e6c399071a27324d3c399072e269a59bc6152341298e3338a6284770e6c11d437f8bca0dfa4d4c39113511cd62af87348bcf21e42f346c78cd61b1a237c4bf08dd2cd618b92169663093c8e04b2d8cd6421a595c61123d12c9e06d8e6c86e308ac1b845b1a14a1d121edc3db0b6216e2591c0531da92c86650917d029d20ee299894c82bb36a41c3815d10751eb609587ad22052c6646a839f1209273e4e7839f1491278e10c89e295332a641c989ce962f0e5c1cc88cc85d70bac49f839311a90bae1cc838d11a5086e10d82eb04c92c1e2cf846494e31a2c53887108307195c0c14b0587c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108e2719182859b0b345e6441f819e02f4183441d9a6e106c69642d18f323b140bfc2d102fe10a420e8423171510668a9886b1fba22ca073c41901ce102420d8d30883334ac5bd840f1a5107660ec8b4a87db12ac1f642e597b22c94204816f00020b940b58c1a87db0fa40bf43c18f7a20dc01942e78836103c68b42e59846102461242d182fe0b4420f841717410b465c884251a95074e30691f2835306a424c849f144106a6516849b143902ae345846d035101567528b8c809f01540278c310681015602780ab024e1b64725882700e1013e0558f350156015402785410df61144788879d0abe3cdc7888729136d015602780ab1e6a151a027c83503a60b9c02a80ab05a20dbc1f783cb009e0b921b7c87902562eb2173c1d317ee02ac39a804f05a20fbc1e582e58f32115c7c642d183a602ac0efc36f07d2162c761812b0e6a1f9c274404f809e202c055404f8156074c027836f0bf6205c1f441d38156202c055804f03a606fc16882e7090240f425741d381561bfc218804f095605fc02784ab0bf6220c3ce804f0bf602ac4018a37006236a40598c370b86172c13282f3179505fe213817f0832074a0bfcb9d08423572027c17f01560f0402782e506de21e42288f11178e17e48f58e56809f02ac2a28547009e21e45e3404f825645a402781bf1e3a46840ef8a26878305fc05583c1098e04ac39a83ed09d1131e0bf871f07d10f060bf80ab06df157c2b083e882ff05fc05586fb05cb3cd42a041df9ece0f020bfcbdb098e05fc4418c7c82ff13bc263817f0156077c35186fb08623cdc3098bdb1e6a31bc1728ee9084e318c456820906de08e426042e58c260b92277c1df01561a8c37d843122a5131e0bf80ab03be1a8c37d84311e6e184c33b8f351dce0cec18d915309de109c8ff8431041206542638e5d0ca113be323826d0c263b2c31d80bb0b6d131e2e78c8685cb1bf476541df82fe3f0c79b417f8156157c2ad85410156156c2b086a702fe44fc0bf8bdb09de02ac2af855b050e1a9c456864a82ff3ba4277817f0f860cf4631866505c905fe27780ab0abe19dc090812702fe0f0c78e8649115a080c26381de89df02ac35386771eca0d02272c62108d613bc66343ed897e015476e83ec89bf18848b844c19a9a454c6208ba483b331cc20d8c6a81cf2df42018b7e815702ac0738bd117820bf436640e781ce3ba407380ab03b213942608bf709be3b9c19d8da9068209b4401831b04261c448b084e305de0bf41f285fd0f31137e26f83bc8c5b238c4c686d11225154e5fb8089079a272226fc0e705fa0bbc12881f509822fdc0ec80ab09be200c4e483cb07ca154a2fed18d0905154e8f887af067a138c3cc44df996a039a260c0e703b2139405584c11dce0cec1a0826d04d2200c333831b025a0bbc17e89c90aa630dc26f44c189820ef22a9c67707ae13d42e885cf0632466c30544c181ce07d40fe81d901560bf42608089186e272426fc439086e12bc23944c181ce0bf4177825103ea07f40ec84e509be02ac4338803098227241eb83fb01a2154c35384e70a8e17560dc83be8aa719dc301860917ea0c648b044e583f218b226fc1d91f89135e6da83be83b3039c055867709ae2fdc26f855303b23b9c19d83411006199410984e5050a0ef412c82fd0bb6189c3ff919103460c0c2bec57909b625d46ad455389c62fe226fc4d7015607641a084e30499136e36289870936257a26bc0e701560764773833b1006199c26b82851eb2139c25586a7016630dc2e1860289af0cec18d8341025a3b9c40189c90cca199c6d484e11e6e1844057826522c232bc1bac3d70bfa176a0ecc79d01cf039c773833b0cca07645a282e58c1a18848f141d98156039c1a0812d06760c6c33286671dce36a4423867703b20b9438d84e306ea31bc36b82130c1e1e645f083bc86eb0d0427184e5025a0cec18d86770c223d6c5b38bc485cb039c0ec8c950d960cec33380ab06ea3d64172437581ce3b9c1ba8c6f03b2325419d86650a8e2d142ea83bf037207043ff437581ce076464a86cb015619dc3088f5b12c60b961818bb883b317ec0558341025a0cec18d8da91dce09345a2853d09c613840d98ebf18de27240ec8c370b86182c1408c35077d076633383d70bfa40ea073c0ab0cee039c3068f5703b2136c2728f41067a199418e831b0eae2f6c36b42ad8d3a1fe435141d981ce02ac30691a103b2151c172812d17b6402466341d99ba2039e05580e7055a0dd42288055185e395c36588ad20121dfc30786090f520c0c2be81d886eb02ac07382ad08a2015433b861103ee0dd47ad89630d962d9c19e83030b1612ac10981d983b22e92228c69d0d461994271833c855b039c05588a3055a1b2c22888ad09ae1dfc2ab9157025a40243d485570aa62d8427344d7915a151c18182e5174a04b443590090f51114633b86111eb6258c181897516c90ab607380ab048e1a7435191c90956199419e812d09c206cc80488ad0f5211ca073c8a30156039c2fd8835055a137c0d940e78bf6228c07380ab055b318c41a853d115a2efc22883bf077a03cc31f40e78156228c59083ab0cee18440fb81ff1eb617ec34891c91d7e47f4342883518c6135c4e491e30b860f5c3008b471d6a0f0c07382ac968f38dc255832b168d0dd605584e30cee18440fb8f5b0d96) (ReplayFast.packedGroup 6 0x1b2c04d83c316ee06e42db80ab07d20824679870318d502ae29b850505961e6204dc04f00723ecc029809503f217ec0ff88050cee0a947ad83bf1e6e19dc6c985a105a102561de8c6f012a026c0298039009e37c4055409b809e00e419e882b05de014c18e86e70cca199c1df81b901a216dc1fc8e86812b02540298339009e2b7c50d409580a631bc12f82ef007220ac028804f077e3aac0dc80d10aea09d4098802f07de0ffc661851680a70ef401c833b0cca0efc333804f06823aac7438da91dee074440282f9013619dc04a82cd1f6617ec36581d9059625e40298209006a302c6498c6b172234bc679834501aa39da165c53710220f2c28541d1877a0cec33b80950cca199c1668039009e02ae7d983bf01e60c1c1678c66812b0ef41778341067600e441588030cca199c02783bf1d5606e474383ff01a100e6027867701561a1c34f80390f8604544bc40398156374402780ab0d0e1a7c01c867707d6185c04a833d067607c400e81ff03a20f0204ac0390156013c1f586170e123d3418c8111168a117c0ff8bf7012a0ac415982cb05f2051422e842f0c0240ec28485030682045c027869f0d220eac19583bf03560b4c2fe865f0ac617c44a18569093e2b2a2f8c63b0be21de424f89808be317c436f897d02ae237231dc63b0ad225a232fc733170518ee55a8ae713ce055c36f45fd91d2339c47b83718ad223d2169c37105a60b042fe856285a70b4c2fe83a51286127c5658779158d17f62fe8a9d15421de454f45fd8be2127c49d45f1957627443c38ab886e323a416082d3074a284424f8a0e85a70dc416986ab19f9117e027868707d6185c34f867712f2117c01583ef03a1117e3888341086e117c1de43eb8e1230441de40ab8156013c347831707d618ea0e8c08303a22bca23fcfad07810fae055804f062e21a20e8c089016a030c087845c81ff013c34780fa81570ef423f82fb18de0bc417f81d10156013c34583ff0b2603fc1f5833d0cce0efc2a4865f0a310fae23f82ff05f602ac1f5804f0d160bec17886771b520cec333919b198d11fe23f83bc8b1719dc2638051067207d41e044c784da172c132447f83a202ac01c847f0be2162c1a0833d1c6e0c742fe845d07a21b9c263458b807202ac0e8847f0b1617c600c808301123adc22e458b83a202ac027867707fe17c42c586b500a20ce41f586dd83ee0f0235ac33b0bfa131e2fd84c68b17013c34580ab0cee0bbc17990790b160cec0f8825f098d162e027883f0072074434580ab0cee199c2fe919b08ba15240bf84dd8b863dd21f5c3391435085e20f85f083a302ac0e88677003200ac05a80c310063d1c1f58c1901c617ec60741d1809e02ac10b833d0676014400e81d0842f2e4c02741d18d1607442a48272815700e4027855d0e3e02ac10b83fd09b9085e7a3821707d513765318470850b0ff435a40ab807202ac2ae871f009e17ec36e8470842f185c57940ab8072200c1428bc7009e12f435a843707ad00e6027867700721f0c08a868f01561a7c4bc40ab809e02ac25580391dce1f0c08a821709ba162c34786518cee25e22c5c3170d1e19dc77684bd024a0fdc2c585fb09ea415c284817e842f194401c87c3015612ac2fd82168ca300e426ec317009e087482b8471039900e6055803909ba194437e804f1e9a1a1c34e86770a0e170c18c83bd1f06473460846fd815600e426e86fd0ca3013c343869d0e12172c027869f15320eac19581a9895606a426d85638ca2090c11b8cb283531a442558209035234ac668837119d9137601c84dd0dfe158c1de4703869223a2366c131020a0e1a2b1c04f0d3e1b3415285631d7d1b360278c630d0e1a7436685da8dff137401c86fd809e1a1c3d244dd8072013c384869f09ba2e5c1de869f0da2158c0d946d18d0e1a74366c63f01e60efa211ce070a3d085e23984230f3100e601c8803077a02ac255804f042e0ff435a86cd07d2131a366c04f07fa0bbc1ff883f0d160bcc33b825f0b860cec333919b014d1ad6238831d063629b210bc039077a02ac25582170d6a1b161f484728d6b013c345825f17120cea10bc03910060ef40278471063a0c6c536801f0d6a37c412f82168d6b00e4401804f08e20c7418d8a6d0d1628d433b83bd015612ac1a084e109c644bc23982591e3e40e2328cb5504562d8a01cc0390ca1076619d81950636397201cc3bd162602ac02786b5067a17ec36e833d09561b2c01c8bf70b16084a01ccf3d0a12076426d8c3b19f600e45d046b5877a013c05586b5067211c235acb13009e0cec18d85fb0c9606543f0884c8ca302ac228c54921321142325c3fd0db9192618b863b839a0d52055cdd10155135e3a38b4306922db447440ab809e0ef417f82fb01563b9c3e1831714361a3c33b84bd0d6902ae1de8301015603347da40ab877a0bfc17d82f1060231bc06880ff0156013c1df85490cbe305450d40ab89ae0ef405583411e8231c2309c5e911f917f65fb821281570ef417f82fb05e20c0463780d101fe2c4c02784bd025a0efc32f85fd0c26138479b86450155184e25e8c150a320cec4568db08bfb12f428f866508e116de755917d029513be62583ee884f109c263c54902fd115e2d785a901ee191c24084ae88a317ec1f64429870e05ec1474427897a1c0a0c0cf6f030110964c583e112dd)) (q (ReplayFast.packedGroup 6 0x19dc2a0809b05a502863368da2813700840fe802f02623d0405081f5007a12ac00484db1a562ffc58288ae812b00ec0fe81f5009e00842a49099012a026c3888033067a041484c85490142071c1c3800905cb30048d540cd8bea331c23586211971026e01781311e82033204ac03b03fa013c2a4809503ea19dc04d82d2820f0954167409b805e04c419e8f410cca09d41e88a34812b00840e3803b009e07f40fa803d0956041c0cd8131020a0ce42a48677015625e404a8c09013502560fa8021044e00e46cc826104a602ec04a83870501066e7a08009033502ae33b80ab05a71c441e040ab898602aa083c1cd0886199c33287111732053a027c03b009e183408380391b320984078865285972c5c58c42ad98a2327c555818d155d07664c688891271041e027860d007607f40fa89c91de200bc08383190bea11ac31083d11456435c0b04107809e18340ec8021020e0aaa0eccebf0bf20ab20b1c345075e24b2083c04f007607d40fe89c9005e00840e3816304ea154c21c843707a20284083833d03b2199486b8040820f07d40fe810684eb18342308602809f00ec0fa81fd1392159433b8275009e0c64334856505950b3e64f8c5112590b2e01781610e2e1a14181854700ca15f2027c1fd0042013a04ac3030a8e327c6288095155e2ab42ef8aaa809f00bc02782250cee0ce433485790cf200244ba8b1b1c710aae1818547019909d6010803b03ea07f453a82748517032c05c830882c305841c34285a2ba0e1a13ac9c9005e041c027c46f0142002411281c702c6013c5ef88d511c2237c26d82dd0bc20dca10bcbdf23550766172851301cd041e33b80a786720f0201dc0210cee0d0419d8da9020e199c332831b00763b5454c8045014e183436b90490a9242640ec8c37001234b45c084091a6507668248ed5008a2e5463a84c683a3032c1408cc6814f00ec0108da9014e150414380cd801215e44ba8d3a814f00ec1a08ed5008a007c0108da906760c6c3328667020e033405d80b9017a0a040a580a68353002407340a7a1be15fc05385490a3e173c2fb8268833712ac2a4909909b634da066c0cd0296437c2a4819b019e0c24877419b8afe034428f819b098d033606580cd05020c24053826d0b8a099201dc33b068236a418d884d0cca199c33b803b0c1a1b5c21b851d09bd01060a5857f10e900ee19d8341020e36a418d884d025a008401d80bb017202f4140814b0afe03fc050804112ea013c0048c031a120a2c66740418cca0ff443a403b80420cec1a081071b52058c0968225038e089c5e88099001206a4650857912ea2c6c6478c031706333c6308ca5008205ac06a8e77069600ec81f88da83530d0419d86650cee0a1451a84e109c61aa4073860f095503fe38880fb886e3b8a071c56512f102566808d0b18ee325c3828d3c809f24044668903121a08a448540399c1a01c40228340806f18441594021806e00846cc8055078500de01083410db20f0c0108eeb0681008601b91fd00420c5c02780390cee00dc029d0f3041100de07f802180723cd40298bdb00a600e4027867701c6375c7a691fb09560fa407d8087010602d405f80c10186200c7d08739004246dc15584d7213e0ce42834021809e038c01c80530cee47ec2558dd707d203ec7d083bf0356200c05a80bf0186030439c8fd30bba3d34290869107560cac16b81a903ce074401083f5012a226c46188c7093e2112010c0b5017e030c06087390112020c04383e90e8e00dc5af8021112506a61f481a881f700e402780e31bae014c33b91fb07d20824787803107fa2e5c8978489077e06d417683bc81c7014c01c804f0cee03ec00c802b016a030c401887901c617ec1f7842681f700e402982091e1e03ec0ec83c2841328cc0fb81ff143d076601c81b500a6013c018802f003e07644208b390e923fea0ecc5fb08a204ac325833c81f7014c78780390cee47ec2288f11054a3bba055c02f0d162e6204dc4ef02fd025658285bf0ea20762029c3bd0072013c04a80ab00a60bfc18080fb067a049c32e809b1fa6152433b842708323b2c2b086468137014c01c80fb067a19dc04d40fb812a014c17f8159007231bc4cc80cd0296013c33386650156437c6e8854880a731bc04a80ab1be200e4027867700a60cf409380fb0cba085c1048f4d2286141c81c861916861d1c1a48937127624e47bd8930841317ec21340fb8072013c33b8837146d014e04a820918de02ac029821706721b8418d8203009a11746f88665063203ec7c18451195a1a72104c0950cca0ce463780ab00a6085c3708039009e082434e8426841302546f88319067231bc0558053042e1b8407d8f8309b9076626d842a83a32c140e881d9093e0d320ecc9a315d9074657483dd15b503ee01c84730bf640ec31f80b783760efa029c31d0cca00e40278a3704be1a7402940ab8072157c09586fb215e0cf45fb836f063a0c3405b409b8c8a3d9204ac039067619943338341024e04846378a331e22013c33b8053012a0b343688a70812b00e419d804f18de3c44519834102421c24029c6650cce2e6201cc04f00a61a3c18b8039012a03ec408880515f90256347864880a70ef401c8053009e0bfc17d8c6f077e06e42c9857504ea16dc50d86670cca0ffc74340538072013c7d98053012a20140fc8c630bf6) (ReplayFast.packedGroup 6 0xec38480aa818b100c69740ab809604dc62181e70cee00240e980998cfe00f46538c0502d63242025c319104100f642a91d0806f007401c80f10076015429b8557220a16aa00ec709003a0c647a08da903fa1b3401d86770aae3d5c00e8f41024a3d1c6d4867703ea0c6401d8557006e07f42b284e70f0219e442683cb07b20194142811703ce45fc010804b088a1cdc3cc82550e020e1c0aa803d122625944c788e309361b9201ec09917361acc24d803c8133063462889388097155c2d7918d02c100f66f78b9b0dca236201bc01d06323d046d481fd0d9a00ec33b85571eae00747a084e3007636a40fe8f4703ea15944268557063219dc01e804b006e1aa41c585ff07ad00f600e8f41024a0c641c38763003a36a47a084e3007614dc092855706320a140108037013200f40b0409988e6039c5a1825504be0d1c3a3892d1266058c1d881d6809706bc7a0403d8cee3aa48c640379e8204947a38da903ea213418c917f004219dc77685d102c2171c145826a803b00ec010801d0032009c05a80bf0186070c1b781310aae00dc29e8fb30b0616a201bc01d00421ff43f88363105d0076010803b0cee04b4088801d22fe07e431780ab0cce199418e8a99049a311c01b8009007a10c460a85770a2a122c10d86f1098d00f61868d2d170210240ec8d33160a361430b8106806f093476a804b22ba0a3c77285ad006e124416b800905d60b9401e91d10bd622ea01ec6c7007a3d4c4c7403d9ea622ea00ec111003a0cf43328dd3003a0d040fe81f5025a00f400e8341067a07f43888111025a00840628009069a10c4696809903b209541f08c511261031618e834d029d00d605983fd08620d2a00ec12d188e044463f908b004204b46238111007619dc0bf801d088a168c14781c901ea1aa401a8d850832190c053cea9095d00d633b80c4803b05fc010812d188e044401d8677006a0f24810801d0012029c2cb886505ca10c4062cc150f7a0312053c3c90cee115c76484190b16361200ec12d003a074470340999a5a2e042108d3c806b05fc010812d188e044401d8677039a00d42ac8597042610c40e78c150a2e03146d89124806b0084088812d039a00240bf8c470076161433b80a70132006c01a804b03fa031433381b1044e34b46518c5f1702063c2048c011a660bd40af409989523b54098809903ce0424082867f180206c6218860f020f36446c340a7804204440968c47007619dc053801b03fa0314333866508ae099413685cb04e610c410940a782fe0084088812d039a311c112803b0cee3b5409881b10902115c05384010862041c20c41b18212311c08b83eb0862073c28b8db10a3105fe096811102fe02cc10b85f50361085e08880b3025a311c01d86770b5a085c24586a70ab236c4200843b0a1a1b5a0d8c021036219dc6ca85c706e607f44bc4217822216bc01d4111825a044438480ab004200ec402852104270bac10982b91319084e10985e523a1084e17582b9139e25c2088c12d004200ec08883f506820cf40fa81fd063a00cc384828f0b42199c33b86650b4a15147438213042d0a3e0d085b6842f3aa42908225051e0aaa0d4c5a50351044638483f5068207f4010833d06820024088809b209e085a1fac70907e90c9e4e78967128225a419388d687eb04b45da812d0a8a0fd401d8559004219dc307859f0352119483c858a87eb04b429080cd0042045c11283eb857225c44f289648573215452f428f95462a942f28a5e814f007433b80a71da904b6096803b0aae3caa096c03b025a0a3c383833c851f04b401d8557004219dc09283f509ce0a3c1f584450e0239bc7ab82b887d700ec2ab812d024a0fd4273828f1d8619dc1f58f570b5e16a488283ae87eb199c52a43eb824a00ec4088701051f0f945e1412d8076155c01086770a4214f4096834122ae079c1ec8f57044a0a3c8e8862c851f19ec0c6898b0bd60b0a096c03b0a7a14dc2908557024a04b426c84e3051e169433b8021036208947ab8d9506e607d419c86e70cd219e41fa80e715463084552437384da09942e581a8851f00ec2ab828f024a0dcc373833903ea008401d853d0a6e138c26c812d0a42089433b83f503520f5c2cc8439086e12bc07b83f923a20faa1fcc2c30bca07621fac66907a2173427a820b0c163e0c135437380760cec29e812d06361c44010853709c61484112855701360dcc2cc83af01ee09b42ee83eb8586256462a9130875f463425780cf0502120a1b9c02103520fec263828b0b0616aa01dc03b1e8e1fc440e87f70fb608a440a436f810602140048bdf0fb50d363328a64839b00840e68ca11c0e199419c8a3505eb0a2c26342b181e200e2155c3fd01cd05163429074809f29c412d81128077008401d917f03f218bc3088319012a02ac0278ed51532012c15882b304ee0bd415580092116051484c830c86970024186c41d17010aae3848548815717d48c3404f807645fc18c8667063618bc09689c90cca008402789b521160aaa04ac0391be603bc01b404f807618bc30884e11e6d00ee01d81fd012a026c02781f50cee0bbc845803b03fa013c04a809b067a04c40828387009e008401d81f503fa02ac15542ef8782150204dc3190e22062c07f4095809e025404d85f91e95026e04a809b21150b4e887833c813700ec0fe804f03ea))) (q (q (ReplayFast.packedGroup 6 0x21c30491fd0eb206641f88007018a291c52b85a51a79012e027803500821c2400e855b0042012c02a841100710156025862f006a010400e805523ed012e01a801d0256013c0108709007310c42a28009007a34f201ac04f003a01042fb8035146e006405a80c310f200e4200854507de02cc3ac84ae806b17dc18d86650042013c00e804b01e20f2c2e585c30df615148f18ffb0c1601ac3088f8104c202ec1d7803480d70c6c33291e30c1618441409161017600e4263404b8cca010400e804b0c5e0d0436d8055863a007c015855b0c4e18a404d865703063bfc04e80b91bd9012e18e80210bee199400e80410ab6045c095804b0bb6096c7fd83e900aa0424075847d231a1cdc5fd404b8b8a00742fb85dd009e0104010822702560ce408b855b0cee3aa42a284310d8e0fa4084804b0c0233946838d331a5a33343cd8403160a0a249168f531315013e00e8677009e3d1c18c815c809f010400e8f0b004219dc027917f067607d40fe806b01f228dc05a80c1061202ac07f910c8157030405f80b5010e1a2c2ec875904a602aa07cc02b078101ae00e804f067a0cec0fe81f500823c2c010806b010e00ac04480b5017e03041f780f90b8647e207ccfb304c2045c304860f09060152035c6770781013e00e80410d16013c010806b146e03e405a803910ba03fe2e791f880d70074020804f069a01ac00f802b0cee026c30784370b3e002a035c3fd02263c2c2ad867707d23c7c084404f80d6007402791f9146d013e03580210082007478586670d1600ac00f83fd069a013c36d83411ff6045c7d983e900aa16648c6842280d71a2c020801d0b86171407c801f00560c74333868b1e16156c33b806b01fe3a1c28f85771f1a37b48dd845908aa0f5a07fc31d0cce19dc8ae828f029606140658097233603fa07cc31b0cce156c51b801901063e84743871880d70fa4333868b0ab60dd435440558096039a020c01d00820c647a08429022200740208319215e04948458ae5004203e47a38a3700aa3fec6d48f41050a079c33b8387070a05ec0bc86a90bfe01ac1e984f51dda12ac1f6867904ba0714156406b87d201aa092c1110082007485785408223010400e8f47146e015408980f98082007418c8f47146e3d046d490af004219dc12f825501f204442a08287020d0446261906081f301046d48261003a0c647a38a3700aa3fec7a0812103fa07d485780f8820f0a141c38179059d03e633b83c104160fa4255873e80ab00740208f47063236a40fe81f5215e19dc02a82ef21150156020801d063219dc01090af1e8e28dc2a480550c4209041f484ab17e603e202ac01d00820c6485785491e8236a47a38a370cee098421485c30b8209041e78630808300740108055146e021c0208cbb0d4e181202ac11100aa010430681070c0645fc1e891f6822317d402a410780623fec30682750c0a10e414091610176193a02ac05500823fea02ac055003a03c40208021003e00bc018810680d701ac2e941098cce0f5a02ac01f005e00c4020801d00420154083c6030c161a9c30882810176032c04e8ded2135015602a8041012b17dc7b44055808200741e686fb012a01542e9409589561bec02a85db04b61cfa02ac6650d160cec29f80548083008400e804101e2041c2b08cbb146e0f2c04a4107803a010407880210212041c51b4109803a0104078846b0e12042400e804107961bec2e783d3003e008433b87c503360ce477941098b860102078c08907a228da04cc7ab04223e743c884ca812b183c2b0916f1dfa28dc036c18b01f5010600e880b00820074036809507d204ac7ae40958df63d2a036c5f70081015625581df02110106310805503f2010400e80950f5a0fa43184055803a010403680550f5a0fa420c82b1013101563d686770c7a42641f480b3021200e41a0833b017602e405e81210cce19948cd814b00a901b6036801d00821eb425583e9013101b600e80410f5a03c42558c6904c200e41a0833b016a02ec03681210cce0c6c51b828114120f5a020c02101e200740838a37008207e47888548820f021c65d86a70c110106010802f003a15240a2854702561bec2af85e7218a1ed428f848f034e0102078c70901e200740448a370c022b0c1e681f90df6152404a863081e300740448a37079a1bec00f84890c02041c0a8854101e1041e33b801d011228dc083868b2095042605982610131041e00e8089146e007c3328107146a054430083cd0df61224078c28700ab015425584ad0c7a03c420c4055804202cc04c8df300aa098c12d8261193e31445f58a48820f00740448a37079a1bec0838540818b001c5238d39018a34d2083c665003a022451b83cd0df60f540178709172904063b991d281eb0b448c7826a813303d483580991a96102c6a240f981ea2adc567906b01320e8c69740f58d92101c6a3840d1a81026620b84051aa5012e5518aa5013203d42f283e109aa1dac3b687910f761a5c32a85b8807700ec0258aee81eb2a9429980988157120c362409995520e841d18a9c80970f741f08ae080770f7c1f08ad8806f110c0a7401d804200ec00e80391be6015407780b900da03c401b80ab18860984080804b0d46310c09b81e700120262055c03b003a015401c80f101f200de00e8039017200840368037188609846f980ef00aa) (ReplayFast.packedGroup 6 0x28744d080a504de331a0e6ca7f06d628720ccc021045e05c40278198836314d4161419983620b0a0bdc17102f60b420c1c3df12bd05c60c1854f02e2001c880418382e2001c0c186ef05e606644e3839304bd0666140827c8307013c112817182e21a547878171000e013c0cc81710a6a013c4af866b0f8e1d6c02781cd030624320e6cee9009e05c400381990a6a001c027866b0f921d8453f88dd147e2a3c0468a7f07be07320c1c3df174505c61178fa9009e0eac0b8838f073a0e6c46e8ee90516060c14089d6851722943dd87890f721af400386ed106220cc15e89ac830722943dd87890f721d3c3d9873d04b505c645287b31f52001c335817103060a04145417185c622943dd87890f6235cc3dc86bd0f661cf433d8fa9000e089c02783ab0cd60c2414182f302e221bc3608493051e022c84881750b36127467f861d1e1a113406f856905c20f1c21987530e250c2645287bb0f121ee43a787b30e7a001c12d818e85c72f6c7d4800703350a6e0f78c52844b40d416141c58a9e0dba0b8c0070611027e33586970f660714831828a809f0894773834b013e0a6c229854f0cd605c41b588ef11960e743e487c70eda1d6c130917507c604740274171844a3b9c04f834b05360b8c493891b04c2114c8ba834d02e10b8e1128ee7013e114c1719175057e246a14dc4530a9e0a6c1b58a4111ca0c34477429b88a619ac493819b11fe239c48d88cf0d4a0b6c0f5808d0e1e0a6a04fcf0f044a3b9c0cd809f059f155c2a782cf05850dd627e890a859f148416783738cc6199c729409f813e08942a78ee703360dcc42182c286e70894773854f03360dca04fc2251dce0b8c0998375116222bc000882b013d0dd61128ee70336089477382e30a9e0dce1b78b050586421488b436fa3be0b0a1a5c22517b63b9c774854f06960974172834da2ea22042938f308697153c171819b20a645d2171c53713b90896010822505c623244ec43098dda222c2624225844a0bd601082d0844b089400382f4844b001c8808225061209841af892f12020c360f78e2e8613089400382c30a42277455e4225800e089417acf0f0335089600382f506be24bc11282e685eb3c3c00391df05c90bbe13e88c485d70d7c49742e78c0e24c2172c19b05850b8e0bd8ee905a1095645282550f650b466588d7d13a5095612a82c2859f13a42f782e309cd0176526805c8573001c5e042b1800e2cea032c4bf00c9008e0118602855f19cc36742ad8d020dda153d031054e444a155c8cf0726245a147c7b30f720de4145c9bf22ee299a144c39d071e265a142c08b22d10a06595801f001e1adc21d427d873a0e3c4ed4275873a0e3c46942618cea0982139c6750abe3c22135c27b001e0e2478d8489087d09863088f5a84bf21bc537425d8c1a468212dc5351f6e12641ef85690ad6111c3a0842a84ab16f40d7424d94020e6c4f842258a660f740fc421b86d2248a10bcfc721ba084e30c8896841714b45758369123d07f656a8369215107e633586bb0f66430c34b41f589aa3fac28788da83bf1a448764111a1520dac08841d9916a26a41ce861a83af45d429891db1501074e0da83ba81a7034c47d41b98d5232241df81b92371074629a8922839f28e41c88a6680bb017451f41cd893611320e4ca3d073e270a0e2c9c122ee29a20deca8d217627fa0d8c1bd06d60d7c0d841bd9a060d9424b41b18a6a281a0c5c18b138906be0d7839d073626ba0d7ca3b073e27020c1c183137d069e29a8a8e8337066c1ce839b1199066e47f839f119d066629a818f831626cc1cd89c483170e7c1ce8a3e83070e7c1ce8a3882ff1cf43cb417b804204920bcc121062e19dc0fb80630f02169c77e416f810e32ec35382ae82d723e41b6895482c7021c04180b501821f420b0c0070cee3b020afd12d02bb2b048b24153800e47920a8c76f1f29051649c836511f104de40382bd12b504b600389b6824b04941b690d4824b001c4ea400d801a0cec0fb89c8822714d4486411191ee14ac4794109926a0d844a841078bc2273a003c883000d03fe29e8de081f3346c07ac2e710d903c624d815281d705bc8d28000818b10ec30440b3914e0e1a055d16b0585026e2a782c280d7183c77840558aae3d642f78eb8809f2ec47d5404b872e1e8a020cc5b1682102462e4039931a0f844b8403789d23ce433190fc806b14f41f98f58803b00741d283a3157d007654d83a1154d001e33b801d0082156c7ab801d000e3d1c51b804106323d048888da903fa42bc384804f0ab619dc01a80371ff600e41e983fb09ea151407a87cd0b5d00e62eb82530a8a0fa420c4037806a001c18c801d1e8e3d0485780410e12013c01084310a8a0e1413e838702f2056c31387ff0b06404c2d687cd0946041c1f485cf007a319201ac04f003a001c18c8f411b5242bc384802104be09542188545020d001e0108709003a001c01a833d0256013c01c4035803a001c19e812b009e45fc19d80370e120954218854518a200d43f88a36806b00ac00e80410042001c027917f067600dc12f826104aa1c2419e812b0862151416781bd036e19dc0fe812103ea082c3ff8ffb075e31a2003c03500821c24027801d0ab600840258a37010a020c43c909f030a0ce400380c1016a47e48fe85cf0612099a003d08f018202d404480830032)) (q (ReplayFast.packedGroup 6 0x480a12dc6110b4e180a112c18f175d027e33d809f04ea0b0a02fc5a708d5002e00581df062e0cec0fb87c300a219dc0e4861508fd002e0ef80210d22002c0ef805f044a2b9418b833b03ce1f0c33d868d039a05e436981c480bf0c5c3e180bf00be0d442e48354844b077c0f9c31706761f0c02881f71392311433b846883bf0724005869117b632320e4c00b0d2217ea09fc1d7114a1ecc3b3878d22ea19ec09f81c91bc60cbc48d41cd862e19dc3469123166907268ba81cd200a16ec32c84d10662246a0c7c02900320812063d1cd0c12189c8ac400b8bea3c3c10e80c70016001c2a7864d00aa07240c788b683931a44220868f0a6e0694032887082ff051c82b4055800e1a44220854f187205fc02782bf116e161c29b8811097a069402a861120da3b0c8ad871b1ff214942ba809082ff001c3488c3907be126c0f381f303f616fc3c8878d0f721e7c31a8619114a0afc29088b713ba1844227860282e304bc23740c79e1e001c06381df036e22dc2fa80070a9e19344398dfa818f01ac063410b91821d92063c0070d2206dc61c85f5000e153c00584f10c9a0f7c1bf84990a6a19ec4528569090e1ecc3a0817e80c3013c0f38691036e05c461c400b844a096c45e825b00c20894063825f018e001c105825b00c208942a7864d02160b5c45287b90d7a0df4005410b800e22dc08581e718d9031e2fa80070d22082c2a7822504b6018430b88a50f721af422080970c9a1a3410e91e30c3218a431386350cae12440e480c684b7096c11280610c2e001c0db82e9116e17d4003864d0d1a08747bd861923c50186112826b117a001c3488c390bea001c105864d0d1a087433d80610c3218448f1427789560fa458284db1a8d09ae135825b85e6096a135c691000e30e40db897506fd097e17b84a684b7087434683bb113a4484395425586a6199c2f742259e1e001c10dc21d0d1a082c2a78353063e23041614215800e1a441058bd50a9e06dc24f8e13165a37042b581f8841b16f44ef40fb8aba03ec1f28437053e118a0dbc21b12a5048e190821506a5023e3079073011e183c1f2843708b5002e3ac80070eba002c21a8105036e0832082c0970ac23d840828184818f01940038c171ec2024c09187150a3609e4063420d8cae1d0c13b8840800b1ffc00241c98ac211941068efe837b07cc0fd84ed0a35062e01081258bca04920b9c0970c1e40ac2b081731eed04a60328714824b004c79a82d11dd204941d5812913b2424c0098167114a1ecc3dc87bb0e7a1d3c35e87890316096c48d418b86be0bac3f787eb057905de3e3907f014104960358124825314d4849412580263cd41688ee900260efc1688561221227640c588a50f721af41de860f036a0b5c3eb81251f35024e0948092820b041457a4173837606d430b809705e640ac420827701a210d477e800b0e623fec789414184d61902092c435028100c6018902e811f072439640138bca004c0928b330027004c035808f05e9035e3e4877b0d4a1cbc37486bb0fa6055c3938173070215540bb819d074e035a0d7c99f072628320c7c5331e29023e00381bd011e062e348883c811f06f411280130c1e001c45287b30f621ddc6b982550586023c0c781af0972062a12ac2f304f621bc90080fb03f61d120dec2250026001c0de82550a660b9a112c0070cda3c3c0ec822506be245c46783151241089600381d90cda1a9439181d9122a24c4495890111a20c4c0f7811d066d084e4de86191e35072613f85b0837b185c2ac86a90cc23c620d3c6190005062e5a682130a99023e0e4839d03920e6c4d840138026001c04780210379023e2f286910026001c02781e70316023c71781a7044a1ae210cc9e304322e9a112c3191e3106f60de8363142506f65028aa6834f1a4404789a706ca26aa0c5c0210025054e0a98f168027062c00982ea8317246c009c5e5002505ee7618c9c80272ccc0bd804f03ce004c1ce8e2e8027013c0f3825f044a062c00981710379004e308825f009e079c33d83df031a004c3c9878d1dd21d843cf8217034d062e0f381710315097e112825f04c2066a12fc67b009e079c1ef91df0319089602781e71c5d05ee467835f11a105c633d83df0a6a0632056c42f0a99013e0bd804f210202b4773817083f329dc1ce89e082e3013c0b889bd050223020b8c17b02e107164a5836d11dd06c61f081f882e3013c34881711871066628088a482e302b477381710332013c0b8825f12a5066612f821a82e305c40bdcee7015905c60278691191a05c416780ac82e305c41b481c5015905c602780ad0a9e20ec16141418c32180a056c04f02ba013c34880a5800e2f22027c171009e05ec7738452809f05c4052817b1dce013c056836b123502b64fb839d1335013e0bd8ee7014a066c7b180a502f63b9c0cc854f009e02b40cd81b102821e7c3d087a70e7a1d343c4825a8283131424e81410b36186416b823d0492184430182b31eaa010c5aa41b19dce3d8c249419982f63b9c052817113d60664140828883333b9c4f5899307260a044f940ad82f63b9c052804f17b6076464480ad077d02960cc854f036202941b581991dce013c49140a582e2013c0cc8ee7014a08940e68b2d14410896112825f8a6a0ea2112c04f02e223da052cbdb0332153c02781711dce06c4335816d13de) (ReplayFast.packedGroup 6 0x19b41088333013101562f0849f1e0a21cc7bd852f0e961e0c3cf858d085a165431c805701b60ed40c98d50809f2b745718afa80172a4453d8a89032e29ca000c6910016015401480870032009c04180b50182017410187e5010a3b9c646884b026a02cc609804f187e32140008c29060e30aa042c00b00aa017400c802904063b9c06680550032017401380850d2219b46468c89182604bc44380aa819b002c02a8019005201741018ee701670154005805d010a153c0858c891096216c8b58c5280bb015400387e90016015400387e50a9e021434884411912216c059805d1826033416140b380ba015400386910882304c0428c890cda0184055c80f102a1fdc27e87da80bb015404280071912002c42d854f0155015602a8021016603dc8ee80f70166477c02e805501ee3cd4059800b03361a4c2a7866d0f921f1c3b680cd1216484c48384b901f6134c19685b50f15033633687c11c76153c0f7908901f60284266865912d2235c43080cd128222ec39381571bca105c3558fa48167015402e800b01663cd4100804f0223155c33a8ea88167015402e800b01ee148479a8061016607642ab854f0cda0314047890312120dd446640b38aae19d418f80b3077a3aa4128804e81ef017402a800b0a9e0b0c79a819a81a707bc87540c5922e247c46784fd1241017602a802100ba475c062892300ba0314005854f123a248407b88a5097215a406940f791fe245c1c882c2818b0174005854f018a241c48582c306620662047c1ef211243e407d405d811e0744047805d0016066c08985210a9e07bc84480fb07b2045c2758f3d0cc6199c1a9821d022103863f180fa811f0174005854f05c9017602e808f0016044a047c05d03a214842a7839b03de42245d580fa80bb002c2a7805d021622943d9808f01ee0e6c161408f8cea0c7c644815b0d1a11c444a405d80aa002c2a7805d01c219ec45287bb0f12023c51f8a3d1e9215a40d58e7521fd023e485890d0ad20b0c6e089bb0922023a070c86101c2153c45280f70f65047e036875481c3153c45287b306e6038202ec0550016153c02e88a505861eec3c4811f147e28f451c8f490ad205d40d58e751485047e005886113750176430854f0016031402a88a505861eec02e8391039e1e2453585691e9205d40d58e75149d042e47f836b11c9041610e905681ef1afc48b40d181ee0344252830681f719b40bb40d3863e3e2204dc52d0135027e74b835280ab0154003831700160cec3e180511d2e309a030c68f034a221c0978323028e08741ab40558016153c33680d3120a018445b805512320e6c0f787c7014236946e5865b099a0cda02ac0610016153c02a4061813e002c069890500c2153c40883d92112246204fc0d30416027a070c78d047620645d140d38016153c5d480d3116e14cc0d840d380160da447f80610d2232342a7866d01a61a3c0d2858f043a41b406683fd0bb6193430c804a81a7002c5d4820b0135027e00589050a9e031448c4061836e14d40308951001624140db854f0686027a062c39b0535027e33d88a5058615a43dd8391073635d43e78dc109661e2443f887b0b1a0b2407081911e01018600583691752153c0e882c280ab0b0c78a89a4808b17d4906400ba3fa002c02a80451dce1f0c028868d02f2194202ac00b004201140058ee703ee079c3e18051062e001c33b81c50cf61b0c34884310da501160f9800b808a015479a80c5008a19ec03082f901f645d4099800b17b6034c02a854f1ec6027c2ac8f0916222c0c0f38b48813f45d4299809e81f7098402ac0450a9e018417980fb00aa185c09f4055808a01841798225008a018417980fb03ae01540058bdb01a60b5c346854f027e22942b080970f72121435e82ed0c7206d4248810508c903ee1398055808a018417980fb00aa075c8ba854f1e2903ee30b82a5009d0156022806105e60894005804517b6018417982f902160154027855d0d1a12141f380fa80ab12f433a868d00621edc14e8413040a047c02a410b801601145ed806105e6034c16b868d0a9e044445287b90d7a3e6c30c8603186e174a07dc4bd0cea44d40b88754818b3c3c0224061877a011202ac48501890116005854f0d22323422080fb008a087408581a503f622dc8f687bf04d214cc1f0864d163a37cc6a680550c2e1564583404581f61a3c3488441191a002c2a781b7043a4834326849f021607ec1348267008a0b5c31c879f10e622dc09e811f00c1042e10e846d0f8a1c2c0bf851a80c301842af8691191a002c09e8675036e153c10e853501f61a3c906864d093e110461c84ab07be35746a5841322b61efc13881c880c31a44646800b027a0874030810b04d21f14022811e8217002c0db8691191a087407d868f241a1934236844103ce146c085814720b103ee3488c8d0016153c10e820b01f622dc2a283e11a9a1efc0fd8eb7216903ee005820b0d22323410e81df088204f42ab821503ce07f410d8c390c2e19ec0c683d901f606f210dc00b0d2232340ef821d027a08540f3820b0cf61b4a10ac7bf04d21f140228e9883fb1a4410d8c8c83bf1a44646800b0a9e19b40db81fd0d1a0874906864d0a8e0abc24f8d5d095647ec10a41c98cea146c3e587808017077c33b800b0392185488981df0f8607340e48b370015097e18b8027017e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c05740cd893e2162057c05b065e27ec4f989fd093e0ab41bd8f3280b719b402d81ab07860b5c64140a38cda026204fcda5013b133407d4033862e00ca008d051002100ce77387c3024e027a008c0af013a00cc09a81370022254c4c3896b121a17a416f83e1201e16fc874879509b61c3c051878e802319b409c8011122225bc2128397019900462f182df093e43a431c83e10f3e0044483413982722b442f4812f07c216fc3c990450f8504e624f85e3120a253416d83e121d104de09a8033001623dc47688f111f6239429785e1072e273a09ac00b006602740578135188a19b409b821912a623744c3890d0bd20b7c15a895f05be19b4149804b014709bc0514137801604d46228137162e19b42f4813905b2461439d879f212e06b41dc83a102a6251a09ccb1712220b7c6414137988a19b44ab8905059617b424f90bc826b23dc622899111da19b447d88e50bc2127c5e940af8d123f240574123920a0d9c47f410580ba247a057c00b00660274082812309f602bc1b38ba9123a167408340af81b204bc05790e7123104be297894c815f19b4057894c824703644f68123025314bc47841238cda02bc47841058066027434f800b09f60c1406c8201020a048c16f8367209a332424f88a91b363312091c00b09f6036448c89050736047e24f866d129e08b44a84105801603644f681050a5223ca082c00b09f60364082866d0217017447941058cda285424f822d142d036647b895306ce248a069c8d506ce233a04ec1e71dce0272057c3e10131016e3368f84806737441df80af1156002c7e58de10d1200cc02d83bc816f05b40f5823d048607b451e856916e9016e0dd841f1cfa016a022c045077d02be1de800b01260efa042c3e9160a021204ec00b0049024e73f8dd1117101b6664824916ad01ae65f824916a5011645581bb00d500ee01d804480d70ef4094841f1cf9016e0dd83510c7e39aa019c033115604a401988ab00160ef420f80b71cf9011660686f5169d00ee11e822b04862d6a012c0d3004900ce1de800b1821009647281ed11fd002e000800b0e1220ba005c00b000e000401281e100762184019403b871a0e3c53d4037a0323cd483d89ca804b3c3c0058709000e0004430810a8017011400580251e6a002c78787090002002c01280070cda00dc08b84ff0f8e1a3410e875b02460d4c3338e99193a1efc2ee805b066624a201bc70900d6218401e8001000e19b43e38dcb00760f8401b406b8e12000401280070cda018443087c71b9601ac4e58a73151213f4545406b843a01843468353061e2184336833703de29744dc8a5109fa296a02dc68d043a0d4c333867508ce01840918861000e16fc1ec8e9901b20fdc30f826505fa45843d485db0baa1ffa022cee9001500ee5428ac90fba2962012c00b1dd2002c0358045004a000402d806d2132152401d83e9009e12ac6a3406d801601ac0128045000e05cc2b0886100da218410e868f113a0d4c0a481650e1604bc71581d504c9016e0b38fcb1bc21c9429085dd09560fa41d583bd04b2098c1a88509230a1e0c3cf89cf0e8e016c4b5813712dd021626d8cd080d70094000806b000e13fc84c897107c20842035c00b1f96011404e83bd029209641a84045804a0004035857905522b942a18af1163e0904022406b8552150c5728007026613fc2bc8af118790096012800b0d3e01ac7e583bf1b6a02140d0810480d722ac7e580af02510096035800b00020094774889d0292024a012c00b004a0272022c045012502761de83bf1b6a1f5a012c0250015024e2bc8af10956013c18185471ab5009633a809d004a06d40e9809305e608744308ad7023d009604e86750d1a087444e8ad7004a3c9c032858e813b157c346821d10c222748908165026a02e40da81d3030a076c179809c826b05341de812f85fa1f5c3ff90f4825344a48584061800e0182082c0af06a103962bc8af11ac101961fe843700c902163eb83bc80cb0f941eb400b83c200040058971008a0004003898f07c2178401bc1351251002e00585570cea3d5c0008007131e00dc00581a5097a14dc33a866d043a1d5403283fd2072178461c861901c900de000897b0d020874346866d13061f1c2b884bb0ee2389c30c83510272176a019c5811589002e022800b0002263c4c4866d2132178424f81071f0a3d4c1db8ad280170114005906d001600044c789890cda000435d879f0f8238ec2f08675043a127c7d2861908e244d481c830f07fa25244ac8d6b1ad2244c1378084801721840198001000e19b43e387c10eb61da46b9800b131208d44b840338252151c18185f5000219b4019855f0af22bc40e38cab12b20ec47eb897a806704f43468123043a00dc12a84e7020a0d4c01983cb23e104a6000898f060604a408389708253001c000898f0bc2151c181868d02460874336813f04aa159427384e9020a04a409741058646040c082412982521c5402783cb1cb23e9209fc55d0abe12ac02781c71ea632a41db895881570f8405541358cda36943e383330eb61da45d94113893643a202ac3e100a9042e0858a45072229ca085c39b071e294207bc49f0559036e24f90b2819b14bc04c40458d1a087402240b3885e359a055c66d0f921f1c3b6875b099e19642f085b8810b146c034405d8d0215ac8698dde80af) (ReplayFast.packedGroup 6 0xc40178e330ab606fc45582f10602164c068813b237a16aa017c60d026613fc5878037129232240dc83bf033e35c400d802f0ea900de4b88257056e1c8432c876d0072134a018c02b04ba005a015c00b00220004309800b0022323400b8bdb002e002c008800111fa07b44c48913073619b43e480a10ef619644c180ad08d5005e0088001002e24a2013c5690e4d005e0058011191a000400c898f03da178c00b8f3511c60e74013826109fe03ea013c011003200040058017131e178c0f6898f00ae323200bc019000200444c785e303da005c4b8802b004e244c7b18949071e027a013c5e303da0e6c04e9088802f00040088019131e178c0f6802700b63d8c4a4838f002e03846d240178002004400c898f0016009c02d868d0bc607b47b1894912f601742fd8303006e061c0188e51002e130202ec66d11c613f44c1405b8022000448982db0bc60e6c336808f1ea6157456e40378bf60c0c669402780220004494805b00320004008898f0bc6009c2908971006e3d8c4a4838f139d00de00080110016323401b89710a420f84832898280b7000400889290002004400c8027131e178c0058c8d03da098402bc5fb0402244c16d8ccb00f222e420f81951cfa070472f8c98804f00440138548805700040088989131e178c33681ed12e200ac4898f6312920e3c04c80a101f61f241ec83e30cb2045c27f877b12ca03244c1402b83da178c33682db073602648c283e30f3e259431b860f0c32260c30184b90ad210bc6c040298d1a0f12013c5210016004400086cb0a8e00644c4898f004e004400089290506127c00880010cda07b44148f6308e22524187838f1b421a946ee8fa51ea602842b7856d0e5e037c30e86ab0b6601fa013c001001600443658019131219b4494898f2182244a00cc0110016000447e4011802202fc0138689001600ac18b80191f66480a00cc057004e00640148ee704061f0c0988fcb004217cc0b740578d3e1a2412f402b8022002c00c802b0d12015c02d8dd30d3a14f41f7880900ba0f842f9818f016a006470780c102c60c2c091884b00d5017602d86891ba6004460980570a7a04a4404405b9ba200448fe80110112016c00c802b07de020c05a80c3096211740058057031e383c05f8b6f0afe02dc042405b8d3e002c008805d00b6015c06180bf0d1215ec7e4818f018202d40448083010e058c27d830b0246212c5e782db17d2152c664405d9f9617cc34f80111bc202d460e80570016063c00c8e0f015e2dbc4ba802500d9015e008800b0fc10046008805d00ae047c0088fb300ba015c08286891ba61a742ee853d0a42036484a812f01a6273c447839903f208344608a790d021f4c10986ac81b3004402e8057020a19cc05880d9025104be25c84b712e504a6344869d0bba374c29089cf01621a2434e85dd1ba614f429083e103ea1dac3c885bf03da0aaa082c0110d12374c29e8fb30ce619b409780b1020a036645582a71c65015e3448dd3001614f402b831701b1015e344869d0bba374c29e85211f6619cc00581291e6a048c02d81eb025e43841208057176e29f2097c91d06ce2532094c6891ba61a742ee853d0a423ecc05881d90cda0c9a082c9691282235c27e896680bb0044005805d020a047e84a86891ba614f45de41058d12374c18b853d01b300cc50d405d8022036484a80110d121a742ee8dd30a7a14847d9800b016219b402e866d139e0a240d789fb132613f44f940d98d121a742ee8dd30a7a148400580d91e6a23c44f689ce81b3002c344869d0bba374c29e852113d6273c478405d944a267451184fd1415016e47a892106ce254202bc367129501560f68bb6802319cc02a80111dce07dc0ff83170782015400887c31dce01743448541050e073434d817904ed0156828805d00220a0c005805701b213ec02a85e900b616741b3812e80b704e41b3811f1299015627d80d911da04a402d805513f1016e1ca810711e1015e02e80111bc21484058805b1246051c4b583e100ad016e0058fcb0bba378429080b1020a016c4938fcb0bba37842908139823e247209bc3e110e6042a09acf9d0cb21fb202dc1ed00b625bc4a383e1071e369202dc05b071e250408fc3e110e6127c085c74b166210b2082c8f7050604144fc8a0300ab212402a8106820b23c447588fb071e041a02ec05d002219cc18b800d097e1a24334405d8d123f243448ebb002202bc00580d900ba1a7c0828f632039041600584fb01b219b4085810501b629da085c367023d01763448ebb1ec6002c336869f021627d44fd89f3071a0172085c10b072a2582085c10b11d902be09b8987026e002c7e585dd1bc21484344869f078a02bc49381ed026a0e3c4a3413780163f2c2ee8de10a421a2434f83c5015e04dc09e8139027d051e1c78942827f36948e48182827b19b40f6823d027a04e609c8492827b3d4c24d91c914fd04de344869f078a002c7e585dd1bc21484057813d026a04fc8c08136827f04e413a41358d3e19b46d2813507be47244ae413d83da08f409bca8717c502be34f866d015e28b45148a53026902be057813713fe283c1c78da507be472450e41378d3e19b409b89fb13e604d41c989930273157c0d941378c22016c7778288826b397c6ef40af815e27fc50783350ebe1af430891c9143a049e1ef8216815f)) (q (ReplayFast.packedGroup 6 0xd840108952811b1ffc78d40878002062c88040439f8a014c000893d031624e201cc00100a6062c49e40138002004c01c8fc5127900e6009809f00723f1447140399f8a014c010805301123c3c009803912ca24a4188800b0222010a038c5591d51010e0098929073a19c404f84ff0e3900e601c8fc5008501263368da50f921fb40f3876d1f5d010e009805317b610f404f8021131a00f41ef826109fe04cc1f48c328073004c01c8fc5122500e621e8013013e0234021800700723f140298087015a263c057898d05fe023421e83df016a20ac0388e0d00922f9a05ac00704da05ec6b2881118162ca420a8be51b0a301a057c0070026002a056c043000e004c7e2800b0c560234009849b131a00f43754043873e004c02180ad11fa0294123876d11e219bc3e440ad83ce0d7405690330d46091c34e809d0a422e7c162891c815b004c02980211251010e046843d015a004c04f866f008623f412388f08087000402180af01d22c345848239049e37c46cc8afe815f2c2c8278b148087092c1248b0d00862c02056c08d073e10f4009809f056a1f2416b876d014a092c1248231015a02bc021904f16b102be5f68253165d02b65bb8eb117e1029647e9033048e23cc6df88f080271a4402980210025021e27f88be8027027c0008013010d027e79a8fc500a502760418007123d018e00080628113000416890711251014e044805281232a4c048864c81370eac029408f800e023a04cc2a31de9017e41a805e80c742740314093921e24940f488f881230004092408f80020512041c001126623cc04183610042253a044c00700bd021e0009100810b15ac3ea8476810723cc1ae891e80ff148c49140798de6188a036c60d04f60bec3f983251e3101ae30891cd1f26478a031c9150466239a006c5710019018611c824f16b9017e000815e80bb17cc272405b8cea3c9c3aa40598002004a02bcce1046e2dea029c001179101360ee8207000e4022025c0a5225901162f083df1f8e20e42df4033809a39e41014031806200cc4824029819600a2019c2df05b22442018c2db05b2255a014c0b90615003e0e580cb001d009e0038e4b1d6201dc7a1833f017203b40c0400f81e60c2a005d1cf1225000600580011049002e018800b062e19dc014802700a21b74000800b000e003c0188317004e11c44b6866f0052014400b90511f661a3c33b830502c23a5c82b914310fa14442ee90391c9618640198b730a5e2612019ca1913e2012c5174031801600c4828800f000e000400b4031801600c43468007006600040078017212a002c0188ee7062e1f0c613825302421a340038033188a000400780170cee150435085cb00b205e42a08630806300c4005403791f6239416e88ec80533b9c00540278f86002a00bc16b1319003e010800b8016005c000800f1f6600a2007c017000200a4346800b001e374c00080ff12ee1484058909512da22c417786f88017005c00084f90016005c0078001005200044c28fcb1bc217742908dd11316009c07880370ad225fa01bd1811775009e2b0817c803303ac5ec840302d232040b48bdd183d00366a48ab3081e106c6a1400b802e000427c80370002005c4c2800d0032000402286cb0202000400582ef05862bdc56689e915de12e40134045800200641778de1116225b4290832912fd0036006801700021a7c014c453131900360008029001900de5ed800e802f000400b81e109e5005e787800f802e00048408001002e114c0228017001e3cd4000867b09920eac33585850dde22c401b89770d1e249440f882311be25fc42f84b9128a0c4c06b4045802e003c000896d1e6a000401b806112ed00de00086ef0135005e0078001002e3ecc4c64017806e005c000898d001e3cd4007800101fe25b405889951bc2148445886f912ed00e671680e9209e09b201bc0010e122632017c5671f7d003e0078039001e00dc774802f0002262a007c00f00022632017c045005e089c01c4045801e000457c802f0bda003c000849f1efe2a5485f8a60805f00bc000898480730004229402f800200bc01c854f0a6a09341614039805e003c0008a30806f0004840402f801e00044308995165a263200bc00109f1003e000800f03c213e2007c001001e002c6e880b1132a26146f085211f961774066898a801f003c6f085391ba21c24022400f8e12003a008c06d048608f45ba400f877e024c1de400d924a237c4bb894512fe19c427e400b8cde19c4541400180020044417868d005e005c18b867700160d4c33482230442003477387c30ab600cc03181790c22169c12d80c7001e189c14f86570ae60242018c3170d1a0d4c1108677062e19a408a80e30f8500be00b802f0f863b9c0fb80370062073402f8062806f311401b4031802e0c5c0058031001a3b9c3e1805100720c5c33b805280733a5c6db40318022002c3658030806f0c5c33b8469109900c600b83170022002c000800d188a150c57280310412309c07285c504b500c63468032801b005c0178ee70d1a07fc3e183170cee11a40068978805f00bc346800b002e0c5c1a98e9700a21f0c00b402f9dce005e0088001105e005a015c66d0f810066346885e802f005c00880011251005e00580110002184c00b800b002232345ed802b0016004464680170002080400c81ed0c1a) (ReplayFast.packedGroup 6 0x140328611122602044c78671009e01c4471404f8112012c00280650c22244c1cd800b087a02044c4804f00f61c8c0348117011625c41f190990145022e02580050ce23ec4045408980fa3cd44ac406580fa25640258005105e01941cd839d071e244c471806d04f6446c13d911d01190196040898f0096001433887ab007a0192040c07d12b23ba4025808880fb026c025c021009501660b98088800f0004040807d00b20da41b68877000e213a040c05906c601f603e8021000201640c5889906be221203ec059000201f4448887f06ca001c428407d80b200041af889080f719b4352405980b2023c03d8059114201f444680070126215a03ec07b00b20d6c450405980f600043f787fb06b60d8402c800280f7020441688350a7a201c41a85210a76008403d87d901fa449a03dc07b0dc61da4002811d09a212dc406407b80fa01ec22480048103206c4168021106a01f44098081000a201c29c880d1cca1df4397844b0fea1c2405887df06ba1fba040c005010201f441a85211b9e3cbc339811d0fb209041ee8800811f000444f405d8a5203da029c053011e0172045c55f0b2236840d58521031218cc0458852813f23ec04ac93b06c2255a043c087046208dc59f4087967a092462740498462083a020c8350b0a027c0038087012a010465f84091982172c01d80488083001c02080f90b96336c11b802480833ecc2cc80010042001c195809d009208dc45681591b0a053c63c82b10012010468684f71a2502560438fb3000e2dc45a8859916ea000445681591b0a053c89c8082810f3ecc00380f50b86021c5a88b79115a3b3c5ba86ab16d5021e20d80dd197e170c68f8c371a3211d40408001000e172c456815919ae3b3c0a782c7046e347462c8c572465021604a8025010e24fc010800500020212043c087012b1c240364087804a00041b0892a80db2524000806d125502161ae892a80db0d7c1b2800500b3001c012402f8bc20f7c0894025804a148402488350111009605a8685016a025447c866d004a23bc3e3875b005e0124002833300b21a72017c02511f200bc0f288f1012a0842017c06d005e23ca036c0490d3e0222017c04901121a146e8828d004a23bc47d88f9012a19b447b802f11e9016647c85dd052900960248087016623f402c8049000a025447c866d00da00943528723000223a41888337241e1a7c4798dd1106a23ec290853d01b623da036c0b311fa23d430b80591196012404a88f923923ff447888f7000223a411488eb00da02ac47d405980921c9404440498092202c02c40498042021447d88ed11de016404a88f9009223dc052812d015623c2052c09511f219b43e4876d230a1f4c02c87e10412029447483710e19029602c867711f2311418b90f311e23f3c4794049816a016484a88f90cda025447787c90eda02d43488059014a04b42ee804911e102166e880b480b302146e88058810b02dc478809511f223ec04280ab11ed01260f28048810b021401088ec810b23e405b88f1012a19b41d5808511fa1f243b68efb1f6623ca05bc021010a23f401088ed1196374447c88fb0cda1a7c47980b711ee02f629e8834816f14a42c4405991fa016447c40b591fa02ce47c80538002014a04ac095004223b41c688eb06320e5c78c88e4812b00141ce839b1196239404a80af11ee19cc12088ef0c223bbc47a8dd511e10256002839d11960e6c4729095015d02460108004810f000489540538d22014a042c00102b9012e000804a80ff024454b406180c22e1411b8ce880cb1af43af8126806f19d425e80650ea900c6018803680e3126c1ef886280d30cdc00083111279014e0c58052808b1a44044400580d20224001c0710d3e02dc4938003000a127c4914005816e249c001849100e2155c29e83b3034616bc24d891b1cde1fa405e80048007249402280b7124e01a447385e3123e1a0403f8923209a42b46e28619000602cc490407f8d0a0212022c07f00d219b4038891b008a3bbc062407f816e249c03488e70bc6183c48d83df008a245c30888ff004a1b52034c071016e249c05a807f1246127c34285f7010e247c8268681124a17840348dc50c32183c24280951ff61002043c0b50bee0d3c038407f816a01fc0384085851a01c203fc6850bee2f5a038c92500ba24a448e807112360f8c05b89270936178403f89230b3a0214439810b11cd01fe48e8071123624941f180b7124e126c2f0805d125201fc290853b1e8a247c3a5879f176e1c242168639047e239a03fc05d106a24a2038c0b5010e01fc3398070810f02d448e8925010e02dc49390f11e0901fe05f891d123e01fc491854108f61eec34d8929045e229205fc925124e413448e8f051245021648e8927124610f424e83e30bee0fa425585e11a9501a6491891b00ba24a433683df093202dc49385e10d3e247c82690ad00d20214859817517c60b243c18785075a1e3439e874d0b7e11342168291164d02de02e8dd11251021e7d9892280d3247c85682ac80bb1a440434045808a0174493404591ce24942f1804480bb0224058805c808b239c49283df093601140f38025028609ec045829700d1011624d83df008a43a430c82db1e3623fa05ac929010f021c02940af80a60084044409386c202b2012c025012502b6000893c813f010c009800711ee))) (q (q (ReplayFast.packedGroup 5 0x7c013801500322342006c021000200e441a853d009a0034008880507d200ac004805680230034008803b0042089c6e88304802300e411388350a7a312400e81e71ba2004200ec021000220d46e8809503ce003411380390a7a013462488050056015c0248aa3005e0072015c3dd156100460108227060a00c4020400d8656008401c8fb3013a089c41a853d00861a6433b80011ba2172c04a80330022199c0f8833b0d62014405d80cb019e25e474b8583224e00ac054800c8023089c01c8835004200047d980430d32374404a80330656027433b8bcd059a19a406580cf067200ac2c18571002100ce021853d0b960004010804d0a4219dc19e831b06823124025855b006606a477f404b800227340838938808b089c0254039808a005c01c82270002374404f4045802e1a4401e80210005005e11380ad008a089c00b404580420112026c001126100e611380390042012e022803d000900e6113804b002f00e400b404b8c4a0134025404f8d0a2c8c02f404d893e17b41138001125a018c49c82df0cda00dc88389310f3e1e342c4807311a1012e0008936807b012c6e888350a42004c1ae82270002010c49d85dd0d32127c49c81ed006e24c434f89330ad61a046e2861900d600f4480401386ba000449b883506ba00047d980130a7a24cc2ee893100aa24e2025c35d015900f61cd8671216642248c280a108060542015c03d06ba0244015403d800224d201bc49f0bda14bc09b402b8002042200ac33f14663be2005c2a10099001e4c6807d12b2012c002882f009e2594003839b073a0e3c48988e300da025c0a04007800e02044c7804b000a19c4414802b11c600dc005807b230a1f1c391879f0fa61d6c03480710236046471386af033a00f41ed8fa5014218dc25084950b660aec00a400b8096002c0f3807d12b200140f688fd05e621bc04280370056238c3388c7b015900de01588e3009e259430780810096001433886190c06260c217860504de1f1c3ad8037001609ec1c18084806f260c03d8723009600143388069022e13fc01e85bb1b4a19641ec8d811fc63152015c04f12ca183c03e895900960014417807b230a00ac38787230fa61dd401b897100b2244c0058069022e01c403286190c0a016c1378989050a0a62038c6830159019603e8959009600143388e271f623cd44c4405b8c1e180c4c1842f1e0d00de307804b000a19c433a91131312260c7d88037096a12f46c0897b085e069c23b40378c1e19d48898989105e3ec44c18f27006e18647fd860300b610bc49e8551091a055433e806c806f012c0028671105e389c23b868312f600dc49e404f8096) (ReplayFast.packedGroup 4 0x6a00ac045004200640228015044e00340018361000202548ae814b029e408c0148fb30012254c05c800d044e01dc38b849f0dee343a00dcb5d0492335200cc011002f003411385fa802b002c0868103002a0cfc00240158206043400d802d044e3b5a008c00300220d2411582390016089c0008015032a313472d8341000900560018011068a08c411c80611b323452008c003001600040088067049e32dc5bb8079002e326c7558c2d002a0a0c1518bf101aa00fc8ae8c8a802b00440338227196e08040108014802f06ac1df80158022019c65b8b77044e0034182800b00c20054002401180160014009801116d2089c00080171cb63d040048ce8802f004403c8002802700840224011801a000c1b2800b00263f1400882450006089c00b8cdf01de0b040378340802f011c1ac40139f8a004a00ac29d00023c5c004401380c2089c5bb8cb7001a000c1b2836100160004009830514f6292c5524013804200340018365001600467af807e801b000c1b28dd1000d002e1b5803c800700e42c2800b002e004c001400b844e02bc01c8227002200346d4800b017a3122005c011001a00e4113800b006a2e3c6d4400b802200346d48f4100a200e4893800b1e2d004601c8fb3044e0004758807720023b7c5f780751c9639447f9913b0172)) (q (ReplayFast.packedGroup 3 0x89c8e68202800b002c0028019001e0b4c00882271c42006c079800d002600a400c81c302560072007c0190022004c113800d2002006c01480f3001e070c29e801c8023004400682270bf600442ee8013002e000c1b08955003e1a1475d800306c2089c009800d0002025423c801518a2013c29c853d0012020c02e8952803f0034000809500060d8423c8227129a00dc1f089531f6644640418135170e2eda00bc011044e000c0098017001a0d8423c87fd0572006c1828209003e0074788855f025602640c4401d844e0034182800306c2253484a800d00020254001836112a600dc4aa401b802a000c0438349068e) (ReplayFast.packedGroup 2 0xc38480008007014c0034001804a0114010800306ca0004004800680030114002822700021ac40f140098002001402282271f263c5c33b800d0176033c16a821f0012002c18e800f00ee00445fb871b00450046073810f014d003e34285cb0d39002e19e833b00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27584 : (runProg 6 (evenMask 217) (s27584,get4 s27584 0) p27584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h94 h95 h100 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4007 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u114 114),(R Z5082 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1813 u100 100),(R Z7005 u95 95),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4271,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5375,Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z7302,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u1 Z398 1),(R (R Z4769 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,Z6021,Z1228,Z1228⟩,⟨Z2219,Z7628,Z2219,Z2219⟩,Z3517⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1470 u61 61),(R Z6852 u95 95),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2452 u127 127),Z3758⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z958 115),Z5145,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u36 Z1834 36),(R Z7073 u95 95),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u117 (R u115 Z2852 115) 117)⟩,⟨⟨Z298,Z4463,Z298,Z298⟩,⟨Z1109,Z5424,Z1109,Z1109⟩,⟨(R u36 Z2049 36),Z7441,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R Z3121 u92 92)⟩,⟨⟨Z472,(R (R (R Z4791 u12 12) u76 76) u109 109),Z472,Z472⟩,⟨(R u121 Z1276 121),Z6694,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z7713,Z2242,Z2242⟩,Z3569⟩,⟨⟨(R u71 Z736 71),Z4914,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1557 63),Z6876,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2493,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4096,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5202 u114 114),Z983,Z983⟩,⟨Z1928,(R Z7179 u95 95),Z1928,Z1928⟩,Z2914⟩,⟨⟨(R u71 Z325 71),(R Z4651 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5511,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z7515,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨(R Z518 u12 12),(R (R Z4816 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6755 u95 95),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7799,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3644⟩,⟨⟨Z804,Z4942,Z804,Z804⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6897,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R u115 Z2644 115),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1012,(R Z5301 u114 114),Z1012,Z1012⟩,⟨Z1974,(R Z7262 u95 95),Z1974,Z1974⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4748 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R Z5741 u114 114),Z1203,Z1203⟩,⟨Z2175,(R Z7597 u95 95),Z2175,Z2175⟩,Z3443⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4853 u12 12) u76 76) u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1399 28),Z6811,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2394 126),Z7849,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u65 Z849 65),Z4982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1726 36),Z6938,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u36 Z2678 36),(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),Z5102,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1822 36),Z7011,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R u117 (R Z2770 u113 113) 117) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4303,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1081,Z5388,Z1081,Z1081⟩,⟨(R u71 Z2019 71),Z7329,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4775 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,Z6045,Z1232,Z1232⟩,⟨Z2224,(R Z7657 u95 95),Z2224,Z2224⟩,Z3530⟩,⟨⟨(R Z704 u94 94),(R (R Z4887 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6857,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2463,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4041 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z5162,Z971,Z971⟩,⟨(R u36 Z1838 36),Z7083,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u117 (R u115 Z2864 115) 117)⟩,⟨⟨(R u7 Z306 7),Z4528,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5433,Z1121,Z1121⟩,⟨Z2071,Z7479,Z2071,Z2071⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z484,(R (R Z4797 u12 12) u76 76),Z484,Z484⟩,⟨Z1282,Z6723,Z1282,Z1282⟩,⟨(R u36 Z2247 36),(R Z7769 u95 95),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3585⟩,⟨⟨(R u71 Z749 71),Z4923,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,Z6884,Z1574,Z1574⟩,(R Z2503 u128 128),Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),Z5209,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7206 u95 95),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2923⟩,⟨⟨(R u71 Z329 71),(R Z4687 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5549,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7519,Z2136,Z2136⟩,Z3375⟩,⟨⟨Z538,(R (R Z4824 u12 12) u76 76),Z538,Z538⟩,⟨(R u28 Z1349 28),Z6761,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7809,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3651⟩,⟨⟨Z808,Z4949,Z808,Z808⟩,⟨(R u1 Z1672 1),Z6901,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u115 Z2648 115),Z3877⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4223 u109 109),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1020 u92 92),Z5330,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1981 7),Z7268,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 (R Z2964 u113 113) 121) u125 125)⟩,⟨⟨(R u71 Z363 71),(R (R Z4753 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,(R Z5768 u114 114),Z1207,Z1207⟩,⟨Z2185,(R Z7603 u95 95),Z2185,Z2185⟩,Z3458⟩,⟨⟨Z653,(R (R (R Z4860 u12 12) u76 76) u109 109),Z653,Z653⟩,⟨(R u28 Z1407 28),Z6816,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u63 Z2404 63),Z3710⟩,⟨⟨Z875,(R Z5045 u114 114),Z875,Z875⟩,⟨(R (R Z1759 u100 100) u114 114),Z6953,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u36 Z2682 36),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u51 51),Z5112,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u36 Z1826 36),Z7031,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨Z1093,Z5401,Z1093,Z1093⟩,⟨Z2030,(R Z7368 u95 95),Z2030,Z2030⟩,Z3071⟩,⟨⟨(R u65 Z430 65),(R (R Z4781 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z6162,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z7701 u95 95),Z2230,Z2230⟩,Z3545⟩,⟨⟨(R u7 Z713 7),Z4904,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1509 62),Z6861,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2478 u46 46) u64 64),Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),(R Z5181 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1894 u53 53),Z7147,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2888⟩,⟨⟨(R u7 Z316 7),Z4564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z5454,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u100 100),Z7493,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z488 u76 76),(R (R Z4803 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1300 28),Z6732,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2254,(R Z7777 u95 95),Z2254,Z2254⟩,Z3606⟩,⟨⟨(R Z780 u12 12),(R Z4929 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1612 28),Z6888,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u57 Z2515 57),Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z5233,Z997,Z997⟩,⟨Z1953,Z7223,Z1953,Z1953⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z333 71),(R (R Z4736 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5614,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u46 46),Z7541,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3386⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4830 u12 12) u76 76) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6795,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7824,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6919,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u115 Z2659 115),Z3881⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4247,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1044,Z5337,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z7284,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z4758 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,(R Z5794 u109 109),Z1217,Z1217⟩,⟨Z2189,Z7609,Z2189,Z2189⟩,Z3473⟩,⟨⟨(R Z674 u46 46),(R (R Z4866 u12 12) u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 Z1416 28),Z6834,(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u63 Z2413 63),Z3719⟩,⟨⟨Z887,(R Z5067 u114 114),Z887,Z887⟩,⟨(R Z1763 u114 114),Z6969,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2688 u51 51),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R Z5121 u114 114),Z948,Z948⟩,⟨(R u36 Z1830 36),(R Z7059 u95 95),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2825⟩,⟨⟨Z294,(R Z4347 u114 114),Z294,Z294⟩,⟨(R Z1101 u54 54),Z5418,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u36 Z2041 36),Z7409,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3105⟩,⟨⟨Z446,(R (R Z4786 u12 12) u76 76),Z446,Z446⟩,⟨(R u121 Z1268 121),Z6429,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z7706,Z2238,Z2238⟩,Z3550⟩,⟨⟨(R u7 Z722 7),Z4908,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1516 62),Z6867,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2485,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z979 28),Z5197,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u117 Z1909 117),Z7158,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4596,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5481 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z7506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨Z493,(R (R (R Z4807 u12 12) u76 76) u114 114),Z493,Z493⟩,⟨Z1322,Z6743,Z1322,Z1322⟩,⟨Z2271,(R Z7789 u95 95),Z2271,Z2271⟩,Z3613⟩,⟨⟨Z794,Z4935,Z794,Z794⟩,⟨(R Z1630 u64 64),Z6893,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2581 u54 54),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z5275,Z1003,Z1003⟩,⟨Z1969,Z7240,Z1969,Z1969⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4742 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,Z5715,Z1193,Z1193⟩,⟨Z2166,Z7581,Z2166,Z2166⟩,Z3425⟩,⟨⟨Z620,(R (R Z4836 u12 12) u76 76),Z620,Z620⟩,⟨(R (R Z1392 u92 92) u95 95),Z6804,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u126 Z2388 126),Z7830,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3671⟩,⟨⟨(R u1 Z827 1),Z4972,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z6925,Z1712,Z1712⟩,(R u115 (R Z2663 u113 113) 115),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4260,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u117 Z1056 117),(R Z5344 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),Z7294,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨Z386,(R (R (R Z4762 u12 12) u76 76) u114 114),Z386,Z386⟩,⟨Z1222,(R Z5841 u114 114),Z1222,Z1222⟩,⟨Z2210,Z7624,Z2210,Z2210⟩,Z3501⟩,⟨⟨Z679,(R (R Z4873 u12 12) u76 76),Z679,Z679⟩,⟨Z1449,Z6838,Z1449,Z1449⟩,(R (R Z2448 u109 109) u127 127),Z3737⟩,⟨⟨Z901,Z5078,Z901,Z901⟩,⟨Z1802,Z6980,Z1802,Z1802⟩,Z2710,(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4008 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),Z5085,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1819 36),(R Z7006 u95 95),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R u117 (R Z2766 u113 113) 117) u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4287,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5376 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z7308,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z415 65),(R (R Z4770 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1229,Z6022,Z1229,Z1229⟩,⟨Z2220,Z7639,Z2220,Z2220⟩,Z3519⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1472 u61 61),(R Z6853 u95 95),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R Z2453 u109 109) u127 127),Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 Z961 115),Z5148,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u36 Z1835 36),Z7074,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z302 7),Z4514,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,(R Z5425 u114 114),Z1114,Z1114⟩,⟨Z2058,(R Z7457 u95 95),Z2058,Z2058⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z473,(R (R Z4792 u12 12) u76 76),Z473,Z473⟩,⟨(R u121 Z1277 121),Z6713,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z7723,Z2243,Z2243⟩,Z3570⟩,⟨⟨(R u71 Z740 71),Z4919,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1560 63),Z6878,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2495,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4099 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),Z5205,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1931,Z7185,Z1931,Z1931⟩,Z2916⟩,⟨⟨(R u71 Z326 71),(R Z4652 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5515 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z7516,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3353⟩,⟨⟨Z519,(R (R Z4819 u12 12) u76 76),Z519,Z519⟩,⟨Z1341,Z6756,Z1341,Z1341⟩,⟨(R Z2291 u76 76),Z7800,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3645⟩,⟨⟨(R Z805 u76 76),(R Z4944 u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6898,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u115 Z2645 115),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4212,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1015,Z5320,Z1015,Z1015⟩,⟨Z1975,(R Z7263 u95 95),Z1975,Z1975⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4749 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1204,Z5750,Z1204,Z1204⟩,⟨Z2177,(R Z7598 u95 95),Z2177,Z2177⟩,Z3454⟩,⟨⟨(R Z650 u109 109),(R (R Z4856 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1401 28),Z6813,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2396 u109 109),Z7851,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3679⟩,⟨⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z6939,Z1729,Z1729⟩,Z2679,(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4014 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5105,Z917,Z917⟩,⟨(R u36 Z1823 36),Z7014,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨Z247,Z4306,Z247,Z247⟩,⟨Z1082,(R Z5395 u109 109),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z7330,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1233,Z6057,Z1233,Z1233⟩,⟨Z2225,Z7683,Z2225,Z2225⟩,Z3531⟩,⟨⟨Z705,(R (R (R Z4891 u12 12) u76 76) u114 114),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),Z6858,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2472,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4042 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z972 28),(R Z5172 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1839 36),Z7084,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2878⟩,⟨⟨(R u7 Z309 7),(R Z4530 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R Z5437 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u100 100),Z7483,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u63 Z3231 63)⟩,⟨⟨Z485,(R (R Z4799 u12 12) u76 76),Z485,Z485⟩,⟨Z1288,Z6725,Z1288,Z1288⟩,⟨Z2248,(R Z7771 u95 95),Z2248,Z2248⟩,Z3589⟩,⟨⟨Z758,Z4924,Z758,Z758⟩,⟨Z1606,Z6885,Z1606,Z1606⟩,(R Z2504 u128 128),Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z988 28),Z5222,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7207,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R Z4733 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5563 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z7520,Z2145,Z2145⟩,Z3382⟩,⟨⟨(R Z540 u76 76),(R (R Z4827 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1351 28),Z6762,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2310,Z7810,Z2310,Z2310⟩,Z3653⟩,⟨⟨(R Z809 u76 76),Z4950,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),Z6909,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u115 Z2649 115),Z3878⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4227,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1021 u92 92),(R Z5332 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1984 7),Z7270,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z4754 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,Z5772,Z1209,Z1209⟩,⟨Z2186,Z7605,Z2186,Z2186⟩,Z3469⟩,⟨⟨Z654,(R (R Z4861 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1409 28),(R Z6830 u95 95),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u63 Z2407 63),Z3712⟩,⟨⟨Z877,Z5057,Z877,Z877⟩,⟨(R Z1760 u100 100),Z6955,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u36 Z2683 36),(R (R Z3989 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4019 u12 12) u76 76) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u51 51),Z5116,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u36 Z1827 36),Z7037,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 Z2812 126)⟩,⟨⟨Z291,Z4328,Z291,Z291⟩,⟨(R Z1098 u54 54),(R Z5405 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u36 Z2035 36),Z7375,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z431 65),(R (R Z4782 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z6213,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R Z7702 u95 95),Z2233,Z2233⟩,Z3546⟩,⟨⟨(R u7 Z714 7),Z4905,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1510 62),Z6864,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2479 u64 64),Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4055,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,Z5190,Z976,Z976⟩,⟨(R Z1897 u53 53),Z7150,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2897⟩,⟨⟨(R u7 Z317 7),(R Z4566 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5458 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2082 u100 100),Z7496,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3318⟩,⟨⟨(R Z489 u76 76),(R (R Z4804 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1302 28),Z6733,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2256 36),(R Z7778 u95 95),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3609⟩,⟨⟨(R Z783 u12 12),Z4930,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,Z6889,Z1614,Z1614⟩,(R u57 Z2516 57),Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z5237,Z999,Z999⟩,⟨Z1954,Z7224,Z1954,Z1954⟩,(R Z2930 u128 128)⟩,⟨⟨Z334,(R (R Z4737 u12 12) u76 76),Z334,Z334⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),Z7562,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3388⟩,⟨⟨Z545,(R (R Z4831 u12 12) u76 76),Z545,Z545⟩,⟨(R (R Z1389 u92 92) u95 95),Z6798,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7825,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z6920,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u115 (R Z2660 u113 113) 115),Z3882⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4248,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1046 u53 53),Z5338,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),Z7285,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4759 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1219,Z5800,Z1219,Z1219⟩,⟨Z2198,Z7610,Z2198,Z2198⟩,Z3489⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4868 u12 12) u76 76) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6835,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,(R u63 Z2415 63),Z3722⟩,⟨⟨Z891,Z5074,Z891,Z891⟩,⟨(R (R Z1764 u100 100) u114 114),Z6974,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u115 Z2697 115),(R (R Z3994 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4023 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z950 115),Z5138,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u36 Z1831 36),Z7060,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u63 Z2833 63)⟩,⟨⟨Z295,(R Z4348 u114 114),Z295,Z295⟩,⟨(R Z1102 u54 54),Z5420,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u36 Z2042 36),Z7421,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z3118 u128 128)⟩,⟨⟨Z457,(R (R Z4788 u12 12) u76 76),Z457,Z457⟩,⟨(R u121 Z1270 121),(R Z6589 u95 95),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z7707,Z2239,Z2239⟩,Z3564⟩,⟨⟨(R u7 Z723 7),Z4910,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1518 62),Z6869,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2487,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5198,Z980,Z980⟩,⟨(R Z1919 u109 109),Z7165,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2907⟩,⟨⟨(R u71 Z321 71),(R Z4599 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5488 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z7508,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3331⟩,⟨⟨(R Z514 u12 12),(R (R Z4810 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6745,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2274,(R Z7791 u95 95),Z2274,Z2274⟩,Z3615⟩,⟨⟨Z798,Z4938,Z798,Z798⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z6894,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,(R Z2582 u54 54),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,Z5283,Z1006,Z1006⟩,⟨Z1971,(R Z7257 u95 95),Z1971,Z1971⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1195,(R Z5732 u114 114),Z1195,Z1195⟩,⟨Z2167,Z7583,Z2167,Z2167⟩,Z3427⟩,⟨⟨Z628,(R (R Z4849 u12 12) u76 76),Z628,Z628⟩,⟨(R u28 Z1395 28),Z6807,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2390 126),Z7843,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3672⟩,⟨⟨(R u65 Z840 65),(R Z4973 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1715 36),Z6926,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u115 (R Z2665 u113 113) 115),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4261,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z5350,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),(R Z7298 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z387,(R (R Z4765 u12 12) u76 76),Z387,Z387⟩,⟨Z1223,Z5850,Z1223,Z1223⟩,⟨Z2212,Z7625,Z2212,Z2212⟩,Z3503⟩,⟨⟨Z685,(R (R Z4874 u12 12) u76 76),Z685,Z685⟩,⟨Z1450,(R Z6848 u95 95),Z1450,Z1450⟩,(R Z2449 u109 109),Z3739⟩,⟨⟨Z902,Z5079,Z902,Z902⟩,⟨(R u115 Z1803 115),Z6988,(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R (R Z2718 u100 100) u114 114),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),Z5091,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1820 36),(R Z7007 u95 95),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R u117 (R Z2767 u113 113) 117) u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4291 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z7309,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4771 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1230,Z6029,Z1230,Z1230⟩,⟨Z2222,Z7641,Z2222,Z2222⟩,Z3521⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z6854 u95 95),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,Z2454,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z5149 u109 109),Z964,Z964⟩,⟨(R u36 Z1836 36),Z7075,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z304 7),Z4516,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,Z5429,Z1115,Z1115⟩,⟨Z2064,(R Z7458 u95 95),Z2064,Z2064⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z476,(R (R (R Z4793 u12 12) u76 76) u114 114),Z476,Z476⟩,⟨(R u121 Z1279 121),Z6715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2244 36),Z7728,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3581⟩,⟨⟨(R u71 Z742 71),Z4921,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1566 63),Z6879,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2498,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z985 28),Z5206,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1937,Z7191,Z1937,Z1937⟩,Z2917⟩,⟨⟨(R u71 Z327 71),(R Z4683 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z5519,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z7517,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3355⟩,⟨⟨Z531,(R (R (R Z4820 u12 12) u76 76) u114 114),Z531,Z531⟩,⟨(R u28 Z1346 28),Z6757,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7801,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3647⟩,⟨⟨(R Z806 u76 76),Z4945,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),Z6899,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u115 Z2646 115),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4215,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),Z5327,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1976,Z7265,Z1976,Z1976⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4751 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,Z5754,Z1205,Z1205⟩,⟨Z2180,(R Z7601 u95 95),Z2180,Z2180⟩,Z3455⟩,⟨⟨(R Z651 u109 109),(R (R Z4857 u12 12) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1403 28),Z6814,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2401,Z3707⟩,⟨⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z6941,Z1743,Z1743⟩,(R u36 Z2680 36),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4015 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5107 u109 109),Z938,Z938⟩,⟨(R u36 Z1824 36),Z7017,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨Z267,Z4307,Z267,Z267⟩,⟨Z1087,(R Z5397 u114 114),Z1087,Z1087⟩,⟨(R u71 Z2022 71),(R Z7366 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4777 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1234,Z6093,Z1234,Z1234⟩,⟨Z2226,(R Z7698 u95 95),Z2226,Z2226⟩,Z3533⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1504 62),Z6859,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2475 u46 46) u64 64),Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4043 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z5175,Z973,Z973⟩,⟨(R u36 Z1844 36),Z7105,(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z2884⟩,⟨⟨(R u7 Z314 7),(R Z4531 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z5440,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u100 100),Z7490,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z486,(R (R Z4800 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1290 28),Z6726,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2250 36),(R Z7772 u95 95),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3591⟩,⟨⟨Z774,Z4926,Z774,Z774⟩,⟨Z1608,Z6886,Z1608,Z1608⟩,(R Z2505 u128 128),Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5228,Z989,Z989⟩,⟨(R (R Z1950 u46 46) u54 54),Z7213,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R Z4734 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5575 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z7535 u95 95),Z2151,Z2151⟩,Z3384⟩,⟨⟨(R Z541 u76 76),(R (R Z4828 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1358,Z6764,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z7813,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3654⟩,⟨⟨(R Z810 u76 76),Z4952,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1692 65),Z6912,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u115 Z2656 115),Z3879⟩⟩,⟨⟨⟨Z179,(R Z4231 u114 114),Z179,Z179⟩,⟨(R Z1022 u92 92),Z5333,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1986 7),Z7273,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z365 71),(R (R Z4755 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5776 u114 114),Z1210,Z1210⟩,⟨Z2187,Z7607,Z2187,Z2187⟩,Z3471⟩,⟨⟨Z657,(R (R (R Z4862 u12 12) u76 76) u114 114),Z657,Z657⟩,⟨(R u28 Z1412 28),Z6831,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u63 Z2409 63),Z3713⟩,⟨⟨Z879,Z5060,Z879,Z879⟩,⟨(R (R Z1761 u100 100) u114 114),Z6957,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u36 Z2685 36),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z945,Z5118,Z945,Z945⟩,⟨(R u36 Z1828 36),Z7050,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u126 Z2813 126)⟩,⟨⟨Z292,Z4334,Z292,Z292⟩,⟨(R Z1099 u54 54),(R Z5406 u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u36 Z2036 36),Z7392,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u28 Z3091 28)⟩,⟨⟨Z436,(R (R Z4784 u12 12) u76 76),Z436,Z436⟩,⟨(R u57 Z1248 57),Z6357,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R Z7703 u95 95),Z2236,Z2236⟩,Z3547⟩,⟨⟨(R u7 Z716 7),Z4906,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1513 62),Z6865,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2480 u46 46) u64 64),Z3783⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨Z977,Z5194,Z977,Z977⟩,⟨(R u117 Z1900 117),Z7153,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4567 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨Z2083,Z7498,Z2083,Z2083⟩,Z3319⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1305,Z6740,Z1305,Z1305⟩,⟨(R u36 Z2259 36),(R Z7780 u95 95),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3610⟩,⟨⟨Z787,(R Z4931 u114 114),Z787,Z787⟩,⟨(R u28 Z1618 28),Z6890,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2570,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4178,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,Z5240,Z1000,Z1000⟩,⟨Z1960,Z7225,Z1960,Z1960⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4738 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5618,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),(R Z7579 u95 95),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3415⟩,⟨⟨Z599,(R (R (R Z4832 u12 12) u76 76) u114 114),Z599,Z599⟩,⟨(R (R Z1390 u92 92) u95 95),Z6801,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2321 u61 61),Z7827,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3665⟩,⟨⟨(R u1 Z823 1),Z4966,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z6923 u95 95),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u115 (R Z2661 u113 113) 115),Z3885⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4254,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1049 u53 53),Z5342,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),Z7287,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,(R Z5821 u109 109),Z1220,Z1220⟩,⟨Z2204,Z7613,Z2204,Z2204⟩,Z3498⟩,⟨⟨(R Z676 u46 46),(R (R Z4869 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6836,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,Z2432,Z3733⟩,⟨⟨Z892,Z5075,Z892,Z892⟩,⟨Z1765,Z6977,Z1765,Z1765⟩,(R u115 Z2699 115),(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z952 115),Z5141,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u36 Z1832 36),Z7061,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u63 Z2834 63)⟩,⟨⟨Z296,Z4358,Z296,Z296⟩,⟨Z1103,Z5421,Z1103,Z1103⟩,⟨Z2044,Z7437,Z2044,Z2044⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z459,(R (R Z4789 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1271 121),Z6622,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,Z7709,Z2240,Z2240⟩,Z3566⟩,⟨⟨(R u7 Z725 7),Z4911,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1519 62),Z6874,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2489,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z981 28),(R Z5200 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,Z7167,Z1924,Z1924⟩,Z2910⟩,⟨⟨(R u71 Z322 71),(R Z4624 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5492,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z7510,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3335⟩,⟨⟨(R Z515 u12 12),(R (R Z4811 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6751,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2280,(R Z7792 u95 95),Z2280,Z2280⟩,Z3620⟩,⟨⟨Z799,Z4939,Z799,Z799⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6895,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,(R Z2585 u54 54),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4200,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R Z5290 u109 109),Z1008,Z1008⟩,⟨Z1972,(R Z7258 u95 95),Z1972,Z1972⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4744 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,Z5736,Z1197,Z1197⟩,⟨Z2171,Z7584,Z2171,Z2171⟩,Z3428⟩,⟨⟨Z631,(R (R Z4850 u12 12) u76 76),Z631,Z631⟩,⟨(R u28 Z1396 28),(R Z6809 u95 95),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2391 126),Z7844,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨(R u65 Z843 65),Z4976,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1723 36),Z6927,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2666,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4262,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),Z5364,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2007 71),Z7299,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4766 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1225,(R Z5860 u114 114),Z1225,Z1225⟩,⟨Z2215,Z7626,Z2215,Z2215⟩,Z3505⟩,⟨⟨Z689,(R (R (R Z4876 u12 12) u76 76) u109 109),Z689,Z689⟩,⟨Z1461,(R Z6849 u95 95),Z1461,Z1461⟩,(R (R Z2450 u109 109) u127 127),Z3741⟩,⟨⟨Z904,(R Z5080 u109 109),Z904,Z904⟩,⟨(R u115 Z1805 115),Z6990,(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u117 Z2748 117),(R (R Z4000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4011 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),Z5095,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1821 36),Z7009,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4292 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5382 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z7323 u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4774 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1231,Z6030,Z1231,Z1231⟩,⟨Z2223,(R Z7656 u95 95),Z2223,Z2223⟩,Z3524⟩,⟨⟨(R Z703 u94 94),(R (R Z4886 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z6856,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,Z2461,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4038 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z5151 u114 114),Z970,Z970⟩,⟨(R u36 Z1837 36),Z7077,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u117 (R u115 Z2863 115) 117)⟩,⟨⟨(R u7 Z305 7),(R Z4524 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,Z5432,Z1118,Z1118⟩,⟨Z2070,(R Z7459 u95 95),Z2070,Z2070⟩,(R u126 Z3207 126)⟩,⟨⟨Z483,(R (R Z4796 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1280 121),Z6716,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z7729,Z2245,Z2245⟩,Z3583⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1568 63),Z6881,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R Z2501 u128 128),Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z5208,Z986,Z986⟩,⟨(R (R Z1945 u46 46) u54 54),Z7202,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2920⟩,⟨⟨(R u71 Z328 71),(R Z4684 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5548,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u109 109),Z7518,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3357⟩,⟨⟨Z535,(R (R Z4823 u12 12) u76 76),Z535,Z535⟩,⟨(R u28 Z1347 28),Z6759,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7808,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3649⟩,⟨⟨(R Z807 u76 76),(R Z4946 u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),Z6900,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u115 Z2647 115),Z3876⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨(R Z1018 u92 92),Z5329,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1977,Z7267,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4752 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,(R Z5761 u109 109),Z1206,Z1206⟩,⟨Z2183,(R Z7602 u95 95),Z2183,Z2183⟩,Z3456⟩,⟨⟨Z652,(R (R Z4859 u12 12) u76 76),Z652,Z652⟩,⟨(R u28 Z1405 28),Z6815,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2402,Z3708⟩,⟨⟨Z864,Z5014,Z864,Z864⟩,⟨Z1756,Z6951,Z1756,Z1756⟩,Z2681,(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4016 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u51 51),Z5108,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u36 Z1825 36),Z7029,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z268,Z4318,Z268,Z268⟩,⟨Z1088,Z5400,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z7367 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨Z2228,(R Z7700 u95 95),Z2228,Z2228⟩,Z3534⟩,⟨⟨(R u7 Z710 7),(R (R Z4901 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1507 62),Z6860,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2477 u46 46) u64 64),Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4044 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R Z5180 u114 114),Z974,Z974⟩,⟨Z1871,Z7145,Z1871,Z1871⟩,Z2885⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),Z5441,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u100 100),(R Z7492 u95 95),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z487 u76 76),(R (R Z4802 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1299 28),Z6729,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2253 36),(R Z7774 u95 95),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3596⟩,⟨⟨(R Z779 u12 12),Z4927,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1611 28),Z6887,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2506 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z990 28),(R Z5229 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1951,Z7216,Z1951,Z1951⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R Z4735 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5610,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u46 46),(R Z7536 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3385⟩,⟨⟨(R Z543 u76 76),(R (R Z4829 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1381,Z6793,Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z7823,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R u65 Z1694 65),Z6918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u115 Z2658 115),Z3880⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4243,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1023,(R Z5334 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7283,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z4757 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1213,(R Z5777 u114 114),Z1213,Z1213⟩,⟨Z2188,Z7608,Z2188,Z2188⟩,Z3472⟩,⟨⟨Z663,(R (R Z4865 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6832,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R u63 Z2411 63),Z3718⟩,⟨⟨Z882,Z5066,Z882,Z882⟩,⟨(R (R Z1762 u100 100) u114 114),Z6963,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u36 Z2686 36),(R (R Z3991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4021 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u115 Z947 115),(R Z5119 u109 109),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u36 Z1829 36),Z7055,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u126 Z2818 126)⟩,⟨⟨Z293,Z4342,Z293,Z293⟩,⟨(R Z1100 u54 54),Z5415,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2038,Z7393,Z2038,Z2038⟩,(R Z3092 u64 64)⟩,⟨⟨Z440,(R (R Z4785 u12 12) u76 76),Z440,Z440⟩,⟨(R u121 Z1265 121),Z6394,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2237,Z7705,Z2237,Z2237⟩,Z3548⟩,⟨⟨(R u7 Z719 7),Z4907,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1515 62),Z6866,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2482,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),Z5195,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u117 Z1903 117),Z7155,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4592 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5471,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z7499,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322⟩,⟨⟨(R Z492 u76 76),(R (R Z4806 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1313,Z6741,Z1313,Z1313⟩,⟨Z2269,(R Z7787 u95 95),Z2269,Z2269⟩,Z3611⟩,⟨⟨Z788,Z4934,Z788,Z788⟩,⟨(R u28 Z1623 28),(R Z6892 u95 95),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2576,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4183,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z5268,Z1002,Z1002⟩,⟨Z1962,(R Z7239 u95 95),Z1962,Z1962⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4741 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨Z2163,Z7580,Z2163,Z2163⟩,Z3422⟩,⟨⟨Z609,(R (R Z4835 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1391 u92 92),Z6803,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z7828,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3668⟩,⟨⟨(R u1 Z825 1),Z4968,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1706 u113 113),Z6924,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u115 (R Z2662 u113 113) 115),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4255,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u117 Z1053 117),Z5343,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1995 7),Z7288,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z4761 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,(R (R Z5826 u109 109) u114 114),Z1221,Z1221⟩,⟨Z2207,Z7623,Z2207,Z2207⟩,Z3500⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1447,Z6837,Z1447,Z1447⟩,Z2434,Z3735⟩,⟨⟨Z895,Z5077,Z895,Z895⟩,⟨(R Z1791 u51 51),Z6978,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u115 Z2701 115),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4025 u12 12) u76 76) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z956 115),(R Z5142 u114 114),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u36 Z1833 36),Z7063,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2848 u51 51) u53 53)⟩,⟨⟨Z297,Z4363,Z297,Z297⟩,⟨Z1108,(R Z5423 u109 109),Z1108,Z1108⟩,⟨(R u36 Z2047 36),Z7440,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R Z461 u12 12),(R (R Z4790 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),Z6690,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z7711,Z2241,Z2241⟩,Z3568⟩,⟨⟨(R u71 Z733 71),(R Z4913 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1520 62),Z6875,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2491,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z5201,Z982,Z982⟩,⟨Z1925,Z7173,Z1925,Z1925⟩,Z2911⟩,⟨⟨(R u71 Z324 71),(R Z4644 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5510,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z7514,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨(R Z517 u12 12),(R (R Z4813 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1339 u94 94),Z6753,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u100 100),Z7798,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3642⟩,⟨⟨Z800,Z4941,Z800,Z800⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6896,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,(R Z2586 u54 54),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,(R Z5292 u114 114),Z1009,Z1009⟩,⟨Z1973,(R Z7261 u95 95),Z1973,Z1973⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1200,(R Z5740 u114 114),Z1200,Z1200⟩,⟨Z2173,Z7586,Z2173,Z2173⟩,Z3430⟩,⟨⟨Z646,(R (R Z4852 u12 12) u76 76),Z646,Z646⟩,⟨(R u28 Z1398 28),Z6810,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2393 126),Z7845,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),Z4981,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1724 36),(R Z6937 u95 95),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2677,(R (R Z3979 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4263,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),Z5366,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2010 71),Z7300,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4768 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1226,Z5977,Z1226,Z1226⟩,⟨Z2217,Z7627,Z2217,Z2217⟩,Z3506⟩,⟨⟨Z691,(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),Z691,Z691⟩,⟨(R Z1469 u61 61),(R Z6851 u95 95),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2451 u109 109) u127 127),Z3756⟩,⟨⟨Z907,Z5081,Z907,Z907⟩,⟨(R u115 Z1808 115),(R Z7004 u95 95),(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u117 Z2755 117),(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27584 ok27584)
