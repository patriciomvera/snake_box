import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s40652 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359063) (lf 7231979435594699227144) (lf 155653)) (node (lf 2885984291) (lf 131950724382820) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 8855274923874838855732) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 1035951066443448416) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 963856091224653852) (lf 7969876227838769135638) (lf 614411)) (node (lf 26940786647049) (lf 7896161312436369653788) (lf 26940786647049) (lf 26940786647049)) (node (lf 663621) (lf 105565330817088) (lf 663621) (lf 663621)) (node (lf 16108085478) (lf 1103490769752735756) (lf 16108085478) (lf 16108085478))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 7969930293024530235454) (lf 1812111379)) (node (lf 3288719403) (lf 837761896781660200) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 963872581550260282) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 1103496268921569316) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738707987) (lf 1008918473160097803) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094074931) (lf 8486340038001930223660) (lf 4094074931) (lf 4094074931)) (node (lf 8120901719) (lf 1117004865827717196) (lf 8120901719) (lf 8120901719)) (node (lf 3440925) (lf 1130522266879852612) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3375461) (lf 7969930263337716285448) (lf 1204359)) (node (lf 55528894275619) (lf 1117024657037197323) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 9150503893848021368884) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 9150666050922397696102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 837761898996252712) (lf 7969903251635556663322) (lf 112711552835717)) (node (lf 96768366002312) (lf 1008892085149630492) (lf 96768366002312) (lf 96768366002312)) (node (lf 99739700883462732043010058) (lf 1008922876978135124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1085498367919390896) (lf 1130500273425743892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981046450943836164) (lf 117659959091286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 9150539916047970631720) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 9150620990736868098106) (lf 14430134467) (lf 14430134467)) (node (lf 7986864223) (lf 1130522264866586662) (lf 7986864223) (lf 7986864223))) (node (node (lf 1279055281468424204) (lf 1117009263874179083) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1107989974220161174) (lf 8265096202707324796972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909905995) (lf 116554944168020) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375405) (lf 1130525565817438282) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 6272640659568023879692) (lf 2483134469)) (node (lf 774711505958748292) (lf 6862999529118679597084) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5704884293) (lf 1035926877187555380) (lf 5704884293) (lf 5704884293)) (node (lf 843817) (lf 1130488177992351752) (lf 843817) (lf 843817))) (node (node (lf 647199) (lf 100067101990956) (lf 7231979452087373643814) (lf 647199)) (node (lf 6862972516324592599178) (lf 7084324435803647606824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 131953610063962) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 1103489670912180246) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 131953610285168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 8855473075661373751336) (lf 106114751783085) (lf 106114751783085)) (node (lf 9002984002601856041108) (lf 9150539929242110165056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 123154631229530) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 1008900881242652716) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 9150666041026793046100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309881) (lf 7453115184498247565320) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3359103) (lf 8191264172823892541452) (lf 319495)) (node (lf 127005875364007) (lf 7084387479601361141788) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 1080962874132480052) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 1130514566271811592) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 8191264189316566958122) (lf 5435957261)) (node (lf 11068316686594672508940) (lf 810740299017388072) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465223) (lf 7822284280641524072506) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 1130511268944838682) (lf 958549) (lf 958549))) (node (node (lf 1237141) (lf 1116994970222805003) (lf 1237141) (lf 1237141)) (node (lf 8855301943827497287824) (lf 8855247897879028072492) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311441649815) (lf 1035933474257403968) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 909831586185822270) (lf 3260687) (lf 3260687))) (node (node (lf 1581215) (lf 123154631262304) (lf 1581215) (lf 1581215)) (node (lf 4094124077) (lf 918834391621926964) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457315920) (lf 1117010363385987158) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 6125057697579801018376) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 7305793433487435923464) (lf 155659)) (node (lf 11208532131) (lf 136348770959460) (lf 11208532131) (lf 11208532131)) (node (lf 864796144299327662) (lf 7896071253637961613364) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806341) (lf 8855473106447699329120) (lf 6778806341) (lf 6778806341))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 7453223280784909303834) (lf 1663115)) (node (lf 3288670217) (lf 8486457122796149047324) (lf 3288670217) (lf 3288670217)) (node (lf 565257) (lf 105565330948160) (lf 565257) (lf 565257)) (node (lf 16040902830) (lf 1130517865075179532) (lf 16040902830) (lf 16040902830))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 3154468903) (lf 7822284270745919422504) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734800) (lf 1035930175722438714) (lf 123159329734800) (lf 123159329734800)) (node (lf 16712122612) (lf 1130525563267301412) (lf 16712122612) (lf 16712122612))) (node (node (lf 85232590957988797898440714) (lf 1080976068271767563) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33538661720085) (lf 7896071249239915102252) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967257) (lf 1035940071327170636) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 1130534361507938372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3506533) (lf 7231790286609372577804) (lf 1335435)) (node (lf 55528894341157) (lf 819747501627473948) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 8486457135990288580660) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 137999716098084) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 92368305602600) (lf 8191102056431446442020) (lf 7527046280383705464964)) (node (lf 58827026571307) (lf 9150593952646429409308) (lf 58827026571307) (lf 58827026571307)) (node (lf 112163810721930) (lf 1080980471016194132) (lf 112163810721930) (lf 112163810721930)) (node (lf 958563) (lf 1103496267847827476) (lf 958563) (lf 958563))) (node (node (lf 99516339626131) (lf 12214952026) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 9150548923247225389096) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 7896125303430559924288) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640652382) (lf 1130500274902138922) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10537361549) (lf 1008923973335646294) (lf 10537361549) (lf 10537361549)) (node (lf 4362510377) (lf 963864884297777196) (lf 4362510377) (lf 4362510377)) (node (lf 1558297154224275482) (lf 1008922871475208276) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506477) (lf 1130525566220091472) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 7453250294686092181516) (lf 10000343173)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1008905279289163828) (lf 55531042086981) (lf 55531042086981)) (node (lf 991333) (lf 1130494775062216712) (lf 991333) (lf 991333))) (node (node (lf 1187975) (lf 864785690750451723) (lf 7969885243834116915238) (lf 1187975)) (node (lf 837764100167843978) (lf 774711501595705384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 1080987068085960800) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1103496267982045206) (lf 2023635) (lf 2023635))) (node (node (lf 1252047977422446610) (lf 963872583899070522) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 132504104607919) (lf 9150666016837537234984) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775721031) (lf 963875880487796800) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 1130514568956166192) (lf 3178761) (lf 3178761))) (node (node (lf 1302679) (lf 126450683035659) (lf 1302679) (lf 1302679)) (node (lf 11584834534455803985946) (lf 1035922479141126188) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087639) (lf 1080981565830021206) (lf 6376087639) (lf 6376087639)) (node (lf 3473723) (lf 6272568599774962565128) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3473791) (lf 7231862348601457147924) (lf 1368199)) (node (lf 1384489) (lf 8264979100320919928860) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 918836590779400250) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 1103503963624030216) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 100067638861876) (lf 7969876242132420296752) (lf 9731940489)) (node (lf 97318390292621) (lf 918834390816620584) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 864793390150582330) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 1130522264061280282) (lf 2007221) (lf 2007221))) (node (node (lf 1777815) (lf 105559156588555) (lf 1777815) (lf 1777815)) (node (lf 3959840803) (lf 963870387358842924) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571270) (lf 1035933474525855808) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 1130522266477199422) (lf 3227925) (lf 3227925))) (node (node (lf 1581213) (lf 1080987063388209163) (lf 1581213) (lf 1581213)) (node (lf 4362575901) (lf 1008906384169500724) (lf 4362575901) (lf 4362575901)) (node (lf 123710025212113) (lf 1080987063388209242) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293515) (lf 6494001586253917896712) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 8191237149027105013768) (lf 548899)) (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 860289795624386718) (lf 8486367063997741006900) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7449927751) (lf 9150666047623862812768) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 7969741122048971030554) (lf 42334217805837)) (node (lf 97318121824421) (lf 963856088875843612) (lf 97318121824421) (lf 97318121824421)) (node (lf 729097) (lf 963882482657837132) (lf 729097) (lf 729097)) (node (lf 62129856716849) (lf 1130525561656688652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 102266795671563) (lf 8191291225207982391364) (lf 12013723795)) (node (lf 7449468967) (lf 864783494143279144) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1008908577824047162) (lf 5839167571) (lf 5839167571)) (node (lf 958525) (lf 1130500274633703462) (lf 958525) (lf 958525))) (node (node (lf 711654513434574986) (lf 116554273030155) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 134152566751380) (lf 8486367059599694495788) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 1117004865827848268) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227943) (lf 1103500669249847366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3441003) (lf 7453160222693544607756) (lf 1597603)) (node (lf 99517145063587) (lf 6641602571436743295004) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 963869282344288308) (lf 13624729795) (lf 13624729795)) (node (lf 7584145509) (lf 138003608412254) (lf 7584145509) (lf 7584145509))) (node (node (lf 139271) (lf 1035920282332479528) (lf 8781415881189735350308) (lf 139271)) (node (lf 58827831861283) (lf 1116978477548732444) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 117659958804566) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1130534358286712852) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 12214919268) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672337) (lf 1116985074618417192) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 9150503900445091135552) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162371) (lf 1130511270018580522) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 1035945571099918422) (lf 10537312397) (lf 10537312397)) (node (lf 171528109326376) (lf 963864885371519020) (lf 171528109326376) (lf 171528109326376)) (node (lf 15101305045) (lf 1035944469373681748) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 1130525566756962392) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 7231979437793722482700) (lf 11074117765)) (node (lf 10847144907794660253702) (lf 9150395794262824747036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 954875284410613892) (lf 9150593965840568942644) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121098281) (lf 1130500272620437512) (lf 8121098281) (lf 8121098281))) (node (node (lf 1433739) (lf 94567328858156) (lf 8191327237512327004198) (lf 1433739)) (node (lf 26941055131661) (lf 9150359772062875484200) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 131953610063972) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 1130525562327777302) (lf 2056371) (lf 2056371))) (node (node (lf 12282159251) (lf 102263910252602) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 7527082324569524437036) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 105559827890240) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 1130522265537675312) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 7114276875) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 1035922479409578028) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 8855446079352376918102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 8191029983444245594120) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 756690508365234204) (lf 7453250299084138692628) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 7822284264148849655836) (lf 2751782949) (lf 2751782949)) (node (lf 4765294601) (lf 102266796015674) (lf 4765294601) (lf 4765294601)) (node (lf 7584211051) (lf 1130485979237498892) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187977) (lf 954862082686615563) (lf 7305793463174249873470) (lf 1187977)) (node (lf 130304007577741) (lf 100066833236008) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 918836585276473402) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 1130494776941264932) (lf 974951) (lf 974951))) (node (node (lf 14563844233) (lf 105562445217856) (lf 14563844233) (lf 14563844233)) (node (lf 12148170915) (lf 100067101720620) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1116998268758081600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 1130534361105285182) (lf 3277079) (lf 3277079))) (node (node (lf 15101075613) (lf 1117015862219309152) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 1080963978207559732) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 131948912345178) (lf 15101321425) (lf 15101321425)) (node (lf 3490125) (lf 7969741112153366380552) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8191246156226359771144) (lf 1204357)) (node (lf 15235113123) (lf 131950724382826) (lf 15235113123) (lf 15235113123)) (node (lf 1441187619047702576) (lf 918833286070501428) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 61029808136231) (lf 136347495776356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 810740300963545128) (lf 7969849208440028119066) (lf 112710479126669)) (node (lf 792726454291169416) (lf 85768618590236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 50032947060803) (lf 112162400714828) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507191877809) (lf 1103472078591655956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 105565331218496) (lf 8191327255104513048646) (lf 46732801122323)) (node (lf 12819243183) (lf 918826689671823400) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1080966172667314234) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 1130512369261789222) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 1035944471588290644) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 918828888695078956) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 963886875201421396) (lf 15101272277) (lf 15101272277)) (node (lf 3195179) (lf 1130534361642156102) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 7969687071156861091852) (lf 1409359877)) (node (lf 99517145063557) (lf 774704904525938716) (lf 99517145063557) (lf 99517145063557)) (node (lf 15235375299) (lf 8855401024664405458996) (lf 15235375299) (lf 15235375299)) (node (lf 8121098343) (lf 1103463281693196296) (lf 8121098343) (lf 8121098343))) (node (node (lf 385035) (lf 1116985075625295912) (lf 8191291207615796346916) (lf 385035)) (node (lf 90068884532267569981440010) (lf 1080949679992946716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 123157516910682) (lf 44535388872717) (lf 44535388872717)) (node (lf 13651122103079349665842) (lf 1130496975025029142) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 99516339626117) (lf 126456052146278) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494582086001678942224) (lf 1035920280117870632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 954868680830386240) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 1130522265135022122) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1117010364392734806) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 1035922479141044268) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832803997) (lf 8855473099850629562452) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 1103512765488545886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 7674728317161321299980) (lf 13221798021)) (node (lf 100617059377319) (lf 100066027929628) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924366468) (lf 1116991671688265780) (lf 116561924366468) (lf 116561924366468)) (node (lf 61030076604459) (lf 1130511267736879112) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 783713206245867654) (lf 94565113888779) (lf 8781505956480817807402) (lf 783713206245867654)) (node (lf 26941055082509) (lf 7822230227550390878248) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1117019163639873638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 1130496975293464602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429905047) (lf 102263641948218) (lf 14429905047) (lf 14429905047)) (node (lf 132503030800529) (lf 8264952087519248678956) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 1008911876358930496) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 1130534360165761072) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 136347495645195) (lf 14966841503) (lf 14966841503)) (node (lf 1126002723126591642) (lf 1116987273641803820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15034212510) (lf 1080981565830103126) (lf 15034212510) (lf 15034212510)) (node (lf 3547567) (lf 7305604282303086018568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 100066028216348) (lf 8191246162823429537812) (lf 1138699)) (node (lf 2751782921) (lf 864776897476165660) (lf 2751782921) (lf 2751782921)) (node (lf 729159) (lf 1116994974384062522) (lf 729159) (lf 729159)) (node (lf 7449960527) (lf 1130496974353940492) (lf 7449960527) (lf 7449960527))) (node (node (lf 1712273) (lf 98962086723595) (lf 7674737351848366751806) (lf 1712273)) (node (lf 1062946280693907596) (lf 1116992774421282856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 954865382295502906) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 1103489671851704356) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 1116998269764829248) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 7527109346167288709164) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 963882477154910284) (lf 5973401685) (lf 5973401685)) (node (lf 3277083) (lf 1130514570298343492) (lf 3277083) (lf 3277083))) (node (node (lf 15101075601) (lf 7114358795) (lf 15101075601) (lf 15101075601)) (node (lf 106115691405495) (lf 837768492777685044) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 1117019159478976602) (lf 15101272273) (lf 15101272273)) (node (lf 3424597) (lf 7453250292487068925960) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 7305766411889671651336) (lf 286725)) (node (lf 2886000675) (lf 136347495727111) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309487) (lf 9150422829054728552500) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 123152416669792) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155211) (lf 85770967482396) (lf 7969885235038023893014) (lf 1155211)) (node (lf 3288670245) (lf 954848888949997596) (lf 3288670245) (lf 3288670245)) (node (lf 5436383241) (lf 1008911881861857344) (lf 5436383241) (lf 5436383241)) (node (lf 131957436235950) (lf 1130512367516958732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812127763) (lf 98963160465419) (lf 8191291221909447508030) (lf 1812127763)) (node (lf 3288719399) (lf 8855274917277769089064) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 9150548933142830039098) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 1130517866685792292) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 112156897542155) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557187605) (lf 837764095804915756) (lf 3557187605) (lf 3557187605)) (node (lf 6510288981) (lf 1008918473428697164) (lf 6510288981) (lf 6510288981)) (node (lf 3473693) (lf 1103503967650562116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8191291192222633558024) (lf 1335431)) (node (lf 29140078370853) (lf 1117024658312331376) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 954862083089530932) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1117024657037197418) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 954855489039663144) (lf 8191264180520473935898) (lf 112711552966797)) (node (lf 96768365985928) (lf 8486511165991677591580) (lf 96768365985928) (lf 96768365985928)) (node (lf 99740291179273090748661770) (lf 116560447176788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124760752) (lf 1130507970007253012) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10537312403) (lf 117659958689803) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 963862685945610280) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1080966172667363386) (lf 14430134419) (lf 14430134419)) (node (lf 7986864191) (lf 1130525563401519142) (lf 7986864191) (lf 7986864191))) (node (node (lf 10478020865789331144716) (lf 1117009265149542484) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107986125593821334) (lf 954857685714108460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 116555346821204) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 1130534361910591562) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 7453232280287582666764) (lf 4630618117)) (node (lf 810740302977712260) (lf 7084360458003596869660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6778626117) (lf 98963160776756) (lf 6778626117) (lf 6778626117)) (node (lf 8121098341) (lf 1103472077786349576) (lf 8121098341) (lf 8121098341))) (node (node (lf 647215) (lf 837764092583575559) (lf 8191210143922015158310) (lf 647215)) (node (lf 837765199746654370) (lf 7895981175048344272936) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495239061920055308) (lf 136351656640602) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007219) (lf 1103490770423824406) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 136351656763512) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 9150620980841263448104) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002017000365523092) (lf 963875879414054976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3416479) (lf 1130511270421233712) (lf 3416479) (lf 3416479))) (node (node (lf 6375596055) (lf 6711623691) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 8486511174787770613804) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 1008923970718351446) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 8190984947447971807240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3383707) (lf 8781559983183671934988) (lf 581639)) (node (lf 6715398561535624495238) (lf 7822257242551085383708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 1116991671688314932) (lf 117661100425350) (lf 117661100425350)) (node (lf 1630361895557480490) (lf 1103496267042521096) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 8191291210914331230250) (lf 3288473609)) (node (lf 11068316684945203691532) (lf 9150395800859894513704) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6376005711) (lf 7896071256936496496698) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 1130512368456482842) (lf 958517) (lf 958517))) (node (node (lf 10134659209) (lf 1116994971498381370) (lf 10134659209) (lf 10134659209)) (node (lf 1466419) (lf 9150395803058917769260) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 105560230625344) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293455) (lf 1130514569895690302) (lf 3293455) (lf 3293455))) (node (node (lf 1843359) (lf 1035951068658057312) (lf 1843359) (lf 1843359)) (node (lf 4094124061) (lf 954863188640956468) (lf 4094124061) (lf 4094124061)) (node (lf 193520556818520) (lf 9150666042126304673878) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195211) (lf 7453223270889304653832) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 7453367386077380771848) (lf 286731)) (node (lf 11476967587) (lf 126450951569419) (lf 11476967587) (lf 11476967587)) (node (lf 864796144299327646) (lf 864790090541957172) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778560549) (lf 9150621011627589025888) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 85769020735499) (lf 8191093043734633545754) (lf 1155085)) (node (lf 401449) (lf 954848890023739420) (lf 401449) (lf 401449)) (node (lf 729169) (lf 1080969475899916352) (lf 729169) (lf 729169)) (node (lf 1974385) (lf 1103500665357533196) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1116991671687872523) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 4228243499) (lf 7896071247040891846696) (lf 4228243499) (lf 4228243499)) (node (lf 131955422757008) (lf 102261695660090) (lf 131955422757008) (lf 131955422757008)) (node (lf 136905708437720) (lf 1130534359360454692) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957989897410068490) (lf 1117004867103031372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93091568025196665124454420) (lf 864785692495446060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509781) (lf 1080976068271964236) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195173) (lf 1130514570432561222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3539301) (lf 7453151215494289850380) (lf 1597579)) (node (lf 55528894275589) (lf 7084306414808068325404) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 954862084163272756) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 138000118751274) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980976582794) (lf 92368037249064) (lf 7010528450110397169700) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 1035913683048103964) (lf 58827831877675) (lf 58827831877675)) (node (lf 13691871370) (lf 1117009268035223636) (lf 13691871370) (lf 13691871370)) (node (lf 958547) (lf 1130517865612050452) (lf 958547) (lf 958547))) (node (node (lf 117110136283283) (lf 123157517230176) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 92365688356904) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623812) (lf 918839883140268096) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 210014640652350) (lf 855777395541000234) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14832345243) (lf 1008923970718318603) (lf 14832345243) (lf 14832345243)) (node (lf 8120705077) (lf 8265105209906579554348) (lf 8120705077) (lf 8120705077)) (node (lf 1558297154224209946) (lf 1008922871877861460) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 1103512764549021776) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 8191120057635816423436) (lf 11074084997)) (node (lf 10846892702916925472774) (lf 810733701544968220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 117111747289283) (lf 8486511179185817124916) (lf 117111747289283) (lf 117111747289283)) (node (lf 8120999977) (lf 1103475376321282056) (lf 8120999977) (lf 8120999977))) (node (node (lf 1302673) (lf 918828887084204043) (lf 8191246172719034187814) (lf 1302673)) (node (lf 837765199679471754) (lf 8486276985408123666472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1117015865104990304) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1130517865746268182) (lf 2023603) (lf 2023603))) (node (node (lf 1252047976952643590) (lf 963872580610506763) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 106114751766697) (lf 819754099771080748) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775720983) (lf 8855401031261475225664) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 1103496269726875696) (lf 3211529) (lf 3211529))) (node (node (lf 1564831) (lf 126453166162010) (lf 1564831) (lf 1564831)) (node (lf 11584825526706189451290) (lf 94565114347564) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 1117010363385856086) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 7231799291609604079624) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3506559) (lf 7305649324896429572116) (lf 1630343)) (node (lf 26940786663461) (lf 837755299309240348) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436399685) (lf 963872587053187130) (lf 5436399685) (lf 5436399685)) (node (lf 131957301805228) (lf 1130525561388253192) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1187981) (lf 837768495797583924) (lf 8191291214212866113584) (lf 1187981)) (node (lf 130304007577771) (lf 954863187835650088) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 8855301948771138011194) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 999883787524096026) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 1008911876090232843) (lf 14563860617) (lf 14563860617)) (node (lf 3959840787) (lf 100067101589548) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 8855473088855513284672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 999903578733396030) (lf 3162391) (lf 3162391))) (node (node (lf 1843357) (lf 1117015860944044039) (lf 1843357) (lf 1843357)) (node (lf 4094074925) (lf 100067638542388) (lf 4094074925) (lf 4094074925)) (node (lf 15101321437) (lf 1117015860944044122) (lf 15101321437) (lf 15101321437)) (node (lf 3375437) (lf 7231871349203642138632) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7453376393276635529224) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 864790091615698996) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1080990361923141732) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 774711497837576199) (lf 7453250302382673575962) (lf 80999653353768227677749252)) (node (lf 92919941079177) (lf 963856089278496796) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 112162400583756) (lf 1663051) (lf 1663051)) (node (lf 7583965233) (lf 1130534357749841932) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013756563) (lf 102266796335162) (lf 8191327254005001420868) (lf 12013756563)) (node (lf 7449600047) (lf 864783494545932328) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 9150593969139103825978) (lf 6107603027) (lf 6107603027)) (node (lf 25502318652) (lf 1130507971215212582) (lf 25502318652) (lf 25502318652))) (node (node (lf 837756402579759242) (lf 1008922873824018516) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1098977826827436180) (lf 864785693569187884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272279) (lf 9150666036628746534988) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 1130522267014070342) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 6272586616372495335436) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 6862963500321660567580) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 8265105214304626065460) (lf 14161600707) (lf 14161600707)) (node (lf 8121016421) (lf 138004682154094) (lf 8121016421) (lf 8121016421))) (node (node (lf 253969) (lf 92368037298216) (lf 7453277329477995986980) (lf 253969)) (node (lf 90067113590792198824411146) (lf 1035913683316555804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1035945574254035030) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 1130488178931875862) (lf 811091) (lf 811091))) (node (node (lf 12147925125) (lf 12214632459) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446953) (lf 1008898682219397160) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 7896161332227578953792) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 1130512369530224682) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 1035945568885194763) (lf 14832345229) (lf 14832345229)) (node (lf 171531867521064) (lf 9150548925446248644652) (lf 171531867521064) (lf 171531867521064)) (node (lf 15101305037) (lf 116555346903124) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 1103512765085892696) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 7453340366678639755276) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 837769596718497820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163408068740) (lf 1035926877187637300) (lf 112163408068740) (lf 112163408068740)) (node (lf 925737) (lf 1103486371437723656) (lf 925737) (lf 925737))) (node (node (lf 1302663) (lf 94564711235595) (lf 7231979454286396899370) (lf 1302663)) (node (lf 33538124898341) (lf 819754099502645288) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 136351656640612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 1130534358420930582) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 102263641899066) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833297) (lf 7822230229749414133804) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 105560230543424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 999895882152001584) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 9329000538) (lf 14966579355) (lf 14966579355)) (node (lf 1126004372998078634) (lf 8855473077860397006892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025162911) (lf 9150593984532266614870) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309887) (lf 6125012661583527231496) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11342520453) (lf 774704907143184412) (lf 8191210134026410508308) (lf 11342520453)) (node (lf 3288670247) (lf 864776896402423836) (lf 3288670247) (lf 3288670247)) (node (lf 5973352519) (lf 1035930181091246138) (lf 5973352519) (lf 5973352519)) (node (lf 7584211047) (lf 1130488178260787212) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456905) (lf 963869285364187188) (lf 7453367415764194721854) (lf 11879456905)) (node (lf 130303739076749) (lf 1035927981128466472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8486421110491804434490) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 1130496975964553252) (lf 974935) (lf 974935))) (node (node (lf 1777801) (lf 1035933476472012864) (lf 1777801) (lf 1777801)) (node (lf 12148170899) (lf 1080963977670688812) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 9150666030031676768320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 1103490773510832196) (lf 3293463) (lf 3293463))) (node (node (lf 1581201) (lf 126452897726564) (lf 1581201) (lf 1581201)) (node (lf 4362592315) (lf 1116992775226589236) (lf 4362592315) (lf 4362592315)) (node (lf 123709890961617) (lf 136347495727194) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178833) (lf 8191102041038283653128) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 8781541966586139164680) (lf 1335429)) (node (lf 8338730055520019054755) (lf 136347495776267) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575601) (lf 8265060178308352278580) (lf 12953575601) (lf 12953575601)) (node (lf 131407143526567) (lf 1117024657037197412) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 100066833522728) (lf 8191210137324945391642) (lf 112711552868493)) (node (lf 96768366002340) (lf 85769021243420) (lf 96768366002340) (lf 96768366002340)) (node (lf 58829979623499) (lf 1117004869988712524) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057660081) (lf 1130494775867523092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190509573) (lf 112162400985164) (lf 7969930299621600002122) (lf 46731190509573)) (node (lf 16040468655) (lf 9150503887250951602216) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1116994970223149114) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 1130514568285077542) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 8486421102795223040044) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 963886875604074580) (lf 16711885013) (lf 16711885013)) (node (lf 3244331) (lf 1130517869235929162) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8191048000041778364428) (lf 2483101701)) (node (lf 99517413499013) (lf 774704904928591900) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 9150548929844295155764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925799) (lf 1130484879457419272) (lf 925799) (lf 925799))) (node (node (lf 647179) (lf 1116985074618007563) (lf 8191327236412815376420) (lf 647179)) (node (lf 102816082665643) (lf 1116978477548781596) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 12214632538) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023669) (lf 1103478675795738646) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 12214919274) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 92366091092008) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330671253) (lf 8486457142587358347328) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1130525563669954602) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1117010363385823243) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 94565114265644) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832738461) (lf 9150621005030519259220) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 1130534363252768862) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 8191237151226128269324) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 100066027978780) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1035926877456089140) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 1103490769484300296) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 94567328989228) (lf 8191246174918057443370) (lf 1187857)) (node (lf 33538124849165) (lf 810740297943646248) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 131953610063978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1130500273828397082) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 102261695397899) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607889) (lf 810742497637990444) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881991) (lf 1008911876761583680) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 1103489673596534846) (lf 3162383) (lf 3162383))) (node (node (lf 1302685) (lf 136348770959450) (lf 1302685) (lf 1302685)) (node (lf 9224227823600260169882) (lf 9150666019036560490540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269340830) (lf 1117010363385938006) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211591) (lf 7453178234893030866952) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 100066027339787) (lf 7674755343157132083220) (lf 106507)) (node (lf 335911) (lf 8855301932278463594524) (lf 335911) (lf 335911)) (node (lf 5973270537) (lf 918839889314283584) (lf 5973270537) (lf 5973270537)) (node (lf 7449960495) (lf 1130500272888872972) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027202705) (lf 98962757812235) (lf 7969885257028256448574) (lf 14027202705)) (node (lf 1062944631225090188) (lf 837761895707918376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7584096337) (lf 954865382698156090) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 1103490771363348516) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029725442067) (lf 1116998270033264704) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550824099) (lf 7896044227642150830124) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 963882477557563468) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 1103496271069052996) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880251736208) (lf 9329000548) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 106115691405487) (lf 8264979113515059462196) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764496) (lf 131948912394330) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473749) (lf 8191120055436793167880) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 7674701293364533772296) (lf 286727)) (node (lf 3422904355) (lf 136348502524004) (lf 3422904355) (lf 3422904355)) (node (lf 105015911309471) (lf 7527136372163099492404) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 1080987063388242016) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 85771235917852) (lf 8191246163922941165590) (lf 1269899)) (node (lf 335909) (lf 8265096193911231774748) (lf 335909) (lf 335909)) (node (lf 729157) (lf 105565330899008) (lf 729157) (lf 729157)) (node (lf 16108085422) (lf 1130514566540247052) (lf 16108085422) (lf 16108085422))) (node (node (lf 3422773267) (lf 1080962874132037643) (lf 8191327250706466537534) (lf 3422773267)) (node (lf 4228259887) (lf 9150422822457658785832) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1008908577555562554) (lf 132506252353681) (lf 132506252353681)) (node (lf 991321) (lf 1103500666968145956) (lf 991321) (lf 991321))) (node (node (lf 85232590831888008332066826) (lf 1035940071326973963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074901) (lf 9150422824656682041388) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769429) (lf 1008918473831350348) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 1130525565414785092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3424613) (lf 8191327221019652587528) (lf 1597575)) (node (lf 55528357437477) (lf 6346436651858344083484) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570650179) (lf 8265096207105371308084) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720846534) (lf 137998105485324) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 6346382602072256233604) (lf 963862688562855976) (lf 8191327230915257237530) (lf 6346382602072256233604)) (node (lf 1400875) (lf 1008892085552283676) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1035944474742407252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506990543024) (lf 1103489670777962516) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12147925139) (lf 117659959124054) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 8486466136592473571368) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 1116994970223198266) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986733119) (lf 1130534359494672422) (lf 7986733119) (lf 7986733119))) (node (node (lf 1279055281468375052) (lf 117656804606038) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1107989974220062870) (lf 954857686116761644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033349713947) (lf 1080980466318393428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440941) (lf 1103500669920936016) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 7010528436916257636364) (lf 2483200005)) (node (lf 810742502000967812) (lf 7822230220953321111580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6778691653) (lf 1080962874132348980) (lf 6778691653) (lf 6778691653)) (node (lf 925797) (lf 1130493675550572552) (lf 925797) (lf 925797))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 7969876236634862157862) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 774711500924616744) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 123157516943456) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 1130512368188047382) (lf 2056439) (lf 2056439))) (node (node (lf 1252017190627065862) (lf 136351656640523) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106114751783081) (lf 1080956277062713384) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002018649834291348) (lf 8265105220901695832128) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3482023) (lf 1103490772168654896) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 9328951386) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051498) (lf 1008900881645305900) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 117654455795798) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 5534689829625983565832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3408255) (lf 8191327223218675843084) (lf 1122439)) (node (lf 8486285992611741450374) (lf 7896044218846057807900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457193447558) (lf 9150666023434607001652) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177933) (lf 1130517864806744072) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 100067638829108) (lf 8191327239711350259754) (lf 5435957257)) (node (lf 11068316686594672459788) (lf 837769597523804200) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449747535) (lf 864793389076840506) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 1130514567479771162) (lf 2040053) (lf 2040053))) (node (node (lf 14563860629) (lf 963875882433953856) (lf 14563860629) (lf 14563860629)) (node (lf 3959857203) (lf 837769597792239660) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1080969471202197568) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 1130517868430622782) (lf 3178773) (lf 3178773))) (node (node (lf 15101075615) (lf 1035951066443415563) (lf 15101075615) (lf 15101075615)) (node (lf 4362575925) (lf 963870387895713844) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 123152013983834) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244363) (lf 8191093033839028895752) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 7674728314962298044424) (lf 286739)) (node (lf 12013838499) (lf 1080990361923141643) (lf 12013838499) (lf 12013838499)) (node (lf 864796144299262110) (lf 8265006135112823734324) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604253569890156580) (lf 1080987063388291168) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 24740152582149) (lf 1116978478555529244) (lf 7010510430214329516058) (lf 24740152582149)) (node (lf 3288670217) (lf 8855392004271011168284) (lf 3288670217) (lf 3288670217)) (node (lf 5973352457) (lf 1116998272918945856) (lf 5973352457) (lf 5973352457)) (node (lf 7584211025) (lf 1130522263121756172) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 7674755369545411149892) (lf 14161191059)) (node (lf 7449468971) (lf 864783493472190504) (lf 7449468971) (lf 7449468971)) (node (lf 131956429430928) (lf 1080966172667232314) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712106200) (lf 1130496976098770982) (lf 16712106200) (lf 16712106200))) (node (node (lf 102815008792731) (lf 963886877550231636) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 8265006130714777223212) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 1117004865827799116) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 1103496271203270726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7674512144379207122956) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 756690506016423964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 8855392017465150701620) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 138000521404464) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046286980775231620) (lf 92365687947275) (lf 7453250307880231714852) (lf 7527046286980775231620)) (node (lf 32438747488291) (lf 85769021325340) (lf 32438747488291) (lf 32438747488291)) (node (lf 112163810721930) (lf 117659958722646) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1103500665894404116) (lf 974947) (lf 974947))) (node (node (lf 10537312389) (lf 123157516910603) (lf 10537312389) (lf 10537312389)) (node (lf 62125695672361) (lf 1035920280117788712) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 918839883811356736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 210014640521278) (lf 1130507971483648042) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86322065875085) (lf 117656804687958) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120606761) (lf 963864884968865836) (lf 8120606761) (lf 8120606761)) (node (lf 1558295504352788506) (lf 8855446078252865290324) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 1130534362313244752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 8781415867995595816972) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 810733701947621404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 1008905279691817012) (lf 117111747289221) (lf 117111747289221)) (node (lf 827433) (lf 1130496974085505032) (lf 827433) (lf 827433))) (node (node (lf 1433745) (lf 94564040146951) (lf 8781559997477323096102) (lf 1433745)) (node (lf 1417261) (lf 774711501998358568) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 126456051843172) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 1103500666028621846) (lf 2056419) (lf 2056419))) (node (node (lf 1252047977422446598) (lf 102263641817146) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 132503030833321) (lf 6862999537914772619308) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 9150548936441364922432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1130517867491098672) (lf 3227913) (lf 3227913))) (node (node (lf 1826975) (lf 7114276871) (lf 1826975) (lf 1826975)) (node (lf 105015911276715) (lf 1080958476085919788) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087583) (lf 1008923970986836054) (lf 6376087583) (lf 6376087583)) (node (lf 3522875) (lf 7453160220494521352200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3539327) (lf 8191093040436098662420) (lf 1122313)) (node (lf 2751782949) (lf 837755299711893532) (lf 2751782949) (lf 2751782949)) (node (lf 5973270597) (lf 102266795933754) (lf 5973270597) (lf 5973270597)) (node (lf 1957999) (lf 1103512759717183496) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 864790088797028363) (lf 8191327243009885143088) (lf 11879456909)) (node (lf 95119232770189) (lf 963870387090407464) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150449853951027707962) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 1130525562596212762) (lf 991351) (lf 991351))) (node (node (lf 1220745) (lf 105562176782400) (lf 1220745) (lf 1220745)) (node (lf 12282405043) (lf 1008906383632629804) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 9150620994035402981440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 1130525565012131902) (lf 3211543) (lf 3211543))) (node (node (lf 12953297041) (lf 1117015861950873696) (lf 12953297041) (lf 12953297041)) (node (lf 4094074909) (lf 1035927981933772852) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 126450683117658) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440973) (lf 7305658325498614562824) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7674737322161552801800) (lf 1106053)) (node (lf 15235080355) (lf 131948912394247) (lf 15235080355) (lf 15235080355)) (node (lf 4362592317) (lf 8855301945472603127860) (lf 4362592317) (lf 4362592317)) (node (lf 6912794663) (lf 1117019159478976612) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000833945388945089052676) (lf 774711497837576203) (lf 8191120065332397817882) (lf 81000833945388945089052676)) (node (lf 97318121824393) (lf 9150548916650155622428) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 1008918478931624012) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792661942320) (lf 1130485979774369812) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7748434236364146507923) (lf 105565331185728) (lf 8781560015069509140550) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 9150449844055423057960) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 1035930175722520634) (lf 5704933443) (lf 5704933443)) (node (lf 2056429) (lf 1103489671985922086) (lf 2056429) (lf 2056429))) (node (node (lf 837755303000948874) (lf 116554944118795) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 134152566636692) (lf 8855301941074556616748) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885015) (lf 963886874530332756) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 1103503967784779846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3506539) (lf 7010456379322219577356) (lf 1089541)) (node (lf 99517413531813) (lf 7084324429206577840156) (lf 99517413531813) (lf 99517413531813)) (node (lf 15235342531) (lf 963869283015376948) (lf 15235342531) (lf 15235342531)) (node (lf 843877) (lf 1103458883646619656) (lf 843877) (lf 843877))) (node (node (lf 385041) (lf 92368305733672) (lf 7231979450987862016036) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8855473069064303984668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 117659958853718) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1130493676490096662) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 12214952036) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446929) (lf 1008898682622050344) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785941) (lf 954868680159297600) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195139) (lf 1130514568553513002) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 117656804737110) (lf 121506572181645) (lf 121506572181645)) (node (lf 1405189058732654632) (lf 1008900880974168108) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101304989) (lf 1080980466318475348) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 1130534362850115672) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 8191210129628363997196) (lf 11074183301)) (node (lf 100616656707747) (lf 963870386285101084) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561454579844) (lf 98963160858676) (lf 116561454579844) (lf 116561454579844)) (node (lf 991273) (lf 1130507969201946632) (lf 991273) (lf 991273))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 7453340383171314171946) (lf 1433735)) (node (lf 24741897609229) (lf 7084360464600666636328) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 126456051875942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 1130493676758532122) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 102263910334522) (lf 12282224791) (lf 12282224791)) (node (lf 106114751733905) (lf 7896017206044386557996) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038939215151126) (lf 1080969471202115648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 1103503966308384816) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 131948912263179) (lf 12819095703) (lf 12819095703)) (node (lf 1126004372998078618) (lf 9150620983040286703660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034212566) (lf 1035945568885309526) (lf 15034212566) (lf 15034212566)) (node (lf 3440961) (lf 6272586614173472079880) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342585993) (lf 810733703893778460) (lf 7453367392674450538516) (lf 11342585993)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 663623) (lf 102266796064826) (lf 663623) (lf 663623)) (node (lf 7584211023) (lf 1130493675819008012) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 963869282075574283) (lf 7674728344649111994430) (lf 14026940553)) (node (lf 792728653582860428) (lf 100066833285160) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223437) (lf 918836585679126586) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 1130500274499485732) (lf 7986798679) (lf 7986798679))) (node (node (lf 118757323341960) (lf 1035933474257109003) (lf 118757323341960) (lf 118757323341960)) (node (lf 12550856883) (lf 1116992774689718316) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1130512371275055172) (lf 3195163) (lf 3195163))) (node (node (lf 1843345) (lf 126450683117579) (lf 1843345) (lf 1843345)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 15101305049) (lf 126450951569498) (lf 15101305049) (lf 15101305049)) (node (lf 3375445) (lf 8781397851398063046664) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7674755336560062316552) (lf 1597573)) (node (lf 1351717) (lf 136348770959466) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 918833286741590068) (lf 12953567408) (lf 12953567408)) (node (lf 127008828350631) (lf 1080990361923174502) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 100066832744459) (lf 7969876230037792391194) (lf 95118293049477)) (node (lf 792726454291169416) (lf 1080949679992815644) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829979639883) (lf 963886880704348244) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990160) (lf 1130496974890811412) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801187861) (lf 116560447463508) (lf 8191327260602071187536) (lf 46732801187861)) (node (lf 11745452199) (lf 954855486690852904) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1035930175990972474) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 1130517866820010022) (lf 1941725) (lf 1941725))) (node (node (lf 33537051025429) (lf 116555346771979) (lf 33537051025429) (lf 33537051025429)) (node (lf 855784546461073558) (lf 918828889097732140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 8855401042256591503444) (lf 16711950553) (lf 16711950553)) (node (lf 3260715) (lf 1130522267282505802) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 8781343810401557757964) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 9150359765465805717532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1008905279020679220) (lf 1613893) (lf 1613893)) (node (lf 991335) (lf 1103464381204840456) (lf 991335) (lf 991335))) (node (node (lf 253959) (lf 1116985075893731368) (lf 7305676356389798494246) (lf 253959)) (node (lf 102815948431523) (lf 9150666010240467468316) (lf 102815948431523) (lf 102815948431523)) (node (lf 12248998395249496195084) (lf 126456051843162) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056437) (lf 1130500273559961622) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 12214952042) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491159056) (lf 1080956277062664232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406084) (lf 954868681233039424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 1130534359763107882) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 1117010364661170262) (lf 4228112411) (lf 4228112411)) (node (lf 33539064422427) (lf 1080958476085837868) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927826794610844) (lf 1080980466318524500) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211577) (lf 5534653800828964536328) (lf 3211577) (lf 3211577)))) (node (node (node (lf 73735) (lf 3506557) (lf 7453376395475658784780) (lf 73735)) (node (lf 127005875314855) (lf 1080963976596946972) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912925767) (lf 8855473082258443518004) (lf 6912925767) (lf 6912925767)) (node (lf 1630363545429098570) (lf 1130512367248523272) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 8781541985277836836906) (lf 1140957193)) (node (lf 90671650296583557193433100) (lf 8264952085320225423400) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 136351656640618) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991349) (lf 1130507970409906202) (lf 991349) (lf 991349))) (node (node (lf 118209782210711) (lf 102263910383674) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 8486313016404165951532) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610110881943) (lf 8855446067257749012544) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 1130511271360757822) (lf 3211535) (lf 3211535))) (node (node (lf 12953313437) (lf 123154362826848) (lf 12953313437) (lf 12953313437)) (node (lf 4362575931) (lf 837769598329110580) (lf 4362575931) (lf 4362575931)) (node (lf 14967029918) (lf 9150621006130030886998) (lf 14967029918) (lf 14967029918)) (node (lf 3227975) (lf 7969687068957837836296) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 100066028249116) (lf 7231862349700968775702) (lf 221195)) (node (lf 2751782921) (lf 9150449837458353291292) (lf 2751782921) (lf 2751782921)) (node (lf 581641) (lf 954868686333313088) (lf 581641) (lf 581641)) (node (lf 110620845065368920025317422) (lf 1130507969470382092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 98965375451188) (lf 8191246185913173721150) (lf 1204243)) (node (lf 1062946280693858444) (lf 837761896379007016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 9150539925943575281722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 1130512369127571492) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 112156226453515) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 837764094731173932) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 9150548943038434689100) (lf 6510288983) (lf 6510288983)) (node (lf 3375389) (lf 1130517868833275972) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 131950455947364) (lf 1335331) (lf 1335331)) (node (lf 106115691405471) (lf 837768493448773684) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 136347495776346) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 7453277314084833198088) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 7969849198544423469064) (lf 548871)) (node (lf 6644129827) (lf 136347495727115) (lf 6644129827) (lf 6644129827)) (node (lf 7084410014100092207262) (lf 7822284277342989189172) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 1117015860944076896) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 1035913685262712860) (lf 8191327228716233981974) (lf 1400971)) (node (lf 2751766537) (lf 954848889621086236) (lf 2751766537) (lf 2751766537)) (node (lf 5973254153) (lf 1035933479626129472) (lf 5973254153) (lf 5973254153)) (node (lf 131957436235950) (lf 1103496267310956556) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5570256915) (lf 1116991671687872519) (lf 8781650082664010203198) (lf 5570256915)) (node (lf 7449485359) (lf 7527136365566029725736) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430988) (lf 102261293006906) (lf 131956429430988) (lf 131956429430988)) (node (lf 136905708437720) (lf 1103503965503078436) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957989897477251082) (lf 112157300195339) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3557072917) (lf 7527136367765052981292) (lf 3557072917) (lf 3557072917)) (node (lf 8120901717) (lf 9150593979034708475980) (lf 8120901717) (lf 8120901717)) (node (lf 3522845) (lf 1103512763743715396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3457381) (lf 8781650052977196253192) (lf 1204363)) (node (lf 55528894308389) (lf 6641584557038233780252) (lf 55528894308389) (lf 55528894308389)) (node (lf 6644392003) (lf 954862083760619572) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846502) (lf 137999045009434) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7526974222789667537028) (lf 92368037167144) (lf 8781650062872800903194) (lf 7526974222789667537028)) (node (lf 32438747504683) (lf 8855446047466539712540) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 116560447225940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974965) (lf 1130514567077117972) (lf 974965) (lf 974965))) (node (node (lf 14295408787) (lf 12214550539) (lf 14295408787) (lf 14295408787)) (node (lf 16040583343) (lf 963862686348263464) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9150666026733141884986) (lf 1744981) (lf 1744981)) (node (lf 7449862207) (lf 1103478677137915946) (lf 7449862207) (lf 7449862207))) (node (node (lf 10537361557) (lf 117653784674315) (lf 10537361557) (lf 10537361557)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1117009263874228308) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457325) (lf 1130522267685158992) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 7305676342096147333132) (lf 9463472261)) (node (lf 810742502202318980) (lf 810733700873879580) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5704818693) (lf 1116991671688183860) (lf 5704818693) (lf 5704818693)) (node (lf 7584129065) (lf 1103473177297993736) (lf 7584129065) (lf 7584129065))) (node (node (lf 1187979) (lf 864785690750451719) (lf 7453376409769309945894) (lf 1187979)) (node (lf 837765199746654346) (lf 8264916056523206393896) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301387) (lf 123157516992608) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 136351656796280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849705) (lf 1116985074618548264) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 963875880085143616) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 1130512369932877872) (lf 3383707) (lf 3383707))) (node (node (lf 1302683) (lf 126452897726554) (lf 1302683) (lf 1302683)) (node (lf 11584834534455804051482) (lf 9150593961442522431532) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338079) (lf 117654858448982) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 5682272789415183171592) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3441023) (lf 7969687075554907602964) (lf 1237127)) (node (lf 8486322024707295297670) (lf 837755298638151708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126458200121478) (lf 864793395250855994) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177901) (lf 1103500665089097736) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 100067638149131) (lf 7231979457584931782704) (lf 5436219409)) (node (lf 97318390292645) (lf 864791195288076328) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8265006138411358617658) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 1130517866014703642) (lf 2007253) (lf 2007253))) (node (node (lf 1237129) (lf 963875879145439243) (lf 1237129) (lf 1237129)) (node (lf 3557187603) (lf 864791195556511788) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 1116998268758032448) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 1103500668712976446) (lf 3195157) (lf 3195157))) (node (node (lf 1286289) (lf 123152416636939) (lf 1286289) (lf 1286289)) (node (lf 4362575917) (lf 100067638460468) (lf 4362575917) (lf 4362575917)) (node (lf 193520556769360) (lf 123152416637018) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260747) (lf 6272640657369000624136) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 7969876220142187741192) (lf 548883)) (node (lf 15235063971) (lf 1117019160485757030) (lf 15235063971) (lf 15235063971)) (node (lf 864796144030826654) (lf 864790091213045812) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 1117015860944126048) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 1116978477548142603) (lf 7453232287984164061210) (lf 42334217707533)) (node (lf 335881) (lf 9150539909450900865052) (lf 335881) (lf 335881)) (node (lf 663561) (lf 954875283403079756) (lf 663561) (lf 663561)) (node (lf 7584210993) (lf 1103503963892465676) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403111059) (lf 102266795671559) (lf 7969930296323065118788) (lf 10403111059)) (node (lf 4228243495) (lf 8265006128515753967656) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1116994970223067194) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 1103478676869480486) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 963886874261880843) (lf 102814874558611) (lf 102814874558611)) (node (lf 134152566751396) (lf 864785693166534700) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 9150621000632472748108) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 1130517868967493702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3391851) (lf 6272568601973985820684) (lf 1597587)) (node (lf 95119098552483) (lf 9150341751067296202780) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235326147) (lf 9150539922645040398388) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 138001460928574) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139275) (lf 92368305684520) (lf 8191120070829955956772) (lf 139275)) (node (lf 58827831894059) (lf 1080949679992897564) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624688778) (lf 1008923976489762902) (lf 13624688778) (lf 13624688778)) (node (lf 974931) (lf 1130525562193559572) (lf 974931) (lf 974931))) (node (node (lf 12147990677) (lf 123157517262944) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446957) (lf 92366091010088) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 918839884214009920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014103650366) (lf 1103489672254357546) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572230797) (lf 117657073123414) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705065) (lf 8486466138791496826924) (lf 8120705065) (lf 8120705065)) (node (lf 12765570287405265141786) (lf 9150593983432754987092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211569) (lf 1103503968992739416) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7453277316283856453644) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 8855247889082935050268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 116561924366530) (lf 8855446060660679245876) (lf 116561924366530) (lf 116561924366530)) (node (lf 991345) (lf 1103478674856214536) (lf 991345) (lf 991345))) (node (node (lf 1302667) (lf 94567060422700) (lf 8191291208715307974694) (lf 1302667)) (node (lf 26941055131685) (lf 8855211866882985787432) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 12214681700) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 1130522263792844822) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 102260621656075) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751766673) (lf 7084360466799689891884) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1008911876090445888) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 1103500667773452336) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 9060565082) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276699) (lf 1116987273641754668) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054815) (lf 1008923971389489238) (lf 6376054815) (lf 6376054815)) (node (lf 3211583) (lf 7969669054559328321544) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2751602697) (lf 126452897726475) (lf 8191102047635353419796) (lf 2751602697)) (node (lf 22542605918217) (lf 9150422815860589019164) (lf 22542605918217) (lf 22542605918217)) (node (lf 581701) (lf 1008908583326974010) (lf 581701) (lf 581701)) (node (lf 62129856929895) (lf 1130534357481406472) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 918833285130780683) (lf 8781650074967428808752) (lf 14026940557)) (node (lf 97318390243469) (lf 1008906383364194344) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 918836584605384762) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 1130534358689366042) (lf 8121147479) (lf 8121147479))) (node (node (lf 1777813) (lf 105559827677195) (lf 1777813) (lf 1777813)) (node (lf 12550840499) (lf 100067101671468) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 1080969471202246720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 1103512763341062206) (lf 3227927) (lf 3227927))) (node (node (lf 15100780689) (lf 1117015860944044043) (lf 15100780689) (lf 15100780689)) (node (lf 4094009373) (lf 100067638591540) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 7114358874) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 7453232278088559411208) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7969885227341442498568) (lf 1138821)) (node (lf 12013887651) (lf 131948912394251) (lf 12013887651) (lf 12013887651)) (node (lf 4362592305) (lf 9150449850652492824628) (lf 4362592305) (lf 4362592305)) (node (lf 56631493189671) (lf 131948912394340) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 774711504212951080) (lf 7305766421785276301338) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 1008892084881145884) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829174317131) (lf 112162400665676) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192107185) (lf 1130488178797658132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 105565330604043) (lf 7969930297422576746566) (lf 1220629)) (node (lf 11879702695) (lf 7822338313941447966760) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 102261695742010) (lf 5704933395) (lf 5704933395)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413))) (node (node (lf 837756402512576650) (lf 116557561495636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642841255) (lf 9150449846254446313516) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 8265105231896812109908) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 1130525565549002822) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3539307) (lf 7453178237092054122508) (lf 872488965)) (node (lf 95119098552453) (lf 774704903854850076) (lf 95119098552453) (lf 95119098552453)) (node (lf 14161633475) (lf 963869283418030132) (lf 14161633475) (lf 14161633475)) (node (lf 6913040425) (lf 1130480481410842632) (lf 6913040425) (lf 6913040425))) (node (node (lf 253963) (lf 1080956278874701864) (lf 8191210142822503530532) (lf 253963)) (node (lf 90068884532267570048622602) (lf 9150620974244193681436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1117010367546851414) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1130494776001740822) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 126456052113510) (lf 14295670933) (lf 14295670933)) (node (lf 91880723694654925561987088) (lf 9150593959243499175976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 1130517867088445482) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1080981567642140758) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1531963) (lf 94564711612460) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1117009263874310228) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 1071978764957499486) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 7453367388276404027404) (lf 13221666949)) (node (lf 127004935774371) (lf 100066027847708) (lf 127004935774371) (lf 127004935774371)) (node (lf 954875284410613892) (lf 1080962874132430900) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076801099) (lf 1103489669972656136) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 7969849217236121141290) (lf 1433759)) (node (lf 33538124898317) (lf 7527082322370501181480) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 1080990366620844134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 1130494776270176282) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 102261695397895) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 810742496966901804) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215052822) (lf 1116998268757950528) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 1130525564072607792) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 136348502523994) (lf 14966579351) (lf 14966579351)) (node (lf 1126004372998013082) (lf 1080958476085968940) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340830) (lf 117654858530902) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522881) (lf 7231817306008113594376) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756683911430455428) (lf 810733698323546123) (lf 7674728321559367811092) (lf 756683911430455428)) (node (lf 3288670247) (lf 864776897073512476) (lf 3288670247) (lf 3288670247)) (node (lf 5436399625) (lf 1080966177365033018) (lf 5436399625) (lf 5436399625)) (node (lf 7449960551) (lf 1130494775330652172) (lf 7449960551) (lf 7449960551))) (node (node (lf 1450129) (lf 98965106933812) (lf 7969876249829001691198) (lf 1450129)) (node (lf 1062946280693907620) (lf 1080963977402253352) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583965261) (lf 9150503897146556252218) (lf 7583965261) (lf 7583965261)) (node (lf 16712130791) (lf 1130507971080994852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 105560230330379) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 7084387488397454164012) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 1103492972534120516) (lf 3244315) (lf 3244315))) (node (node (lf 1843393) (lf 126453166162020) (lf 1843393) (lf 1843393)) (node (lf 11732417495893935505438) (lf 7822257255745224917044) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305041) (lf 1080990361923141722) (lf 15101305041) (lf 15101305041)) (node (lf 3391829) (lf 7305676339897124077576) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8191264170624869285896) (lf 1138823)) (node (lf 55528357404707) (lf 1117024658043895920) (lf 55528357404707) (lf 55528357404707)) (node (lf 1597507) (lf 918833287144243252) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 1117019159479009382) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 100066833555496) (lf 7674755346455666966554) (lf 112710479093893)) (node (lf 92919873962120) (lf 1116978477548650524) (lf 92919873962120) (lf 92919873962120)) (node (lf 58829979607107) (lf 116560447094868) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124990128) (lf 1103478675661520916) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182836931262867980292) (lf 116560447496276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 954855487093506088) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 8855473085556978401338) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968348) (lf 1103500667102363686) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1279055281468424212) (lf 1117009264881107028) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1107989974220161190) (lf 9150503889449974857772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 9150548947436481200212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309867) (lf 999910175803162698) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 7453223273088327909388) (lf 1409392645)) (node (lf 810742502202319010) (lf 819754098697338908) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5704818755) (lf 98962758123572) (lf 5704818755) (lf 5704818755)) (node (lf 8121016361) (lf 1130485978969063432) (lf 8121016361) (lf 8121016361))) (node (node (lf 385055) (lf 100067101212683) (lf 8781415882289246978086) (lf 385055)) (node (lf 102816082649251) (lf 6862963506918730334248) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104460) (lf 12214681690) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007267) (lf 1130507970141470742) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 131953610252400) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524526761) (lf 1116985074618499112) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834406036) (lf 8855392024062220468288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 1130507971886301232) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 123151745499147) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 1116987273641672748) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1117009263874359380) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 5682227753418909384712) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3539325) (lf 7674755338759085572108) (lf 188423)) (node (lf 127005875298467) (lf 1116992773615976476) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 9150620987438333214772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1103492968507588616) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 7969903260431649685546) (lf 3288473613)) (node (lf 11068316686594672508964) (lf 810740298614734888) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465227) (lf 1117024661198012528) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 1103489671180615706) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 1116994971229945914) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 810742498040643628) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415303) (lf 9150593972437638709312) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 1130512370872401982) (lf 3244303) (lf 3244303))) (node (node (lf 15100797085) (lf 123152013983755) (lf 15100797085) (lf 15100797085)) (node (lf 4094124085) (lf 864791196093382708) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 1080981565830152278) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 8781343808202534502408) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 954848891969896476) (lf 8191093041535610290198) (lf 352267)) (node (lf 3288670245) (lf 9150503880653881835548) (lf 3288670245) (lf 3288670245)) (node (lf 5973352517) (lf 963875885588070464) (lf 5973352517) (lf 5973352517)) (node (lf 132507192058031) (lf 1103489670241091596) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 7969903271426765963326) (lf 1543675923)) (node (lf 1433647) (lf 8486340035802906968104) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 963872580879171642) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781943) (lf 1130514568150859812) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 112159514902604) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 837764095402262572) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1008918473160212556) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391773) (lf 1103500669115629636) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 131948912345099) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372719) (lf 837768493851426868) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 1117024657037197402) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 8191147077034557440008) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p40652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4435e8085032e006407e810b1d620e4412281451e161dac1c387330f760ec219aced300be072c05e870f0da21af42e483350b463bbc0428197242a006401680fd02163cf4758814f07221dac12287331e161e241009229870e0114116522780be1c3c20682ff0646053c79292258ee6080c5bdc24b0e8f1d043ca43358b9216fc0e58ac91c661c3c36786c51f4602248c692150ae63cf45bd8bb10c021974416874710a60cd47779223832e00bc2574335877a1c4a123c6cf0d8a2b1419a824703b207447dd8eef0b92168c5618fa3244346342b94247866a1c3c36886c5048e102490fc40d06460e8a90ed203093a1cbc32e91ed90ca20be42b882e848f47b4566870f157e225c90a8f3d055e091a8f6c8970e1e2afc5628a25032647b219ac89703aa484419a8eeea4331e5406287410ec548463879210866b0754566870f157e225c90a8f3d055e2b140be8a25048e10241cc83351e4948563878ac1863e0b1a19acac50e1e2afc0be8a251126225444b8acd017a080c157824b0f221cec3af82471582103418c8f590ed23eec90185c30b4603145638fa3066a039c2558acf09fe3eb23b4c1eb0bb1091e4498895158a02f4209841b03e23d6456392070b863eb40bcd14d1f7502f638780bd017e06e43b48eef03763b4c1238179243a10443d683990e663c943c6824b243248540fe8f3d112e465a123c7691dde06ec7698ac902c209a436886bd243e0e4411fc23f0036091a90fc70f0da21af47858393044e2d5c0bf8b4c8ed306e405b80b315921c3c0428193032e069c0cc81a9003200b407e8eb11d2600fc04987550eae1cdc39d87af0ed2487413482411e16089c08f521d837202fc059870f02f21034209841b066e3d6290dc0852421485638781b904d205e490a840ca43302fc05e92178406092a90ac1b9242a3bbc0dd81bf1da63eec2ee914d0aba159c7d68fb508e63e6290ac1b9010a485451bd2130bb23eea0bcc1b9017e02f438780d106460c6418f92131e4a3d6479e8fbb040617742ec854702f2102412587930e7e1dc451b8eef032e03f4087814b1da528de0dd81591da505e60dc80bf016e02cc2099215066e3bbc3d687330f2e07c4159817f02f228da90ac70f03e2064a909c70f038606fc7698eef2423043c0cb520f866e4836062920b8f5a4826427875aa40f039c19b87ad0e661d6c06284df09c24802902c04f0149480e27684e924033e648c68fa2a3ff1c3c06980d5082147f636786c5158a17242e18ac3158e164c2b651fb864647e61048262907f01a4191820904c91d163a2883ea3ef013407a51f59dde47ce38791f1810a065a8f6c17d1ddd2b265b791ed179e2b243828fb4a35b1b4436283a295931b343628575235a189c12e8655159147b68f6859d23df1b1435e870aa3db2edc5e085c31f7647ae0ec85d888171b3436286268813102c06b8408a3d30c9c34451ad87e22f243788bcb0cee1cac43087470fea1b745db86d10d7a18fc31c8ac9179a479c5c783ab235a2d6a8f3c71507fe0d5c344869e842b1b9c2c6870a8427084c10a86d8a3cb166c8d451e38dce1c7a8f0c1f301b1477e0ac83a2a3bb05f40cf51db8dda1cb28ecc12f10ab1ba442a51d781f207ea8eac6fb23a71b9438451d18e8e473e4298712a39b13ec8e5d1c50bc146d637a845d0aa521561b683908bcb1c4c2f291b510a9472637d91a8a38f178c8e2c8190e871d0c42a8712a38746dc2f151c1a2f200ca8dfc12f237546f60ec85daa3771b941b78390a37317848dbc7f7236b215c40c51b38dce146c2c785b9026214fa8d8c4f30d3946be373836f026e0e428d6c391022e04dc5d185130a5946ae37c859523531b943854847908e1ae23fcc84d0ff1201e40388630ef9469e37286f70e114696407881f0f95468e3fa91a190c6201a8cfc6b910162134423519d8aa61fd4400c86310011ed642687b4a3370d6c1a480d8a3331b3435f9146a32f0c7c1605195863a0b128c9c6e10af21444295420d841a082c1ec519187aa0f64043820b063e0b128c7c431095146360448431095d462e374838ea31346248108475202d462624584792029461e19c91858f1a213c3d643d98e1e0f628c1c1d70ace175a8c0c06b08ca1bf423147df8fbe45fe41d8770a2fb0dbc1c7517b8e2620944268858a2f3083410786d8a2ef01ac232517580d6118a8b9c69d0d4a45c618d80d8a2df0434292516d8b6613628b5c6c70da615b28b4c1cd0bad459e26f84fca2cb170c2f25163a29a454a8b0c5b309b9457e06480d303f54576334871e8e1b1b94386436186c2456e06b81faa2b30194079829700ed455e07b835e8ae30494119803289530224254456b8ae21b242b545f78bee1c7a2f4c5e90e3d455606585d8a2a739842d18e6aa29302242159148a2a301ac8a7c42908c903d603280f500ed45360e685f10bb1452e0328464a293131425451478b761c7a8a2c49b2287169c8a0c713100e44fe4318852a27b0844160482390ae208a89dc2df22731c4c3d3884110b544de36786c10cd244d62d9871ea2671b5c364825d074544c636b86c9039e07441d0512f893616b2896c86310c1441e28e851f006543f61ee83c4a187441c87e8619218544ae108831d04cd44a62e091278a32169a892c5810b1232ba891cd4d0afa357a890c32f05bd447e27b84fb1b0d) (q (ReplayFast.packedGroup 6 0x48fc041822104da0c8c91c82f704220b2a136c2211e163c9413682211e163c940ff8061000e0b3438a870f0e7e02cc05f81b924723d6417b831f081a49362099242a493461419b5247a3fe036290ec0c50ebe47d639d8791242d1cfe39f92391eb11cfe1108f0b1e4a07fc91f8083000e1c54387832906060bdc18f82cb005a48c4777807d0e7e2dec0718e6f039647d239fc70f063e48fc04182cb00461cfc90180d903b23eea5bdc30300c229565bd80c48443072c1104a3782060512110d23f000e0bbc7ac82ed1e7a0c0403f82cd0e1e29540cc92351dde49341108323082210341cc84131da6491c02f81bb1cde038c9034221a47e001c1778f59243a39bc07182ed1e7a3c941018061249a0c0403f8083059a1c3c1108409082607dc51b920684433c9403086d10d8a0e8c125924904421e32903d207241e3eb49018178a43b48fc00382ed1e7a3c94101924d14aa066491a8eef05de3d6418091f580c2059c76991f503764872926d23f000e0bbc7ac924d04e63c92926d23f000e0bbc7ac8289248e39ba52ad23f000e0bbc7ac8a551cde0a2491f924f1dde493452a8e6f00ba001c1778f5905da3cf418092510e661dac3c692171e4a0e6476991f524a706ec0a25251a49a48fc00382ef1eb2295473780e305da3cf418082cd0e1e1b4436287490f5a492419b8413243d493e0d49234a49b48fc00382ef1eb2295473780e300ba0bb479e8301059a1c3c204841108260c8c79282890406490a925c03900e1492602e816100e200e47584a558e1e1b3c36292490812059c0f4817303ee3b4c7da85d91f7615b42a58a54a493491c36886c502ce0e8a923d23f00a2019439f9245852601da921c337230a092a920c84f0f1948fe003923da47248da91dc8510ee948de38a870f05f20bf4043831f01611cfe00387150e1e031c06580cd081a0d3c07582f9017b0bf4058c20b0595001e19a8f3d017a48e47ac82d11d2603ac19a8f3d24723d6405e82d11d26020c1678f0b00a202940d48eef033202f419a8f3d24723d641688e9301060b3c7858051014a06c475880a9060201fc08080b1000e3b4c02f81bb028a1dbc39d875f018a1cfc9018fa3244f3eec909c4df048d001e05880bd066a3cf491c8f5905a23a4c04182cf1e16014405280a90396001c39f8fa30b463eec8a68fad230615747da84730ace3e628c1c1cb0bb91cfe8c684cb09923e647c4846b1f59001e7ac82d11d2606c47588101060201fc0038fa3231a13247cc8fad00c613843b48fbb037e061406281898eea21443ae40079eb20b4474981b11d6204042588301010601fc38a92271f5a1a8426f800724263eec8c187e70e7e1de40c482ab1bf607a41978d52a30701fc25084231f3207ac8c14007830a1dd43bc87370e7e1d743f380c5000e1282913c4b1229a13447dd8f89240606fc91b40b1a4723d640738fad229a3eec05892271da548e60e5870f0632106c20640b18b7e02cc05881cb017a0cd479e807f0d9e1b140a191f5028a1db439b87750306061415585a31f4646347cc85730a9e2a4c0f585c31b9d48de210818509421de441d87e696f72dec3b152358e1e02140c951ff8da21b140338069074647fa919c7330e9201c2918c1d123e548760a2824b15831dc441d8792919f051403888cd8ed608864278748817b02f41348221047e0a147854221839602f4134870f0da21b1435e838f07220154120820904423c9420883a304f2058c7374221817a0c8c18c8f2504e63d6205ec0bd066a3cf403f870f044223345dd8b7d05620abc0e588cf0812103419183191e4a3d6412587910e761d7c560921d02b22ea290ec8cd0a8e17747dd9203243a0312560c1cb119e1c3c560521589621282467d21508260cd479e870f04422df45dd82af119e234446680bd00fe106c7ac92071f5a48b607c80d8a42b08841ff8b6a84430cd41108f3c9583103419191ad08110cd638782c3810e2b02110c335082608840e580bd00fe48547dd922d05fe0c8c18c8f251eb20184161522d88261c3c20883991e4a0184101830904961e3439987ad08363d649138336a42b01fc19a84130442072c05e870f2406485420883991e4a0184101830904961e4439d875f018a106c913cf59243b038c0b38e6ea42b480c06882ff06460c649088f251eb23bbc030920f0b46481c06f92151f452b2626484aa866b08840e580bd15921c3c1f88409081a0e6406882ff06320c7c79292111eb23cf4030820304963bbc03f878f0f221cdc39d87990ebe0ad430083351f76480c2d180c51f46039c06f921589563eb42648e92866b3c94030921d018a45340738fac8443072c05e870f1da60cd47dd8221081a0c7c2ee8f3d0a8e489c8fac0fd020647d2110c3351f763b4c02f80bd0826088417f8319063e3d6479e807f0587481c123d14d1f5908862098ed30396091c05e8ac90e1e1b443628411074601a412a82c31e7a485477781030456088420f922d1f4648be04484aea45b127c46d922c84431db439b87350ed61ccc3a9810300fe017c110803500260804785805500a20a4c7588e931cde03740cd80928457017c0a242218826017c3b5876d0e661cdc3dd8735245e09141d8822b1e160884009522f88260dfc1d8422b848a0ec41158f0aa45b3bbc387849f170605f451d922b83da036290ac05f0e1e) (ReplayFast.packedGroup 6 0x4a6e3828f38a5331c3c70e8d1f05560ce294bc06100c63c6294ac17f1dad4a3e0fe82ca91af080c126440b90e6001c20588d7251e059c78881d5252a3ca410192111db6019c06d80af062201841348e5101ca3d348a682991eae014494b87370f1e093430786191e8e45442338f430ac2121c7a8529781064a0c3cc87e315923d2432c85a3056a12941669293896202a2564c0831591499e933824aa4f349e43c9528f90e63c44003840b03964a5479482031d7a235c059831100c209a4927824b1db6499e3c9810324f146b61558d1e959f108c2a7845e91af102c0418007250621cc788831100c209a446b81b903a23b6c03e91ac91af102c04188731e22001c94992951e524a5c06a88d7159e499a46bc20325060c44030826924223b6c46b824d0c1e18647a3918d251e3d2406286590eba1cdc3f1928b1eae168c253841f08c9235e9088edb25060c4403087910e761d7c06281bf1eae453446b8f4ca52f102c04191ff24d14a56041870f0da21b1418f82c705da10441d1816705314a4e387807d00fe3b6c79491f3063e49ae01682caa4cf4a0c188806104d246b6062875f0e761e44030870f0496485c0fe8f29168b0c7c1654acfa49e499a205c007250621cc788831100c209a438792371cf60cd403d8f29235a1024205926b039603145a28acea52307c42ec4b4584060c440309211251e3b6c7a381bf0c323d5c126914d168a3d32947d2111db606fc7ab928b8ace1772935c20306220184134875f0e761e44309824c881739ec4398f11000e1c5436286bd01ba394420587090d3e05cc3098f510e0a387c3388e20a4c3059c75e51ad90e6001c0e592611e9a3c4491b83351e52080c188826900c2092c3c8873b0ebe1b4436291ad24d60e8a941c4eb09de49b67a4918d1e8d49ae73d807b229a3d5c27880c501ba059c72851ada35a484476d81bf24c745347ab52619e2248dc19a8f2904060c44134806104961e4439d875f1cf601ec07084e5018a06e48d692111db606fc5a28f56a42302149084b4580c201ec27283110f221cec3af80e1018a06e446bc5d90bba17bc2b38f5108e63d1a439c0070e1e0c8c935923710e62d1493081b9081a10441cc825d11ae2b3e942926691af06e40348acf05a2235c91687150d421a3c5e9cbd30cee2f5a567c1b9159e39c2930c007168a0c3403f887304d249ac91b8335064601a438781cb081a1044209839904ba49849318e7124da0b3c73a82931c6e49dc27284f11d124534748526d9ce2017c186807f11ae49b49168e88a4c7104c168800509ca13c446b80d901f207e42ec8fa891af236c33b88d6a4c30c3403f82690e2a39ec75e805f24c245343508f4d01c2139406292830eba394439b82930f323bd416a82010d1a0ad433b8bd2a4c33af4186807f04d23d5c27892831ca20a4c9318ef523e648d40d380fd24c23a82941c05f006e0374904526384d20a4c0b69262800b01fc16880df0009495e8c68f96968b21cc9359237066a001c7948e79168a037c03d830704d20c8c38781cb25061034208841307323ae4002927705b239341498ef2968b49ac91b833506461c3c0dc840d08220e649454873a4d648dc19a8323000e1c3c4398f291cf20c1c03d80df0396103420883991d722d14941925725174a14932525780be495a941c4e509e23cdc939d14d1e752d1607e810324623b62581cee3231a3b92439d283000e0c3403f926b246e0c8c03487150e1e072c2068411073221cc7389273059e39d494586a11d121a449468e3705122d141558b02a51b03c492d528ba29a3a4427881c324ee38dc02580f4a4ef017c0718289018a1d6c3af87330e761d243b7927580e200040a2527380be104c186807f159e49b474480f90516225c06c526d81ce139493b433b86760312567c1bb250a39ca439c71505a221cc567806924e609fc0788eb524b7012c03b487385a2104c03f806900be496c0dd928b051221cc07c80f124da1394732487385a21c3c06c88d1118a05f40f48872a4b701a4942928b0512496c7208ed501e2012c93a528b8e2a2b3e56686710d3e2b3a944c75510a21eba941c00724d60c8c034870f1cf6072c206841107324a0c75e805f061a01fc8a68f4d01c213949428edb24ce4a1e0819256a5073af4186807f1eae13c49418edb250b07a491a52838386017c08192850ede4a0c39d819b0ebe3a8406280dd02da3942942c1c304554a0e3b6876f0e6e1cec3ba875f030a03142d180db1e92022406c52818e1e31dc5b982ab19b549fe93d80c49ad735bc33b8d6aa4fb01a403b527b8ede212c3af5279a2fe0512936c30724da399493bc0c50d220cee3b1833b0e831d043d9527584d23b6c14480771c8149ce1448e3ea4e31e5c77681c31d651e5e0dd81bf1da100161838337241e1eb4002805f00c61ccc75c8ec50f2e463415a86591d8d49be03e807f1db149b607380e31cc949ae191808300d2072c934c0eb01b1499e76d81bb1d79499676c81bb1d71498e76d8ef51d7a3a840819260a40b020c0d89204a4c3017c1c383b1028a49743dd525f8fc6128a92ec84f0ed5496e13f8edaa41301c406292090e9149662a7814ea4af031492ac75f0e761dbc0a2477990761de2928c0eb03d2029291fc1e908192bfe38782ab0cee2bfa39fcacd0cee2b2a110c1cb0821001e38a870f000e))) (q (ReplayFast.packedGroup 6 0x94a965c061242e094430c8f32a593212c3c852c781c6037c71b473f8c4e1cfa95dc26b04ea391293dc2d905a23bca3a6c84b0e99492e0308275249546b632c8f1a97a713ac27789cd9e36463478c440b80be0ac6062927b029d0016439800704d2102c15889cd2576001478d47338a8e153c2ee8f22800b463478c84ef1d6e017c5e983070e1e1b4436283a30812072c33e8413063e46b4786800500fe39dc0628ac90eb63c7439986910f5a0cf2962c0e701894aee43982b10d8a1b441d192baa58719c419e52c190c61f0a95fc089231a12ac74184c91f1d387638a86cd0d8a1a7c3138d6b065e38726b5cd690ce635aa70ec6131c394af62a58dc6939b21cc15886c50da20e8c4e692bb800e4ae42054e75859e39d295cc7150d9a1b1434f86270d1e184c66b529199b619cc66a49cd800e0ac420588730e2a1b3436286bd139a3c3432c869f0c4e1c243478e1d1c4618cc70b51ad8376070c76b8f23252248d24e6c31f0cfb1c3c36886c503960e8c20842b190e61c3c33e82b08e6f3c6c30c8f8a85630ac44398737235a273478d52b7a512025a954c8510ea948369068338939b21cc003918d13992f4e07380df1e3a2b2473b473b9dae3b9430c918d1dc51cde0ea9211056221cc00387370c263b5a39bc0070e760754158840b10e646b4908926f0cb21cdc791928b139b184478c473789d6183c03383070e2e1b3c35e81bf0b4637bc39b8f1922a2119c78b8561088a2f4a39bc9cd0846129c3f187370eba0314071913f82ce3922421c6b90e2644fc42152a590c21cb294fc6dd23b62186389913f10c14a667c7928b1f514a4e741928b1d21497e15a878f8f321cdc3c79216a35b0ac4309800690b321643894bd38a7a368a39dc1d5242249bc158800708160c1c13488731e1a3b6403086191e6646349458bd31e6a3cec27581bf0b4603143ae875f0e6e1cec3f1879104961864799918d1e6a13ac0088677094d20e6077833180a20292158c1d52422001c205830704d221cc158918d25160cc441c8f0d1e763b6479a84f1230f02045e9806103aa4a2c79d8ea7837e285650a80c497a7038c55ac1671c9928563af873b0f22094241cc70f0cfb021c18f82c70596171e117829a86630754158928b2422001c205830704d221cc19885c70cb220e476b867d1e4520e603f80610406235c15a878f10a21e6233ec00710e609a420582b10b8e196436686c50b4619d63138df48b8f01fc0ea928b231a48447728f1b1f4206fc10184f116f6038c0b38e60866301fc945918d24220c1c13482cd059e0b4433a868b0d220cbc19885c71dca3c6c7d081bf00c2235c27892188b8f09a427586590cfa171c0308ab51399171e13484eb0cb219f403f92a50106171c39d879111ae3c7476b8ef101de168c028850d1072354a2e3c0830ebe03140df85c70b9a3b547738de71aa60144077883983e2029233ec07f1d223c247918fa90106014403080ef0152235c25884d10f1e3e1439b842124bd19d69459211060e09a433a84eb0cb219f441c873b0f2228547918baf80c2235a50ac2690e2a1a7c50a8dfb11ae2ad62d18ed68ceb0b4416782cd00fe4a2c8c69211060e3a147728f1b1dfe3e8403088d700a213c40df878f0f221cdc39d87750ebe20e4062867d01ce0aac7cd8083231a484477280ef014a4a2c0cc8fa1037e060c08092051d4d0ac60ea9211000e102c43987150d9a1b14317929f175e0ac433a869f156919d616782cd00fe4a5c18382690d224abc19882ab1bea2f4c33a80ef1592461c062817f0b9a45347765187810601fc94b875d0ebe1cdc39d87e30f22235c78c8f1b1de2108c251805125252f4e03f92971e3a3e3c77388d709de4aa43c84ab58e1e46b470e42b1975e4a7c03f8873252e1b14366862f03aa4844003840b060e09a438a82b11dae080c46b878d0f1e1ccc39b87ad0f320ad432c8ee515921a8477380e70d224a62158c715253e0ac45d7807f10e64a5c36286cd0c5e001c205830704d22f4c3509187256e2ad43488f1d0406235c3c787370f3219c415a4ab581062ad405184aaa56f01fc3878f9b25563c6c073869104062dec6fb817f1a3d2f4e94f8baf00fe21cc94b86c50d9a18bc003840b060e09a45648bd3230e3c6c10188d70f1e1cdc3cc82b50ce2059c5c051878cb21a3c70e4bd38e2a1a7a5c0cf1b1cc2235c071918685632ebc94f807f10e61b14366862f03aa48442058269000e1c543878bb917022f445e982b10cb219e43508ac91e363b940bf8b7b01c6059c8b14baf8816001c95b8baf09ca13c42778f8f229a3e5a95bc0e301be4ada5d7d237253e21cc36286cd0c5e102c13480070e2a2ebc3508bd305a23a0c7448477256f059c71b4bd397a219c45e94bafa52e075490883070d9e1b1435e914d254a0b445dc81690e1615a45ea8baf0b9216047d852a580fe39dc7398e91254a235a94fc87302ce4a7c7998e4d08f605a479c52b58eb6213c3a9529f8e1e021c18f82c7253e48da959c0df05b20ce2958c083008e0292957c70f0ce2347255ac70f1bee347c0be8ab4a55b1c5c0238049036d4aae27584ef1f154aa639d817f25414a9e0ea806701b14a963c881bf25471cec950c75f01894a7e041870f063e0b1c1768298a53b212c3ee529583aa4844387840d08260cf43d687330eb61e3406282512529) (q (ReplayFast.packedGroup 6 0x21443ae87af24a20b2c17f8321095e0ce47b88f630d2213ac7b280c5229a070c7b652518da21b1438a82f907422dc2902c2cb1e594746908920523a21b4436283a0a40b1b4436291e78742256e209870f12b631d28e8c41d10a71c3c429513f8d22348a6b4c70f17060fcc5c94bd180c23b64937820324bd0926341836b17a2092476b4bd197a2097476d8edd0d7a1b1420e8709082e358c97b8d6897a33b6c76e870f083a105c429c95b19d109261b586830492107442948db8e2a021c04182f911b5214e1b58edb0d063b7438788530d063b7436886c5073e256a4abc0610e1e485c125928f1db11a0e1b5920525ba3b6a1b5c36924720dac4ab8edd07e60dac4ab8edd17a20d2c4ad833f069a1b4436286831ad709741cf46838d0635ac7774bd192ae3b741b586d10d8a0fcc5c98b7106ae2f5c1cf825d17a218c45e5495b87e632224abd2110da21b141d08957069a2dc24abc6d10d8a0e8435e8709199e33743218cda86d71c3c5c1834d06960cfc67491d10e1e348c204840d03aa1a1400392db0ce6097468e43698da21b14387836906d6479c8a9895724224bc40e8840d07460d5c12e8d231a3a1a0c89f4957a3ce0b3419a836b0e1e0da44ad89571db2494476b830904061e3a928c6bd0da21c3c1488ed5071e49445ff52db8da21b1438783a318e9479e1b5836923ce0b34387895d23a233a41a282c71db21b443628c7525ea0a441cf51d18d7a1b44362870f18ea0e7c148838f0e122ffc1d58d2486d70da41b591e723a149461148d16a3cf484436886c50e1e0e8463a51d186d20dac3878edd1db61074429c41719d11f0e27f86a08f1f1e3c15c436b859a0cd41b58ed91db60b3c1688ed51ce6014400291530da21b1438787c30812103496d81d507451f0e387895d24a10dae8a9870f12ba47421b4c6d10d8a1c3c1b5915323fe0da490892f103a20e8c206825d0f86479c00247c3810a1c3c0e89153081a0d5406c436986d21f0c431885307c24be297dc6f30b8a1cb297cce270e250dae1b58edd24223afc02f82cd0fd23cb415392f91e26485c3ca88150ee61b4436283a7197e4bec8f981b903a63db42e4814ca5f70dac76e92111d7e017c16687e91e5a0a9c97c8f13242e1e5440a877306d21f343ec886d01fa05140a581c30de61cb297cc2cd0fd23cb490886d10d8a0e8497c8f3f05a21d9c73e52f98d7a1b441488ef7071e2fbc1148ccea5e73d8c2758f708fd3021438787e8a5e31c3c8a9928183a210423f4c2c9058e00b406b91f286d74a041f886d10d8a1c3c1f9836b010a4844978436b859a1c3c76c87e9010e07f4164436987c20dac1f8928107960da41b287e92422021435e86d10d8a1c3c1d08bef0722071c08581968fd30b343878ed9010e0b24163801b0062082c10880cd05fe0c5419084af1daa3b5c76d8eef1dca0b64030824b010213ac73987950152205425887630fd2128c2108ee109a23b9c07383f501894a061f892f307e64bd416686bd0da21b14940841d19120e7c6b1825d1ad21c2497bc6331ae14a0635e86d10d8a0a441cf8709191233741ab92810c86333a97ac2cd0d7a1b443628ed505aa39cc1c792f7073e097438492f518aa316c3198c62a5eb0b3497a52f797de4bd61c38ac51d2d4bce1f883f32422021436886c50e1e4bc61d08c8925df071c0f481928ecf071c927436b87c20f1c1e4836b06ca0a9c3b3523fa4220e823b3c76725de481472080f122a60b3491c8edb05a239cc958870f039648fa977c2cd1dba39549468e7d01d206a4958528d85aa0b4477b82971e7d1d9e9468edd038e493c73e80dd0ecd48460e792108ecf4bb402e82cd00e21d243a5884f10a21e343b392171e264bbc73e82d505a23bdc1488f3ea5df021438792eb1d46047c0cc8193032a032c00c80a4a5d7021438792eaa5db02143878037007239f475192eb821606b40ca528d8e1e454c902928d252b072c206528d88360b3476d82d1059e39cc76a805101064942902d1530e1e02148e8c1d1247e064a8a9c3270632001289fc673000d2b160759204957f47443e1473f8ece21443a541ed86521b3436292dd03da001c4398abf0e7d2b0e76c86591dc92afe19481ed10e64b748ff827304fe0a24778928d1c9107b636886c50e1e0c9c0e5841115860e8c0f68273051244fa512c2731e35225e1398ed69127454c72041ed866a072c36286d1064e1c3c2088ac30746484493792e3081a4b748ff8abf158a225c44986890d0a0364307868b01b607b40fc9295144a17642e5817d1dd917360bf85cd1dd92b0e38783270396103420892dd066a0fc41cc8689065219b435e86c50c421c24974828b15a21b74376872b10ca215c404884515854ba638a914d158f1a943424ac3959a2b143878abf0d8a1b3c2b98ac30b923cec56392851dd92b1e28c817d0786289435c81f10cb644a456352e18206102a96ec3290e1e0014193822125ba1b4436292e107454b9e36686c525cb18ac34452e386020c0c78652e182ce4b7e19482a0a5bb0ca400283270e1e4b6c0e5841104ba479e8f38682a5b71c3c204825d23d14b6623e8f32939b13b427489cca5af0a04778527b81d24ac2918c10b246139d693d8e751cf14b5679a918d1e654b4e030830724394b46043831f0e1e0b2c0fe8b7aa59f12ac95f84b1006e0252966c2030c32) (ReplayFast.packedGroup 6 0x1094213884299c7035c067870f03fa080c1658eb886771b4436281430676488493383f1074e09e499e9339268603740e6830f0372035c02e8ce31eae3a443e98a37244a3cea671c103061e035c067805d0e1e338c1e081e504a2092c30781fd0d120b2c98841e583721e5440a8773029e17142e48c8103ca32e29a1c279061e06e446753398676488493381430da21b141f883a704f24cf4187805d01c64d0c9a281cd1f7601f4187870f268e3cec1e08c6d267231d29a3c1b901ae033c38782cb058e00c416684af241e13ac7d0534580ba0c3c13c80e326864cf403e81c70372035c0678ce30e4e1c3c9039309059a0b1a9a1c0d70d121a14307868b267f4cfc128533d861e071c06b80cf2662255c3c6884f0f5a1c9c77786850d164cf476d80e306794cf606b8685038e1a642478ee699c71c3c6718c6ca4cf0cec13c81c7267a3b7419d81430da21b1493353418cb23cb299fd185067948860a181c701ae488499f867d1db94cfe19d82790286488419d86d10d8a4cf4933c3a724cd211642b88450d71499e90281b900ba499c06b80cf0e2e1c54387830306120c4479f8f2d1ee20b2c16387d30d0a00c473e8699069a12bc7b284d91ec612d4574533d8286035c33e53378cfa3db2910c33b0286071c36886c507e20e9c4ad92212662073499b533b81c6233a99cc1b901ae4ce41288795102a1d8c062849d0cf23e847dd918d25cd4ce606b9338a66f09f418781b901ae017499b88150f2a094499cc60f0cee1a247dd533780ba1dcc51b475981261d643ca53358e1e4cce1f98ae4a66307347765221a6260fcc671c70f0b86078c637433b8286071c06b80cf0da21b1438786cf1dae19f40e683a71e263c8c19d93130b463c6c8c684af1e3215cc018854f05963c341e08c6a8677073479189cd01ae050c33e8f130da21b141d381c71dae01f40dc80cf00ba1c3c9988f250d0a1a2c6718f0d05960b1c01882cd095e3c6c2d18c8106a23c4407183050675338e0e68f2301ae050c33e8f13038e3b5c362870f0d9e0f040f08ce50b46172478d922119c54cc60e68f2301ae050c33e87271e254cbe02e826f007601c2996c3c107ed4cae3a687b0a40b035c067870f03fa080c902532984fa233a993c60f0d114c9679e92ff1e154c8e18583011e7d4c868c684af1f2e10ac2388f84a63f035c27384eb1f2e3eec98ec6210d114bae32c8fa09d3700dc01c8e7725d63a6a98dc4711e2d4c662448f74a62f0c4c79e48cf80ba49d440a87950496003400188cea4eb01743a8877324e94c562789202a6271c3c1f98c6ca6231c9c79e530f8fa639c2986c4e909da3b1c8c68ec4a5031c3c18c92809deb256c674479f8ec60acc40a879e81631c3c77a8f29010e02c2985c31b0d114c269848eeea5ff082c97f530987823cf23bdc1bd00fa1dea983c20b05f11f4e041870f05d20b1a3bdc3f703061f4c40a877aa56b4ad40624189878203140c48182a60b0c6c34e473f8e7e047a981cf2907823cfa980c0871dd14bfe387808705ce0b2297ec74d0ead4be628c85c10b514bde034893aa5eb0744978c31908194bbe38a870f05fa0bec96ec31505954b6e1ef83e519d13ba63878ee8a4bf21943e2c8570f893a5e0e88c3786461032124cc371db60a2c1244c37986e3a5c124826924be0194024928f81e601da92fd1e11c81487e23b8ee6a3f71b44362839ea3c30a3c1244759902a1d6261bc193049230dc1d483ad23f64782198c08301da0bbc19851fb8da21b140b981691c820e8414491f9a4723b6a8f0c1170e2e1af436286cf0a7e1c2c6df8d71023a07a455d4c37822e1b4435e8391049230dc32a8c62986f310c35e86c50e1616542ce8c370baa17247764ee984220c741654e95862e098a70ec57306d305a42b4419386d2256c429870f197e24f40f481e103ee064c66385c30bb23bb25e8c6990d0924ee18b91f886d31c3c63a83691276092413486bd0da21b1438786cf17a22fbc1c78391246247ec44b8ed71db609e418c8e41082205c40b181d91dd215b47598eed0a9632d25e8c24907be0d941e387cd0fb221b41d68cdd0d7a1b1438585950b3a32d497d8cc686d324f41b48c890e1e4bbc76e4b1f8b522bd6432880990ae2022459c66d0c4d0da6124870f0826102435e86c5075e337465f870b0b2a167465a85d50b923db2124c24915ea2c7c0a186d10d8a0e8438788b3038e0da458f81430da21b1490f48b384921c3c580836916260fcc76e92390396103476d82ff063e0c8c1938ed7000e38745e8436984922bd41b48e951dba09241ff81cb116622d48f04e95849222d438792ee86d32c7c0a182490da21b141f88368963f092435e86d10d8a2c7c57083911d2a2bd40b083a09d2b092458f8ae10da21af41c881171d2949463b180c49d2b05849284b279dba484475f4b1f86fe1c3c1248b01116a2c7c75981c7249e065c0c9802d0032042c74a83871d6a08f40f48b1307e648f475f4b1fa422092438b86bd0d8a1b3c0b481610e163ba429f8b47163e15ec57a8159164d494675992311d291fde402881f10d51ebe42b87f68d070f7c1b283c686d30e8457a424986d20dac34187af049147462578f6291b71c5406c868501de1a923d7c8db23a2484475f805f1e7e1c3c0e381970326493c016802f0216066473e8ea300f6037c01f80930eaa)))) (q (q (ReplayFast.packedGroup 6 0xf0c27980f91a0a3cd498f80890956037401b80d90962025417f92b48787168c19d87170e2a0f0c04484ab095e10ac26e80eb08ee03641908f369a0b1b3436280871dd233fe19092e4878711dc7cd433b81ae071c1e180e301ba039419d8edb1ce63b9c5648bd126cd0cee1e180e501ba038c19d80d70e1e072c0e6847d257e3ad48f3939519fe3db47d08fbb0782338a67fd3951d6a0f0c06e80e508fa4afc0e5870f257a342c67f872726ed33fe75a870f257a035c19d83c301c6039423e91e703923b4c7d6939719fe152c2e28fb50bf234129cbc1b9038e0cec980926f1d6a07240e5939501ae0f0c07180e508fa479c9cb877710961dbc769810300ba4e6e2a38146a57b4e5406b833b0786038c072847d23ce3ad406e92bf039a072c0e486c50d9e0f0475f8f711ec619649cd856d257a3da29cdc1cb078603949ca83c101ba39f47b280cb0bf21424268939989123d729cac0d706760f0c07180e508fa479c0e681cb27234c049c851e78d0a4c747a386991f1d3ad61e180dd01ca11f495f81cd0396038c19d80d726f63ad49c5938f08fa073406b833b0786038c06e80e51d6a4e2c980937903964dec1e081c90da21b14387865903c2479c6744eb58d0a4c7475a8f8ea6ff3eec2a78ed2a6eb3a4c5648faca6af4e3c7d153399eda3d9473e85a326ad4c7e79d8e791e6e168c5648f349d6b1a6473d8f5715924ce21fbcf290d323cda1e1c33b038e035c23e83c31dc6463498e9366878711f41fb81c706764c0493781b901ae01749bf81c9039607349c2931f018a1d7442887750f321f8c9cc931d078606149ca937487874e648c69391272e4e4c081818b07c60f041e18e2f1eda3d8c75a84a6a72f3b4c9cb8f70a7333b147998f5f272f040c1e0818aa72b06140c3810307823afa9c9cebf1d8e1f4425352eb8e4e4baa9c8d36f1e594dfe23e83f7038e0cec980926f0372035c02e81c9039607349bd938526f24c7c1e080c50eba21443ba879926fe4e248c6938b271a4e440818182a7234da49c7c7271f414da61e086590b46169415b82b91c621c8c1f79368a71b3b442d18ec6a7173eec2d19200a7133e643938f96a70f4c04799931d27014e169c2830b061a3d7c98e8f70a70b4c047968f33263a4c5a9c1c54708c54e0696a84eb1e794c7e06b9381262a3e5c98f8426a7031a1498e86991f2e138c7c7537f88fa0fdc19d80d726fb1a1498e8699091e3e3a9bdcf5f1eda46342d18f62a6f34b542d18f3aa6ef19647b1537582063ae29b9c47108563d729b8c0cb019e1c5c38a80a50156007402984af09a53e9e0b78fa6a6df4d7c79e536d896212aa9b5c05d028d4da6103820510854d9e19d9301038e4d968f0936395863bba253c659094d4d863938fa2a6bf1c9c79d531786164c5a798c4711e614d762a3935b8206051a9a8c4af1e6948960e681cb1ed90fde19d80d707ee489479f935110e5489619d83f701ae48949418f5926a34c7423e8f46a44b0cec98083f71e520c2c0e38edb078238b493781b901ae017438780c50eba21443ba879908fa3d1c8c68f49263a3d6432c8d0b05720adc39185a5001a081c102818324070fbc42147d186160f0400780110316127c15c44258e4e3d5a1fbc33b01ae1c541fb86890d0a188434586a509e610940e481cd0fa211f40e3833b260249bc18281b900ba03143ae88510eea3b8c7cb8f331d8a0f04081828d031648342d182d1257e3e2a3e8c7150d4a11f47cb84e926a110961fb833b01ae1a2431081cb26a50fde0e3833b260249bc0dc805d10e64d3c1fb81cd1dba38bc7b88f2d1eda07249018ebf018a040c3ae935b10a219642d187750fc648940c543f7884a0cec9808873269e0fdc3e8920389d64d723e8c1cd067621cc980934f084a0fdc0e3926f03720174062876110761f443939331265a3cea1fbc1c706764c0493781b900ba4c240e68fbb240603143b0883b0fa20fda212c05d038e0cec4399301269e105c212535d89e213bc0e69256884f46347d04425a60249bc0dc81cd1dba38bc7b88f2d1eda07249a38ebf018a040c3ae88510eea1f8c9ad86590b46129c21281850316109c1f487210786210a9adc1b9268e3d8c8c68f5f0a9e102a955d2ab1f32139c7d153598eb603129abcac91ec54d5623e8f8aa6a711f47af53519f16452498c534fa6460c14796520ba416031219dc1c906754d3606b86850d121b3436286990c563ea48c684df1f414d2e9378ed904064862581c4e909da2c0a905d20b06794d2613e9218a68f13a42768f63268b46347af5343a6860c441898f12a6873c941878f70a67b11c47c45257a4ae3e8299cc5a31e914c462388ee0a61f1c9c796530d88ee3d7a933c6591a1648962539221877a0f0c75ac7212441338e32c8d0a8677073419d81c70372035c067805d0e1e3acc75b8ed100fa338c98692671d720b2c018820b1d6a09bc9128ed306224c4490c80e301ba4c3c75e531181a6183c30c84651d89489619d81c71d66073476880cf0e1e035c9338eb905963adc1058eb504de4c34671807d0372017434486850c1e4c4490c830f2449486690c824ca4cf0cec0e68ed1261a3adc67181c71d6601f40dc80d700ba0c249338ed30d121a14307827d049a1e5440a8763018a4c4607180e51d7a1a6476552678676073476880d70e4e489633e8ebea443) (q (ReplayFast.packedGroup 6 0x48e445043c3855a168c7d185cb1e6a0c340df833b00ba1c3c3af884b0ede1e449b083c31ec5172e15685a31f464c540df807d0b96038c06e8f490fa63a128c2cf1b1e923e1613a92d29e633e8c18f88a18e4e3d8a2e5c05d0e1e021c77482cb1e36008c01881fd04160c4477f826f2432183c2328736878710441e185cb1e350f0e02e8279242d0ab61e182ad0f2f0224990478f811212bc0128739a72e1a12156c3c3055a01f402e8fa10e720bfc18d8325064e0c847ab8f231eda3cec071820304ea06f43cb8f97114212743c748a180ba4864307915109123e123cbc4e70c2a486239cc73907863e84156807d067601b438786850d323d5c5bd828d1e763cc40de87971eda019c20880f90732036415088a09e630c0414680e30d12183c02e847d1f2e4c74791820311ae48643c8849d10961e6c15c473987863e8403e805d1f52039426f873905fe0c6c192832706423d5c7918f6d1e7609d40de921c8e730f0c7d480e50676017438786850d161ce479d8f31017e06f43cb8f6d0822103491c839908263d5c7918f4384ea0cf48c292169e631a2430783c31f42137c072807d00ba11dc7cb931d1e460c2410193488e731a1419d87150e1e021c16382cb004603641a986a48b970e6451b938c87870f0c39c80d10b4606fc03e85cb231a12ac262847d26313c5e02e84ed2546236a52ac0e301ba39ea46dc05d0f2211c478b8f43040609d412647b38b463cc496a45cb86420c9418d82ff00ba3cd47a48f1b01c609d42e5867f08fa3e2c8a884891ef1172e10186810c1e172c90c43c38e720c9418d82ff01a2168c0df807d07861ecc8c684af0856236c23b84831ee9236e98f8f8e8f6701747cd8f491e36039427187b184061d8e13a8a5487871ce419080d50b460f0a39cc5a3037e01f419d805d0e1e1ce446d86850d121a2c34c860f16f64d547b18f351e9210340718301051a104c19e87b10f66212c40a87910ec6235c0628f1b09da4c747c548db86761c5c38a91ff011212ac25780250856036446d84dca63f11c47be51ff8d0a1ce42d18f6324721c543524eb5a3fe466a39cc5a3055a0cec39c86850d322dec75a935525cf0cec342869916f603e498f80d900d201ac973531f9e921c54387939c9d6b168c23e92d496f71c3c04382cb00464cda39cc33b0e2e1c5439c8089095612bc342802508564c7c06c47398e720c2c75a47398b4606fc03e873916f64e860448025095d4e760418e8505f20b44462539781124e8425553378e2a1c3c04382c7059603641059396a63f137407686a49d6b168c0df807d00ba3e6c07284e3018a1d7c42587910d12183c23b8f8b263a3c6c13e88d696f7168c0df807d0e724e541e1c3c325a91ce63878f35010e3ba416581fd04164c7a156c17f055a2dec75a80d5064e1ce47b64eb59da20cec3878eb51eda1034209933724724c047ab8f3b01c60a241809275102a1ecc99fc6850d160cf275ac70f07821ce479d8023003e0b2a5bdc17d02fe01f402e8b7b1d6a13cc99f82ff06360c9c19093391e5a4d1c79f80dd006e0b4495a8092a67f3ad419d8685267e4d5604484ab095e140c9a8c02501b14cfe5bd85a3055a3d8c33e931d26a93ad65bd87170e2a3ad404484ab095e10ac26e808b267e0c9c99c847726f54cfe38a8eb5011212ac38b84af08561374012833b01b2236e07688da9d6b2dec2d182ad02fe01f49c68f631f360c9c271867d24724c047a48f35060249da5bdc5a30e1e0f0475a8023003e009406a82cb26a10ab60bf833b00ba1c3c03382ad0e723db41938411081a0e642098f2304f24cfc34286890d161a643078b7b1ead4cfe13c833b064e017438b87151f52039499f93a31f414cfe7d4807d09be4cfc79d830924394cfe7d484df00fa4b4495ed2391ead1ce603e833b0e2a1c3c1e08f3b010e3ba419082c7272a0b2c7918fa103fa082c1878f0904de1ce49ce8fa88e73017407284df25790ab6033833b00ba1c3c2d18eb5055a4dec1938411081a0e64209873927521a14344918d0d161a643078f1b04fa3d245bdc0e306064cfa39cc0671d6a0ab49bd83270676168c0bf807d0e2e1c5439c8b7b2747022425584af01b210ac07584dc96f73e6c27193a48e730ab40338eb50b4605fc5bd937909c64e547cd42ad80ce3ad42d1818102fa05fc03e833b00ba116c27693a3274e13cc9d493391ec6037401b8089095612bc258841f012a1d5c3aa884b10a21ce43ae8013055a03129d4c6cd0d8a1c3c19384110d120e6431553a782fe168c0338eb508b613b49d1807d0e2e1c549d28089095612bc21584dd01164e9c193847726714e9e38a807d02fe168c27693a5011212ac38b84af08561374033833b24d14e9619d805d0e1e3d8c7cd832701ca10441cc8f1b0612080c13c8a54a747019c19d8b7b1a0a3cd4796808909560c9c34293a18a0603625bdc06706761c5c38a8b7b011212ac9ca84af1e5a10ac193926909b92dee03e870f1e6a3d8c7cd8087063e3ba407282cb1e3607f413c8b7b273f48e47a44eb58b4605fc03e833b0e2a1c3c1e08eb526f2021c7748321058e0b2c0fe820b272a4c7c9cec68501b21a649cbc0ef05f94e563879377810e0c849b3c2cb006212ba98fc05d1f363c6c77f80e509c60c3c13792bd8d12183c90c4eb58782168c0be817f00fa0cec02e845b09da) (ReplayFast.packedGroup 6 0x46341f8805d0e1e1f4c774939505964d0c18a80c50ebe212c3ee8f3124d23bf478c526980ba4c6c22f47d389261f4c96a5213855a484c93484e509d64c868a68f9aa4d3484c18981bd055a01f419d805d018a1d7c425876f24d24c049908f3325164d7475c5321a6021f4e19d85d908f611dc3e95269a4260ab498f933726420ab40de831300fa0174062875f10961dbc93493618676017478c928b1d6e4d769ae85dca4d3021c189805d018a1d7c42587910ede1d6c42787ad07e20cec36886c50e1e49a406a85dd0a8e3bf494583a726a209d49b082c9059a0cdc19c895b26d319bc12853618ebe212c3c8805d006207f412693558c1e11929a8c05d029a3af277ec0870eb6213c3d687490e1e3d1c13a933d059a0b24105932f1df94cf618983390d224ce68a68f8ea4d3021c19d87150e1e0b1c1658023041649a417e5321862601f40de805d018a1d7c42587910eb6213c3a4845b26423c6c39b8f4904ea09340018070a64301f419d93210bb211ec23b8f219e4217b478e532188460174062875f10961f7419d9320a66f021c19d870f264f0c541658023264b03dc06c531f862601f40de805d018a1d7c42587dd06763cd478693251e664a2c98f8eb8a64b0cec02e84232643186498cc45f0a8e1772909c2ad07ee3e8c9098f3d010e3ba41f89343037a01f419d93191f324a2c769931f8bba040c2a3840aa6330cec23d84771f6a3eb496cc5ed0bb14b363ad884f0e923cf40438ee91e4a4cbc99243f787ee4af69808325243b4c7496c43f7867606f4186895907ee48749458b011e1a3ca475c928784ea233a90ec3c31a0a3cca1e1c45b09ce0f0a4acc305061e3c421fbc33b061a06f403e805d018a1d7c42587dd0f220fdc78b8f3312b20c849934f178bba151c0de807d25162c049708eb896031c54190868516f61a924acc05d0e1e3c647998f47010e0c84165827503fa09321fbc33b0bba151c2ec805d07ee108c22f860f08f611dc34483210fa73cdc2f68f3887ef116c1e1cd051e690c362ee8547037a01f436686c506520c6c34286890c5601ac94580f701b2021c79a8f0d07ee3ae418784df25c10ab61e18797055a0f0c7dd807d06761c3c7d0830d01b6038c06e8f571d2248e40418f6d09323cec32c83c112b21f4c46dc31701b11f4e0718f5701ba3a4424c8f3b016a3eec791820305721e6c42587910c2602d402e806f11ad173630c8d1c89330c543e9430d855a0f0c7dd8fa109d601f40bb833b00ba1c3c24c8f6d11b63cec18686590b9a3c8c1918411073249c4943938c8b9b0ab41e18fbb11b63cec03e81770e1e48e47ab800504ea4b4c2e68b0091b70cec02e870f010e3ba418f83351e460b2c20682cd062207f410584131e1209bc125878d109e1eb419b92bc89330ab41e18fbb09d601f402e81bd062603143ae88510eea1e6424c93011e7619641e09369057200340c14499855a0f0c7dd84eb00fa06f402e8313018a1d7442887991e46126479d86590782080c15c449987863c8c1568fbb09d601f40de805d0626031424c8f5704ea236c34586911f523c5c066850b09624872951c6571085487627580c50eba21443f186710ce6128c00892189e2f0cec5bd48db810e0c4c062875f10961e4438787b3a41a12b616682c903fa092a24cc0870eba214439a875b109e1d4c1e1807d00ba1c3c18a87d3058e0b2c74882cd03fa00dc4508093093205ec00943c3855a0f0c3d984ad11b63c5c06e80e5267248e44394f178f660ab41e184ad11b63dc41868089262a06fc03e805d018a1d6c42787531e2e21cc79f937b08ee461499c4f17855a4c5403e81bf0f660f0c25688db1ee20c3402e80c50ebe212c3b7833b0e1e0c5c8ff93371eca10441cc8a371d95236e0df807d11b60c5c95188db062e487246dc8db1e2e4876393931506160174062875b109e1d4c8c68f991eb211dc0449375230b0b449b688a09e2f1c9c98c44ad87860ab425691851e2e038c06e80e526720c6490e4f17855a0f0c3d984ad230a3dc404484af08560bfc8c69315037e01f49668319267a3c5c98dc61926354b3698f937a91b70374072872726e912b61e184ad11b6038c06e80e5267248e490e48db8f660ab42568f71061a0f0c8c69315037e01f402e80c50ebe212c990933d0f220c34044833b0b8611dc966914926aa12ac257802501b2236c28086770ce6383299ecf711e323e147a35321855a4c5403e81bf0f6612b47b8830d00ba03143af884b0f220f0c8c6833b23fe4c8499bd18d08ee48e47af5321a59a3e3a8ffc08923fd4b36186805d259a3c72256c2ad07861ecc0df807d07821c9c25644cb885603b426e44ad895a03740729374895b3c94101830b231a022498a805d018a1d74428879905664c647ac8f3105a210ac74984cb09594c668c68f9901120cec23b8fad23ff03ec9a884ae8f6747fc1e180890f664c6418f84af26e64dea98fc4711eb94c663d983c301121c3c9b34f71800e3dc23d9c3c3011212bc21587b2a547038c072921d94aa2b247a651ff855a0f0c8c2d18d011212bc21587271e634cf47cc48a1806e025a1e1c5a3055a4c540df807d1f460f0c4508f351e623d8c19183190b964612798c5a3055a4d82450c3c3055a168c79845cb81c64e7a1e1c2ad0b463e8c2e58f35061a4c540df807d00ba0f0c06280e31e92))) (q (ReplayFast.packedGroup 6 0x5ec0bb833b0e1e03dc06c89510e4e4c224bfc4b512fd33a621184a697a319649ae92211a15272e0de81bf1ed9041691c8104861b0c2490b410582f60cec24781051eca03ec4e5824725e60c349a249cb891e04144e592af1ed9272e24781051eca03ec717817b00fa0cec02e870f037e091c9a18f71018a1d7442887e3061a3d7c035918d1ec6109c06c831524ce3cb2213c0872682274a186cf711e261b34362870f08b6186431789c7139637d468480d90ce20c546fb8f2d06860aac5dc424786362f42082c48f02f60cec36886c5020a109c1868ce91c4a4a2c1d382470cf232fa712c33b0bb24aac7c791490bda3dd42438f9299d30cec2ec845b09de4aac7d687d1a29233a2213c7d1262a3eec27784eb084e4e223e8c20506361a148c686991f5213a47cd4105820a123c0de807d00ba0cec0bd830d268603143af884b0fba1dbc3e8841f0bba151c2df8e29229a4b923e8c33b0bb23eb49099166820f0d441634105837a123c03e8e25267a06f403e805d091e38949a180c502f61c3c082845b231a041c3e883c125d6342a3e8c06b0676185e3938fa91e7603ec9d14107837a01f402e80c50eba21443f187990eea05ec3878fad259a480407d83c104061f442508951030e0acc258809103320b340558e92820b4d0c0bd833b0d9a1b14387862f2712041430c89c71bea34241e087270ce23cec9be8df6820b1d7442887990eea06f40bd807d0e1e3eec71992cd0782080c0c3818b056634243928107020a0fbc30b88429c4b0cec102831b0d0a01ac34c93751e3a3cdc18782031c49480e1018d0b030e062c159865b0e4a041c0829202a747021c18a80d8a73f0224255430d8e1e081418d806b231a4c94186939d878225429cbc4e309be495a9bec31526eb1c3c04382c726db0d4c06c535d894e128479684b5093239f299ecf230e4e3c92969cf0d093239da156ce7d09323cb20bdc33b055a05ec96980db01c6037407292af26724cf418c8083248d4b4e15692d326da4d7419192e910e54d769b692d3260211f40bd8f5f1e7e463467a934f25e64d729b6c48f055a05ec79052d3891e11f415685bf26ea4db49be914d00fa0cec78e8f4d1f1e4b9413a918d03763e6c27592d325a23cda9bed36d055a0cec2ee86d10d8a1c3c18c91df08214db69ba866d08fa05ec7af936d231a4bca9bac48f055a05ec7b88f2126ea45345635375855a05ec24792aea6e7164c2b7536da6864d7623e82ad067617742a3817b00fa01747af928b1d7e040c0dd82b0958f1c541938ac6a55f45347b24f21a29a48e47b2441f86761764790841f084648bc15b4f2189de0cec2ee85470bb2017422f847b0c323c8268fc70f255e347a98dc30706223c420bdc2ad067605ec06d80e301ba039499c932107824cf4041847d11b64afc8a6931aa693196463a531b87e216fc36886c50e1e3e3c7cd929900d60e9c98d8c750cb23eb246dc06911b54cf68a68e88a67345347a65321a29a4ade74484991e6d3bf679e84991d25081636686c5256d05ee102817b1df94c7638a84f309ca4804967c325158d3bf604482ad095e10ac8c68f7509064ce20bdc17b055a081427082b9811212bc215833b05721762674c5ed08f611c47c0417b855a0cec10285d9011212bc21584ab0962463477e830b037a01f402e80c50eb61d7c427884b0ea61dbc6748f75007a05ec9b08f7d1e8e120c95f82d1012d3df604484af085600942558715062e47fc06c80ed22c105ee1028089055a12bc215918d0676176420f85dd0a8e3bf4185807d037a0174062875b109e33a47ba803d0eba214439a8753040638a40098ec502f61574967848d1f2533a623b82b988f611c47c085ed1ef9081677e83c1037a0ab403e833b00ba08142ee85470e0e33a47c5806b25163b1c08181470ee220ec3ce82b919ea3e8c272932099eb0c9498e42b99d8e0c2c1f8833b0da21b143878f1b074e080c15c8913119e19e413a8fa326363d22674c2ad1dfa0814383833b0bb20f0438784eb09be125424e8cf519d2091c19291e706524cf2674c33b0bb20fc419d86d10d8a1c3c99c928b074e256c0fb8ce8a67b1c54342933789fe1a9298dc31b26491c1e19d85d909ce0ada102cefd061606f4156807d06760174062875d0ebe214442587750f321f8c3b7847d0e0e08147c5928b26ba3b1a383c47d1dfa0c2c03e81bd00ba03143af884b0ede0ab419d85dd0a8e459c97087071c523e2c9458ec6a5c30c9467992e8a2cf0cec2ee854700ba4d6c9704cf3862e4df2383c2ad067617642ef85dd0a8e3bf4185807d037a0174062875f10961dbc3ae88510f321d6c42787f3078216fc35e86c50e1e4d8410182b9093638a497084a30d021a2c8b392e50bda13fc3838cf30c7a33da972d2991d95128e02e84a2a5c33e649458ed29c5306f403e92e09c4b017434484a38c1e4d2215bc47b08ee3e742f68f9a840b0f0418581bd00fa1c3c2d287d10cb2128c15c895d056e12c40068201040e08141668723030606641f7809110863894714805101594ade18d92e4a42717b423d8fb49dfb06f4156807d0e1e484c2498089231a12ac25784b1006210ac77e87d31dd24e5416582c9062a0b3498d92011e323d1c7ba84e504ea00f495f92b726794c6e8c684ef1e6149a697e80969dfb0cec2ee8547011212bc215841f0062) (q (ReplayFast.packedGroup 6 0x1c3c1e08d0b12a2062c0c3800f001a04040cc82b3059a0b4416784250ba21c9c33b93190f2d17467588e931e1601543d944258e1e342c38a86a11a1a3eb2210c41f091e2f4403e805d0162041413e9301269e03143ad884f0f5a05ec79e8f2d269e107420b82892586354a20fc48f17a201f402e80b1020a09f4980934f018a1d7442887990eea4af420f8cf526a5107e1928069020a05ec03e833b0e1e0f044a8818b001a0acc1688e3301b203bc67a847d1d0509f62478bd1016205ec03e805d084a4d0c062875b0eba1d7c427885110961d243ba87990fc61e4420f827d0ba23d7c7898f71231a09d47b188d7094e183c2108813a2a23d722e8c17b091e4d0c5e8807d0e1e0f04685818b001a0acc16892bf0ba246b479245d1891e2f4403e817b0782062c000805d04ea01c213ec41f091e2f4403e805d084a4d0c06287611076204c3ae88510fc602c4082817b067609f47b28f5f1e263cb4035918d16f609d47b180cd107245447ae84210942121c25884671ed214242a3855b0bbe17447b64839810e03143ae88510fc61c3c307921903fa004416484a1059a12c4906868b0a1509f620f848f17a201f402e8425268603143af884b0ede09f4792936122cd09f620f848f17a201f402e8425268603143ad884f0f5a02c40bd8275107209f450a80d50c1e341438786770ce6342c1f9833c9a0b3e648a88f89090e119c9008fb49073107c212817b1e7a4b54249931f1f2509f604380b10e1e09f220fc48f17a201f402e8425268603143af884b0f221d7442887990eea02c4082817b08b6341420f883907823c4c7b882750c32235a41cc6c50d9a18bc0bd807d0e1e342c4a8818b030e34240068101033219dc1598eb11e620b3416880571d261ece07780a4883f1b1421286cd08b618bc9a1848f17a202c40bd807d00ba1c3c20f8f131e5a3dc413a80870c3237d490c81fd0ce21d8e16482cd2419107e247842517a201f402e9343018a1d7c42587dd0ec63c9420f91668ec705ec082848f084a34145e8807d00ba4d0c062875f10961e44058833b0e1e09d46fb808716f603343b1868b0f651d8e36286cd08b618bc0bd883902f604142478d0508b601f402e80c50eba21443f18f3122923e8c21187629bef116c9658f3c84fb09f41654d058d8a1b3422d862f0e2a3c743508fad107318647908df6884b123c5e8810500fa11f421293231a0a20e47af8f130406128c8a89398907301f402e80c50eba21443cc8775016205ec38783c112a2062c0c3800d03320acc16682d1059e20e43d8c05d0f6134162478bd100fa01740828425264603143af884b0f2202c478e8275242d1096082833b084a2c047964425884a123c5e8847d016204140bd807d00ba1b443628305018a1d6c42787ad1efa4b5478682751a0a1a2c19e839f2625341603e805d018a1d7442887e302f61a1434080cd0946142c008921497a306f495789ca907339dc41c8ef08ec71284258850a884b02c4247870f1e3a3cdc7b2830f010e0c8416581bd04fb07f43b140b1891e04140bd833b1e9a109413e8f5910e6001478880b124da1384794865904f22cba270c31f16f502c64398f11000a3d6436686c50e2a1c3c22d86190c5e37d46848b2d04de02c4152865905563d245dc8ac905f102c6794831f016109f6212848f020a3d3403e833b00ba0c9c5bd86891e52183c23e91e71e22453413e83091d4e3d5a212c10500fa017479f81bd09c23d6418980c50ebe212c3b78bd11e8e3cfc7ac81bd08492f460828f3f037a01f402e84e11eb20c4c062875f10961f743ae88510fc6123c7a6833b1a0a4c045e8847b0f2e4b647a84d059eb2107c75044e1891e1384192847d23cd13860828f3f037a38b40bd807d0676017438789591e2203143ae875f10a2212c3ba87990ede13847a3926d16023e5c794930324063d5a270c1051e7e06f40bd807d08b63414981818b08f6040408184e0a4270f0463652018a8e15847148ed2a2cf1c9c791476380fa01743b14425884a3e5e19d85dd0ace151c9a84f7d86762c02790c6711be93a8679f84251eb138ce38a92ce9a1b19c46864e2f9eae153c75e4bd19e7e1c9c7ac426da6864c6c13644e19d7a3d440b28ea0820b05ec19d8329020a01a418b8bd109c238bc9c391e7262a38cc7b884eb19e603ec06c867913a538ce0bd833b0e1e38ca717c4e1062e116c27384ed19e647fc12392aa99e73ea47cd8f7d0bb1138627084e509be4e5c90085d919ea3df47c54bd197a233cc0de92391e42272a679d23908fa2f440828317260201a4194817b00fa0cec02e91e7270a03143af884b0ede3dd47178cf31f2d3dd67b28f7101f647fc7ba80d899e71c3c6794f97a61e3cf27c9c72719c533ce1e089510e4e036407d8fac97a30cec5e881bd037648e44e58ebf0bba159c9864bd1a472041418b806902f601f419d805d08ee4e14062875f10961dbc5e88cf31c5e3dc47af918d264a3dd62138f629c5f0c5c980806902f60cec3878ce30bba38bc719c3c112a24c92717c54700ba3ccc2b3935b1d71338e3878f971e763eec8c683c119c63e82679ccf525c23e5a5e8c07d00ba041418b8477270a03143ae88510fc64c040bd870f19e638cc7178f2d1ee23d7c8c68bd11ec533ce67981048f2f05ec03e8fbb1e761e5c6748fa09c67041418b930100d2) (ReplayFast.packedGroup 6 0x3f4908805d1e7a3eec212807f262a1dc441d8761057203120bdc00f06763b8c253806b010e0c549924179801e0cec0bc8089095e00bc21591f3262105e619d81790bba151c2ec845b01b64d0c36286cf02f648449b9417b88b64aac007805d1dde3b5c77284a70c32108c97f845f1daa1f840ff826f102a1e54126417981b6003c19d817b011212bc01791f302f105ee06d845b2686003c8f0833b255605ec061831526de01fc97584e18e1e021419d819701fa4844007806f1da64dfc20582b981ba0ae2061c70f0185129e0079364894b003c8f0833b1dce3bbc8ff8ac2892f1c9c92b442580ba0514769442187423a5220fc1c11da63b1c1e1c6591d710ae69278e9285133cf430c8f0c82f7003c0bcceef0e4e3bb2082c7170e2a021404180891ce613644bf8ee481cb0c3c78640db848e0c6c007833b0e1e123c77380c3810a065c01093248183003c19d80dd01ca3a249278ee68163003c19d870f1dba3cb4042926b032d01be0e081c51da2484477640119e6a4bfc77f400f867605ec00780db01c6039400880b114aa3d340418ac90b960304003800509c23ca432c806f165d03061939246816348e4008c00f01ca038c0088179067605ec00780e5002202c403483171eea030c1e0833b02f6003c06d80b10e1e254446d40b181860cec0bd800f01c6037407280110162036c36686c5020a39f47b8808315923d8c32c89cf01b2030459783471bf619cc33a426d9e263dc436686c50c5e3d7c30c8df4820b0cec00780db0e1e05ec06183c112a2253406c86d10d8a03040828afa8187003c07180e50022030c0bcd3391d41030e00780dd01ca004499082ad2722003c06e92d301ca4c840088efd067605ec061938900d6185a082c345073e0fda061c6cd0d8a116c30c862f138e185a058c6cd0d8a1c3c7a68f651f5a4adc1e087271a16196433b8f9b1a124634679862e80230044123800f01c605ec79f842506760044123800f01ca038c0588f3f07821c3c0bd80db14aa020c4a680d9064a47ea008c00f01ca0374071817b0d7a1b44362870f1e9a3d9495b83c10022030457d82911e060e3c3848bf91a1e0e1c3828fa71d550306037800e80231b44362870f073e31b2007c17b0676041400780c3018200440038873000a09b414484ef17a613849c0827508410046060800f091e04140bd833b0e1e0c9c20684110d121a14209868b002205e43c782b900d2097407c914d01b2061c14588a88573030c8a681870572273479142b980ba3d0a0c3cf4909d23d5a0bcc105158e0302008c327067602c458080110f1e3cd427492728183003c0bd870f030e030498a828905720f04685867902f10ae600780c1262a123c9798f711eda46342778e248183061c007833b083e03040348cf5064a1e3c15c8f5f09ce3d8a15cc68506761e3c0bd870f07824b9c6858951092e03642818cee81830f0c0c3800f0182030c19d805d057212949a38f131eda3d7c13a85dd0ace151c75f810326d61dac3b8884f10761d243c9807111ae00f43078812894b05ec0828427a3f6109620e83f68573107c1e18187001e0cec27384ed05723db47b187d10bb10ae600784ed09ce123c082817b0782109415c8706884b0a9438a870f1f422b2417c8e9105a22df220fc187001e123c082817b06761b44362870f1eca38cc1e0841f1f1e46347cd84e925320e9c636441f801e123c27384ed1f360ae47d443c3820a123c7a6800f078649b4274926287ef4c4c64043c3801e123c08284e709da3d2415c8f56830f003c0c39315051205e427784eb229a495a144c00f262a123c7d68fa909de13ac712918d1f3509b69418f58830f003c082833b16023cb40c392d5092613a41fb8f3a830f13b41e187d31e7502c67a68f2906422dea007c10502f602c40078187000e21cc002826d083e0a24210c05d00da1b34362870f15f62cbc33b82ab0cb219c45968b81231a18ba20fc105001e061c439826d000a001c058848f02f601f40bb833b00ba1b34362801109c23c3413a8b2f0cee2cb4317845b25aa461c9328a1480233cdc18f8010830f003c058848f020a05ec19d870f064e104420f84210d12061c034825d051622a49164187801e0c9c082848f06761c3c05881870602107c21086850d161034209807d00ba4534791828d037e482a210ce331e39107e058818706020cec00782b58e1e09f6193840d0826017413a92170f1a213c3d6933e830f0cec00783270162123c082801109c24874058833b020a123c00783270022138414686890c1e1e3c79a807d02ee017436686c51e1a453431592e3142a461c938401186761c3c206841300ba3cdc0438ee9066a0b2c78e82cd03fa09d41819242801f02c4247810502f601f419d805d17a209f4980934f018a1d7442887750f321f8c20f84210f2e061c7b28f711ebe46347b184270cb2129c252800f002212c40c282b503320b341688e7d01de02aa0c3d34f17a201f438783c11a1625440c58187084a0034080810303320acc16682d1059e4afc2e893930e4e1964671928b1f151e5e210841f091e2f4403e805d0162041413e9301269e03143ae88510fc61d6c427875302f61e5c7b28f7119d23d8c0448ac9230a39f23cbc421083e123c5e8807d00ba02c4082827d26024d3c062875f10961f743ae88510fc61e643ba817b0676))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc058824b063e0ac403f80811e690ac600791e1018202c40ff824b063e0c9c0bc800700ba03143ad884f0e92052c32c8f851e35092e908867d016107fe060800f1db63b9476b81ff09d2137c776914d1dcd07fe13a800f1dca0204058805d018a4b443af91f51db1030691c80b1801e0cec38780c11dba02140cb802f23a2003c0608b271dba1c3c042833b032e03f4058817b23c202040ff8f1326023cb406186591ee20ac412581c31eda0ade8a68e328497017412580c48563139c67a8f5e8497017492a41ff8102003c0608b271dba1c3c042833b032e042c7519235033202c40bd92ed1e7e492c3a588510eaa07fc0e18f6d255e493c73e84b5012907fe05880c11e7e003c5938edd0e1e021419d819702163a8c0bd924b0e92213c3b5875b0606020407e805d018a051c27485470bba3db2060c0db0181061e03483250e7238ca06dd18d001e0cec917802f085647cc77084711dc5030600791e10182061c98084a72422107c06081872602129c38780850676065c07e802f016205ec908931701b601740ff8f8b1d8e3cd403f824b018a4c7498a8f9b229a3e82125c06900ba1d7c425876f049507fe06081872602129c38780850676065c08580fd005e02c40bd9211001e47840bc931701b6017404081ff056203120ffc00f23c24c040e2806900ba1d7c425876f03fe1964799824ba706051a0ffc75b109e1d2402e8eb100720a34038418781b60304058800f06764d0c0c3923503fe1da403741ff8162030406d9343030e05ec90881ff092e49b20ffc0c1268602c406d818703fe092c158c4e909d6489a125c7e9059a020438780850676065c07e9235033205ec908805d018a1d6c3af884f10961d4c3a4876f084a092c1588e9b012639dc03882ed25ad0ac6040805d018a1d7c42587910eb6213c3d682cd001e478413a93690671092e02e81451d7907fe38780850676065c07e802f0042484415c84ee830f003c19d8eef094e3b6c7728ee31dae02042758187038201bc9458eb2830f09d40718087001e478402e870f018a1d7c4258791142a092c33781fd0ec5036e06080b1001e478406d9301094e48440bd841f094e0cec98b845b2556061c0ff82b70bb107fe38780850676065c07e9211262e003c8f0805d01020714062875f10961dbc9cd85dc830f129c38780850676065c07e921108b64aac00791e100ba061c04080c50ebe212c3b781c503fe19649bf814683ff017492c8f3a838b0f0c769418780ba3cd47638fa100fe153c15841799e923ca432c8f5881b7116c06080b12686061c90881ff016203049a1818706761b14908845b0d9e036c06093430162061c042921102f61c3c19d819701fa116c955805d08ca03143af884b0ede05e406080b12686061c90884650e1e021419d819701fa05ec22d92ab07ea0712232c6cf0d8a116c2b986cd0c5e02047d18ec71f421cdc2a789b287eb09d402e84e10c3228520e2cf491d7a38bc040840a830f116c36286cd0c5e4aac00787151dde3b9476b8619030e01bc8a686a107ea347a0c3c6190102003c76d827501c6017450a40c18162003c19d847d018201a4719832519ea3b8c042922c818311f4058800f0676129490880c10382071403781ff0bba156c8a68ecf091a4b92060c0b108fa12940429211067605ec38781970042042c265832101fa256402e81870bba151c2328f0d1d6e3c6c03f81470ed61dc4427883b0e921d8406080c488cb0cec058847d094a0214908817b0e1e065c010802f12b2128c255827508ca172a255c4651e8d128e19d81870bba151c058847d094a0214908817b0e1e065c010810b09960c8407e895900ba183c2558275095e235c03f82030f2a128c40a87510ee603040a78ec6818302c426f914d018112ae05893291d79061e058847d094a021419d817b0e1e065c01084cb0642256402e81871e223c3474d8f2300fe2734062875b051a48ca0c3c0b108fa12940429211067605ec38781970042132c19080fd005e25640c38275095e172c23284ab119e3b1a2e5c8cf1d8912ae101807f00ba183c25188d709d21e54768881524e9061e0588f491e8e3af40c38081081612ac2a3846889970cec38a868501b203e435244af919e3ae2255cf29030e080c25144a592b2003c19d8edb1dca3b8c76b80e304ea12942ee85671d66070446744a5801e0cec5808ed901023b6c071806f1dda2c0c3d844979e364a1c76341ff801e0cec36286cf01b601ba0bdc33b249e29520bcceb70e66051a0a5c70f010a0cec0cb810b1e523a749258f0c81b717749b985d881874c8c9a78f288183030478e8eab24963d32058c00f23c20cec38780db01863b747b88085032e00bc058865923a102c606180b1062a3cb2061c0db06761c5c38a814b26020c5c06184a5094e13cc04484ab095e132c46d414b801e0cec3878179029602248c684af1dc600bc0cb414b82f2036c9a1800f23c20cec02e870f02f6021490881970186008401780fd062a07fc2ee854709de172c32c8f1b1f163b1c10184970295172e9088f351d72070415c44ef80ba3b4c79e8f251f3207041018425092f1dc441d879326aa094a0ffc315001e01bc0ff849705731c3c042833b032e03f4908800f23c2017404084eb0cb23ae40a2877110761d8406280dd249e39e20ffc00f00de1c3c042833b032e) (q (ReplayFast.packedGroup 6 0x19649c54011820e00d40dc80d7019e1b4436282470d121a1430780b11e36018418780bf074e3b1c0818011040649e412940118e1e3cd400882c704e20d441a6933515cd0236081830f00c21c3c1e0820318da094c2e4808d0f2902fe7cd80d30902122c7bc8f9d0852158423140b1806a035c34280cf0da21b1438781c5074e02c497f8499058e0d441fb81cd0b46035c344860f048e01f40dc8f09017e3a449a68f231f5209c402f830f01c22852058c035039a02c20eed371069a01da058c6d10d8a07141d38247020e116c01a80d3000a1c5c38a86cf016207741fb889326f20f040bd84d3085207fe0b9856d08c5077606b8685048e07741a8937081631c5c38a84d901620f040bd40b19e6e39e49bc80b082f71c3c63a8c6d093631a2083c07d006a4a5c10292ab020e3d8c7898f711ebe4814211861903923afc081817b0cb23cb415692ff1dee0104009873510a21f6c567922482f7072436886c5074e3c4c1028f711ebe1864366862f19a9041e3628035040a1b3431780d7019e1b443878107006a073436886c5038a0e9c102817a838b072401a41079f461cdc0e283a718e633541e083f30ce23cd4643810719ad07160eb938e806b1c3c01a8087264d062e33b9290830f14648a2417b8d8a1b34317817b1e4a3c6479185a30c2232f20bdc6cf0d8a15cc0bd8cbd195a184c9bf8f9882f71c3c2d185a51f7638c43098cd518e6195c0a7c3bf07721c8c421414b81f60362082c0051cde03963938e6a817f1c5438b84d9271a3b2c73880b1896a324a01dd2b5012d00d636686c50e1e00d401d80c1037a06ec4e58f631e263cb47b88ebf251619643178f5f04da18640bf8d1c807702c476e81c100de00ec75940b1837a06ec4e58ebf00774a2c1024035801e49bc00286d10d8a00ec1d380b1018202fc08280351caa3d8c7898f711d7e03cc32c810300c2001472a845b00d61c3c63a8cbf02fa4dec52d85dd255a151c0a7877110761e4c90b826900ed00d636886c5074e003c38783c1006a3c6c7638fa300c2080c0818c750e4e19dc7d082530bba1e542a3808d902a1dcc0a740358da21b141d3800f0782039407983c10e1e243c4898c6d18ea12742d181c50cb2127c0818f251f76080c2ee85471c52053c3b8876f1076212c39e879d0eee004c1598183006a02341668199014a3a4a082c0bf01621b44362803b074e1b3431781051ec63c4c7af8f710c32196466a41058d8a02c4366862f017e0304368803b074e1c3c1e081051f461cdc6394105817e02c406086d10d8a00ec1d383c10d8a1b34317870f18ea31cc32c8f250c2a3e62072c0050e1e4d2473740bf8162030436886c500760e9c0078f2d1e6a3ae479e84eb017e4d7c2ee85471c5245342ec80051c9a019438b86cd0d8a1c5479b80e11cf203942698627229d0396023808301e607ac05340bf9e7a38ac36686c50e1e3ccc317828918e632f466a83bf0772169439192a281631b44362803b074e001438b87150636091c05f82491dca3904773806501e6036404180b1020902fe18d86d10d8a00ec1d380bf040a01ac22d814b264a17742ad80e5255e122c7b4414b848e0c6c36886c5074e1c5c38a80db01e6036404184d901ca3d8c9bd8f6512fe39f2072c70f0782244a06dc6d10d8a0e9c002870f1caa224c90940bf848e0c6c36886c5074e001438b87151c9a3cd403280f301b2020c49e89290163136424d891a807700ec05880c102ce02fa060d363049102fe00286cd0d8a1c3c7248e551cc239bc1e086591a16224c945862f0b9a3972058c03b00ce001418d80f7040a036494581671c8200143878893273a395201dc0051569003e007830b06123c4a007c0e51e59001e159800d0406062c78d85a31e4500160589239000e0014058833b01b5001e00280b10676001c042832300d248d4387922b0819001e058800506761c3c191841107324c0401d9271094e48e415b400586761c3c0a580892446052c04480b1001e1c3c0028ed9063e4d9a002c0c1001e3b6c76b82750296463477184930162478436686c5017e001c002862f0e762bfc56592371592487a05fc03b016602fc058833b0569052e058833b0e1e05ec0428197005a2d14387817b010a0cec0cb8019005a0304058800f23c2061c003800502f2493c91b81ed1cea08f41bf814b0cb20b44742414b8e1e021419d819701fa48d40cc80b12462030401d80b31d3a052c01c873e830f02c490883270cf905ee060803b016602fc058800f067601743878ed71db609d40bd8087066a0c7c16582cd081a07f4926417b801e00ec05980bf01620cec38784a704fa3b6206dc18710e500ee06d80b100760cec3878323081a4c040bd92850e1e02c419d840d001e47842538ed906020abc1548edb0d0a3ad41a888c482f702c401d833b0e1e0c8c206806902f60214915923482f702c401d833b0e1e0c8c20883992602003c77284a724de3acc0608edb24ee139c67a8ee2807702c436886c5007607fc908817b07464a020ffc0e30162003c8fc403b81620cec36886c50e1e07fc17f8411007648441d1403b816202e40078ee51dae0c0c18483111db63b6477792ff09320cd41238ed51ce60b34773803b265e12d493441ff849602c400791e103fe19e400341ff8e1e07fc042833b032e008405880c1064e036407c8ac68497) (ReplayFast.packedGroup 6 0x3620eec29501ee49f20e2c29500d21b44362893b02ce0e820a4c70f19ca343c1d58bf8817f33d40028e5d048e11d473240359ee24c047968f3f000a395438a82930d3e3bdc17b868f059e2f5a008c2090481001e36886c50e2a00440038edd1dca3b6c01a914d017e3bbc350839f083a052205fcedb229a3b9c0028e411dae01840408edd12b2107405f827d0382059c75940bf8ebe212c3c880be806b001c772808100223b7477680350e4e3bba01aceed000a390476d8edd0da21b143678035083a0e7c21384170b92170c63f8c830bf2039e0b3856c806b3bb476e806f1dae01844ac8edb1dce00d43af884b0f22107405fced700c23b7436886c5073e225c20b891912ae485c1908ed8800f00440038f631e263cfc1818061000a395403e81dd04e602fc0dd81c4817f07342ec85df255e039c26f80051caa03c413e875b109e1fcc349920d09fa07ac16684b5017d07767b686d10d8a0e7c2d180051caa1af40b98f690e161c1466141c582ce3afa06dc3210d1102fe9588e7c800f01f40088005037a256400380bf229a036c7308f1b1e923e8c7cd806109ca039c062875f10961dbc0b38a371d8d036e00380110e2a02fc8a686a10da21b1420e81c501b60e7c0a4c417191619c442940db883a1c548a686a10da21b143878e2d073e036c4ad83f3029105ee1f9817a838b25640de807d0e1e3d647928fad00c2137c07380c50eba1d7c428884b0eea1e643c881c5010e105c13984ad240d07160028e6f01e206f403e8f3d2612080c15982cd05a23a4c9588ac503320714758418b8316335a0a7c5a510850416002870f1c9a39941e08659227d02fe003935703ba001c00886d10d8a02fc11e81051c620e7c0a740e5800a03920eec0110839053e20b80da829319c463b40db87ee169438780db10a5041e387817926063bd206dc657029e319a05fc1051f7502f60308252811b021c38a870f017a0b1a003c0110e2a1c3c003808706420b1c165802304160bf407580d90022001c04383210e1e0b2c10581fd0062008c4ac86d10d9a1b1436781c9039a1a241d3860f011a02fc0ff862a817f07340e480051c92224c73592bb1c7e0184989824d02060792046c60f03fa00c40118959037a1b343628f111d7a018408182530c561e5423188150a8e1dcc0a44007837a1b44362800701ae1a2430780bf1e363cd40e481cd074e3b1c0468fa0817f001c06b868900221b44362870f0d9e07240e683a7017e0f0406d8173235215b40f083f70b463ec463c858118d502fe0e681c90c1e25647948f0d1e763ae403085a302064c4c0f2827704a1001e00886d10d8a1c3c0038f49040a3cd201ac0e709c60312003c011006a453405f824b020e09b4213824b078203e48a68959037a168c00388510f9e105c0de932c800f01f43ba879903ba001a136d14d002200144498426820f0f040088959037a01f438a870f05f2041c16880df16fa230c5c185a3093a3c8c06282030f3d092e8a6823c817f453405f423d820a3d5a01ac0110da21b1438780351e1a3c44102c3c1073e1074058c41718cd00d60088035016217642f7823d040a092c136427d89be4b12136c0f103d64ac2125c203078201844ac81bd00fa1af436886c50e1e0b34159879b0f320e7c385884b10a21e443e7932d242e0ebc63c420592b23ca479b8f3901ce081211ec5dd0a8e17642f785bf12b21c5c38a870f05f2136411e83c104963d3474482d117062df424d8b788497137c1258e7b1d1a039c7148e7108e64a4a125c4df07821c3c07084b51c522de41689260847b25647948e791e6e3ce406f820589be3c5c2398f32816301844ac81bd016202fc1e08203020a3ea426f80f100fa3d5c07380c50eba21443ba87990566077616692b1158a066475781c58202060a05fc1051e7502c638b87150e1e0be426c80b10782041c05f8f4d1f520b442d18b7c820f3a44082c5a3084d02fe38784b516f233bc16885a31ead02c636886c51cf23cec79b85a3096a0e7c649403592b206f403e80051c9239947268e5100c2039c26f83c1040603143ae88510eea1e6415982cd05a20b3c71b8e450106014456280eb1c76029408081990305004601a80111dba02c47778727266102c676b830f00c23b9404081b901ae033c38782470d123b9c30784df01624bfc24c82cb1daa39cc0fe827103b902c677282471dce137c06b86890c1e3b5c0028e41037202c407080bf1ce502c6187806104f64d2a008c03501ae033c00286cd0d8a1c3c08380111caa02c408281c51e5907760709218820b00440588f71006a3c4c7b181070da21b343628659020a0e9c313861319a904167b88f1308b61b3436281d726f6189c3098df4816300440028e55006a032c06b80d3019e1c3c34280b1058e0b2c1a6801b00ed02c60078011006a035c344860f048e3d947898f63000a39540588e7d017f076c02380d70d0a091c06580d303b902c626f920500c201f40dc80e104f64862008c107006a035c06780050da21b34362870f002202c473080bf074e041479a81c5859600c40e241059f461b34362870f078231d433b862718e502c601a81cd0da21b1405f83a70022041c22d803501ae033c366870f01620b2c0188105038b189c8a540b1a6de0f0405840bf8022041c01a80d30d9a1b140ab862708cd02c63878c7518da))) (q (ReplayFast.packedGroup 6 0x94e3738540849b1b9c29e424b8dce150a124c6e90721091e3748394847b1c3c1ed42058e1e0f5a0ffc70f07a506460428190832b02140ca41c580d6119a01ac493006905260438148832f1bdc8d4418b8dd245f20bdc43122e905e6034912a800b00147374145800a39aa08fc0051cc1041e0028e5881fb001472840f5800a3932062c0051c6d030e0028e5481830c9c06c40bf90821e9a049c66909a502362f8916880ef00c4122406f80d611a201fc275267500d691c8006801f17145d44007800a1b4436287150e1e001c0bb9211001e10741d08193006a39847b18f4900ca105c633803f26023cd415580c105f20bdc02380e9248900fe36886c5000e48441d0800f083a1c3c01a8ec71e923d8c20b8c6700be0c140bb81931e3628940e3924f1d0a037c01f8f35011a0c8495c8fa2807f485c1559248806b001c0bb86d10d8a48441d08193010a001438781c7032e008401a8e5501e200fc9808f2d0cb201bc7b8403f800e071c92780351cfa48d40d38ea3007e05dc593805f001e3cfc3878085032e00b40cc80810da21b1490883a10d9a1c54789827300ee3cb416583211ee21a7c313868f031501de18180df242e0b443ac4035800e071c92786d10d8a48441d0800f083a1c5403b803526020be405f8093052639d4060c70f16ce0fcc5b24093800e4844007841d038e493c0bb86d10d8a0e840c980770e1e02140cb80190126030a05fc0072422003c0e381770da21b141d08193006a4c0403b80f10e1e02140cb802102f201be19280d8806b001c0bb86d10d8a48441d08193001e10741fb849d00ee1c3c04281c7032e03f491a924f01021c5c35e87150d9e00d44ac80c309b245340b9806f0e1615b40f580c1028a1dc441d8761018a03d406f80bf1d1903d67ab8f510a96449465b40c18d8a1af43858ebd1d9e02fe20b91252245024e38b871501ea136203bc081038e48d40d38199249e48440028e511c7e4b1c71b8e3b060a017c0e0803f00ee024c3aa88510eba09f40628e6509d245347354077800a0b3416887e91c99003e0038177001e02fc134836b052a01da05fc00f00d2001c90880850da21b1438781c7032e00b42104077801e4c040028e611c9a02fc32c8e6e801f001c9088085000a1af436886c50e1e0e9c0e3924f246a065c0d3802d0292003c03b80c11caa39f47518f2d052e4a341c88ef725de05ea060c0850e1e071c0cb802d029203f491a81a701ee493c0bb819324221c5c35e87150d9e03040e28107023e45340b9853f03ba136c061935683bb00bc00c8454838b071c942417b870e2d2a0a4c70f25b901de00381c7249e05dc90886d10d8a0e9c0c987170e2a01dc7b18f131cfa3cb432c8f71048e3d9426c84b504f62ba203bc70f010a071c0cb8019004248d407b924f02ee064c03b80c0823f00d438b871509b2030c79a8fa31d8e3e6c742807f0382051427280e124fd041e3878085032e00848b840c183d20fdc00287170e2a3984726849b0cb20304737824709b10416382912281cb019403b40c387ee126c060c17b18f502c60259158806b017c0308eb6800f001435e86d10d8a1c543878007260200d41248e271dba3b947208ed90182196c19280b11db6030c14992e90e12107476a82f7071e3bb420b82cf020a2d3c39285a116ee0d941ef884281873b6c0028e411dba01a436886c5083a059c20b83a104c62b9c104827f1da902c601a80072602030467a8ee3048e11d47734035800e4c0400286bd0da21b1438a80b11caa3d8c79680c31e7e03941498709083a3bdc17b838f059e04142d18f6d056e3dc432c8034820b2d5c5df83ab17150396058800701863cfc9808f2d1ec6001472a86d10d8a1c540b383a101ca3dc432c81051dee0bdc167827f159904160028e5501e201a492d40e59e7e4c0479680690e2a0c9413182091dee0bdc97482cf04fe47f47b640c3800a077472a40b1800e4c0435e86d10d8a1c5408f80c30782041407282930e12107417b8149020e453435282b7038a059c1d080b0838b1c3c0bc8f5926721a3469141498e1e3d240e28efe820f1b4435e838f07820524083870f1e12071620b82cf16ed05267ab81078b460522082c0c30782047c00393010da21b14072810502ce0e840e2810701631c3c05841c5864a1b44362870f07420fdc97481c501623d220e2c70f0b463d5c1458ae4820b047c20e40e581860f0408f8007260200143878e5101ca1074082841719c9041600291631c6503960028e511cc21c5473780e5229a1a8408240c3800e4c0408f80c3037a49bc00286bd0da21b1438a8e4d1e523cd40e2826905261c2420e82f71de60e3c20b81ff158a3a741c38c1702e64a6a0ffce791cea037c6b48b8b118e127490741c5800a001c9808e4d023e3ca435e86d10d8a107420b8167074205cc0b6870b0722323457383ad17bd047e003806903fe4c040de811f047a0a540e28715040a0bec023928e840b0a5407b8317040a0d7211ec3c1062e01a4002870f1cc239bc0728659039a2574992411f800e4c0400286bd0da21b143878e4d038a3bcc0b38eb902da017c0818a37071e0e8474e876b008a0e1c4278bdd17ce1d940be811e840b0a5407b80690da21b140b383a103c23a5401488da83ff001c05f81dd852a03dc18b80690da21b140ee801b002e3a541d081e58392) (q (ReplayFast.packedGroup 6 0x1e942ce89e48f4b15d43d98a1100fa02042e187b1101620243fc8427103217842cd8595133626cc28991930de611ac2a9478586d61f3a3bfc31f081d1cfe41a83910f0912f61ee881488b310c48bb41ef80fa020403d81ef13ca11643bf899b0b6e261441689c888b311643d98a110f4a20ca0f7c4bd11aa07bc1f783e7111207c44ba44bd93ea211c3d98a110dca020403d88270e3e19a43338985141a282c22184bc83df211c22c87b3142227d436f81ef1336111442041ef80f601fc12686d703de203405f884f0e7e0b8a423c5b10efe266a419c99b049a1b248d448278f6647bc5084459909a1e944cd88270a76116446a86690f66284437291ef0e3d1e964e4807d010220cc39e4459904e045c21e884d08b2266c3d2890107d61b8442584970a2627223d2c827109a11644cd87a507de04bc44448419096211a3d2c43d0f6628443d2857910811e9641381170ec71b84425849888b3015c21e811710de01e4225845913ea1e94480812b00660dc43b1884f80f601fc171821d23151d8e3b187a08f4b01ec03f822905c61e943da842507161ad424f44bd89ee12f2426c985087a020403d84c10fd61d8e19c87629093015c229445987de0fac444813d1201113e227801d08b112f625e87cd0ebd20e607780a8904f209c4cd807d010220e4424484b87260b2a41cc827133620ce419880b0ff21ecc4238a108eff1ecc508883913ca1dfc2d9880b130a1fe42208846907301f4040883910931cf44e44847a32621064d9883b8df246a241cc9c910161fe42c1851308ce20ce22289f4904f01f4040807b1392209c2db85b1130a2794416c4f50f6220341ae84be904f09cc36487b323522842412c35d0981207e2e185e2903b0dbc1ec45af8b9216ba40ac3f30791204e1b782b0901f0dbc12448058cda1ca2330d1cf06721982401c1590ffb1c042b947f386da1f5a3f8c70107411fbe1ab869e8fd3146c12947e385921f7e1b586628fbb146c13947db86da0ac23ecc3390f411f5e380815907411f4e374871e8fa315d42fd47cf8ce219823e6c3390fd51f063d785c50f7f20642f047b98e0205642c7856c8f6719244fa47b18b8616aa0f7c07d0102143c0f747ab8a261e9e40587a38ff211a23cfc31f08191e7611a86bc827704ec125479b8672473a3ccc4f30bc11e5e2c28467087a137427985e68f2b0d0c9b647938d761c7a0f7c5ad1391077e0f781df01b11e4609e82b08f1f04c4139478d865e0b823c5c11d03451e1e1ea82e28f0b020403d84f7097d1dfe03e80810b62272439e899a8eef473c1b292c107951dd61ae880c8ee30dbc0ff476f86a21a823b5c36507951da610582a88ec7282c3af89f48ec3020403d875a8ebf020403f87488ebb0d2c20e475b89f212fa3acc07d00f60fa40d047559032178a3a4c6010cc51cfe11489008e7b144c2d6473b80a6029a39cd39f245e10ac8b044a780be153c25387df028d1cde37482428e6b418c30c905c8e67011c0534731847e09041b882488e4716dc8f144358b721c7a219c31906bd0c2e21a84330db1062603f830b03111c4e560822a8e1709e4160470988364a52383c1cb01b11af61b6918a8d734bf404a469b83661c7a2efc31b0bbd1a3634c901c8cf3005c07241e580ce079233ac69b0e3d19be06e8037051e01c232dc5b70e3d177e2ef835e8caf103430bc40f06ea0f62306c3fd01b1052e18c81d90295177e332871e8ba3012c07245cd885a11522e5cabf0789169621491748b430ae45608250861b0c34160457186ca0f122a2c4b90129150e2db82728a8310a42ad917488a310a4228453f8062114a29ed179048114e6372871e8183076406045318a721152297d179048914b61fa82ce861b1e4c18683b08a5745ec24f4111805a0444124824489fb0b0456082b889df03a407244e98852114a272c0ef09a202a2270c42908a910be01b84de885b10bc21686d885e70bcc38f44df80e2233415c44cb90c21ca2257c3c30bc10e9607c8508873b0e7436583a480ef007403b403b80f600ea256c061142912ae0998570894f13a456744a58e1e46421b0c0f706c1128e035814a894301ec450407180ba01c224fc6df0c19060e03e8182812f01ec04b418580fa061222fc06308bd093e030824e84a30184128414780be051a0a6c05f0299127604084a0812b01ec04a438b8dc60e2a24cc6e10a61125e370852e88d31b8429644678dc214aa232c3e72241118e4268846884f21344014425909a2092210c8570f45107e42b877e87ef213c9ac42c5909e0b121fac7d90fad0f6e3ec87cc87af1f643dc43d58fb21eaa1e9c7d90f0d0f0e40f881c877f207c4074395903e20121c9c81f0ff90e4640f87f0871f207c3c2436b908220ca1aec8410fdd0cee42088268673218c4164311902a1f02186c83b0f7d004e4288012860321443c542cf90be1c4a165c85d0e250b2642d8712858f212435c40138e6a004a162c73100250b06030830c8573040c02f9252856f01a474a42158df2085215ac08723290ace0439196815b020c05640a9810602a2158c6e90725098e034826284cf01a4133426580d20992157c08705950ab604382c08553021c1624289810e0b1a13fc087227909f604382c884ef1c3c1ea42738dce14fa0afc06702bd029e04180a6814b020c05240ab810602aa136c6e70a89) (ReplayFast.packedGroup 6 0xfac3cd88dd810201fc3e748cb80f601fc32289891196199450b88dd1d6b1d7c11483eb0f0e20da465c98900f601fc465822907d6261c17187d90ebd262633386691311240e1ba839e91df020403d8eb5120a199448188ef11f63ae63af88351d6f0e4422184c09d6b23ec318864303de469c4854eb3805a00641214eb18212006401784551c66114a757c39d12853aae36a862a9d4f1b5c1d14c6986de09da148c29125ed080e1018c68911322241ee83e314e13a8e22489589d430fb41f78b629d3b16c413941878b92061a74dc6450c76193c70a4e3fa31211f471f4e95823a213a2b3c7010ace0e8a749c6530c9e2cfa399c0e90e653a4636c842d1d1b181c0194e8987b2104215ac21105693a0e01c80e300e139f610482669cf7014c05249a9803a45d24c9c9a9132615fc4c649a98b0a15ec4d44e778b6e092a73ac6c10d7615ca739c51308cd39c63d788190bcd39be8e285e69cd701ec04090429c4b019c0358e250ad53996244848f221139862448f729cbb38ec80484812029396603580690dfa18aa71dc4751c75025e16c80969cab1b5c728c6cb0ae5393623c848520113926244849122152ebe1848bae93371c044cd4e459cce11e472d4e41804a005437384549c7f123c24891169c7711bc80649f38c7a19244f94e378da61b1c2b7462d8dd2451a314c62d0d8e18a2719c5b70fb938c635b86b10aa538be37687289beb19a405184dc99e733cc8e98df51c5138b637992a49c57009400a84549c5301ac0328475091e4062713c51108cd389606985d89bef01ac033851b0add37d606986f90bb535a6035806700ca40947e8854d2031348e342862c99e733cc3864d1f817a2b040a34d1d81921434332850899e716542cd857523aa469c67989369a1b1cb4257c4af10d534268dc84669a0b0d441204cf580d2019c1b683a299e724ac490891d0a2246d42f08801102d33be39b82fa99d31b4c36b821a99cb0abc671c37504ed32f60668688830b04040cd81848427084c1314c77882e0a2c19e4c75814a451c0544c6d81d606a40524c6b88721b62634c3090179319e374915c97bb164c2fd4bd785920dac32e4bd386d620325e8c70f0e3d2e0e28d8b818e021b625bec1cb121d2dee2e18b650d661abc32e8b79a3da1ca25b2c5c311862c5a294c6b30a52127a5a2c3ef01222cb6164835d09852c9e3808568962f170c2d34acf8cd2028c17c49c18106021c1a5823505e924be2f885088baf175c48949299412249631a8a12923f243408e8890918317142e489c090fb13d42f045d7959e251c48f89290bae07a443e45d782fa46ac49788c107c2033c04285d7124a4be42e083bf1dd60b2a48fcacf128e24a42c881f110fa247c4604b038b3a46a22c8c5911075247e0be80cf010e021449285dd0b92247c84a4abf8b662afa580d12d0e552bfe2dd84d895f70d5c3524ae58cda1caa567c0d1019e24d43258643113e25041ab841108392b362228466957f199455f4acb8106021c1a888e89593045c0db4ac78b62162c3ee4ac3859e0f4c0d14abf8112020c27f84d8956b126c2d34a258a2611a2505c49b0cc5246e01b80708237046c01380cf02be246c2ca89469237033c013815f0236282a474c66705f11d461b587c88237046c489891b10fa0f8c0b0875111d21b7446082cf07b60f2c48fc2ab12790ec61b5865e8237247c08d8913076228941f9891894ab1e6c32f491f9236247c43e4a3790c21caa512c71d0106021c1a882f8930b0f844c2491f923e244a50ac2c90e8a1a5248fc16107c61b743a882cf07b6247a45bc64b0c8622da4e2c23505f5247e1e388e982fa24a208dc16902351d461b18365049223a21d8c64f12810c4632489c4823724a4067802702be05843ee891b12260344042811b080e21f448f891902fa0fcc2c39098823707dc20980cf004e057c0b087dd1236244c041808502ce21f40be891f142a419c81c8fdd023a046c06e8a25076201c41888750944b0344014808504d209e413190909423143426c4a0d8b8616a248dc913004e033c0af8169141a284448d80cf01a207a4203491b83d2246a508c083010a1c740b081b69237022400391b314221ba438f81eb0b7602240438085123e24bc48d8929127a161424d90df21fe0f048504a15923e16144974a1192320eac4744a0d804e033c0b4815f141720ec4a349f58a2627963d18858939f212c23349cd863a084413249cb852200424e4c31704120a4413249c780a602a24d9cb1d08862c5a4cdc1590a3609348a8856e930b0aac2e54217842e086436c497fa25215fc2e0875590121d524bac133048d2576378872a92b703dc0e680d892b3180424f4957921e036404283d8929b12d4259902892771884133490f810e0c7c06c4901822647c246bc0590065235630286ff0db1233e04d82f8919b156c0e248c78cbe23161f882a503fd230e1df886b101a0dac338865d11531ab439448a187f20dd40ff48978b361c32449c5c52369222653183e919c121be288857708d1218e2ce870c909f1444427485f8a2215dc2e291c308d121762bb885b8b8a215e97d88538bc621461e1886a909f15dc97d84690ff2219a426c12f0491211e2dc878e90831b2c419c137049120b63658248904f16c438f48158b6209323d9c6710e551e96085819083df07bc4e487b31422)))) (q (q (ReplayFast.packedGroup 6 0x26e798809b05da3ce4917842b004a1c3c26e85031ea1026e9178f31004a0bf404d84cd1ead3d267a68f489eaf1c3c7a8c71f1e672df47994f4d87ca04740d287810ff221bc1d58cb69e932a6c55d897f15253d1e1d483ab168d3cc6917802f1e613d0e1d58d3c9e7f29f43248a769e7b468440b4f3b94a219245254f37875e2b7253cc4ff0e71201e53c8d5b1a7a354c3d888070f151f7e30087df10193cd615d808906a248bc012802f08563cc479a8f371e73131c3524f378e1e1c7c26e86c30a06183413b4f358e1e022404d84cd01b21c7c1fe8f338d8609da798c1c70321077e18f81de9e5b0f7c3b54f298756250a792c3e50a5b14b420c4ce18dc633e476c8ce09e1b3c346db4f2387e6346a781cc771e06198242bc5c50aee0fcc42b4f21823a21ba78ec44523253c6e8ba862e9ce315dc08e8e7110dd3c6653685cb86ca172a78bcc770f36386a789cc770f3636d2788cc770f363762786c3ab1a713bae371811d13c93a567758e9514b204744278f0b8756351a74acab11d2a376a784cca71dde3c2452d811d109e0eac6a44f0995763a546f04f038ce2315a77fc3e9147d3bf6606885d18113b8e7718d3c9def0eac70d47778dc61ddc67d4ef58dba1b846174ef38ce62572778c05905f91e1663b82c90f0a3812773cee714eb0fb41f28a749ddf383c776c3ab1ab53b9e7738eeb9c0e3ba61d58d589dcf1b8c63b4a6987be0fb45344ee58aea46a2771c3ab1b7d3b8662a8edd8c92318a76dc3df07da29b2600ca4f07c630025bdc2cf05920f6c1b58b7a9db30f9463b4b13875a2c4a76bcc770f36359276ac3ed07ca29e2769c44512b129c676983ed07ca29c2769ca4507d2301a768c6df18ed3b2e52683e918253b1e2be8d989d7f303c3248c169d730d4420e4e6b84220c741574e49888a127a71dc645157933be5fd8c49149233bc6264df5a4be1caa531c3df07da298a5fbcc27148a2fdc6158cef8dbe18041f187e298ef18043f14ac38dc20fb408e8ac298eb0eac6b14b8386421a125bdc6630d6a18041e58bfc93f32ff41f18a4a93370fa41ee8a4093132ffc1f18a4c927729441f18c028f371e6c3e741bd8e1e31d20c4c1bd031104460848110925f1c6467748d9860a31da469c58f1335232e0e184a6807f0c0c01f489587c6477204bc041012d1e1e23e8e3a8e7f11f472447358ce22dea33ec6e71705151607085448b5f14642d744ef958e389225fc5bb1be91286192893a84ff0374250427580fa0204772918d1dc601fc76c93011dae4e5477786cd0d8a3b2a138c0d500ce009491780690cfa001a137c3df04e1011e02384ee84d70c7413f40e98e7e23bc1378ec704d61e1c768807b01024184477873f04de232c074873509e612fc44a87ea81d301ec03f80812092199c15a80cd0552006c105903f04ea0d64074473580f6020482f873520ba01ac03d807f0102412403e903711a6418c35193a303a21c9c829473580f601fc04090490cce0ad422d8e6b010201ec23b8fc100ca234c39a862903dd234e03e807b010240dc03f904900f20c840e380d8853b114c1264275853a09d2456c6030cc51e1e477873f1da203ac3c3489580fa020403f91a106721d7c33189c311171acc2d6478784de222c46584b1015601f4040807f0f0e06a48494787896202a40288047003602ac15a82a9062a1e1c14e88948f0f01f404081a921111d8600e84a8853b089c11188d284df232c040807b00fe1d841f5826e84e301f403f876a84d71cfc47788cb010201ec03f8eb904d61d84137c98913f109ae477873f1d721b8c03d807f1da209ac137821d059e1e1c46c426f80fe0204856807b20921b8c4658ebf096209c4056804f04dd09c6040807f00fa424c03d9049035a09be1c3907084d73b44477873f1d8e1b8c75c8ebf010201ec15a88ad019a0aa400d820b01d20d640768e6b207e09c413a40e9810201ec0748e6b207e413c135827501e20a72074c8cb096201f404080e904de02b2456c8ef0dc6232c39f8eb91d7e0ad47688ec70962020403d88ad1da624bc1058245009601647e0848920ad3b4e03e807b010240dc0e983150552008c9d1492f80f6020481f807d206e074c7358079209e09ac13a829d00ca3b4c49786a29da70c8406c48ad856a232c258807d010202ac054801b008e0144154831504df06a4847908904de225614e8275915a08a444a426f84de3f8c13a90b284df09ac1378ffc9da323bc46584b1273d3b2e30c862f03dd3b1e37188cb1d723afc258866a9d7f199c4ff879b0ebd3ae61f5876111b3232c040807b11163ae4469488b9196020403d86671d7227fa3b0ca170cce236239fc8ef00fa020439f8ec70b7e3b2c768873f119601f403d880d10220d741e9876113ce07c475f81a111153b2e39f8ecb0b7e1b8c03e8081239e4684768c5ab13a13b2e1f289769d8f23bc7638eca9d9f0f941f588c89d971cfc76589e711961b8c38e807d010201ec4e8897707ca0b24165835d077e12fc39e84f3133a16642fd4ecb8e7e232c3b0835d0dc625dc1f282c89d8f23bc39f81f713ce1cfc46587610fd6468403e80810f622742762c6e307be0b2275fc3ed11153af61f58eb784520b8a4c4c22905c63adc3d448dd80fa020428785ad137d1cfe46e873f11950b8689c82e09197232c37189830cd2199446989ff13f2) (q (ReplayFast.packedGroup 6 0x1c3c15284930776222c49d898914a61f7c5414a538cc618043e78c56931330fc6238643188924ee2dd85388fbf144c05185bb0112124c41888350ff20efc39e8177036e045c24b843d097e48bc01287de91171c3c2dd8c5518c214e43218c628fbf03e43cbc1db01b10eee15d83ba8edf13fc34e472598b21f7c628471184ba18a21ddc70f0b7602249178025085612fc28180d90e3e063436181cb04ed0e1628985bb1e9a202c40487f910321e5a163c3bf10d61ca20cec4451e61026e8c682a50926026c392888b033a298c1f683df14ce0b1c3008a6a858f144c1ef83ed0cc620c441a83bf0b4e3d342e48a6914ca44dc1c28575164e294a0cec76f18022624445871126ee0a942498bf713f2144c3008663106a0dac1df873d033a29041dc83bb058e19c439a86ed1ee233bc49d899b8b6614e20cec49313120a9444589f90c02198c41a83bf0e7a20c43fc8513033a1dda3b7c9891336222c9bb82a509262fdc4fc86010cc620d41df873d14b605f43b78a4294b72fd43b7cf4d0ede13fc677498997f20f8c523488b9db62622392c09b054a124c4458a9d0e4a29b452d4a8b8dfa15a2536c6e318ee1e6c6da8aaf16f6346252dc6e3054a124c3b5cc770f3637c2392c09b11164ddc735918d054a124c597876b1516144c53683650dc62ab478c91cf14b646842d385c90e4a2a4c42187010bfa17fc3178ab28ed70a94249876a90971be42b4476b8ed61b8c67d884b1a2d1dde22284968ed705f43b587cb077e1cf43bb4b2f8136222c1528d0b1536368c08e8def06ca1b8c42c91cf0f6a4b041c58571044e0fc41f98b2f0eba354a5ffd1a50e792dee0be873d234a1daa54ed3770d3e0c5454c488b81362a72355c88b0d521aac3318bd30b59222e8e787e32342222a54ec2a509262a745fb4aa78dfe0e7a54ec6e1239e468454e8c7716f62ff461f817d14952a765ff8c43149a05f439e4a99855e2a5e018922e950f308c7ba8c2a94f7144c2c28f4d070a202a52ecf69148d293e1d58d52936b0e84087c1cf021e0642487c6b708d122b607c850c8703144c41888350ff20efc7d0434f8a4248ba04dc34f01360aec8c684930d0a0e023d1c3ed07ca29f236dca5107d2305a1c0c2a5070216cc15e82bb0e1e44dc38f86db0d861aec35f8a4f121e22b43d18f1307da2a3c3218a868f471aec36d89b50f461e6c2c38a990a263eec3e747a387da047454b87e30f4621624dac6bb0db63c5c1f68a9f0ce23ee42e48a950b2615a2456c2a5136a22b478983ed151922b615288ad14f62abc54e86010cc620d41df873d14ba05dc1fc8ce4915b0fb408e8c77152e37c428984690ff60dac45686251c252a5e2ba857b0ad23c424dacabd07da3c5a487cfa9226e243c54b8fad226e16cc1f6811d1f4e144c42c91cf0ff24684234873d0aea15ec0bb85fb0ad226d413b850116f92a5e6fe8abb0a260fb408e8859239e1fe48d084690b4e15d42e485691bc1243e6fd890f1c46144c54b84690fea468439e8177075609dc6b783f919b52a5e2ba857b0ad2377a527c3811f323c0c5278a83985a30bc3218c26949f44dc5278a8314a2190c5254a83a26e2a0c54b87cf0ce21bb441a836b077e21a439e8f930e552a5e3218c3e9507311c28987cf106220d43fc83bf0e7a169c0ce85c908d22a0c61d4a4f988a293c62b85130c02198c41888350ff20efc39e85a7033a17242348c39150715d42b443819ef21b8c7cd8a830dc63d443c283ed15522a845538a970f9e1bb4300851310620e042314f519ea23e247da873515313eee41883858ff20e142344a998c862a627dac735153d3e2637183ed023a3c5c3f188590b0a1e8e35987a29ea33e247a88aae9f131b8c1f6811d1e2e31dc2c28f891be13e6e7cd8fa99b7a36fc3218db29f373e6c7078e0d9c06190c7064f9b9f363ea455d8fad8c862ab27d4c6e307da04747d1858513ea3e9e3218dee9f4736e46fe4f9b9bf6243c71187a79e9a144c2c287a69ef33e647bc8f9b189231443218c4e9f373e6c7ce86430e6a30fa7d0c73d033a11a27cec735188d3e6e6228c570fbf1f7c7a64f9998c631543218c6094f71b8c5578ed914f53e5e1d58d649f270fc47c7c17704ed3e2e2c18f898f563d32425c445023a144c42584969ebb13ec7374db9a2823d325bccf5d1b72369437888ad0b862de27c2c36304ed2bd66268c611856310c62d85c31e9a2bd47bec6f10ce61ca27bccc231eeb30b439a8c249edb312c31a8c48950b30fc620863118892a0e78983ed15062a127a8c6e30c0231dc33183ed106a3d4454e4f6987d2302a7b1c40507410d3e917843901362e0c37282bd05761c3c8c6871f0b6613341a783611ec53d963228e0c9ec7474c38686fb04ce05cc7afc2a105ce0a7a1b0c6f70c490d3e1a7922f003a0af4121836105f92ae61f28f12921f2ae408e8dbc869f48bc012890f069e07849d1490fa45e009420e83fd03e6243a541ca830e6a2a32704c6710cee38227aec6710cee36e27acc6710cee31727abc3a9167d3d461df8f4d8a262c5a79cc4670aa611ac2f04f338a461b6267fc51319fe1cf2798cc43189a318c2898585162e33fe8d1846685db016422a409b9e62026c17684c7245e10e41a68353004a46345be82bd057609dc67286cb04c633fc34e42eda45e10ac174802506a61c3c26e8f330ce9) (ReplayFast.packedGroup 6 0x161c2344c1f96be0fbc3708b5f18aa307c22480911a7b0b2c1c884c09a2f01440534ab999562ae45f14d0b985e33ee3248c26905320a441583d707263396672838a99df0eac52f4b0f875a2c3a675c3ab0999339e1e983f507d20f640ff817707e2068420c808b06520be2672c6b7092d338607780a699b719b48d84c618dfe05642b94c458cee2c3261ccee318552c4e1d58b12985b0a8c39982fc97f30ea458d4b07875a2c1a56bc3af15ad2fde1f8841c965f0eac6b04a759c0215dc6ea4a73869a1a9252bc51113c925fe27a8e6e919f1c3c1ba88d4900f17148e3479b875632aa266c3a9166d08360028b650f36133417c82fb06860d3475988070c2e0744917820d0ed5185e0c88616900f07fc1bd83b904851e6e00293a101121e6c27f8bd117f21b0c46781fe8f371c3c29c8005231a124c3cd922f086e29244038a5712fe328252bca5703a2075472883d894af07fc10286cb039e15ca4bfcc9f195625fc64e4a4782ee16aa403c0050f3648bc2158b2f09ba022c52484370e1e14e45b2918d09261b84523880714e629d452b83f103a207541ec83630d9615cc5fb8c2d0a263a5430088430dda332a616c3ab1bd52fe60e381cb04092cbe00e803109922cbc17c834d125d29d6387853914e6292426e808b14ae0fc40e881d507b21b2c2b98a74958714446e24a758dc20b2c8e783bf225a3d3497d8cac94af29cc524820502ee295a539c3e514e629d252bc6e115860b2c1df873d14ad29763368b0c900f00145248b650fbe201a524c375080a07fa403d22f086e1c3c29c8b65231a201c1f881d103aa0f6436585731e11201e387853916ca48bc2158437231a124c0ff82050d861b2c0bb81cf165e15cc26e8eef01163d244034a478f3648bc21b870f0a7200145b2918d0926291c1f881d103aa10141ec86cb0ae629746068a4918a230f461983e917f1297677e8eff0dc20b2c1df8f4d17cd291e917842b0e1e14e45b2849303fe08141b186c306ea05dc5978bef09ba022c5f486e117d6180452386db14ba1bb4289919f1e99291e37082cf05960f4c1df873d0342291a3cdc0050f360f64600c6c317a12fee37686f11c292fe62e4929e97ef353c5348d4497eb0ea45174a7387da29f453d8a7297af170c9524b658e1e0d4417b82f9099a0bcc91786c3005e0f640ff81d103212cbe38784c90cea0be2467c795119e0c9c3504b0d8c022f5a467c795119e036257ad035207a1c9c81d4ab386a21a9254ec4891c692a6632a863d16712a1e2e485a6950b10944ac4a698de617249524a4f96f6334a427cf471ae11f7e76a8eca8f37172c0c847858b8a37121dcc01d245d04ee2db844d02750d3e36e86df18b1026e4728f29122900168c682a50926026c2dd80a3069e2a740c985cb23e206dc0f481eb02de05842b5800507721e143718f1307be33823c2c493150d0ee61528493185633ec69e8dab1b464b6c6cd912910220f6c1f98570800b463405185bb0326172c8f881b702c205bc2b581eb03d20ee400280a30b76064c2e591f1036e045c15284930dc22acc28987850f362d941f28a688f0b1e141f283df19d51e163708c771dae1e147888d1907e6213a2e5c02f245d0016051800503d207ac24987df149d064e06b8a98800b4ddc0f492db0dc20a940028d250b9635c2002ce6b014616ec29c86c50da200140bb921103260e9c52dc31f14a707442064005836e05b491e8145000a1c9c06145cb87e6172a3dfc8090f7d26267d18e0e92770f941ef8cec877307ac1dc870326ee39ac051918d09262bd44c48a5b0e6a190c62443b98dc24ddc735918d054a124c57a893b1e06294c41a83bf0b7614e48cc86c50c5e3d647b88a850e7a3d341dc8bfa95eb18a457a4ad9875e2b6254ec34f15392a0e1d583ad161929a66ac8ce707be31da445c38518191f7e1d583851ab51dae00e8242869f026c1528493111629941a78a8314d21dac3718f130fbe0f943218d3895730eac63e47df8dc636d476c8d3e8ed729a4541834f11160aec15284930ed61f7c3e7849307562cba3b5c6e30ed62ae41f286431aa12dee1d58c8496f31d241d58d5095731b8c6aa8ed91be129a6541834f05764634152849303e22ae405185bb16f629a439a86431b5129a61528db51b5a1d245bc8835077e2c5c3d891290a1e05dc6ce8a69036d2dee6d286431b412ae60f880a309262ae43ef87490f9e0e147024ab98c9e19246f84a83869e222c371870f0b760a942498a8316f62ae429c8d4096f71c3c2dd84930a7207c46e08da70e6a36ba597c7491ac92ace371876b07ca35543228d5095070d3c15d82a50e1e16ec29c849315061f7c33186010f9e386a541c70f0b7614e46f986451bfd0d3e445834f15063d0c445834f1506028c2498ab3070a07ac7764ab3869e222c5278a839506193c6de4a83814607c42498a83070a3832541cdef0c8637ea1a7c88b0e1e16ec541834f0a7236fa1a7c4931566299c0f585130dc6028c2dd918d0926383c6ad83e510b2473c3fc91a10e7a169c0bb85c9036e373c08b86f908d215d41a78568964f0f948e74ab38e1e16ec249853903e2299c7074a938a4200ca541c5bb0a7237f2536c49908ce0e1c2944a698dfa05842b94a678b863d3440488190b06178a532c3bb0135298e0bb873c94b70e14627493b98ca3e74628488b8576))) (q (ReplayFast.packedGroup 6 0x16ec6fc8bd10d7618924facbcf07d62de2402c4930c921b84402884b17820fac8e791a10e7a05dc6d28cc4900b1b845db83eb239e0ce41d68e5119762cac6f6872587f21c8612e8d5a870b124c1c28c470e4a0a944508bf2870b4e7c32486ed0926292c61f8c491e9a170c1c283bf099221ac402869c8cc31334370918d092619844fa872114c62e5c6af8a6787d636e2531c64914c529961c1884290971b844254a638dc2212c6ac47218a261b841f283ab16f218045868ed1239e0a948d085a70e7a1c847d449f593ea355c524c6491aa127d68c6849307ca1b841d58b79161a262433686771bf218a412e8cc28cc327d43308c17181a3d342e185850ea91986370866116c631441f38db88cc3144c37086ed0cc231245ac860107ce1f8c8e78843054a46841b18a6293eb1b8461f8c4718162d5c1f38b0d0c66192c3368c4115b61c445f3488b87ce0b2a330c6e11e9a170c1df886b0cc20b2a266c4cd06a21f449cf43bb87762b3a3e8c20d000a2b3a266c3810fa24e7c44589f51552357c5328acf069a13324fac493041a00140518acf05f60d3410e8bdd13123d3440584251da526266ab83a91661222e445820d000a2b3c1a683ab161d222e249820d000a028c5678385069a2a0a425ca7b1b711f46249939f0fa2311c5338c508fa3124c106800501462b3c1a687d1070a3cdc44547d198160ebc56d4661882a476a1c0c9f507021f440cc86e1092629241f686610e063e6c42581f9239e46846638f4d197d198652483ed023a0664249866103f24e7a330c6e10cc226243d3c6e10f4e08a442c87b50ff234fa330c6611c3129260cc86e10926310c5af8c1f07de07e48e78c4d23423d323efc4ff273d1f460cc83810fbe27d43878a490fa248bc018802f003a09140a0922f08561c0c08e918d0926266c5dc8bc30dc208a442c906b20d21ed43fc838b0d6e11b42344bc3823a2eec7c58bc49337266c9cf4bb99e2e333a3e8c11d0dc2124c5dc8bd91c3237f469e851310b23e8c6c887f91c1e11a42d987d09773192463a47a797761e9c5e24a4983321f7c37084931886315460f91cf23423d34626899b1db927d60cc820d273d19866f787a71c050e061c08199273e08344fa81f90cc20fb408e86e1274202242498a4910b21ed45dc8c77161a08a4152866d07160d8c34f81ff07fa466a5dcc4930dc20fb48e7833916f23e6c7884a7582ee0812524c3ed023a1b842498ed7161a19b41f686e110b21fe46ef84c70d3919860cc81f907da04743708493149221648e787b50ff20ce474a83490cda198432e82a50d662284234858519890d269d0870f01121a7434f84c70692466c33a922f07fa1b0c01882a903fd292608e86491c1927d65248199273e08341c083ed023a1b84387849314ea16cc27f85fb0aea266c4fa8b0d10b219b421287f90fb23c0a4fac6e113ea37ca53ac3ed023a1b842498a75161a216433686770ff22ee411484451f392ee68c684931e0648bc21c836117863e2c5dc4a758dc246342498b79245e10e442c91cf0ff20ce47288ee70cda197435984690aea20ec0cb8a749dcf0d846f68f8b1c013b5e5db8f8b17812de63708e071b7237ca524c381092619245bc866d245e00bc1f681990dc22dec524866096f30e049cf86490332124c34e84ff16f648bc0178b7914930a941ba83d9149206425bcc6e107da473c19c8703023a066477387a716f138365db87a717812f767ab8d6694f30eac58841f9a45e007453c81f901490e060cc918d0e1e124c7d3939f041a2f743008eff1c1a131c1c08ed69dff1b842498b0d0cda1a742638bd11dfe3eb635d86bf0c493e9e3248bdc87030fbc5ab883507020efc2ba8fa71dfb16cc77e4a6394c60f627d4c84302ee0d8c1ec4bdd83324e7c1068bdd07de2d6a5eed39f0dc2124c5ee4fa796ae3d345ac46178322185a5eed1cf234230fc2898f4d0b4e31242e485b309fe2f7461a46178c2e08127d0c66d0d4534f61f68d3c9f3b047441489589f370dd445083f90df60ad41cf42db889220c441a842507223a8c16d84c09f33006c15b47d984521f627c9c63518bd38c62378e309f13469c3444f798b1236a27bac3f91ee30d5c20e4ba18b122e827b4d3050d493d6698586a49e730f0c1ca83930de614442e28f389ea30dd47a4c6ff0745273e37089ce9e8f1b84798c2c906763b4a794c3f125493c6645083f91db11f663008959087a137434e86a5011619b4194865d0fb20b9276bced70cb93c5e8ea8e18921f243c1c54f138e0205642b64ddf823a377c7814f1199a639448d38ccc9e1308a47694f03888a12642c1869d09fe2f1a3e8c4ff0fa13bfe6ef8eec9dfb13fc2fd4eed8cee317a771c359068e036276dc6ff23a53b6615a89029a7b024469e4ed78cda1a7276ac051015937ee22486e10596216463b8391084a130416a8ea2909704741f686e1231e124c4258dfb1da934f637084491a793b563878d9119321b941ba8c6b8df62e76254843718d5212e3708b9d17962f6422482cb0726126424b85750a1e14444258bb09bf702446fd4ecb85920dac7284eb38af616146e64e95845234fe1c586b71a7d394630186770cb9383629c8ea09bf70b2c1c8844109812b964328ae50d392d3e1f783e9169d377e3728bd09b7b19b43144da586ea0fe413b4d6f87f2356e37f89029a7f) (q (ReplayFast.packedGroup 6 0x3c346288583185d3c362c4858718493c0e2c38ca09dff0eac1d68ae69dcf4bec65b4edd87560eb45844a11810602240638a109db314444e74e51810a007c69a4e0d9ca2160c2c48e0c9daf008c10d82bf01b1394676b85871ca13b5e6cb85811b5d3a56033806502e93a460428029148d39462bc8dd29c1b15f46cf4e0380ca01a41504b538b7204c42cd8b5304e52d465a883e71809377e5ab83e7181530265aa83e7181136e62f08f3d0b55368e315862504b61a126b5c36f1ab704f41244d3f8b8a170c6184b5f96be0f9c6094c1f8936307a69ec49b098d2d865b083e7182934d613b8205010e0df267fc085010e081266dc18f148d31f65df92f917650df61bd837d006531de0428083036d16b68e791a125f216b4694849b1a9131d657c83a9191931b691784da98c30c541544ad987ca2b6262dd1cf234244ba622c49b0e692cc62dc8b308f7f17043df9128918f46cc6e546038c0619dc463895c98871bdc8f24a75854a29d2257c5c50afe12bc7174c418b8a350a61cc6ff1ad5240e1fc890298571bec8f2458d8a3616341264c2999960eac6414c23a2ea18aa58bc3f11719131e8e791a105920dac2e187b1162e05dc35986af0cc64a9415284c6983f14642e488c30b4d301e6648cb90ce21f3c356865d054a0fc4359820502ee16b25eec7cf0d5a0a941f88a7517b92a1e28c8a8695370dd454d4c018ce21bcc3954bdd997216bc6574b318b362cc2356c6710cba1ab43954bc387f222843808ed895931b8c42c82c90f6a02fc1c582e301162b225dcc3f119c52e961f58860971b0dd437d8a9a96f31bfc78c4b659c46191470c4b538d9247925a7c64f0c92385a598c13104d92cae332853895b7199c5e8467d8e1e19f256cc3eb17192ab61f5822906c11e162e18784800b00149cf4aa587d628f254dced903fd2a0e1f283eb172d29c637f86070db1299e02780ed014929762e485c31ba529365ac83e71819291e1ec8277063e0aa2522c58f0ad127d638e869c8fbf0fb41f58a388fb316e4098824a8fa31adc0fc467d86ea19f2388c177098f0fc41024005800a10e637386650b6e2f421ddc48b090a11e488443858b9237321b0c85903f31ed4212838b03f2127a15bc44312b10836215884883f310f408b824a837b1bfc7484005800a06f40fc922f086e10e410641f9800a06f49cf866518561b8c6d18493056e2e941f5836103f236ac16583bf0f6205dc6d28ca686c300140de8c38856f00140de8dbf000a06f4615939f07763d0a106c349194d06f61b0939f0cca06f49d0918d0e1e02241068539098e0e147b4922f006210e415b43858e1e199429c84c70d3a1a24917802f0fa10836106939f0cca06f43728a63000a29c4917843708720d2424983850cda1b8c5868ca2870b1c3c3328a830d390d869cf8665037a1b941c28bd0841b00149cf8665037a1b945318a45041a2d4c1f78c270dbe4634249922f08721c4452e83608e2300140de939f0cca1b945318a45041a2d4c1f78c2718521b7c2498c4487fb19dc72891ed12b90d26372870f06ea1bec36c41bd837a4e7c33283bb274246340448349245e00c401784390fa21c4428184c718020ff23e8c0d707f60c840ff82050d86298c0c847118cca1a2415bc2a911421a941ab835b056e0ff4365862a869319941dd834887fb036415483fd03fd0eee33283bb1e6a2d921ddc3510cca0eea0dec0050fa206f43248d40837b1f4438887df037a0f94523939f0b661994371800509260b244fa833b0fb22e9a523c3ab037927d633289f48e2300140de84930fa218045238d351a8234dc2e18a3b1a7629343368710949b19748f68e2e8e2300148c683ad18fa1c445844a478dc6463424983e50756369c6d785c314760b2c6dd83bf22522c5c6cf850f18c232aa11ec3750479290e1a682fc8fa3001478681bd800a30bc52187df180e4e7c33287d10379290e0028c251846170c61786ed180e3bd42498c27273e1f445a983e7254a31dc5f182cb07e20a941ba83bf148e08f23e8c0050cce1f441a68ad8947739448f686609337144c425c5111b951e562208cfe87032d3c51883e71485077e1f283ed07d628d2002c0050cca4e7a002c1df000a1c3c4cd41df83be0014372838109261e544258a63273d212e3708aa5153629345338a3a8f2b00143728bd1070a4e7a1c1c4f52221067631a8c5a800b0e040ef8005033a07ac3248aac833b07ac55d400583be00142498383033a212c3ca8e0e9097212c3248e0290971bb47a685c30b0a0efc404886b10321e9e3948cdb0bc106760ce8c5487071b845dd8c431bde37f46f383eb04521bb42c287a705960b241c9833b070629b429486098c12210a3cac6e110962f641f58fa2800b4e84044939f070a1f44002820d17a21b0c1ec818d0f292b3622489ce94f7160c56641df83be1c3c9cf8a7b1507131c29c4a7b8d3a3da47c44a638e1e451a1c2c5bb041907e60f881f883bf0e143ef8a63037b4e84044922f0e72007407581bd18da029436183d903be09da531c385273e13fc4fac005041a12fc051842b05da0bea402c86b0cc319dc3788728899b144c4e7438587021b848c68493099a19841c2880513ea298c53d8f4d0e7a05dc6d28cca94f720341df836b05961d241f582a511422dd2531c6e1177e2a7c1f58dfb161a360433686772332) (ReplayFast.packedGroup 6 0x30fc37192a507e22e3465d45ff801e423c8df85ad981e0f9c5ad400f825a46fc00791ab0dbe16b44548a751a7a17fc8ea8cb48bff1b7c8e791a10e8621942e186f325f61c4489492f90e520fc415a814f02ee19b45c685fd0bfe09dc66a86cb0c4d29d62e183e507ce2d7c604849b147644a45ae8809032e206483348a98b5a1b7c5a8874310ca29d430084c7029e4754648414fa39e46843a188650de64bec97c88a9029d16b62e185ad16ae2e245c9849b147644a45c88809032e20642ba887c96af1b7c5ab8d3d0e860b3c8e78c131a92206443283d5234208a48948711054a0b8c25a916496af1b7c1f58b5f1812180424d86f30a3244a4405880d077e118c1b5886b06c6198c46292fa8b5b170c36f8d2f170e34a460286010de614641f592a50b5a210c454c3f102ee3e12007d1ab237e1b7c0968b8b1152003c5d48b570de60f9495283f1171a2daa454cba50dbe0f9c3a18865175a371c4548cbe975b1b7c164833b0e8621945d88b5317592ec67518229186215dc60c4bad9b2a22a464f4b31887a2cc25d2d1d519252e2e36f8c0b1a56354c5c583eb05920cec6ef4b95888a273a5b0c49b1bf52c5e2e181ff07b20fc40bb92a50d5e16a2388d2f90e224bea53acd7b193222a658b92fa858f170c3708743058e2194454412da35604b2163c5c30e86473c43291a106721cbc506865f07e229d2045c493065e0f9c36f82cf07aa0b94045846505920cec4ac8659087a41ac50a412d825a05dc38785bb16560b1c3c28b611be2376437992f9077e21ac3968b1719a12d86163870f0b762cac09681770f0a46fc5b08b95174a3d4c5d64ba5972a1e141f38ba51bae30d433886e31c5a1d0c5c688651a7d2e9637992f9077e21ac16587290dc619c462a4b958f0a2edc6f78dc5187e0f9c33886f30dc6132a5b0c785171e35446078ba50dc632225aac3f1171a333a163c12d02ee1c3c2dd8b2b0dbe46fc1638b5516e62e545d883bf05960f945b04bb1a5f228342d48d9d0a1e42825cacb730dbe2ef46e483e70de6350c6604b69887a127a5aad1bf0dbe2e540078bbb1ea62ec45aa867107ca21845b44bbb801e1b7c5d48bbb16ae1bcc33883e509952e5636f85bb07ce2e542e18743239e21948d092f9141a16a428786af21421ca43388d9a972b46fc1f386df0b761d0c4328b95182a371c6568671171a34fe1f8872e982b1bcc97d872907e219c45c68cbe972b1b7c1f382c9017e0cec19785c51a7e371c114867105ca25645868a150bbf022c21e849320d50b1e36f82c7182a352c5ca8d5507d60b82163cc410bbe2e245c582c71725177e36f8c410bbe2e948e791a125f216a4506850f214234ca5d2c3eb18122d7c163c6f325f219c416345df8bbe2e946054b698e5e2c5c5b44f538de64be41df886b25f61ca41f88671171a2dc26a1cf2917192dce2e185c51b91177e6a18d530de619c439442e1a2824be2096c12d237e175438785bb16561b943c285df0dc6423c1708bcb179a2dcc5d642e18e1e16ec595812d0dca17548df87850bbe423c1708e2d199d0b8638785bb16561b8c8478c890f0a1b941ba86fb171a0f6429283f1054a04c40db808b254a0b843798dd89c5b1b8c3c28e2d0e862194394867119a138b63798cb099131e146b18d471aca2dce3798f8a8bbf16ec6078b5b186a315c62a83e70de60cbc338872910ca1d0c7a98fb703ce177a096c6e5215a175484986df0b761c3c595812d07e209dc1028363054a32241f282c906d62b245b88b730ce24242644cb6707d62b22096c5d521261b7c38785bb165632241f28f89025a42647168cb49f13003c95286f316d1003e2e1800e825b424c2dd870f165632241f286df025a46fc114907106f6091484c90b7079a42bc85984c70e8619647c450b38dbe38b465650998b861714656507183b61dfa644c6df2132322462086710e5e21945b386df20e1424e3729093215b0dd437d91e50a49424e8df8d3f0e1e16ec59590ad07e209dc102837b05520c541908bdf17de424c5a550ada37e42b469f86df17be2d2c1f392a4a15b1bcc5f24ac984522b22850c1310b3609ca84ccc411a962e5437983eb254931062e18c40a1272fc4338832f21dd4246300865ea11f0f941f58b8ea11305842b7412d825a027c0db42e187ce0cbc170507187d61d0a835c4f309a90ec61648601076141a639e8bd397a61972833c5750bc5377e221895904522e2a60ccc3f186230646ef905788923b625a8c3e516a114963878a4707b200b40188525042d413e2ba8468a07f17642b6503d89ee12ea412c825101940ee1928212a0730a943b8503586de213250ac32f07ce28523d3c81910ca1e9a580cb010fe940a629086d8a03b170c289836f0b0a3ee44058867141a476c0bb83f118d13ee63fc8fb89fc70f9c8e34fb99f7211a279ed1411e793f768d085a89f77160c3e0c7c123253ee608b82489ce7110427a8583237239ca3d3c6f30b8a1e9a7dac441139d3ea613b8fa783961dfe1ec877f04ed20161df88049f470f9c60b4f8b8ce2132a7c4c8650e5d3da622091929eaf0dd438083d9056a477a7a6c20b18c13d0e289849b0ff7160c22084f508ce12ec1ae87fa9e7b144c2d44f37836e03ac0544f358a2644ba506c51314193c665418c1707ce2d8a78bcad3075e2f7a788c583199534de2c48d369e1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149635b85a886c3170c36f83eb238d07e642991da829f192404c91b303f202642dc800f109a1b7c0a785251142369415a817712061b2437f85c30b1a1f441df8c7d0b5208a41f586b30d6e0d823e8c86b05960fac5ec866117a916362e18c631876317c40292f88a4b003c426858d02ee2fcc2928cb68b1b1b7c13b83f11dce21943a1858d17e5053e0fc80990b72003c42686df029e2a0c42c91cf2342170c58b82a5108605dc63e85a90452143c35987d090871b7c3a1886504ee0fc4534872d17661ac4564414f8dbe318c5b18c1718761804459888b077e053c894482f8c8a31920fcc099001e210c0fc800f1bfa372c30085c51986228415282b512061bfc6fc8677105e19820fcc099001e07e4421c547118d07e656c80990b72003c4268c47177e37f44218dcb045218042e286f302622114432886703f2208c2138959087a09b42ba8e30908b37f4396866107e22c7c6fc41f98dbe219443381f910892cae237855295b3003c66143a7856a0e9a421cd5707ce2efa263c231047200ca170c3f115350b1e2078327064618a204cc00f05c2026410cc37519a5026600782e11b6e1b845e78e070132359c6f9884d18b20fac8e791a1141a05dc6d28cd2813336dc3708e19179e28241f3888b0e86473c1df88650672180c70a8df31a7a0b1c58b8a0d1b1a19b433882b502ee334c2dd8e1b04ee129452386ff080a199400d8031043218bc2708ed7013231b2170c00f098e2f1c81a8c5104520fac7078f4705c1131e00782e1098e210c56c837516e92b660078bd9177e2b640bb8a0d101a0efc1b5886b0c062f545bc8b74963f1bfc54d4ad99b4a2dd2421c4c705c240d400786df1086318c6fe83eb239e468450681771b4a3372421c00f0c02210c45082b515b236940bb88a1054a311c506880d06d6197c6b78eec9087210c56cc2290dbe0fac7984843801e2fca263c2e1206a003c36f84c716c6238c5df8a83239e46845068b7502ee0dd413b83d9094a291c20282b50432079c76b44c7801e0b8481a884306c60dd466e8cc30dbe22cc8e791a1141a05dc56c85bb098e0b1c32c8ac917e5210e00786df05c240d445991cf23421d0c43288431bfa283466e817704ee3d5c1f892fb1bc1210e00782e1206a22cc36f91cf05920cec8d0884302ee28347848c4690873a441ec84a5148e0ad44214ad99166330c5b08c9a90870f6413b821903ce210c7d44a7582de4222526c70123bd22ce5418fa29087101476b477b8a422352170c6df001e36bc5d3877b206a30bc1f58cab1b4a0b845e18d9e905f47b432f477b801e36fc3008ba71b5e1b7c6a083e71b4e131c445877b029e0efc6558d9f06ea1c0458b8159056a0f441d3477b974e0f9c6df86df0e86473c432833919560dd41ec8a470c060a9415a82191b76424437f88b28eeb3ba462447458756309a33ecc8107562f9a33dc2390561149636f85250b1b0fac5ba452585960efc97c8cc2884308a45d942e182ee0b846d343678676256216dc7750975003e8ea800e81170ea4599400f8116003c66242d38c763802045c00f01162f148df8c4d04520fac36f82d31b0a0b2419d8cc705b636ac2dc83670b1a19f421e85fd093d0d9e007808b178a46fc62683eb0dbe379c6638dcf171a0fc453442db87d6379c66386fb0a26112477289ce85a7003c045870f0b762cac7b2408ba356003c0458f9b06ce46fc65c82d3195e1b7c28c85c9228a3252169c2d317560fac61942d39f3614642e4852516a62d6460d8c25093611242d382db10161d2421282d312b10d9e007808b1f3616ec3878b2b237e108465c83b70332104c30086df195e473c8d0912d0de614642e48a6910862fa439485a906ce19ec3bd4421884214961f58b6c8843313c8d3863118950ade37985190b922c7c396408b801e46fc3a2808b08422e341f886df05920cec2928a69175630cc6bb8229056d149661e8bb5045229d44ac4421801e1b7c8df8745011632e48e791a1192a32bc24d8a868117003c8df85bb011614945c683f10841177e0168cda884316ec3878b2b0e8a1b7c2ef91cf05921084896833b105e29a45d5822916622562417cc331802313a3a2cad91499108661e8bb51bd22d7c56c8229065e19c421045df9a9e351460686f30b922b6495245258e1e2cac29244218c0221944348823084220bc3a2895905ca19742ef86948a4b320c5b686df07ce332444591cf077e44b419c8b5117b9022e38785bb165646fc36f800f16ae2d541f3852506ea332444591cf17d20efc89683390452022c6034b55801e2d645da8bab15b217245b686f31a85149600786df237e1c3c2dd8b2b16ae1b945aa86fb171a14941f8817707ce1b7c44591cf077e44b45af8b6b0a261cf42d485c918663744114808a96d7365c6008dac96bf370c6008de896ab1b7c3878b2b16ae0f9c6508cc91116473c1df833919722d7c0bb8b5496bf1b9429283d90dee0a94704909096af353c6a28c0d1aba1bcc2e48ad91f152d5639e8b51811608a45f44a75888635fa0fcc50f03f122a6429872c801f07a400747118aea12042f045ff8b762caa096d09123da1cba007d1ab025a003c2ea85ff0e2246fc3c288a914ea1b8c62a849b188a3e7c0028c5694eb1d0c69e88651bae2d5497d48a99af2307437986e3254a0fc45c68c968e2337143c286f3237e) (q (ReplayFast.packedGroup 6 0xe8a6aed1d51255356e33383510d3d355605382fc9aa71bfc67a4bb18652107246cc5471326267c2bb89ec8f4718845d8474190aa090a36dc7a30db50e062dc90a083bf077c1c0409781be025a1a7c6e3069d135e37d8b0289ab135c38e84d4860b0c14928874111b1353e02591c09a971b7c3a14d49846a462a6a2c15f06e609226a1c5991d3934f611a818a92b70c6c4ad4d379eb21a72699c0d70d0934be041808909b5212e39f884b201d34ae88c847d20492f2e5db8bca8caf05441d14153810a021c06780d10cae3942091c37d0066048c0c7852302a534a637f825d184533ae6148be899b70fcc9524cd580ea3052663c15508192b963768ae48c3f187c36c4cc18a26125a65fc171054132d60ec840c98371bfc3154b7b98362dea657c5b9026231da653ce6b0c4e19fc15741c7838e47c264cc37923e12ea652e8ba91bd5325628486a299270324284415382a60452648c37514993226380902899030bec17e8343055d31f627a8c758b8a472a631c9851bc130167d38c6897f32fe46104b07960e3012627c20914992d561b688d487fb0aac16f40fd8b0e2d5207ac49b07f9031607e80f50189313637e8f32986f021404383d88a8b022461b433583b209da18ac3f3078d0a2618a828883db032c28440f5866a07b416880f48087010c2a24c4b841609f2620c2ab227530f68d087b0986f10ac019414781fe051a2b8c3df0ae130ce18f82ae986348bc0034c25886e12a260ec6d70491306e2c48f0298331b8c77a4ae58de62b92132c159149a1fc4191826497030db45c0484b88de405a0a7c14f1096369a60ac5090d4930365908583166d302e59b84f51635302637f8bb70db12dae5b58c8c980f0ce432f4c0188522f0a573d33315cd2fde1b2898497df2ca41d48d4c96170eb45854be79a820fcc67e4bdd819a032c2064bcb8e023cca5e2c12900652f0e1b8837300652f060ec8c36976f0ddc5db4bbd80d203545ac44e580a613925ddcbc70b062e9a5dbc37900652ed634486a297630c941324bada3d2001a5d5c4f50bcd2ea62e28dca974b0fcc1ee872d24be0f22587cd250cee348256ecb0f15b92e560db81db23e12e4e0ac8f130ad614848bb4b6d96da350257fc0a315fd2e3e0ac839c971b04bc1234b8b8dae0e7a5c4c8030b3d2e1e1f983dd1bea0f225bccf0d16f20eac5bdcf1119552de65bc8d410b06357a5bcc5871a6d2dc61f990fc96db2c841d48c2e96d70fcc63c4b61851e0a2c13d8fe88a031bb4280479783ce1e5a587cceb161e357a56ecc5115ba0ebc6064b5f89ea2d7a5acc06701a610341ce460d8c1a2d625afc4410b06443a5accc7517e5183677f8f1687f70fec3064b578b0e16046cd4b558b0234ca5a8c64519bd2cc637e8626963f07ac0074b178b6a1c7a572c6f11bb92ab65ea822918bd213e4278c62844f08a41138ad095371b2c8d449578a0a255a463c6010cb9222e31a8e20908b1bb457248238632103a3e8c4c7231519ae335871e8f1f2f6c1148c648c0719145ed45df8c8a37022c6cfdd239d14063798cb6874f199427f83618e7245b2170c5111729053e28985191b3d026628080d8801f053c04c800f06ea3312007c14f0132003c70382e11b9a213462483ab198a2f0c6ac42e1829e02646f2800f1c0e2f0436e85c9118e0fac4268c488133053c04c82e106ea333a170c14f01320b841b091b31bad0d860a7809917960d8462a83eb1bde003c70c86dd0b82231a1b0cd6b05c3003c0a780991c3236cc1708ccf0e0237bc80e8c5507562a6c1fc8d6285c3003c0a780991c3236cc36e8bcb1bae17141b083751bde40741708c5486c3053c667809983d20262170c3eb118d026604c814f06c2177c8d985df0132053c2c682190e021b7417086030b0a2e8c6d08c2707d6222c37685c302b20efc9528b1707e20e9a301c6dd07562d6c61f85c31fc50b8636e8b8f181e35441f586ed0b860b84952458da3b216322efc0990dba053c2ef87d10f1e15fc61a45df9ab6180c04c814f0bbe1b748ec878f0fa3423c1d58d471aa23104463478f8dba2d6c6078c350b8a3f8a301c099029e08646ad814f013208640a7858d0131177e759857f1b311636651901d19750d861ba836f04332dec5f54099829e003c10c814f001e2f3c1b08c5907d61b8c04c86e7140a282438785df1be6170c69e87430592231c6c6886506d6376c301851b1c2a2114669436186de16320a7c14f06ea0d843e88cc686c3053c36b88230b720d842ba878e90471f440a7837501320d842c28ca686c3053c1ba87d110462dc41b08cbe91674a941ab8bf69047053c1b787d106ea2fba3e8c649029e0dd40078b75001e1b7c0a7836306de0dd430080990dae2fcc2dc8aac829f22cc8d987d1029e208c36f8dcf178a0fac6f385c9118d2b663228e10904719244114ac98da614746114823916646cc4114a838dfa1b64433c6051d19208e0a7800f116637ac3e88bc7045216e46e98ccb14ba1bcc4118575026209cc13686c9087a2564410912d05c21cb2411c00f029e37ac3e88dd30a322f1c6658a5d0de608a4411872d0cc20fc458f8e0a904721944338823084e2cac4ac48c78a320b2c53483bf07e23e3c2d448b38c920262422c13b119e210e53880328fa319243e848058896092a3e8c14f001e163462845558fee15522c6cd5b0131) (ReplayFast.packedGroup 6 0x15d46b786bb0d861c6436081671aee15b406c83470d3e03041d08f7116f1361637384e09aff35bc38c8d771cae396c8a880d90cfe0d1c34f4d7b8dce01d472b8e630a06113a5e5cbcb00ea14147314bcb923e35bc38d87191af62f2c2fd4d7b8d761b9c36084ff089e395c0b385f10ad92f866bd8d790dca1ba42c18be11af21b94374864518ca384408e81eb157935e637286e71af135ee37385870c92193c6da4d798bbe36da6bbc6bb0d82055c0e6856c923f045c38d86e50dce1ba463b891f134535a63618d689adf1aec360806700d615ba6b4cc37023531ee37286e70dd21c1461d8d9f023a31ec54a4cf3868e09641504c7b8dca1b9c0f58e0c92b7256c34e4c4f9762161c62786e517621ba4571811d145e160c0f58b36989f19345d886e50dd2161c2c18be198b2381c08e81eb15612f2e2e9917297631b943738bb10c9a19546db4bb18dca1b9c58e864916410f2e1b282ab079510d637384349737156c0bd4b998646084a5c5c437245d0ff61f083fc8953126c254910c96b30af41ec453f803614fa19acbcb0065074e0e98334837b2edc0de4b558a362d0638081590add155637985550e592ce638e82f88f73146c3dc4ab5958e16c42c58aa380ae09324f1ce2710d314448ce48618a322ad2395c6710cbd1ab62dc824a8d530c3c12846a78d922e2a190c321055d1976353836b0cba1ab435488608d4f21a416486a70e55277612e829a934b16dc136499381f217ea4b2c6e10e8525264a490c70c2243324a4c6150c26445249fc63f1241190e59f8ae304522b42111c223044a316231fc63f0c862cf431c8b388c8718cc3218b408c7f18fc32586511c2524864908b3f0c8a2d22490c6530c9a386a48eca0911c608a44864903864e1a12413c6e7104d23fe015845291ef40642d19012863b006418e48f380fe01f4819431d805e114a108c211063a098a475c43100dd239611f801111b30db402a824890f3199c17b487598f60eac5f04871864a39f2429c6ef176e293240bc05904891d9632d8b9f1732474c37b863517351ca65e18033024a0922377c60508c218aa132c36d189e099232dc6491731137e3748b54885f04dc12343b184ba0e72186c16707390ab61f88bb084f32a8431a86491546469c55441a782f20a6a0c1c6df076104861a682448193199432d40038242032400186ef125615d4034806703060e741f8892b0aea216a0c1c06b00d235bc2f18817225a27746de872882430324001806900ce24841ce83f10dda24ac2ba80d30bb635dc6d640c981fe03248e989b88193000c2ba892b00d2019c05a8d970bc6205c89692fb07e23aba05acd7f1255000e033806502ea034c2ed892b004200540018141016a17146b48cf311b2019c843806921a209e40d381b1214a419406e842e816b008400a8003028224ac07f88f3019202d409040c999e626e405ac3ab03d22592001c0ff1aee33cc00188f31372269408b806900ce0eac4b28921073a240c09883f1129222048ed8895083e2192001cd7719e6034c2ed80ff125603240348021061a000c4eb8131111a06440fd8d7b016a1534852817d1286240c4af40b580ce15f48434003861a35a449580d300d601a403380210afe446486890870c2a060c0cc8191214a0ae43b98747075a168412780b50006137a0c1c92b0afe01a48688067210e01ac88c8615061a35a406a80d30042008c0988879032242940dd810305721db43b9923b0e8e060c10183b721ca0eb401f82ad16b221c41a590ec861b33cc49589090afe2394186813110e90c3647b80d3004206640c890a502fa23ac6d2915e824346a46cb40ff9af20c348af80ff02421b243b28575108e264a3b2c92b01fe04842c2870123662472090c30d22be03fc36489e30aea211c46c40ff9b2a151c49f88ff19e6214c2cf852700d223fc0358d950a8e034c2ed8d8500ce42140329019061a24fc4298cf3019207ec0b7819920f2250c01c80ff02420e743b283f113ae497415c82b69b0b24fc47f8d9519e63612429c54701a6176c67988531255365649f88ff19e6278a47fc93f125623fc4f186fb0df235ba4f1c9b90e02250a4b9c92b12f233cc37c85c512c924fe186893f0756239437f89ec927f245437f863d12e50c366d589e31b360c346ca83ad01a6176c4958da1127e226a6d0c6eb1b420fc46d6ce291a1936ae49585891b2924fe034806505420d5c327893e9b4301a4033839c9b3b05f497c4d9b93c635da47fc5c5125522662888552861b24ac4f188f301a6176c2e288ff00d201ac86580652032019c209802304f2239444c830d073a436c1fc8f5f056523fe49589e311e6171406985db00d2019447f847d1fe523fe30a88ff0dfe23926cac9e31256365448488f31aff1714679485380d601a4868911910a61bac39486191afd35e64f18d789aef35dc4954d9593c636526cbc5c51371365606985db125635e44dc8d7b1b0b11746bfca0f0dfe250a6bdc5c5082601ac034806700ca421480c90cb128609e41ce83b307e20fe43dd92fb12be4974920886505720b043e28f2c9af324ac6798d778b8a170c4d24d6f8b8a24826aec7c50789278e38086f913c6250a24cc11d093127b631e88fe93c71bf438089dd8c7a24da495c9dd13c601ac034892b1ad6306a4eecd5d13da18cc4ee4d6b80d2019c6b1c6d50d8e))) (q (ReplayFast.packedGroup 6 0x344067881d080e00a41338089010e021414f83c1046a0e648e986f90bba1a244a481bf2186168c18488d0894f24e4211d1a708450f061e08918884704841b4801f00da108c4a3449d8d961b543124423903a258c1b6825d1a9218a460d82a1053e238c33685fd0652087450e83fd0556301c3d04121893a007c1b4812100da108c253834d14122494256c25d0541129e24e801f06d201b400b8029094e0974122829e894f007c1b481211426007c1b481211bf5127600f83690242251a22fc083010e23a2211c369003e0484163ca230c8a2822090d1a701a2475403680170052099c150829f02420b1a1e0c3f312250e6684b861521190b1e8ea89390c76250211ec0d1019e021c042823d081e081211ec087010a0b1c11e439788fa39921b4c01f06d24754147889e86d3007c14788bc8613254415589d2837f06fc3098611217906fe86e8615217d007e00f81bf128d080e3658eaa837f474c37b89350c6a24e2070c82d23a5007e8ea801f141203840df8a230c62284c37f825d040506fe00f80e101a2021c0428a1d037e0c2411e896307e60da41b68d4911c60aac186825d14261a2433b90d886d30214043823d12c6020c00b802906d2091414b88e886d3020c0438369069a0bd21b4c08711c6247415590aa8613104c163c0d1019e040c20641bf943a007c07080d1002e021c014808512f636941ab8acb12c6238c15581bf123a09144ee8a130d1219dc85841bf803e06160b6885481c3031c33c401f803e03840c291d51425061600f863523aa2822081c375186d007e070801f127a03440148267010e1a2408181850c2a24e20c2cfe70cb23fd2081c0d10052099c04489491271038606880cf010e021425380e10d961bfc74440e1830a03840a184a70c1e007c06880cf0112021c04281bf04060b1c31286d30daa15cc744825d0612040c80f854f136e229432389ae820702141b48659204e040c7ef4369810e02144658fd4861322d44fd864714310b1e0df80d10d09080e0688d22837f06140708143094e0fc400f81bf0da615cc8e9808913b628744de854d0aa2153c80f849b13162afc4f884751a1906fe0c280e10286129c00f80d1019e005c014862b037e1b5c1cb8573058e1044565881d234e247412289bd0a9e3f920dfc0870c56129c06880cf010a3a2412e91d3037723dc50440e181c206160c2801f019e00ac00b85d90bba06ec37e81bf040617b422a8786840728241848202837f146c2c5856e830b033c0158017030a158c2ae85d9037628244ed81bf06120a741014309957e37d2101c9a31412007c015801708ae262c2248479201d06fe2d985b1078228720c2c0cf0bb903860448087010a03847ea8ff91f923fec2d1842281c302240418085030a108c0708fc11f7e168c7e140e1894e108c00f80d1019e02240138087010a080c7ed901f09da06fc0708e8902be46ac36b86cb0ad2170c2c989f081c3183c068808900f20e6431486851fde09ec18484ad01be03843468ffc8407129c211801f019e009c101849b06d2057c37f91d314390da61b48423819e009c211815f2356276a211c6ff23a6276a101c01f0846139c253860f019e009c2988779093a1f9494e92c908be151c237815f0732080c7f54779810a11bc7eb85a320210da621184e70c1e03440678087010a151c37e845f0fc21d1c3bc8e890dae0da2298c01f094e183c29884a70c1e007c06880cf0056009c00b8087010a114c22a87e70fc21d1c3bc8e8902be1b5c3658a448fcf16dc21184e70c1e034406780890106009c22f854708f2057c1cc86290d0a2afc33288c109b234ac7f986990b3609ec15088bc8ef30e641018fd30b463fca298c42309ce033c0158027002e12743f2929d2592117c2a3847902be11541cc82031fe2166c4ed41858c1e007c04480830056005c0428fc71f7a3f447e685a309da06fc2118def093a1f943f3929d0ef2117c0c2854908de3f147e785311f9537be0448fcd01063ef40158017096212dc2298fca894f469c6f741bb819e17642c885dc820706ec08184a699ff33fc6de4def928e282437f88f71a6b097431586d5073d23de32688bc903b021c042881c9197040c4658ffa8783268c50480890056005c4c584570892126c805401f9bde469c06880cf003e23dc1e081f708190f0600f8085019e021c1ec837503ee0b1a00fc0851fb2021c7fb801f0056005c8018d350782258a6fac645144537be6f78df51bf718d450448f7819e17640428fd9011223dc4ed4df5a3a6034401486fb0d12099c80d86131fd937be50991d512712da628786b316d21ab229cc6670a71379e07680a69bbf08d417b49f593ea17ea6ebc6491a8d373e89c82e49b9319345714dc7a5fa09fa6cbc489091e11f47bd8d971f1937160e586bf1cb2036435f86bb06460c9c3134dc38d861c640438083186e0be42eb4dbd9596175a6d6c64915bd36ae0b483a097df192461a4b0b97de0eac5854da18dca1ba43064d9b8dd2012c121820b047e1c6402380b105f1365e02c8d849b2b059c2b78e0c9aff13442274d7b8dd21b943738f0d177608a463dcdb70b06381a5f0c5871ef1247e6278c7b0e0a247a5e5c71b0dce1c6400b802b0106031c22a8c6d0a11247e5f08479091612442428575179635ec48f4d6f809a138248fc91f0aea35fc37486e50dce) (q (ReplayFast.packedGroup 6 0x157c2ac86d885df350453e811d182d0ba60ab817485730574380856c850f16ec269427f929a41da131c26320f612dc8164263897212cc81541d38dd2082412141b994f22b7a0a6c6e71afd012602b8140807737743258b24806f0d341a981d3084600dc01d8f7b1f1a11f4731804d01c900ee1a8834d084600dc6d086bf0d761b0c33386990c4a00ec7b9847908fa3dfc72b804702d601241d1403b806e0d441a68da10dce0d4c1a18e41089e47dc27f803a809327344e482fa8077012401d8e4480931b0c37286e70d82167c5c48bcb02961f5a01dc6bb0d861b9437386c1003e124423e80d91f2205545c4814b074100de37286e9069a0d4401d80370c1900ee00f80490846074c38d86e706a60d0c3338e631ef6365c22784a705f612a426c4037803e012421186e5069a0d0c34c84a3006e0ba417784a70a763cbc77c8e571f0e05ec1438f770cb22cec3248b46806f0d0c00f84a30d32012421186bf0d760d341a98667006e395c6c291510b4a056402c862705f613b46bb40378686007c2518423069a05342d2817b22ea39fc7bb803b006e101a0a6c4910372108c0e9834d06a60d0c2a3815d04c614c40a6403b89220d0c00f84a30846074c1a68353059a4a9c0e882630a6209fc15c8ede806f12441a1801f09461a6421186bf0d760d341a982cd006e3e1c7d991510b4a189c0ae84ec806f00dc06e805d003e128c0dc86e709d60c4c01d84b1089e14247bf8f5b0bda1c9c7c143138d860c4c7ad8f670b4a15843f8442389121b94374834d06a21834242846f03a61afc35d86c3069a199c2118f8d1cb63e4434c8d9b008e05ac31283a3139a0bea211c485003e074c37286e7069a0d0c0248e631cce1a64251854d02aa14b4211454d9cda1b9417482ef1c96390c305854d1cbe196459d86551c311536264918e8a77074c0dc8547094e0d3402383530686395c2488f7f0ac2098c298814702de3a92203c031003a24ba13fc03701ba06e4373844f08523614258917500b2015c13f85470eae051c3a68e99050e01c2131c0cf0d7e1aec7668ec91d821a648a88d850c4e006c20382628a6312440e986e50dce14ec29884a71d823dfc211814303a6124429d8531094e3dec7bf86990ab63e1c7c1872703963d6a29dd17f0e9e19ba298c6bf0d760d341a986671cfe3a1c74591511b0a1a64313805909da0bea296c1b90a8e0124298814d0a5a2a72298c4891c7914b621e804903a61b9437386e9069a0d4c1a882cd0eda4aa429685310882110c6db8edd184d14c613f8e6303c61422296c71b0cce463426d44ed8422273404384078dca1b9c203842383c6167a203c6bb0d8637141d04049869a0d4c0728049009a101c7528c4f0845101e1a1834d03a60d4c072866700361aec36186e50dd20d4424284070d3a3e943d1816b07461832203c0e5003a005c251917502e635da0e9c481069a074c0238407094e123c72b44a780a63612203c475091e396a0e9c66709e61c6c36186e70dd20d4c1a184a7089e101c26c82fb1c8210ac9d184550036074c15744a98d7e1aec36186e900d610a46c280d922ee006c65381d383a60012253c48f0916395c211c1731efd101e38d86e7089e016426c83c1885611521dec3e91cdd0a16142828f1fc10e661ec81d103fd0c46240911685af00c422a4103936218d44d6401f803e192408142c786ae0a8a0ddc13d0731040e00f810311fa06ec1d5897083770b1c0818311002e00a45658357048a06ec4ee8934858f040c47e801f075a22ba081c81d12aa0b5c00f83bd058e040c08b8137025e0db40fb8997110a278444a85130b0a3ee43c043bd85ae24d440e895506da4764442817d12e2255406880cf081a1f5c1f982b7135d0e662dc8c7686d304bc63b41bb803e06ec31e89f68623007c324864f14010b5e188801e858f2154081429d8106021c4e2423d87ba14b20ddc649003d040e40e8085803e175c1848acb010a22bc3288a00810b22dc00fc23d02060a742dc8891058e262c4ed81bb13e2007c0638089010600ac04291750a1213d42c78a1d0936427c88d905f090a066c254853b20f50a761638103003e00ac00b91750a36163c14e42c78376033c2ec8103058e16dc0dd86e7003e031c015918122ea143428d858f0f7219942b68bd102350b1e2db823d0112020c26c8a090cca37d20a9c49b17a6169a081c23d037628744f889a30dc203440678089010600ac00b8087010a276c2ec85c30a260da434281031316451424d90e1214641841cc82d712c6238c56581528207268c28985c30dc2199416388910206258c0be83e31e790da64d189db0a2627c42e180cf0bb21b84081896306d205f4448839913160b1c33286691446238c504867105560f840c143998112021c8a2849b077a4382163c5bb0b060b1a1b4c089010e021484a90a70cb2428a163c0890106136469784f3087a3422081c103128d08f600f802b234e45da0ddc01f005606ec2c8917483770b1c0dd88e303ee08f455f898b143a258c15589db0936258c4bd80d1019e0224043840d07e643520ddc2c7157e262c50e8acb037625ec015801713b6126c1b4815312c506ee16386670d3e0d340dd436987ba19b450481bf8dbe2c32090c669228d007e00f91d5084624a200fc36902420c24211801f00da06fa184c81d1382175a0dfc4a71bf6) (ReplayFast.packedGroup 6 0x346c27a8a6b0dba2d12261c137048e016421e8c73235e215448988330d96479410e83730dae31543248b8512be00cc40281e919ee29bc27a809109861fb421289591a4931ce8d788330d96479468986491a2131561b88832989f16e41364c3784ce033419283171929309638c869e95372a6c62b4c138c8a349a603c64916cb193c6684b4f969e2d92490c9210c923a4c32a8b3c90e721cc003429385262b5a188c46f0621300603d8081206d1d5e3ab81ff23e12fe689887a4895f38142578dd897eb05f415b40cf819e2074206465d8ce2197219ac7010ade38dc36786d706692f6e58d8d930c8e3632199c32b06662f6a5f8c6df0dc236da5eed10704950cd6644833497a72bb465b83af18fd2f46509825297130db41d04437811210dc4a844df99a62bc41d78c84886f10dc26f4b8197f234c25a4cb4915a20cbc58a4b55839a17ea59dc5050d412cd670285c51bb10b0e11a824684d709ac161839e964b45ac5984a3387be28ca07dc0fb0a192c6603f807b208d2c4e36586d50c4d2c4626c8e7b09a52c365fa8a7c960f14ec3174aff8de2170c3964ae1812e4a249594adf8a361c1c2c78a09142610a412643c787e60f1a56bc0f10ba123fe00b88fe9597170c1e342b98ba60ae20adc327081904560ad8114957f192458843c782fa0f1a55ad18f184a15ba51fccef147d2ace11782370065246e068840c81bb037448d4a9d8a36205254dc649105d2a664b2881909ea160c2f34a93967e359c1d48c5894f32c1c1d58ad694e3382c3308e0e90eb21d464d4a6d81fe37da24cd1b7093129866b28ef718ad1a0e1f98682948b1b2c36186d10dae1612521c649155d085e36a86cb0da21b5c10b8e6b0642189a089c1130329286628c8a18946b0f7c3a14a1d8b1e45d250cc5c90aa5032637380c885b7170427a82da9427049c09a8032837b05440de419f87da067a3f0c5791e7117f607d85fc8a5b1bf43f040f381e614b2402c5b71009031691b80c4941b083c40b487986a221e2504c58f16a91c2618c87088ddf1bf437748f380f623ca500c51b1569073e0e7921a8d9b1b1436686810c564634481800693f701946a749f78dc63c924f8c66719011e2e1f68f9c82230fb43c540198032044218ac3dd062927863748b8093b70ddc53849d38c922a6239dc0eb0e7519f633e8cc28e9f01548e044ed8d923a9a236c74f09da11ec239846d20191d3e3a789d3090e11fc80a49d3a2121234804474f8e9e442a2d3c5e10b4e0a1e2798493050d27262e28d0c886b199c21a49c5801e27063348a62833b067462a49bd82fa28320cec19d1dc126de22289e2833b469c0ce49b38b8a278a105c20b064126be12f821a93531b844f2499782fa1632049c17b012525ee1f98a6892e319a45e8496387d221624adc6ff1a691d3e3a7911692ab2cd41d78e0e82f324bc0bc81fe85af016416b8244833f04740cf484f909e2c4c57083af182519de5f88c8b0756337a339c6731c4219dc71146738ce219cc70f4951905a1ca24a6c3ef0122373a4a4c0f90c9525064ad86a4927b16dc12649398bf20e9249ac36507be0e2a497c32304cd24a60e8840e924b2a6c8c5491d87f20dd43eb491984ca1af247ec8550d7a04cc00848f78b06111453648e9888a1d8a471c6590c4d1f161f992fa8d2f1a5c38f45258afa17048e543c7a3b621943e288090a4a0f1a46cc8d9146a0f7451948d987ce0f8453048d787de0f8c5c248d180d63002461c8c3163211044d94129827204a443348cb80ae1732461c445136502ae07580aa896712cc8e548c180aa01440db48bd818e033c0fd410d821a2a4a45bc25907fe2e3a3a8c1590e0209740ec9133171e10040fb903e856316c409b82730dae147428f84c70561197e32f8751078922d606d91e903fd210e1b684df1085013e0278ce08eab013c05341d98dfa09748ef8b8f02b2324436b86d10d861b542b6856f17ba076423080d918120c6403987a305310a162e187550b5109ee13d828491173a6c44586490c7a384a445ce9b1c363a6c44548af805a006412048a58cca44d23bcc1390ef1227e33382371485225628d851d1a5122160aa83751ec521863338ab29073113473b482d91b21af23f3c36d02660ac23f2c1590b261e8412e825f0d7a1f9429084610add1f963d187408fc3181423086248f47015402581748e8300cc09287408f430db452647878cd20bf23c0c36d0d7a215420e839f00aa272a3bcc23b10251d865b98de88eaf0dd464c474f89da120c80b474d8936230c2d542db89360b6c430462380d2188a1e5c36507da08a41e582ab1d6e066c1c547078b1e1f7234cc70f22a61032346c033220e112c35640ef81de029233cc6e11e7919be3348afe8cb31b54363839e8ca33894001464b864e1c1a264c4c90ec220e2318d18d09a9188e10485308a17142c8ae861f8a1616cc286461b8c2645da30ac277055d184e30e86230db1184630d861e8bfb1a642864585842e0aba2b1c71d0d491546065850c81cb032c4d480e480df1884037405f81ee0792006c1c100be1544950840b2592003405e45518012002c68f454d806245da29dc30b22e914c621688d68a5b0a547cc80e489db13b48078477221d13b62358471204113ae333834d1bbd12a67918d66884734e41f98cf8880f32141f98c708687321c1f98c728627)))) (q (q (ReplayFast.packedGroup 6 0x9cc28f8b948ca316e4139826d0a3e1474421413b82761942421c45300a62e523ffc6d311291fd636986d7160d000e0018bdc866b000c19a4437800610da3f6c00317a11f960018ade8e9f000c3a747d580062aca3e9c003142506f600181bc8fa3000c4a447bf800625423cbc00312811e460018ee28563000c158478780061f923a0c0030e811d460018750821b000c086472d8006219a394c003150504a6001812883b3000c0ec47238006214a346c003108514c600185308c97000c325465180061a32319c0031811179e00187288247000c09145cf80061e5a2a2c0030a890fee00183fa89df000c5e1409980060262263c00312ad12ae0018bb688db000c263437d80060df21dcc00316f9030600180c08297000c0a543618006466a138c0030955036600180d88067000c019411b8006441a081c6e906da14ea05ac36101d62c441dc80a481371ba4452408d87e21d72035c25d0f4101a611a834b048e05b41514067822e203a032c1250047000c3e84021889624f200ac00302722f12001c0032356005408191a7000500562e780b50007019c50280650aea008c36f80030042005445c834b11be22341f78357143e07dc3df40658042005403388b900ca000c1ab806b0b9e03ec71f40678006019c00a809a80cf193c324802106ae27f2001ce03000613cc00a82711172173c4958d1d1926162439188a3114e144c2f388190f5e29ec45540038b9e01a40018067002a023404dc64911550236046802080d3000c03380150042023445c400380ce046c03381370005019e035806508da05bc03280670b9e05d42cf8575125613bc00a80691c06226c1ce809b07e216fc0fc446d9c5611b2277c06500d2005415088b8802b195400a8653143d005613480148237163c08d84ee8c2f04f43c886d704e518261f1899684f719943e9402383d2008200ac02100d2019400a802316c2341413d45cf83ee00821a4c0a30f0d046e09b8a6c81ab18244e740d38c2e103204dc06b00d2019c27687fc804b04f460e86ac8043009401080d4804b034c4a180218236034c0108025177a026c033806909da09c46b589e11372203c08b857523b246bc446899f07d203fe3708a568137354c4f940258042034c08d809b177a203c08b8cf50dd6019c034839d07e2354c27682711ad62784035806523b246bc012888d1372283c4cf83e908ba14442bc90172192420c07f8468804b354c033806909da09c46b589e1075e00941a485870b0226321a4cd5300ce01a427682711ad627841a489b10c6626b21a4c06700d20e741f88d5306da0d2431e899886930fa403480650a223ee43ea84190c7a0ca415088b0804b01ac012801510fe221c440858708ba115444184452215026e04d80d58c9224c204dc0d312850086069809b0042019c069890900d22ef47a889ec8043019406a806701a6046c1d58175075222e4034809b073a0fc42768025004200545de86511ea232440f58ae5141e050440a83490e5a3bcc2df8a1f1dfa114a1a4c3e500d2019443683f525be106207fc7f50ffe44b41fa872d0832173c01f40d580ce01a4069809b023615d45de8f5106ea0e8c375870101fe0d241d58a0f1372166422e899f01aa1fb43fa88011432275a3f6c511209d0d264f6890881ab04740f5888c81a7034c49891d30dee18d449b40d381aa034c0348067073a13b46b5834908191efe7ae892a8ba316c42fd411b823619244b6411b92f2046c37d8914823725e4581897912e6474a046c0851d2a07dc2c78002810b1b9c41982470236021436b86d10d961b541b9859b011a131c4fd8a1d00d20a8431583571115023608d859b0b3215d404688330dae215462a880503d217443f687bf0c9e1b7452183e30c9238144bf8d8a8f7f315442a811b0b36166441986d7100a17443f68b510f7d1fb608d8855235e0d5c7b881e102e60a8412d84108f7f046c2cd885519a51cc61f083e3147917464458c3706ae05cc15043418682046c09b88330d96479442a8c55048e1b9c120801d143a0a5c261c9d3098619043268e1489872cfc31a8b42868320cc09b82c30d9647941a08d5b12410d061a0813710aa46bc3f68eb90d090d061a0832708390a5e36a86cb0da21b5c315903b0939021609b8855235e021208dc13710aa091c8d78297018e0c2408d85d102e90a5e09b824710661b5c129805911a209cc2db871d235e211c6a186cb23ca31542618507052e0b0c3df42978a0e016439882970daa1b2c481862511150a5e20e82971c7d0886110841c8fdb078420847bf8e3a016412087bf083a02c471f47bf8f7e106c39d82f88f7f0c7c52244c380b2130c12083a510c1130e1ab81f3182912ce1938410811b07dc41986cb23ca1b5c09b8247235e31cc26182530d5a39dc2c787ed058608e405684b31a3633dc5378d031a1e2e1422184f50b82024482c808d20b512ce09b87ed058620cc36b84c304a6163c2ba8e770d5a31cc8d7891312a61b7432484f514d634045bf87bf168a17041f784b292a7192467849138c92341a3f6c8330d9647948d789130c92195457e44c3a35e04dc41986cb23ca130c16187ed1227346c3268b048fdb46bc09b88550c9231c2261c137048e016463991af10aa244c419837318aa130c3f6895300651fb609b843d10661b2c8f286d7235e201467881e916fe) (q (ReplayFast.packedGroup 6 0x18f4308462389363b2a308c0e508ce19242f9856500322aac6d883e90b0e18446c48441099a37b2308c593020917ce31e8d608bdf18a433284ff1eb1176e67480028ba70fb477545679cde12044e745658c7a159c32480e50aca345423391af1155159e32480e50aca345470084671b622cbc629901d1bd9159632480e508ce358470083f3165e314c8ec8aab110637b229dc8d90ace0f8c1f78b768a4300c400e824088cf006407289d303c2119c7b84385870a37921e3c9d301cb03940f080e5078e119e1ff801f085b07cc06c43c781ca006400f836108390e8608d86d8873f171436e91cf059620041c985111656389a0fcc1550739052e15e82f6820f100c20280d881fb1c6435240e58ba60db441980e50ba6148437f80fd237a176c0eb8b8881fb03f429080e50296174c1b686e90dfe040c083825f0e06167c2b2801f0f7e10b4489911908de444a083c01f1836181c083414b8baa1c0c2cf856512263ec2072c5d306da1ba429086ff003e03940a585b1026e16640fc8d430fb609b43678622829703942f5814b0a42174c072801901fa15942df866d122a07e412f91d91c5e21941d7836d125617bc3d786e90dba041422788c31f021844287874308ce22220fcc36d0dfe460c1cf414b81ca00642e9836d0dd2148437f801f03f22544312817b0a7621cc38a800702961a72072c5d306da1ba437f8019003e03942d881370b32350c3ed826d020a1b3c28f853f0a6104fe09f863e81cb174c3cb80e506da1bfc00f8169078e0e82072c5d30a421e5c00c836d0dd203f448a86ff0c5207e42f9844f04c2097c495893112a218943b780e492a3097c00f81078c0a1efa072c53b01ca041a495c6e9101e062c56d813304811e5e00c801f12561e5c33f857a8f2f006429086ff03f209843cb49498b6e250c139824d08961f4a4a1c5b70a3a046c3e9844d04d9250630386d30c0a1f4c1394931803e103406c83a10a0a017c35149138caa19243c28b328fef0bdc33182f88f2f007c495857a8acf0fa446c45218ace14842e9836d23d61f5a290c01f0ba61e5c3d0825f0c42200c29087be8f2f14b42e9801f0f2e097c3df47978f42174e07e8915075e0eac6d645678b2600642b3867f0f2e007c2e987f68f2f24c400c45678b26159a3b7c3af118517ce38e85f30d3918a6332876e8acf00643cb85d3122609842b341d5940207522b3c6291626159a49bcaa304e524c633f801f125603640ae82b90ad61884276492b81ee14142b18992922b195455f4913803e1fde0fa80d88f2f056400f8b2513ea0984282857b83c603622b2c6550c92161c58e4105803e159207ec019020a03f22b2c66509fe1e5c77e45538e3a1a7a0eac4531539050e36985651835041612e8159149a2e3c2a98f51162619fc94a40fd81fa00642a9810503aa2fbc0a185750af61fdc67d4143803203f42a981d517de09740a18649187d03f600c8553020a0eac48985750fee03f2489c0190aa60eac6eb825d028629223fbc25d0dfe195c00f87f68aa70d5c256801f0aa6078403a83ff01b107e631386290c0a45d2082c1050032154c0ea83f117de07e42bfc649189107e62e2857f03f124261f491c6820b0eac3248703020a09746a381431aa104ee098813a8fcf01cc14f455384ba1bfc00f839f073a2c4c0aa867f01b21e4403a84ac83ab097437f8657003e075200cc64900310756374836d0fce0e7c0ea83a28217042c0ca41438a321bfc0a185c90daa154a471c5190b9218223fbc7ff1a86205409a872d1a5210a460d47518d3230c22a9c6ed0dfe306c313845b0cda154c3fb8e2e81ab144406a40198e06006444543c783ea192a00cc3c700321c0c490801f0b261d421e3c703078e222a31fc12b00650f1e1e381f700310f1e3278d650dfe376431f8aaf0e06248412e85811be217240a183c706ea3462346c66d1625155637f825d0cae1ba43f3868c878f0fa41e341438b9214641cf83a307e2050c2aa43198dfe0c6418d88e28caf0de432b49039ac2237e8ec88a68c7f00640f8864f23b23e5c62b46238a3e188a00cc01923b2193c62b801903d2193c7cb41519e1630d200cc64f02a2006431f8b3d075e22e46b240198c9e054438188df18ae006444548df8e060eac6b283f90e42222a45cc6ff06ea0fe44da8da4895f0fa41f68c0e8033062c11c879d0dd20dd4387801f0dfe09741d1801900461cb41858c1a82a3193c381801f1242222c37f825d095e35941d58c570dd20db43f387a1073e0e8c0a881d583aa1cb434c8c1b061634a2257c7031242222c5578d1907c61b7445c87031242222c12e86ff0e0a007c0398723095e1b5432b872c895f2cd438189211116097437f8627183634a43368d33085212bc2ed89030902444c0b583b09173097470b84ad053e0ca41a5821d18822f323f3c2390fcd22c61b6885504e2462a455cd61114f0eac62948a3901e0dbc8c5823104721ba43878729821a0494394489b8a421ca244ac3570fde1a8c33283a48563166415848458cca13fc422488d8cca4cda443c58b1539220e1f18aca9103199c1a682f68f93199431646518ca2028c42147c78b66319a331c051048512de30087c70f92109405f836b093e3af425b866290ff10d4007486d80b2046a1a0c34501b1021609b80850681219e09b885490a703348ad48438b72) (ReplayFast.packedGroup 6 0x1244242848b2019185e425873f1c99120e30b864b08e2120c87c4617a1ea400423b90f084ff313444d803284c7098c13f9074827b1f4422788ff0a7e04f430b886d04e50cf619e8481091240823e8c5b90b76113a33dc7d10839192e801846b2009040e0428102896720742eb439b983a094a1b0c5b709b50a5614a82028683447c6c98dc116be384219ed10f091e403a081c34102060b1e4b980b115ae05b40fb841d10aa203c0f08309058e12cc35142c78fa22252081c34102060b1c0f9918b0d7a062c6de86cb23a61b4436b86e909861efc5cc864b1625040e1a0833d071a0d846a481f71ee20d5c1188ac502de0a84062870d1c1a265c4b6839b020619ec42549979ee20d5c150832303c207cc256830901b10cf612486cb23a607840fb859f06790d861a0805503c205841e38997083a272c20e839d19fe0d824cbc34102de1c340fb8055022e0f1c20d801116c2019c46dcb371642217c594433d90aa236a038c33d265601c24bfcad712e525965ab8de10af236fa46dcd4502e90d061a0824702da0d0435e896503c207cc49082a3053e0c2446d434192fe259411a81f3068205b40588293101e092442a85d711162c4c4c6c64b08390d060f981e1003e222c1a082a104b603624bfc965124125e61738f4c92e705b4123496d854224bc20e405780ae016412349658e1a474c365816f04911d865b9876092bf33e41558ba292af0aac5d3495389ea364a494c11723751d866e885c90ec10d4e46a872d0c65029e1a980a713e1240e494890317bd254620b83fc816b199405a49318b1e146c49e40b58b6613fc05a487395b6102400341bb837604dc17d8873109919be1ec83990f49052e018834d0faa199c0a5454589de462a25fc4bf0a8a19ba1a9c667019a0d4c52282f6925732846528aff193d24a61f283e71695245627d8d8292270c5c133487f82360af467448738dae21ca032c36f00c90c6618b8318900b1c3c43f47878de6286210bc6c3042d16061f085808c2f16e430b471580fa300236ec6dd17e10bee28e880482931c5417e814905f51d0637e87868e471d04121430f8e021c8a02ec05d24110036187800c87570eac66c48df91be2eea481c3eb16cd237e2c38ba091b3199c41348cb84b60cfc14c48c388761b2431548a384b6227e19f829a813f027c02d467b8dd2232c33d85cc819f034406748838c02197a286c50d09a921e609b8c1d1a8511b640e88a2827f04fc236824690e70dc409f883909dd210e277884290c330d41f28d468b5b423c2d6478584ae1e12422cd5907ca312222dc45b1131210e2f3802d00451f6e50b875f13fd0196032880e8f4708e44ba4785857a086a376c6ed023517be2f78a3107c22902376c2bd0dd90e163c28384813b027444f4769803608bc6aa44678cce119c43c42978d860a5a1d5cc8707562fb2382c35705460a8473e832308391c0e62789c71085005609c823904620052376c25719d104e68c58247027213ba35bc87317fa0f845ad401589de00541244655875631fa31ec36f031618f449484a48c7b0dbc0c5876903fd127e359849e8bdf0fbc1f18b4c8acf154c20e87d10d490e7e3d18244834f13ac11a834d034d019e033863d0c92006466640678c92019c1cbc64f00323342033c39f00cd0ac61cb8e5c8433163c28d85b700421f4c3834067856207ac158856700ce086432491b3001e00642038b6f199e32146628cb118e221341f392fb05560d8c6ae88648433006432482188563019c32a85ef0c92007c15886b68bdf19542b3801900ce192409b86dd190a33142f78589100e25fc6588c970b1e38ca32ac0190c9208642b3c067010a159a2c0c3ef07d62902033c019180e1c1403344df8b02161c6cc406780ce0e7e32483c700321adc64283ab11862faa033c6490e06195426f80190dda1b746588b6f1946321428883e7073e33143ed89e500ce101a3edc965139e21142208c968e07137c32480190dba32c45b781e903ee296466283ef100d195632480190432159e32a801f0e06159c3ed47038c9220047b883f100321b744418bea8acf0fec7b844df8c9200643278cd10ace218432480190e060f1c26f88c38dd208d469e84eb042e462a453c4411b1521862b38649111200641e38b648d6f006432a8af08acf1c1400c801f1002218445186b707e2102432480190dba2dbc6518ccf18e207dc1f0856719891ade00c864f0c92229c2038cd1114e00643248c8516de328c6678c710d6e33142c98105089e325c22090f68d6f0f9c36e8567930a1adc2b348a78032193c3248f7119a121ce1ef83eb16fd2186430864910e6222600c821890e7192400c8beb0c920fc443980190dba220e5b78ccf17ee31c2439c01f07f52186400864f0c9200646688f71043120ce396862687f707cc1fd47db80321f6a400c0190caa1f6e3248af08f7f10743cbc1e106c11dbe18d82a08c7f058c27646118fa6350a2f9c505254d10160aa8405073907e620081f88acb1bfc33f82610c4d056e0e8815a83db07b48eb44679a2e0be21e3c01f1ab621843e88eb881cb140c06c40198c9200642b283c708ce039400f82b10be618f445345ef87ce0fa451c409b8e1e026a00cc63d0c22039423386490be600642b28dd511be36c4288858715560fa42f78fb51b11184631e861101ca119c32489028c23))) (q (ReplayFast.packedGroup 6 0x8d421784090186019c0cd8371046a032c296888a8337167c70685d517524412065c66906420bdc19f8684814f02b411a842f1a920dc4161801108121e8c03380a716d6113c28380cb027f099c1388db6819743d40b78340818704fc5b540ad8196218c0cd80cb0022102437480ad114a13fc332800700ce1ce45b5927b018502b606588790dba0884227801100ce2dac3d180ad019621e429d840904ce414400f8843006209f48698297043a2164212895917b236440488aba852321645428290852f019c5b58409216a0b545ba419b819621e414b88630022019c29d86dd03350a5e06582970022019c0658cd310f21b7429d8859084a019c5b582c7043a3374769864519510b1e36e918b06c62d3c609898500690a5e2ce81968443019c669419b8ce62dac8e7912d12ba0a5a089c959169d032e008853b0812044c0cd870d23a646ac2ba86cb0dee09248c58117043a312c0658407058e21643fc8ca31352289456140cb8a761b7c0658859239e10948968220858f1b84795895f1b650ad61c291ca856305c41b882b084430884724892a85630a8c489829e852f019c66c42919b7e364482b8de08337066c10e8011022614ec03386dd19ba216466984251da632aa13dc63512b2387a0cdd18b06c6091c08b8011022614ec36e806716d604ac66e819b16f623a2138c441088a3632133c443088a35d2120cd0318c62eca0cdcd1b130a2f3a095c12b174d055e66f864519a504fe32484068227004429d8409026e10bc124823104721b5c365837300ce47945b588bd027e0bec76a811302ae2ea42ea8f6b213641cc82a819b152a29a454f41578b1e0e6c468856f0ad2055c2ec42218dbe1acc3a189a910ca24aa109c293040507561f783e714f9061670585c51bb9050e23a846f21e904ae6df898519f9047e880900708ee43ea081c6df1309032e1a18635080d032664286491919031e06b80cb06bd03160c8877e80d3266c4d4405798c20ad4150404b8b0a0bd2008c011030a012c163801080970044025806912fd012e00880c50526012c25981032356031c124805709dd031e0b68010818b25cc00840578dde222a02ac8a71b6900460f481f7002101462c588870852075201ac603179d004600886d12316092436286cf020600d4198841d039605bc0b0903e806b1b143678035231a29d201ac007023e00d40624011820646ac00883c700a21af40088233025619a43ce81030e020db441686e9010a173402b805504c9015e0418057142101561b686e90ef61c8a008c10300a21c041b6882d10aa1af409586e900aa004406380c902de05842e68317005645dc30b40c780a2040c380836d105a215435e812b0dd208c404285cd0fe60564200814301060224063850c82871c04086816f207d015e04480c70c3e1352008c0110f410156028836d105a1af408186e906aa00441208f490286276a028c12b00a2199413d805500ae159a107c73111ae29ba02bc81d08be175a02ac05106a212cc3cb405184260214095822100a222b402a83351241015602b805509c2124202bc2672316015c456849080a304ac11082670426040c230820f048e092402b84ef00a222b4230922f09a9099e0438083103a175c59c8308841f040c1098221010a0a4402a84e1115a0e3402a826708c21ba41388241041e0c4c19e42918206118430d42678dd20a8c02a838d046209fc30e82a08443084c042812b020603ec14b8221048e092414883310daa015c26a84590abe2cc2110c12b010a084c07d82970442099a14bc0170106022427084d484cf248422c83450696299c133823909c213542a884a28443084c042812b02061ba437e846101f6186c1988055071a17343184213810a0a5c11082130986040c7b881cb0bb20d6a14bc0850442084c44542218dd2005c01580c7103a175c6de850b08aa0ac2109c1030dfa088410982970492015420d820f041218aa14bc2970443040c2368411046208e420d824904060a4412d822088371ba41c687288823040c37e824723161b5c53a4309903a0c242eb4267a3160dc44b6834504cd0c263348a1084270a5c8c5412b82060c2435e85bd0822099408182130a0e0c2435e8855105a16f4095836d0dd21e84309855908a104ae1b687010dd20c2c28d812b0e9e45dc47f86131e92158419e441186da040c38086e9061645dc1aac06b02050c2618491ab02050c2620d841106120d141aa81e101b1099e8c5829f06e2099a30dd18b026613ba2dec2130a0e02141fd455f86361a1220dc213010a104420d855f066b0cd4123455f8a0e113c248c16f0679106e2088309010a084c28381030836091c1248239089e13bc23082b088370c2408186e9054601541c682310e5110461098920866b08c44b64213820646ac081833506a2084c380841b0f010d6e1ad82490dae1b2c70e435b82c205bc2b54213866a0d4425982130f7e203c384421388220cd41a884b3010a0d6c1ab81030dd216f434b844f067a157c2ac8133024a084c41984c2882302141ad83fb889e0ac202bc05711a10d6e19a835b0a110cd608186e9083a07cc19a86bd10aa20b41b687a102b20ffc0b78509062e117c472825d17690cd619a841d0396104419383a50d450cd620e881d07f50c5e38083a304120cd4086830b0c35084e18b821288a338fc228833d867a) (q (ReplayFast.packedGroup 6 0xc460f9831086e700a400b8242857309742c98159171e324489982b9123607621b8c25d06d20dbc65786e70dfe195c039837106ea1bb41a94371826205cc328436f8da21a6461c436982aa072c1ce435f8da21b0c58b40d781ae055452283a28613166401085b704ba1bfc32b86e712821f541a8835b252a1c3c1ba830912861b621adc3271e350d560f1840c86a3097461c86a706ee184202dc0a1026a113402d43458b9647c21a1c6c50f250d06018876a867f1b7c114913a866b14fc40b4333895e0f94525432d84aa29320a9c5c902a50c96224849680a3014450442e3844a0b8a18dc65517c90c5e28c860884cf3dd4133431386ae2772154c2a913f102c611780b0829700a40a543098c0e0c22132c00704c908e630382388043147401040d58dc20352097c12f0a5d0c461a8846686130dec3c242d5845212da168ca7917010b1e37989c88587092c02d85da82a714640a942b187f23ae2154c3ed07be29aa14ec70f104d09ce28d858f0fd9099e2f7858107da28ca11cc377135d08d628d858f0e02056481f423187f230ca10bd151168107564508da5139a043c1ce40dd9b8e03720cdc1750392057a0abc1550f3d01ae0358b488267001c48c412f800e1ba429e412b8b1e1fa2092c5110ff501ae1998d73066601aa084c125026600ca07acd1319fa15dc68140d191823cda035c32d172d01065d980911af9008e08d8d42800f1ba4020806b0e1e20741b780070dfe09747a488550d7a04241188531004610dc1858234819f36bc2248d8680d70104003806b00820044374800706da1bfc12e8f49154e05540678699081a155419387f4814b029453e83e319d901a62cb91c88083085c020836f109a0344020c267000e066c0ea888b0022001c3ce853b025603d40ab8117025e08e436e80411c1a21648e787f9234209cc034829c80831994020406980d20a5a14eca8f152a21bc55442979b3e369c6ce8dae84e733f4681886f1a2509c64cd849681eb03d4133d1d9000d096e27b89148443135c4454217a3aa001a07ac0f501a3062c118836f1a92034440742038de61bc46ea40f5800e4754008812b025e001c3ce821d0a76080c07a84430c6a363a109c7c51bc1080e07a80ed8dbe03b207ac4a901e9080636f852a83ab04dc0ab41a789361aaa079c6351c1503b68bd827a814b0fa41ee8a6e8057005c01540418b660294020835901e5029605280ed01e5066e00887f30f42096494a41638746058c14f402b80561154697415790aa001a0a1d157053104be35e80068257006400340ef81de134a07ace191b1a385407a8df281e732f459d40a783aa029c5cb40d1948e03443d240a783aa029a070c5b1102a24dc27440d181ae0aa41cc40b18c0e1e12032c2730fba1b24564404189fe45841e08b10804b0394588401581623352003c00703d60102003c041206a01041018065000e35242758217034d001e02080e1000e019c0128429002a03cc6694025806209f40088067081200940708b6b19a6034429680f38c6a3362068ce0d0b3e43dc86b844501110196020806501c2222a044cdbf12ae33f2032c067234e055a00ac49d1099001e0088409008203cc044800700ca16ec1b48015085200943e4801100ce10243408461234e2dac0cd40658082019400a806701a2469c4a34065808203cc044803108521284012812b025e1c348e986cb0dee09240328688825f00c419084eb0022019c5b58031064210a400e8409027e43cc869819b08c232f4344850901520c6c87a905121ce12d41688b9e825703cc09591a723560712095c04101e610a401280110812019c3408b6b08c2066a044c08908620052079c01108120104079812b000e1f24097413d85921d8c4e7833b0a5104be0208681109a1b2c36a8da2825703cc020813d025617fc36291d282570104044801500620c84079813d09d60044033842b004a00bc2dd840916d6213409783630dba2e540958221099211140a190f0827b01040448015005e1a14192813d0d9a18b209ec5bb099e04bc5ca40d1802a034434440f38402010442686d70daa03cc09e821281e70044020820101e6102442686d50dae001c374821311fe1f4434b817305420c942e742138876080e00f801481e701040798507027a012a079c041171a213407988ff02e6084c101825b0b9d03ce340802501e508d630288c2845b0c6c1af42138d0e0c943b7420180820804070c12f01c108060208089002a10ac10083a5009508060088041011200542158409018605cc1d2848281e7141c10983fa818b2f8463d4065863632fa020c041103a019469e8011018a035c31e40c5805e0dbc06240cb8af236da056c6351a75029e1f48a3c80970eec188910f08ea442a020c0ad046a010449280ad046a0b0c6a48041234e0ac2020c0ad014e352436887c7015a08d4020834d0cce30b2020c0ad046a10bc0088409089e030c033813f111635241b886cb0da21b5c16182350f461ba41bf860f0096010485a404b81e6032c02540f382da232a020c2cd04d20cfc6f382af20a2434c0208201045a1e2418092410e962ebc06e90c101e64002065c7330545029e05682c3046a10bc6a483710d961b5c0088409014e0d3427580cb00ce39ac157819b0532035c0b88163207d032e00880c2814f02b46a480a700221e8c334829d1086) (ReplayFast.packedGroup 6 0x27e117825510fe055a02dc5b70dce1bfc12e86570faa25c402d81450e5a00cc319823901ae0dba012c12f000a000c00380190dbe1bfc12e813b1886195c36d82c90676034c077809f00321b6c37386df04961c5c1a9868d004903be12e82370fcd034e62180030dfe097432b80050dce10f429f8113043a0a7c039873308a61cb408d8149119e10a446a862f052a0c8417a409f8a3a120c3ea887e804b2ea4129857509961bcc54a8dd31212353200ac1350dce112c29b84ab037a1142002c0150006001c0ef80190dbe034c1cc810123aa19942ea81b7022e04d4164833b013e0014077844b0312199409a80ef08961f4c12a8375004a1b1c0b140ef8b6e03bc1b0402586ea19942db844b0fa6095410d829f080a0afc03a8024813f077c36f91cf225a21643da8ba9032a027c1c589350d622c3c26541b7803204048ea80150006034c1cc8ba90baa19942db800703be1b7c8e782cb225a0f0c53881b7000a07640f389a509a615d43cc41e78e1e1b7c8ea82c9067619942db86e7087a113413d811b043a095414f829b24f60dca0eccba90dbe473c8968a7105960f0c8338542836f077c36f82cb0786473c89682c906762ea4109819512b210f438889a4832b077c36f91cf093a44b4114809e820300640018101002904be615888a820330ac44580d38dce001c09d8c430ffe04bc08082fb1cee283469440c7865a282423087d2802b30ac0018019000e031c00a812f01a61ee446991550a121c7469b412f824e04d4373800702761cb43ff8d29006209140804015818e00640018007002a034c079c51b0b1e085c09540d383be015e36f863501e6382a00ac0070dce1bfc12e813b0cae1ffc0808335030a1c7438b801513b604bc6798057003a34a46b1865902aa034a080cba90baa001c0ef86df239e44b437f825d0cae09a414f829b00e601d419483190e5a34a446780d9032a127404f815504520cfc83f90a909fa422a063c0030032031c4458127026a001c09d872d02020914098c0311a51040600386e702021c3c1ba83530a6a19aa063c003000e04c419a888b04ba031c1ba8f51021e12920c2c7ff0495031e12e86ff02561b9c0a2824b0e2e04bc00e8073054234a406392f10cb1051628e84828263222c00c80030dce001c37f825d0cae04c438b813b02020dd43ff829f00e60d4a09dc58f03b104c600386e70e0e0404387866a8203077c36f91cf234244b45d485d50a0e127404f82292172447c55e8e111bc6349c6ce8dfe813f314460b8c3b0f8a300a001c1e9013e000c09885b90dce076c05181b70cd21c7c1a181210d3248fa001c09f020208bc11b811b0702079c001888b0cce0d3460a4003826216e411b822f0006114c08d831d0dce0974467836906de0bcc5ca410196a6027c00c81011116199c1a682f70b721b9c56d81310ca239ac1b482990f3e11b2080d1b31752175409885b90dce001c37f825d06e2195c0a2829906521c7c17582f1172a0b0c0db837503fe10f40bb83f1027627dc0808d5e827730ec15b8c46820335346988d7105b6355a04fc1e9013d03ce6fc8d8f1bba13d4292409f8032040404f80f31856001c78c91b317520b7c0c240f3985646cc09d80f285bf087409882fb185646cc36f82c91a96473c19d881923422da40c487d9189e1ffc2ba888b0cca169a0c4c21d000e10f45068d2904f5027e0808c2b0032001c78c91b3013e2ea40c480f305be11dc08d42df8946211a0c4d1b30275061661591b30c6a04ec6fc4101985600640038f19026246cc36f8185020208745d482c9239e0cec8d08b6903121b5c16f8d5f1ba637ac53485a907e20fcc0bb82771a250b7e00381890a3e468400c8c2b1e32352c43291b3175204c42dc81db01a205dc2d48c471aae372c97d83f1082e1d5c152833e831304c419a86ac830b46cc2334101985600640038f19026246cc0cc86df0baa106c5d481850a1e0b248e78d8718a2357c4f58dd31bd602fc8d08a690452449c2d4841720da0b7c17284950202023c0c44185801e001c78c841b02ae046c039829f04ba01cc1518d4b103246cc098888b06b212cc62785750c6a0612259c1310a661c0a20dd1b3000e211c1c08f191752106c251c5750dbe471a20dc6350836382a0c2cd8f030a21f224ecb9717662efc4bd8b84892315f440344838dae1b4c364825d226630e41ad8cc6813f04c4039844d013d055e12a8ce90d4e055c276447784aa33a41b486a7163e1e7a109cd7104263492236c16b0739119e5cb8f19177e2f1c5d98a69239e0fc41f991a1170a4be41ba8f8e88b31b5c7948c3888a309747a4443b82d20e7412c80d8886f1bfc12e883288631e84217c00711f90cb61bb832c885716dc373859909fe00845aa8751114904ee09882fb0dfe09743ff8d290cae181c09d441b8b7204c412e829f02e601921b9c67509b104562918114810f021c04182f884870dcc121825f061d0f0601085b70dfe0f02208c2550b8d103650085b1061e097c3f243fb8b661bfc2cc802107832504611825f12910eee55a8b93175a03042f486c30fad0e8e11b805a824724f431f826c813b2b3c04e8259063e2e3a04ec34d069208bc04e87010746221409180e5005e12fa1d1d2950fae048636886c302410e6e12c889e873316dc469438d8f72073411a405b80e6016a1bdc83f0745))))) (q (q (q (ReplayFast.packedGroup 6 0x4be02b84d7111603ee00c800300ae0ae432280fa82070d9408140fb89ae177c00386df01de378c3c780a18af204f202bc05701f60282080c37507f236aa07dd1d50202006409780fb0562222a07dc00701f504be0808007003203dc7ba888a8203001c00c8725234e03ee07b83c7000e304c1ef882e81ef03dc5b183e1180503de1f583df1709028600c80570006001c05091d501ee0cb4080812f078e03ea097c32d0202475408d410186ae001c1e38313095a01cc12240fb8c6a04c2050c0a12356222c02b80a1116e09740fc842c816314442e940a18142475444540a18006006400386df234e38342ef88590ff23c74222806518750016283844f0b3e001202bc019000e02848ea80b100ae04bc02d40578032001c00180b10142475402b8f19069a167c706810100b718d402d40b18c6a02c204ec34d013902c607d84450032028407b91d5025e001c70580b118bd04c636f8e0b155a11142c1813c825f056412e8f51171e358c2b2929481f7006400180a123aa03dc0ac80fb0236048e1a6825d061e08dc14d40fba3aa03ec08dc6351b7503ee8ea825d1ea211446b18b311b7e33f45f3808906c619b444140f781f6111407b410184d2183c37f825d095a195c0398075086e1cb433f862b01b213840aa8405218a43a4840839d06061684529909c81f7000c07b91d5000e006470686df00ca0b2c62887e1187503de00191d5003236bc6cf8e0d0dbe201a02bc44500ad03ce2888a6501fd02868ea80a10006006432280ee81271f5404940ef888a3702076c7af103203862e285e281af05ec2d284da81270a6c14f80730e5a20cc611862b0bfa10a404940a1a3aa001c00c80a1018f191402840a18c8a0282058c58300c9028600c8e11000637042c1800718ca019636f8763070e04f202dcd6d07ca317a02bcd4107ca30ba028cd7307ca3192012c4f51f75008e2c18511112500568e4888a800b04fc706805b221d000e00181f7000600142158003000a16642d88051002a00941a68411054201cc0b68022802b000c2cc85b100a20054012c25903c617744c980d8802b1664003801502da009440a8335053d00960b084ec802b001c2cc85b11a8609b428e83350fce114a002c003000a00542cc8949065a135c184888a802b000c00282210b6216644a0825d0572005409a80b1028a038460d40158b62166412e8064800b000c00282210b32252419683fa800b000c1108005026a049c396825d0b32009437f80f7086608b435380e10c5d001656384d7000a0fec445400589ae222c6a1851d0da61b242cc85b104da2b1c12e8351000e114c19a835b00e6050a001c0190006001400a83c706ae0784076805701e60ffc12c830d0541015e076800704ce0784615823500ad0056050800518560054445834b004b05b42564015814200140018025025e049c09a80c70e5a00541ff825d0dfe16dc07780d7095a05c409140d794ce035a077c44b1a51035e342862f02f603ec26a401584ba30e41d886a70da2059400a893c81430064002800301ae02841e381e101da03cc1ff825901dd03ce33280e501b232f434e40ef83c21a9c2a181f3087502861ab80a10cce3ae418881f30ed208c2050c0a101db0d5c0f080070dfe097418982350cae0a8403982450e5a04c206bc00518560064134841307661eec92087bd0602035c1a580ed111616dc38383a305f60b34134860f0dfe097432b87d5006617545d481fd049e41bc91490a881db078461582690a0e016c445860f04ba08d42ea8ba9219e43ac181825081af00640028c2b000600944458c2b0b6e1c1c36f8725041e2ea4164833b01ae0874089843d0309035e37f825d0cae0bec06b8073095600cc135823881af1b7c37f825d0cae16dc38382fb05320a2411c803310721a9c22c83f10d621bcc12040a1800e099c61580f300ad00960028c2b0a0e006402d888b04d2104c1d987bb2482183c12e872503f208d45d485d5219e1aa4160824f2206438c0fe82b2800b00148ea802501420e642db80030dce001c00c897117521b6c36f811a81a704d43e984ab04aa058a050c0250006006400391d50db60e3402b405ba23e254c7084025804a001412e80c70142016c1a68cbf0781016e62180190006009409380a1000a04d439680b1000e1b6c06386df239e44b412e805b020200840b280d7073a19c41f88e1125f6378a050c005004a04d4093872d0162031c12e86ff000602841a68411028a34a4653862b197e0a84214873316720932050cc43000600640028025026a049c39680b1000e1b6c06386df05920cec06980a081631bfc373870f06ea02c41d040a19886006436f85070baa2ea4050844307062b6206bcba902ca34fc1ce40a19afa361c53f8cf71b02170418b4025800a009433380ef0b6e0bec06b8e7718da147c05087d5006603b40ab40d7800a03bc2db86e712e2035a076c14b0065035e012800501ae03b208dc11b0202473c8968660820306747778abb1bc237f40808d2481db10f400291d50006001c00c8149043a1b6c0764149869a1044333839b055e0bda08dcab71c1637746908df9020315f428c817d050903be002802501ae03cc8ea8003000e006436d805681af0d3433386ff04ba195c14d84ad0faa01d417d8c14804b001401285b705f61c1c02d888b0b3626942a18949089a) (q (ReplayFast.packedGroup 6 0x273c16582c9059e03cc07f8447087e0e5405f83f502320e1c23282e5040e004c162876d0ea6025402180b308322854115872708de155a070c4271036038207ac5831d8d03be8e7912d01de471c7ae8b3481df38147798e0080371b843718c268007007c00d800301de1af43a0826481df006c8ec800306da4754374801902961bfc0828855116204dc35e8031002203bc333810701ea233c337888517f225e415d8615098e1a9207ac21d014a1b7c07a4107874e0cc444641058296006c1b68855085e05847a440f5827e0804148860112c900ee08d8b471e8e2c82001c01b0dd2041c07a88550d7a08ec1198003021a22c40ac87f30f42099423088cf17821ff2001c01b01ea1af442a811723aa041c1b686e90006006401d86ff23b222c409b860511b617545d4828f05160414387866f061625e460d82931ffd04160a786df014a473c42c91a10ff2041470684688077006c42a811723aa000c00c813711b618dc01d8e0b10be36ea08dcb1507d228ba07ac01b0862006c8ec81070dd2000c0a586ff02360874457852102aa03d4387880f22de1d3a07ad1d50032029c00186df027a050c6a582cf01ea21941ea83fd051604d459b415590ce006a09ac1351651052e0018149a3aa130a09ed1d50032029c0018d4b10ca04f20a1cb97178e2ecc5d38857170904f610989551ae1046e35e801a81eb344c07a88071a05041e008801a820b2a3c14b8cfc8037007c8ea80190036000c6e4401b820a07ac00d41058032000c8ea8107161a1b6c00d86df1242046c5b6811d020a0b4442c87f9064a144c4c44105820a15d42c980ff1615046e00191d50036006426186db0dbe103408d8b0b05a2213c0c38988825f14648a1411b8b3210341e0410783ee006a077d1d50006248200dd1d5000600646e4801b020e0dd4077815919221fc419185ce81df193400191d501de2b745858107028647540018019162a0f9436f91ce820f000c8ea80ef15ba006c00c86df1276041c8d9864d16422c14762885906761fe447b41078c9a03bc8ea80031616000c8ea80ef15ba1714379801912761b7c09e8b1481df07a400dd1d50006006436f80ef15ba1b6c586801b06ea041c0ac89210fe20fc43268b150236199c42782cf10b227dc67384250ff20ca415282bd030619b42a988f70fca2c8208dc00323aa1b7c00c8859084a089c42789591da610f42218b2112620b42083d1d501de006436d800323aa2b7458586df0921006e326800323aa041c490801901de213c36d86df059e0f541eb83db0236199c58a8b0506ca0fcc5b8823d054a0ca43fb82f70986006c121411b961a04bc0a483cb0235041e00c800323aa03bc36d8add1616352c432864d026903be077800307f2041a077d1d5000624841e380ee8293052451740ef8032000c8ea864d15a203bc582414995a22c141e58b46828b352c432414386ea47540018019225a468497d83f104ee05dc97c8988827b336c5824135962a1f14582412f95a20ea45cb411b875233b2089c11d01fd041e45c81d482073a8455240fb974e047451e40ef968e0aac1b283eb0dbe2614156833e81ab03540b291a881ab0db41bd8b88814315dc05040c787ca1242050c807082a2172047c6df02790226200815d073901961ee83df182d016e2be91cc80af150c22982528007007c02b81f700ca000c02b84d7000e006402d406580ae07dc001805709ae001c00c8f190db60194333834d0d4a0d7c34f850508a230e433f92a680cb0064003805709ae031c001c05703ee02240328003011e0d3404cc66706ea22d434f400380ca02241ba805709ae000c003801901321f5c0fa81068133046c22286df0c6a377455680a0811f0354032c08900ae09743908f51080601940478667069a17cc352408f81120194390840307e21bfc44280570572135c001800700321b7c07d808f013207ac42c87f901de3c7461d40ef8dbe21643fc86690b662d3c71d811d04e210f407784d309261972047c0190006015c26b872107e203ec003808f00ae135c00c8003027e1c841f880fb0dbe0b2442c833b0ff2044c1c3827081f71b7c6e08d9f0de628dc3388dbe80cb015c15c84d70006001c00c80fb026a04fc0818065011f30ec610857920ad019636f82c910b2019419d87b50ff225944ac8387011d040e36f8c2f174e36fc164822906cd023e24b8ce50a221082044c089025e0d343338057011e135c001801902061a94446869f0a0a19b40a1870102b2164c1dd41438c6a35b46ee8d2107e61bcc5808f1c825f023c06ac22100ad023e0448057011e199c1a6869f095a19fc03a857a811f015c15c84d70006001c00c808f1826135c3228c6501aa378a047c4d70bbd0226097805709ae000c003801901123e4c00c800300ae04bc044810309ae001c0a1854702b20cb42c9839f016a113c09f80650dbe0b241ae91cf258218d424581ef1ada34845ea8aad1bf2363c25d8b2d0d060d945b8907d030205fc24a808f054e102a05ac1eb0169050e31a8ddd1a420356379857906ca0352081c4d70235022626b8007057204d409f8089185e30ec2bc8ed88113022436f81031a9a340c1b283f30481040e2888579159a1d946c88cf7020634c209ac88d0263078c3c8410387e6040a044cd41174e33f40448dbf07e60d94300865f0ae219b416a86291ae9) (ReplayFast.packedGroup 6 0x52011c00502910056002800300b604d454986fb234e30ac8d591a9016615d400a808b020a008c1d4805480b701a4002805b2356248202dc0050006016c327811880b747540018ddb0006381c2e28ab118b20fb470d834f00b50156516811d10bd00560838b1c800b00540028093069a199c02a809103e20d7c15c8a4d0fae026412c83548123006404991d500aa00541a780050006316455883ed03ee0ae46f98e15013e024202ac01900aa066404991d5000a00540018e0703d203cc04e8d8d1c323d0c6f94055a3aa000c7038ab1012a31641a786db000a02d46c680cb00aa031409f80b0819747540018d8d09ea035a05ac0030126475400a80050246381c62c839900aa031408e8df30196207a04ac09323aa00140018f751c0e316405a80c50129024e00280930b22034c15c888a81a707dc049c019012502c624c8baa8127001404980d30162000c5308e071b1a13e40018c591ace0f946c6834f01ae2a6402a40d78f7216fc2f240d3812602c4001800501a600540ac8a610242114408a40d38006024c0588005065a08641a78a611c0e031427d8156819746dc51240c7895e0ccc53b40938006024c0588c591b1a031c06581e91561032e6db8e0707da2a62063c005016b078411a40b1a3560012049c003000a46ac7038c590126247406281e9012b346c6db8ab1027a37ca049c32d0431001600c800480d30f1c00a4005800a47540018c590126359c1f2801500d2376c04a80550196144404f8fb51b19027e1a6888c812b475400186e70b6207ac56d8ab10952346c5fa8df2812707dc034c00523aa000c62c80151bb60d3c8ea80031c0e01a40638d6680d33ae437983f100cb17142be88a8804b019449d8c02800b001426b81f703d6000c0a8888b0032000c1a780690db629a46f94005804a027c049800480ab04346db400580320012012c0930006027c012800300aa07a4049809f003602546e68d9910c2096c2c182b4812b000c02a81e90126027c00d8095108a360c6d488590ff23da204ac05503d2027c0498095032e15d4069409580aa07a404f80f480ab027c0498003012a00967028dd91b1601540128db4812b027c04980b50006006c04a81970aea02c46e68d471522096c1de40b18006034c6248aa1016236a2069c6f30006171412d82c70bc20fc440d872112b6109c22d8422816b000c04f801b002a47248d3875d0aea0fc41fc80b4813f000c615809f01a607a453040d3813e30ac00181e901a5027e0018c2b013e058a069c15102ba055204fcc2b0295024e04f81eb0125027e001809303ee135c0a8809f0196006462c8ab10db6044c6db40cb89be032a04fc015012607dc1848015012616644a4822f04aa0ddc01083a3000607dc26b8a61069e027c6a180d30d8e086c15e81430c7222aa049c01501de19a42dd80a301ae475444586ff04ba18ac32b8605012503d6001801b01ea13ec1638105082a201a077c00301de47540b1c15502a229840aec88b09f615f4163864f00d1055e55883bd1acd05460a88dda82ab1dd4703409585a6025431d8dd4812b171427d80f5012a36c45558e7118a503be00a80ef02970d3c001888b0e4a00640a1cddb1562346c4718df2822b18ec70a40ef80061bec8f291c9234e1d7400d857502020fc405ac2a901dd02262e284fb0129005600c801480870de408a4015811200540fb800309ae2a4a00ac14b0112000c2d680430b220d3c2c880031be60ae470a8015016a02466c686231c31005615c8593002901a60018142808702240f580030086475462c8ddb156201a46db8579016101a600191d5029631645588ddb179e0d3c6b380890b5a10ac6c68091059e0f4c0d28387129a37cc20b8a688087000c0a585ad00d2006c0aa8d6718b2281c5018bcf1bb6386c0218db682ab135c04440698006052c2d6808900d2359c1a78bcf1bb62ac470d815507f6363404884f712c62cb4213848508de1e1c6f94155811201a4445414b83ee02220a1c3f10e4212a209ac1b9075e0eb460740898032022208ccb3d075a315a044d1d50006381c044800323aa0464134823f069e31645e78df304460ea41f585c31ace050c6db80c51ce63634332814b123a346c09e8135156104f608e813c829717542cf90ba8287000c6f981e91562050c1c68dda8287170c5e783eb0a3204ec6c684390c12346a09ec7ab1379022604491d50006386a09dc57d18f904668ea80030232316209ac513099a472c8a1843d050d04668ea8003167e1b8c08c91d51e32000c6f981350afa03146ed82350e0204ec4428bfb09522f5a09ad1d51e321d0c40c881e8233475400181e1023215f406282351bb504660018df30b862f3c1f586e3238d02263298019011247540018e068113006404491d500062cfa086c7451a7103ce55891b31b6d022600c808923aa000c27d834f1ace2f3c50a86711c3102268ea80030112006462c408981e647541a780031d361c9412e86b7011208d400180c509f6193c8e585c31be503ce8ea8003069e13ec086857d01e61c9435b8c7481e704342be84fb01e60fac63a410d8c9e376a079c0f31791041e61383a91a71008e613802318a504166b08d390047171401184271036178a045cc4901163562079c5c5012902ce61a8d4707522c8a04ac5e110a23df2021c5790a22174c379832f1f6a))) (q (ReplayFast.packedGroup 6 0xfcc4a540a3816a09d4051807d010203c421a8539036a04e44c1898112fa1ec4406836b0ebe261a09cc13900fa020403d814b137e040c39e84491049052e040807b0296264422484c10fd60ce43af89d0829701f4040807b0f6220341ae836b09821d7c224899c827301f44ef896f1386265449985c310aa19e41f288fa826f01f4040807f12d626fc08f810317fe12f2078c14b014601f4040807f01e226fc4f381390f9e172409b883481e30204078897d0e6a261a0a5c07d010227a44ea87b1101a0dac3ed40f180fa020403d875b01e21fac61e89d0827301f44c089e713d21d344df4137877e26ac39e82150205042e0e7918f0dca1be472a8b9c816b06b40d786e5016a1c7c179824701d103ce0c98344816b020403d807f04ea02d473c80f31d0902d63b38274803b007409c4095812a218c05a40f38b9603ca05aca07026e286c05a888f012a1d7c41b883507b6052c470810b030a258414e89a082971d7c41b83d50296061c48580071175061e03d807f07de0b8a085c0b5111e01f403d807f076e0f8c13783c912160fc44a286bd10aa042c20e833105ce40ca0c2c07d01020efc39e89d8829701ec03f8eb4816b07c404ac14b016a02544b08185137624744a24185829602d40c3808100fa27640c289a10e7a202c21387f90aee389c6dc846b0f0d0256040807d029602d44ec818513421cf440883db04de02520c3c14b016a170c4ec4185829602d4042890b0dc6276403e80810f6246840c2888f07da473a0c2c14b016a021448589d900fa02043d8881107b609bc4b0880d06d601fc4028a210f9e286a05ac011030a23e4386859b132246ac4d387e10f9609bc4a780b5124d06168d5870d0b36059440488190aea207a0bac16510161fe447a88f10a3229ec47d416580fa020439e9129131d052e4f789bf029646ac4d5414b8e1a01f404085af10161fe42cd81031e3a277a09bc01101d104ae001894481e3020403d807f0eb61f343e740958022242a02fc00310f5015e33287c2809f1d6443b4015802a04dc027813d0292170c00191b3027a045427a834f018e019c08c82cb030e0e4422184ba809f005409b8115069e000c8d980c7110e16c421e820d009e041c1658391023240f2027c0030dce21cc46c40279112052c62c40158256163c56391b30a36005402680f102ce015c0fd8429039a15aa00acac72366214c0f6812b0a7e23fc2c78027009e000c28d82e902ea103c0c885d900be061402b84290ad22a2c36582491f52025431a84070029013e8d9818923661ccc3aa804f026e04540b288490852163c71f41658b1e221c09e91550292170c27a81652239062639d812a830f179470341858b1e146c00e893704e61c747784183a60e0bf2063c6db0c92031a019c03306fa2d620c0c03701f905fe104866282f71bd457941718a463ac42b6416582ca121c23f902282cb44442469010804f009c18e40ff8af203fa0a8c00702a1058e3338a7282bf000c669415d800632ea016c57d18e9009e0168027129207720acc00315ed055e0018a3e82ab0f9c3c6415180062f4a0a7c0031851052e0018a4e804707440114149800619f20a1c71d0acd05060018b78827b000c67541359eda15fc8d38c50826304c4099c00315dd04c60018c8307522fa2091c00319bd0486083837f00d1047e0018c6e8083010454a405b80b62dd208cc0670cfa21d424d8cdc8097012c5f94115800621d202dc05b19a5044e37286e9013d01a60018cd300062fcc0018068821b2f940038aec821315dc3708806820f000c33b410595ce1934203410380063282058d1a70161040616c80dc81f71b944e240f58abe0d241058ace81270fcc04940f38e1e064c8f940d580063362055c4451981005e00b80070ba23bf44bf80aa802b047c06a8014802f019c00b40ef80062ae2055c44f0679012e52f811d1955005e00b870d03ee027a00bc70d0bf616d477e80ef069a02ac2e8844f0096463c00b813081df158c2fd4017802e009c448898b121a268c0a0811d04c501be001831b196d006e36f801a80631284018806e81af000c66840d5891a11ec87c40d399be192466840cd81f62d8a065c6430196088c1138b6281972cfc1118bce818b040c7508a5081431b8405040b58df604048e440b380061022058c70d02e61c1204fc0030c190276001815e81372c541f98b0481332ea43248384812b000c1d540938dc60f74338865d146a473c43292c10e5e168c34140918dc60fb4164408b8c020802034c0070c9a2be202dc229044a2fcc0038af880ab08a41b283df05562564410882b25820f544a883c480470f3c4804015a00611cc8024005819a1422001c01f000a0db4001801500461b3c387824900221fcc3d0826104be32d408484611005008e001800506da1ba400a877b0f4222c42174015800604cc0024003800a008c001801500aa3b6c034813723b2022a02ac005000e248476d8023800a47640028003002a008c02d805510aa022e08b808b00321b745588ddb1ace053c6f983e90b92024404d8d8d228a3862048c4a917ea346a045c0030032376c6db885f1c0d01a642a800480b700140118007127d015643380048047001437d800710aa035435e401580220016001801509ae001401181351525008e0fb8015804600140018015026a469c549401583d2) (q (ReplayFast.packedGroup 6 0x1b9c05780bd1cae02d473182ed085211d472d40bd816a02f4057c0b5091e03a405a848f01961b9c00c8059006a10a4176829880b31b9449040198dca006449f803500b20a8a056c0ad065e041a056c6e50dd2043c6b340598006082400c80350d861b94438892f02f225b403380f50159006605a80350032393c2478f4a803302d400c80590d1e1a4c7d586210195016600c80b5051a1b9c05f847d091e3e347bd84e10c42113c25380591f5612c474380af1e01006605a86e71cc61a4c00c8269017e11d472b8e5b089e129c2708621096238d402c8e6d1c8602be1838ae0803302d47318693006a1c6c38c86e902b20a0c721820903a605fc11f805909ba38d43fb8e57042212e400c80ae822703e41dc41118c421534250405d8dce01746bd410f8452305a05ac6e50dd203cc05a410b8dca222a07dc059006a1b9c38c86e9047e0d0439b845709a2060a07ac6e50ce503ce0fb88ac81e31b9437386e9003903b601a867a81d302fc7bd40db8cb62e7a036c06d01a303447308e5a81a311bc23e8e56819711f47c640bf891202f62408e62817717e42cf40b981963c12057c6e517b502b65b58f6e806f1b9404c4035815a00dc1ab80350c920e5a01ac0ad006e0d5c05780351af102be372815e806b02b401b834b0dca0d5c0fb86e9088a00d456c86450b062a6c3c783eb011d00de37280430dd2200459f8ae3176211144908037168e2b44065860107d60802056c113015e00dc1a38359003e036437286e70dd2009c07780ad03c63c640a08445099a052205bc6e516e902d60138645020d02be37486e5020e1b943748645004d02b637286e90c92009a02ec58700b901fe0e1807e8153000c6594095812a34e2051c7430f4d02560568095000e010c5844095a34e03ba02ec58902050026004805c81030024182407f8012102a009c009002501f600483f680f7332c2be8cb680f3010c0018af880d301a42a282330bcd01a611d897480a715f40768f1c8087014c1348043100201a2021c3ad0085017e42091e480a7469c001864d0c823332027ccc90c8a3312021c0030c9a334a019c0031985008e0018c9a803b009c22280ee801b063c021400b87ca1f8a004c0030012192449940098012025448b8023012a003400488c907de01f403d81a10efa468404a80090256135c4b5807d01021ec44b44009801a002400188be8013008c03d807f001200740aa4009801600cc003812b0012014c4778135120a013c386841f235615d43d388f480a7000c01187590f0602fc03f807b1d7a24ca019c03300062272019c00300660894499403380460cac1f4807b00fe0b7400ec7a9071e1d62006c00d025601f40408023001626fc0198103003a1df48d085af00a50076006800b004600cc08189bf012a25ac095807d003a047c1f982b700a708544d5401d801a002c0118033020604ac04a896b00fa01ec1f489bf0b36068c08b800900f2020402985af0b5623744d585bf0a86094c37c856902e215b48c78429021e007438a4053825600340058023012a25ac03e807b07d2068c08b91bb026a1b8c8a04033937e02544b583e9025601f4040807b0a4e1cf409b881107a604440d189290269008e001800910f50036004805f012a01f4040800d07d225a43d8880d06d625dc04a875f12dd00760298032801b003403e8081003a1d643be91a10f62000c493401d812a01f404088ed12d21b8c8a087b0801b025403e808100f600344b487b110220f4c0d1811710aa245a006c07d010201fc3ac877d23421ec44e18ed113a1002e431812a801304ac04a81eb0006249c005883b000600340048081125a240c47389230b861b8c097400b801a002c38786e5003a16e4078401d8aea003400580090102165407d801d004626444d3812512f9008e0b28175077e1b8c76782ca803b01f404089bf02061e544c0400da37e002e00189110016245c204808107e63d8403e807f097a0f6c1ee82ce8017000c48b800b0b7e000c03e807f12222e9437591d2801701fc0058023003a01ec0d4904a8017002c8d580a3001a01f403f85c50de2252c5c389668147183c4758023003a06a403d807f1632186482087271d2e4112011c0f3003b002400e8a9704f90076479800904ea1b9403c81b301d606c434d80e9099e02a4068801c801b01f403f896b023e2e1c378800ba34e07ba004c0a300461c5403d808100fe41240a5800914b6414a004c081004601ec051800901ea418a004c14b0146008c38a81cf030e020403d815b20a6002437c800b0ae6148c0e3400b8a8e020403d8715039e40c403f904901b602bc05d808100f6183c310800d20850026051807b0102008c0a5871502b6414c0e79031030e418405a854f20ba071403d80810016002405b80b90c1e18848218713017903d60c381388047061c0a580a30312008c479807b00fe39e40ad9045021617fc07a410b80fe01ec47981cf205e412c73c918f02162c642a780b48047028c479807b00fe39e40a586e5030a4bd42048023159e31aa0c2c0a3030e06120c4c14b26ee076c3cf80f3030e028c03e807b15e9061e0e685d8829703ec9cf814a830b01ec03f904d20961c9c822414b814601ec040871500fe41241e89053031a1c3c0a581ab0a71052e03d808100fe41245c185d920c604e6393906081e303a438f40b592ce) (ReplayFast.packedGroup 6 0x1fe0338b0480fb019c58d407980ce2eca03bc067165101d60338b6280e7019c568407180ce2b8a036c0671629018e0338a5e80c3019c547405d80ce000c66e405991be11141148ce4807316dc01c405799be33746228c9a80a7000c5ba404d8dc62c9a024c03f234e351c023c635015100fe0a8806e8003000413f403d8002271201cc00112e100d600089c080670004452403180022b6a014c00114c5009e00085f6801300244318003004e327c004815d197246ac0298cac804f225c004c03300060022006c72d0252003200ec0010e1e229200cc449093e0c92004c6491975000600c8001006a1b94373871900121a8400e8027009a13847d6888a803b002400e800108fe03c40fb816d00fa3aa2013c019006a1c6400486a10dca1ba47bd8f871e8200c434881f7020d002637286e70dd2009c0048029003200d438c869f01e5009e00e857500021aec37286e70d82009c01c80f103ee3652013c001003200d435f86bb0dca1c6401382930c4e1a7c4454027803a00d401e802708f23d1201ec01d08f23bea01cc01d08f23dca018c01d000201f40b68ea4804f000c00e8019006a1b9437387190dd2113c0a682fd00ba07dc02b8067015a02da00ec019006a1c6434f801d000205ac00c8001006a1afc35d86e51f6600c47a7401d8032000401a86bf0d761b9400e8fb31e9e009c018c88b0d1e1894313800905263dfc782860b01ad009e00c80351849007600e80191f5a00d438c869f02150076013801d0a8223345cd85ed006207dc38c871b09a61b0c37286e70dd21144033813f02323dda013c019006a1c6434f802700021b9437481731f663d3c34780f3020d00c63728036805f010c015c80115f1009e0138019006a1c6435086bb0e361b047d98f4f0ada17ec7d78fa50d221d82013c1730001006637286e9003207dc0138649003207ac00c86e50dd21b9c0fb80ef0002027c03980030d761b0401581dd09c201240b981670ade01bc2bc804b1d5900ae00c86e50dd21b9c0fb802981de03c4000817302da00c200cc00102e6000c00080350d761b9437386e90d82006403a80291c1a050420e8dc30182039a014c001003201d400180350dca1ba40148649004e370c01740298002006403a8029010600bc078802b1efe13942538fa508ea3e42017c035131900ae37286e70dd203c40138f7f0c8a113c08384d1030100a601a8f4f0002006403986bf0d761b9437387190dd23a2c06f802905fa0a4c78f8061060600ac07880271efe18d4270862b01a900ae01a8719010e0b347a78001003201d40218413083a03b419b80c102ce01643d64029806a3d3c00180291e0a0b6405b40298dce1ba403b824508aa00a47bf848101e203b47d240198086000401a86e50dce1c6437480471b36200417e8c0d0171002600086e71add000605780090006000437286e70be22dea004c0091cce00bc06880091cce000437381dd003238f40eb855d0139006600486e70e321c6c227802b1cce00bc72d8063006a393c00080190d161a9434f84c509a2140c72f8e350182139c06f8e5303820202004c0350dce0024244802f1e9e3dfc22784a7085212c474582ed051a0404782402f8002006401a801d0bda03f200ec6e50dce156c2cf40098dce0024227806c801301b425880350dce1ba423e8f45015e1344740800901ba0b3416c82d71df5002601a8f4504d20a0407d8efa800300040578019006a1c640018d69001203b434f40098dca1ba437380ef003200740008009005e113c0b4816100633dfc7528579123d00be00c80af000200d437286e70dd213fc0a0802f02d23d3a017c6e70dca1ba4057801909fe0504281801d0002002402180e3096205a40e481611efe3ab40fd84d100723a0c0cc86b91d150026078803d000635a4021868b082607cc0b4802f00120bfc0f2402f806a121c7a74001803a02bc00c868b006a1aec360802f0a8e15b473a8031000200f40218593179603c4209841d03e60784089816f01b20bfc19180091d763c3c74f8f270386051c560870a8013038c0384001815e007435d86c1005e15b473a80310a8e00d403c8f4101c6010c0018ec1038600fc78a81111f0e0c1c278807f0002002203cc02f1cea00d437286e708520bb41518037900201e2018c0350dce3d540218939096212247c184a708520bb474781011e0d00be00e80af003200bc0188faf006e3e5437286e70b3e11c427f844f1f0500de37286e70b4a167c7c184ff00ce04fa018c02f003a11ec7ca85a5090e3e0a017c01d005e00c401b847b1d8500de2d284871d8100c601780af012e3b32017c01d015e006401a8719038600bc2a5854f0006025c7a78f91007e3c7c018869e805f00dc0fb86e50dd201ba00ec6bb0dca1b9c37486c11cd200bc71e801d1cce15b42a58e0d03ee01ba00ec0af003a025e37286e7017500760178e69015e39d42c985471c7a070c37286e70dd22f2c0b783a51c7212c40a3876d0ee64aa43a380971cae007407c8043006a10740f0811301b2392c19182c11c8d025e01a8e4f0dce129c21482ed1c6a025c721402f82d2399c0178547123e02d2017ce69005e02d60b08e38805f05a47338003022e247c0cd8549005e45d472d40af803200d407e407d8dca1b9c48f85471c1901667d28ecd1f5e138c0e1807c8033016400c80350532)))) (q (q (ReplayFast.packedGroup 6 0x3cfc33880311d7e031c0198023003e003406380f10016006407f8048806300ac003865300d900ae00e801f005600c401c80b31e7500e600e802b00ba1b84338801f014a001416783db07e628dc358831502fa0022018c05d014a00c433880230067047437082cb072600ec085403180ba020404980088057007c0158007013200ac003801d01f2007c006800b014e006408e80ff00060362015c05d0ce2003400f801d0dc2002c0538743107a0064165839300d61a5424086530916389c03b402180ee001c037401f8006003c064800d010e007c02680090126017200fc01f0171003600b80f900560034019802100a600c4085400d806600340158017000a0064077814f014201ba019c001000a005c01583e5004230648e792c106ca0f945b882a5013e2204085821d0115003600b80ef002e003407c403180aa0172006c02b07ca008400b8c1903d60b2c1c9800d19820022015c0030191008e00180c28043046c00ec01701dd003608e8098800b000c04340018012000c006817700ba002c00e8021000200143b882a5000e042c0d3864d00f90006000802280430004010802380c60fa4064402180161c3c019810b0dbe00340bb801d0042001c011864d0169008e2e1858c8043146428980d9002a02da00ec00d02ee042c02e800b00021c3c07c80c7003a00840198c290b8619e407740218dbe008428980ee8043316c068401d81f2042c02e800b0dbe1c3c00a88d90072008c01f8048801b01740058005021600046348ce3040a031c152801d0072003200ec00b0002042c0028c6919c6031c36f88590ff2012c05580ee8017000c02e80fd003a005408586010dbe0004015800701f2031c0188091239e21641b5912d0042002c004402b8216191c015401d81fa00740858001018e001c32380f2803b000c07e810b00ba180436f800105922164167836b0ff20f4c338872b054a007c07c8031003a047401d83f1040a05dc0cf403b8dbe28dc3578776803f001c017401d8f36025200cc00f006e00ec00e810b0006007c1bf80c5002a034402580b700b6112400c80598d6a080200cc449071620a43db8393003100ee00a801f06fe0314001804b016e1b8c085805b059621641c987b500b2243a01bc0cb0201008635a83630d6203aa00fc0f9031603e40858015003e0874003864d0075007e00880f8802b163c10a810b0c8a007c28d8021000e005421e8443127a093405f80db0229005610a800302160054010800700b601440454021842a00da00ac215003e025c4908015078e0084034809e812f0854087801f012e16dc71980211292250409387d504ae228c598829b069a1a1204bc21502161914001801501a501ce3328afa80af01d45a28f3a80a303d400780c4809b0dfc083400f83d600040074035808601ca011c51901a2126c06483e52286170404b400d801a3b42005c5010232118a000c1eb001200f4011810b00ba00041e3800519c6002c006c49b01a1002e67186010dbe002c064400182160174300803d006a008c36f870f01ce027405f85c3093628ec06a80d31b4a0dd41ec82a5057a1d243f1883500a20efc3bc80dd001a000201ac03d0046042c02e8671006a02f424d8c1f118e06fc06b8831236610943fc80cf02063a8c660821d022e0e2440980f8806b0174338810b0b86311401a82a5025a2ee406840358d160f641ba80568047042c0bb8023006a027401e80bd00ba18043a68671093603b4834811e806b008c001803d00ad008e0bb803500460f1c002810b009a01743008121101a0dac50582a503fe0dd4064404d80ba042c0028601024220348d0836b009a282c81c80f88243126c3d88a871e6a035c08fd1b30205002e1028c69054a002c07c411b888a042a06ec09d2252037208cc51901b1022e045805c822702a431a8dd8822302a431a8cb0821f035431a810a81c7010c07140f9800602e2075c72b118a1eca06dc3570285032e322810a8167001c02180ba8133055c79f40678aee31d2018ccef1e7d009e065822901b500561e38014802f001c01b4005878e072c0028003104500161e380b3000a005c0e583c70cce009c0fd80eb05f20a941e883cd0062000c602403180ba042c300834f078e031c7d08a54804f001401383270d45009e22f85ce800b005c0e583c701f207ec013831f159e0012013c003081d005e1e380670166199c01880270bd617d400b40678e1e02ca01fc413027a0d3c03380390826031c00a8099007e15f48e34067900a07a48d9834f004a000c28080c3027a2f5c004405780ce015a029c06700a5042e033815e8047019c011404b80ce012a03dc06700f50406033812280b7019c02d404180ce010207ec0670241033603380cc81ab019c06a409b80ce026a07dc06718150096033802481ef019c49d40f580ce03da01dc067007501460338050818b019c06240f380ce046a067c067019d029603380a4814f019c053406b80ce01aa078c06705dd03b60338a5c81d3019c48340e780ce288a071c0670769037e0338d9e81bb019c6f140d980ce32da06bc0671ba503460338c9a8197019c61040c180ce35f205fc0671b2502f60338d868177019c51740b980ce2fca05bc067195502d60338b36815f019c5d340ad80ce2f1a04ec0671c21025e0338cca810f019c63c408380ce33f2040c06714dd) (q (ReplayFast.packedGroup 5 0x218c09a40118002001c31a8645234e3172007c8970001001e00180012356001a004d1a70001001e0058007008600240078001000e010c02f800b15da2bbc2bb8aea801f2bbc42d8aec801300240088003000e0412006d1ab0001002600091ab0016000402f880f022e0022005c863000100260218003000e0dfc0868aef10be2baa002c70d00030064004800b002a001400080c10de60192000c0050002005c007810b001a1b7c0058015004a04ec03740018216193436f800d0016005400280130002029409d8020800b042c326800d000a02d4003813c8033042c32680050032007c00780230026007405a80ad0452001c09a40238032003400f800f014e0014004810b0dbe002c00a80c1092202f200ec019001a007c00780a70046042a00cc00d0002007a009c10b0886003405380090dbe13d40094005800a003c00e80f9001a000400780a70012042c00c8229022a008e221808a803300340008052800b07ac002400980460064006802b0046031c00580150012042c36f8003027a01ec403402380560072004c02b001a0024000800580460012004c02b003a042c029800b00560054001850101f208a4005800d014e1b7c013805d00160054006806f014e16dc00485c91f16041c33284ff03ea2e2c588402b8056002c0dd80f88057003c0f5800d01ee0dfc0058015000601bc09e80c30216051497d40278dbe21643da85991a86205408b843d00b20e2a011c00b002a003400e806f00060edc061800917ea026200ec00b001a010c00391af00fe026c00e8008803f0034011401d8016005403b8bf501750066006800b002a01ba006c1f70019004e0058015005a0104596400d806e000c006810f005e19943f7867f001610e46de807303c20392006c013078e014400c835703d2017400983c700a20d3c085800d003a13cc24086a30cda007c013808a803f1804005801509ea035c0a98008803b0074221808b0452015a00ec00b002a030401680bc801b004c1e38051006a002c1e3801500f21bcc00980750dc6003445940198086002c00a807100ee02d407d86e30059004e042800a801b02b42e280788017042c322800b03ee002c080800d00260f1c00c80df00a2306470688070205004e00c801d1c1a004a00ec1f70015006600581e90032004c0fb858302161114006800b02020f1c78688df04f208a43c5805c8033040400583c7003207a400680510216306468580af00c2020c42c82cf0f6a0f541ed83cb00b9004e080800b021611141e381e9001a01442098763019a023c4e780450452087c28a851701d2004c3de80e2801b0044005c00d01fa017400f801d0056) (ReplayFast.packedGroup 4 0xba006c00d026100de0068ae6806b003420340018b2a0002019c00d009100c60068094805f0034696402d801a28aa015c00d14ed009e0068c10804b003456a4023801a303a010c00d1ac1007e0068b90803b003464140198b36000200bc04300062baa00ac00123aa323a006c001001e002c00686e30e1a15d400a8103003e0fb47ae800f003a008400ac001003a46ac00480150226000400a801d03d200343868575002e17142f188190f5e389c7908445155d005e001800b1991005600b86450029005e00091ab0012006200ac001002e002c004870d0aea00547008023011a216a00ac0010e1a15d40448014804707a400687df09f61b8c0334021800632a200fc001003a46ac007800903d21c342ba8a8d1512022454040198c7602a200ac001001a07a4005827907da003c081801523561c342ba8018803b000400180b1002d006607f8763088a373200bc0010086218c0998001002e010c00481e9001a1c342ba800f00062bac5798a2902f6171422e88691e41005e00080432356000c576401583ee07a4006800f0206047413c40138de21bcc05440118006010c576400d8002469c0088007001e309c0008011001a001c61a8c530406117400980010e1a15d42e280e1113100460008011002a47540584015800e000c0218ad28027))) (q (q (ReplayFast.packedGroup 3 0x13cc1f3845d02c62d7200bc3e5000a004400a8445000200242ba8ed9008d005600880050002002c0038cb1198a2fac1f2810880230014000800b001e040c0088031000e006c0028575193a2f8c1f280a30276199400a4011801e002c0818009000a00042ba8c9d194a0224654400d801200940058005008600ec000801108ba05ec0168007000a00040088019002e0034021803d006e2172016c007000a00040088019002e00342ba8039088226ca012c005003200142ba80070086005c016802500020b84008403b80862bca01cc04315d100b60218af0804b00b401283e9144d00b61f283ed005900be01884450882) (ReplayFast.packedGroup 2 0x342ba80150066001c00e85c5002e111401780210cca11743d388990f5e0e54790886b00564bec0148034802f17143e08ed913c613cc1f5845d02c6007a003c0050aea001c09a80270046171422e89b6802b00340088009000a0004009800b000e00542228017026a011c0028575000e17143e08ed913c6)) (q (ReplayFast.packedGroup 1 0x1c0088009000a0004009804f000a15d42e2800d011211744f1844519a1003666680050aea11143e084fb19ad001e0088009000a0004009800b001e) (ReplayFast.packedGroup 0 0x3000a002400081110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40652 : (runProg 6 (evenMask 217) (s40652,get4 s40652 0) p40652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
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
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h94 h100 h103 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40652 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z6848,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4684 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,Z5337,Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z5838 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4086,Z7268,(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5012,Z982,Z982⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5435 u27 27) u109 109),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6074,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4295,Z7787,(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5111 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5553 u114 114),Z2071,Z2071⟩,⟨(R u121 Z3060 121),Z6382,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z618,Z4527,Z618,Z618⟩,⟨(R u28 Z1289 28),Z5230,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u36 Z2250 36),(R Z5730 u109 109),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3454,Z6616,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,Z6874,(R u65 Z25 65)⟩,⟨Z873,Z4723,Z873,Z873⟩,⟨(R u1 Z1666 1),Z5371,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z5866,Z2658,Z2658⟩⟩,⟨⟨Z292,Z4136,Z7384,Z292⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5036 u114 114),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1893,(R Z5466 u27 27),Z1893,Z1893⟩,⟨(R Z2928 u128 128),Z6128,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4334 u27 27),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),Z5155,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3228 63),Z6436,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4583,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R Z1390 u92 92),Z5270,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2306,(R (R Z5762 u109 109) u114 114),Z2306,Z2306⟩,⟨Z3527,Z6664,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z6959,(R u1 Z41 1)⟩,⟨(R Z913 u114 114),Z4938,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1723 36),(R Z5392 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z5968,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4196 u27 27),Z7597,(R u7 Z315 7)⟩,⟨Z1070,Z5060,Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5485 u27 27) u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6202,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z491,(R Z4360 u27 27),Z491,Z491⟩,⟨Z1210,Z5184,Z1210,Z1210⟩,⟨Z2186,Z5615,Z2186,Z2186⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4624 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R Z5292 u114 114),Z1461,Z1461⟩,⟨Z2402,Z5786,Z2402,Z2402⟩,⟨Z3586,Z6725,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,Z7024,(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z4966,Z961,Z961⟩,⟨Z1805,(R Z5412 u117 117),Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z6008,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4247,Z7675,(R u7 Z338 7)⟩,⟨(R Z1100 u54 54),(R Z5084 u117 117),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1984 7),Z5511,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6264,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4415,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1233,Z5205,Z1233,Z1233⟩,⟨Z2224,(R Z5638 u114 114),Z2224,Z2224⟩,⟨Z3386,Z6577,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4652 u114 114),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u62 Z1509 62),(R Z5316 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5812 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z6793,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z6856,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4688 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1601 u127 127),Z5343,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u52 Z2563 52),Z5844,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,Z7314,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z987 28),Z5016,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z5439 u27 27) u117 117),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6084,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,Z7798,(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z5117,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5561 u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6392,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z624,Z4543,Z624,Z624⟩,⟨Z1305,Z5238,Z1305,Z1305⟩,⟨(R u36 Z2259 36),(R Z5738 u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3488,Z6628,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,Z6893,(R u65 Z29 65)⟩,⟨Z882,(R Z4906 u27 27),Z882,Z882⟩,⟨(R u65 Z1689 65),Z5377,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z5898,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z296,(R Z4160 u109 109),Z7498,Z296⟩,⟨Z1027,Z5040,Z1027,Z1027⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5470 u27 27),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z2935 57),Z6150,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z472,(R (R Z4340 u27 27) u109 109),Z472,Z472⟩,⟨Z1182,Z5163,Z1182,Z1182⟩,⟨Z2145,Z5599,Z2145,Z2145⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6452,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4594,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u28 Z1405 28),(R Z5277 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5768 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3533,Z6680,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,Z6976,(R u65 Z63 65)⟩,⟨Z917,Z4945,Z917,Z917⟩,⟨Z1729,(R Z5397 u114 114),Z1729,Z1729⟩,⟨(R u52 (R u36 Z2680 36) 52),Z5980,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4203,Z7614,(R u71 Z319 71)⟩,⟨(R Z1074 u117 117),(R Z5067 u114 114),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1954,(R Z5491 u27 27),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6214,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z516 u12 12) u27 27),Z4386,(R (R Z516 u12 12) u27 27),(R (R Z516 u12 12) u27 27)⟩,⟨Z1217,Z5190,Z1217,Z1217⟩,⟨Z2194,(R Z5621 u117 117),Z2194,Z2194⟩,⟨Z3351,Z6512,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4631 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1471 u61 61),(R Z5298 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2413 63),(R Z5793 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3594,Z6752,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,Z7087,(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z4972,Z970,Z970⟩,⟨(R Z1817 u103 103),(R Z5420 u27 27),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2818 126),Z6018,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4256 u27 27),Z7708,(R u71 Z361 71)⟩,⟨Z1105,(R Z5091 u27 27),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5517 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6280,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4439 u109 109),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u57 Z1253 57),(R Z5213 u27 27),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2236,(R Z5643 u117 117),Z2236,Z2236⟩,⟨Z3415,Z6588,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4663,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u62 Z1516 62),(R Z5320 u27 27),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2482,(R Z5820 u109 109),Z2482,Z2482⟩,⟨Z3668,Z6807,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,Z6860,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1605 u127 127),Z5347,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u52 Z2619 52),Z5850,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z267,Z4116,Z7328,Z267⟩,⟨Z997,(R Z5023 u114 114),Z997,Z997⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5455 u27 27),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2888,Z6092,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R Z4315 u27 27),Z7809,(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5121 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5566 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3190 62),Z6408,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4559 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5242,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2274,(R Z5748 u117 117),Z2274,Z2274⟩,⟨Z3501,Z6638,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z6911,(R u65 Z33 65)⟩,⟨Z892,Z4921,Z892,Z892⟩,⟨(R u65 Z1698 65),(R Z5382 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2667 52),Z5942,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z303 7),Z4170,Z7511,(R u7 Z303 7)⟩,⟨Z1041,(R Z5045 u114 114),Z1041,Z1041⟩,⟨Z1924,(R (R Z5475 u27 27) u114 114),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6168,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4346 u27 27) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1198,(R Z5170 u109 109),Z1198,Z1198⟩,⟨(R Z2162 u46 46),Z5606,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3317,Z6464,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z689 80),Z4602,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5281 u117 117),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u126 Z2386 126),(R Z5774 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,Z6692,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7001,(R u65 Z67 65)⟩,⟨(R Z942 u27 27),Z4950,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1760 u100 100),Z5401,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2684 52),Z5988,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u109 109),Z7627,(R u71 Z325 71)⟩,⟨Z1079,Z5071,Z1079,Z1079⟩,⟨Z1963,(R (R Z5496 u27 27) u114 114),Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6224,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4392 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1223,Z5197,Z1223,Z1223⟩,⟨Z2209,(R (R Z5626 u109 109) u114 114),Z2209,Z2209⟩,⟨Z3357,Z6520,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4635 u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1487,(R Z5303 u117 117),Z1487,Z1487⟩,⟨Z2423,Z5799,Z2423,Z2423⟩,⟨Z3610,Z6761,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4050,Z7112,(R Z162 u12 12)⟩,⟨(R u52 Z974 52),Z4981,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u36 Z1822 36),(R (R Z5425 u27 27) u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2827 63),Z6036,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4275,Z7769,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1118,(R (R Z5096 u27 27) u114 114),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z5536 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6352,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4448 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1270 121),(R (R Z5218 u27 27) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,(R Z5648 u117 117),Z2240,Z2240⟩,⟨Z3427,Z6600,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z800 80),Z4668,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1553,(R Z5324 u27 27),Z1553,Z1553⟩,⟨(R u80 Z2489 80),(R (R Z5825 u109 109) u114 114),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3677,Z6814,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z6866,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4712 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5365 u109 109),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2632,(R (R Z5858 u114 114) u117 117),Z2632,Z2632⟩⟩,⟨⟨Z288,Z4126,Z7366,Z288⟩,⟨(R Z1017 u92 92),(R (R Z5030 u109 109) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1876,(R (R Z5460 u27 27) u117 117),Z1876,Z1876⟩,⟨Z2914,Z6114,Z2914,Z2914⟩⟩,⟨⟨Z450,(R Z4320 u27 27),Z7827,Z450⟩,⟨(R u71 Z1163 71),(R Z5142 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5574 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6424,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,Z4570,Z652,Z652⟩,⟨Z1384,(R Z5262 u114 114),Z1384,Z1384⟩,⟨(R u76 Z2281 76),(R Z5755 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3519,Z6652,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z6928,(R u1 Z37 1)⟩,⟨Z904,(R Z4931 u114 114),Z904,Z904⟩,⟨(R u65 Z1704 65),Z5387,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2671 52),Z5958,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4182,Z7558,(R u7 Z309 7)⟩,⟨Z1049,(R Z5051 u117 117),Z1049,Z1049⟩,⟨Z1937,(R (R Z5481 u27 27) u109 109),Z1937,Z1937⟩,⟨(R (R u57 Z2948 57) u61 61),Z6188,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z483,(R Z4352 u27 27),Z483,Z483⟩,⟨Z1205,(R Z5178 u114 114),Z1205,Z1205⟩,⟨Z2177,(R Z5611 u114 114),Z2177,Z2177⟩,⟨Z3321,Z6480,Z3321,Z3321⟩⟩,⟨⟨Z705,Z4614,Z705,Z705⟩,⟨Z1450,(R Z5287 u109 109),Z1450,Z1450⟩,⟨(R u126 Z2393 126),Z5780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z6706,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,Z7011,(R u65 Z71 65)⟩,⟨Z948,(R (R Z4960 u27 27) u114 114),Z948,Z948⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5406 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2735,Z6000,Z2735,Z2735⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4239 u117 117),Z7659,(R (R u71 Z333 71) u103 103)⟩,⟨Z1088,Z5078,Z1088,Z1088⟩,⟨Z1974,(R Z5501 u27 27),Z1974,Z1974⟩,⟨(R u121 Z2964 121),Z6248,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4406 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1227,Z5201,Z1227,Z1227⟩,⟨Z2217,(R Z5632 u114 114),Z2217,Z2217⟩,⟨Z3378,Z6532,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R Z4643 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1498 u94 94),(R Z5308 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5804 u114 114),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3620,Z6772,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,(R Z4062 u27 27),Z7155,Z194⟩,⟨(R u28 Z978 28),(R Z4987 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5429 u27 27),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u63 Z2839 63),Z6056,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4283 u109 109),Z7777,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1126 u94 94),(R Z5100 u27 27),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,(R Z5545 u114 114),Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z6370,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z602,Z4462,Z602,Z602⟩,⟨(R u121 Z1277 121),Z5224,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2244 36),(R Z5719 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3446,Z6608,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4679 u114 114) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1580,(R Z5332 u109 109),Z1580,Z1580⟩,⟨(R u80 Z2498 80),(R Z5830 u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3710,Z6823,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z6849,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4685 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1590,Z5338,Z1590,Z1590⟩,⟨(R u57 Z2518 57),(R (R Z5839 u114 114) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4098 u114 114),Z7274,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z983 52),(R Z5013 u109 109),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u36 Z1831 36),(R Z5436 u27 27),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6076,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4299 u117 117),Z7788,(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5112,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z5557,Z2072,Z2072⟩,⟨Z3071,Z6384,Z3071,Z3071⟩⟩,⟨⟨Z620,(R Z4531 u114 114),Z620,Z620⟩,⟨(R u28 Z1291 28),(R Z5231 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2253 36),(R Z5732 u114 114),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3455,Z6618,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z6875,(R u65 Z26 65)⟩,⟨Z875,Z4724,Z875,Z875⟩,⟨(R u1 Z1672 1),(R Z5374 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z5869 u117 117),Z2659,Z2659⟩⟩,⟨⟨Z293,Z4150,Z7385,Z293⟩,⟨(R (R Z1022 u92 92) u116 116),Z5037,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1894,(R (R Z5467 u27 27) u114 114),Z1894,Z1894⟩,⟨(R (R Z2929 u116 116) u128 128),Z6136,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4335 u27 27),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1172 71),(R Z5159 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z5581 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3229 63),Z6440,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z677 u46 46),Z4584,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1391 u92 92),(R Z5271 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,(R (R Z5764 u109 109) u117 117),Z2310,Z2310⟩,⟨Z3528,Z6672,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z6965,(R u1 Z42 1)⟩,⟨(R Z914 u114 114),Z4939,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1724 36),(R (R Z5393 u109 109) u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2677 52),Z5974,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4197,Z7602,(R u7 Z316 7)⟩,⟨(R Z1071 u117 117),Z5064,(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5486 u27 27) u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6206,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4362 u27 27),Z493,Z493⟩,⟨Z1212,Z5185,Z1212,Z1212⟩,⟨Z2187,(R Z5617 u109 109),Z2187,Z2187⟩,⟨Z3331,Z6504,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4627 u109 109) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1464,Z5293,Z1464,Z1464⟩,⟨(R u63 Z2404 63),(R Z5789 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,Z6728,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7026,(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,Z4969,Z964,Z964⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5413 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6010,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,Z7679,(R u7 Z340 7)⟩,⟨(R Z1101 u54 54),Z5086,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1986 7),Z5512,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6268,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4416,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨Z2228,(R (R Z5639 u114 114) u117 117),Z2228,Z2228⟩,⟨Z3388,Z6580,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4654,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u62 Z1510 62),(R Z5317 u27 27),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5814,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3663,Z6800,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z6857,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4695 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1602 u127 127),(R Z5344 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u52 Z2576 52),Z5845,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z247,(R Z4107 u117 117),Z7317,Z247⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5017 u117 117),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5440 u27 27),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2878,Z6086,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4307,Z7799,(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z5118,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5562 u109 109) u117 117),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6400,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z625,Z4548,Z625,Z625⟩,⟨Z1313,(R Z5239 u109 109),Z1313,Z1313⟩,⟨Z2269,(R Z5740 u114 114),Z2269,Z2269⟩,⟨Z3489,Z6632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,Z6895,(R u65 Z30 65)⟩,⟨Z884,Z4908,Z884,Z884⟩,⟨(R u65 Z1692 65),(R Z5378 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z5906,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z297,(R Z4166 u114 114),Z7503,Z297⟩,⟨Z1032,(R Z5042 u114 114),Z1032,Z1032⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5471 u27 27),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2936 57),Z6152,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z476,(R Z4342 u27 27),Z476,Z476⟩,⟨Z1193,(R (R Z5166 u109 109) u114 114),Z1193,Z1193⟩,⟨(R Z2157 u46 46),(R Z5600 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6457,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z682 80),Z4595,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u28 Z1407 28),Z5278,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5770 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,Z6686,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z6979,(R u65 Z64 65)⟩,⟨(R Z938 u27 27),(R Z4946 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1743,Z5398,Z1743,Z1743⟩,⟨(R u52 Z2681 52),Z5982,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4211,Z7615,(R u71 Z320 71)⟩,⟨(R Z1075 u117 117),Z5068,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,(R Z5492 u27 27),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6216,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4387,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1219,(R Z5193 u27 27),Z1219,Z1219⟩,⟨Z2196,Z5622,Z2196,Z2196⟩,⟨Z3352,Z6514,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4632 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1472 u61 61),(R (R Z5299 u114 114) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2415 63),(R Z5794 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3595,Z6756,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,Z7088,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z4973 u114 114),Z971,Z971⟩,⟨(R u36 Z1819 36),(R Z5422 u27 27),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6020,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4258,Z7724,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1106,(R Z5092 u27 27),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z5518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6281,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z581 76),Z4443,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1254 57),(R (R Z5214 u27 27) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,Z5644,Z2237,Z2237⟩,⟨Z3422,Z6589,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4665,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u62 Z1518 62),(R (R Z5321 u27 27) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u80 Z2484 80),(R Z5821 u109 109),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3671,Z6810,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z6863,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,(R Z5348 u117 117),Z1606,Z1606⟩,⟨(R u52 Z2620 52),(R Z5854 u114 114),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z268,Z4121,Z7337,Z268⟩,⟨Z999,(R Z5025 u117 117),Z999,Z999⟩,⟨Z1871,(R (R Z5456 u27 27) u109 109),Z1871,Z1871⟩,⟨(R u52 Z2897 52),Z6100,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u27 27),Z7812,(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5123 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6416,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z649 u109 109),Z4562,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1339 u94 94),(R Z5243 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2275 76),Z5750,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3503,Z6640,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z6920,(R u65 Z34 65)⟩,⟨Z895,Z4923,Z895,Z895⟩,⟨(R u65 Z1700 65),Z5383,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2668 52),Z5950,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4174 u117 117),Z7516,(R u7 Z304 7)⟩,⟨Z1044,(R Z5047 u117 117),Z1044,Z1044⟩,⟨Z1925,(R Z5476 u27 27),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6172,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4347 u27 27) u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1200,(R Z5172 u114 114),Z1200,Z1200⟩,⟨Z2164,Z5608,Z2164,Z2164⟩,⟨Z3318,Z6468,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z693 80),Z4603,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5283,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u126 Z2388 126),(R (R Z5775 u114 114) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z6698,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7003,(R u65 Z68 65)⟩,⟨(R Z943 u27 27),(R Z4952 u27 27),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5403 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z5994,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4231 u114 114),Z7652,(R u71 Z327 71)⟩,⟨Z1081,(R Z5073 u27 27),Z1081,Z1081⟩,⟨Z1971,(R (R Z5497 u27 27) u114 114),Z1971,Z1971⟩,⟨(R u121 Z2961 121),Z6232,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4398 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1224,Z5198,Z1224,Z1224⟩,⟨Z2210,(R (R Z5628 u109 109) u117 117),Z2210,Z2210⟩,⟨Z3372,Z6521,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4636 u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1495 u94 94),Z5304,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2434,Z5800,Z2434,Z2434⟩,⟨Z3611,Z6766,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4056,Z7142,(R u76 Z181 76)⟩,⟨(R u28 Z975 28),(R Z4983 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1823 36),(R Z5426 u27 27),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2830 63),Z6040,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4278,Z7770,(R u71 Z366 71)⟩,⟨Z1121,(R Z5097 u27 27),Z1121,Z1121⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6356,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4450,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u121 Z1271 121),(R Z5219 u27 27),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5650,Z2241,Z2241⟩,⟨Z3428,Z6602,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4674 u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u63 Z1557 63),(R Z5325 u27 27),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2491,(R (R Z5826 u109 109) u114 114),Z2491,Z2491⟩,⟨Z3689,Z6815,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z6868,(R u65 Z22 65)⟩,⟨Z859,(R Z4715 u117 117),Z859,Z859⟩,⟨(R u80 Z1640 80),Z5366,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2652,(R Z5860 u114 114),Z2652,Z2652⟩⟩,⟨⟨Z289,(R Z4130 u27 27),Z7367,Z289⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5032 u109 109) u117 117),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1879,(R Z5462 u27 27),Z1879,Z1879⟩,⟨Z2920,Z6120,Z2920,Z2920⟩⟩,⟨⟨Z458,(R Z4328 u27 27),Z7833,Z458⟩,⟨(R u71 Z1165 71),Z5146,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z5575 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z6428,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨(R u76 Z2284 76),(R Z5757 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3521,Z6656,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z6929,(R u1 Z38 1)⟩,⟨Z907,(R Z4933 u117 117),Z907,Z907⟩,⟨Z1706,Z5388,Z1706,Z1706⟩,⟨(R u52 (R u36 Z2672 36) 52),Z5960,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4183,Z7561,(R u7 Z310 7)⟩,⟨Z1051,(R Z5052 u117 117),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5482 u27 27) u109 109) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6190,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,(R (R Z4354 u27 27) u117 117),Z484,Z484⟩,⟨Z1206,(R (R Z5179 u114 114) u117 117),Z1206,Z1206⟩,⟨Z2180,Z5612,Z2180,Z2180⟩,⟨Z3322,Z6484,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4615,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1453,(R (R Z5288 u109 109) u117 117),Z1453,Z1453⟩,⟨(R u126 Z2394 126),Z5781,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z6708,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z87,Z3877,Z7013,Z87⟩,⟨Z950,(R (R Z4962 u27 27) u117 117),Z950,Z950⟩,⟨Z1765,(R Z5408 u117 117),Z1765,Z1765⟩,⟨Z2738,Z6002,Z2738,Z2738⟩⟩,⟨⟨Z334,(R Z4240 u117 117),Z7670,Z334⟩,⟨Z1093,(R Z5080 u109 109),Z1093,Z1093⟩,⟨Z1975,(R (R Z5503 u27 27) u117 117),Z1975,Z1975⟩,⟨Z2965,Z6252,Z2965,Z2965⟩⟩,⟨⟨Z535,(R Z4407 u117 117),Z535,Z535⟩,⟨Z1228,(R Z5202 u114 114),Z1228,Z1228⟩,⟨Z2220,(R Z5634 u117 117),Z2220,Z2220⟩,⟨Z3382,Z6570,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4644 u109 109),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1499,Z5310,Z1499,Z1499⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z5805 u114 114),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3644,Z6773,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4063 u27 27),Z7158,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u28 Z979 28) 52),Z4988,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u36 Z1827 36),(R Z5432 u27 27),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2840 63),Z6060,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4291 u114 114),Z7778,(R u71 Z370 71)⟩,⟨(R Z1127 u94 94),(R Z5107 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2047 36),(R Z5547 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3048 121),Z6374,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z606,Z4464,Z606,Z606⟩,⟨(R u121 Z1279 121),Z5226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5721 u117 117),Z2245,Z2245⟩,⟨Z3447,Z6610,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4680 u114 114) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1581,Z5333,Z1581,Z1581⟩,⟨(R Z2501 u128 128),(R (R Z5832 u109 109) u117 117),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3712,Z6826,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,Z6851,(R u1 Z10 1)⟩,⟨(R u1 Z828 1),(R Z4686 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1591,Z5341,Z1591,Z1591⟩,⟨(R u121 Z2547 121),(R Z5840 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4100 u114 114),Z7275,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5014,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R (R Z5437 u27 27) u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6080,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),Z4303,Z7791,(R u1 Z404 1)⟩,⟨(R u7 Z1137 7),Z5113,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z5559 u109 109),Z2076,Z2076⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6386,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z621,Z4535,Z621,Z621⟩,⟨(R u28 Z1300 28),Z5233,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2254,(R Z5734 u117 117),Z2254,Z2254⟩,⟨Z3456,Z6620,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z6878,(R u65 Z27 65)⟩,⟨Z877,Z4904,Z877,Z877⟩,⟨(R u1 Z1677 1),Z5375,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2660 u116 116),Z5878,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z294,Z4156,Z7392,Z294⟩,⟨Z1023,(R Z5038 u117 117),Z1023,Z1023⟩,⟨Z1895,(R Z5468 u27 27),Z1895,Z1895⟩,⟨(R (R Z2930 u116 116) u128 128),Z6138,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4336 u27 27),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1174 71),Z5160,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),(R Z5582 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 Z3230 63),Z6448,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4590 u109 109),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R Z1392 u92 92),(R Z5273 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2313,(R Z5765 u109 109),Z2313,Z2313⟩,⟨Z3530,Z6674,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z6973,(R u1 Z43 1)⟩,⟨(R Z915 u114 114),Z4942,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1726 36),(R Z5394 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z5976,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4200,Z7608,(R u7 Z317 7)⟩,⟨(R Z1072 u117 117),(R Z5065 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,(R (R Z5488 u27 27) u114 114),Z1951,Z1951⟩,⟨(R u121 Z2954 121),Z6208,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4363 u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1213,(R Z5187 u117 117),Z1213,Z1213⟩,⟨Z2188,Z5618,Z2188,Z2188⟩,⟨Z3335,Z6506,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4628 u109 109) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1469 u61 61),(R Z5294 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),(R (R Z5790 u109 109) u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3591,Z6731,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,Z7031,(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,Z4970,Z966,Z966⟩,⟨(R (R Z1814 u100 100) u103 103),Z5415,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2812 126),Z6012,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4254 u27 27),Z7682,(R u7 Z341 7)⟩,⟨(R Z1102 u54 54),(R Z5088 u27 27),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1987 7),(R Z5513 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4434,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1242 57),(R Z5208 u27 27),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z5640 u114 114),Z2230,Z2230⟩,⟨Z3412,Z6584,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z794 80),Z4655,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u62 Z1513 62),(R Z5318 u27 27),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5817 u109 109) u114 114),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3665,Z6803,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z6858,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u127 127),Z5345,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2585 u54 54),(R Z5847 u117 117),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z259,Z4114,Z7323,Z259⟩,⟨(R u52 Z989 52),Z5018,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u36 Z1836 36),(R Z5441 u27 27),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 Z2884 52),Z6088,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,Z7803,(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R Z5119 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5563 u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6404,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z628,Z4554,Z628,Z628⟩,⟨Z1322,Z5240,Z1322,Z1322⟩,⟨Z2271,(R Z5741 u114 114),Z2271,Z2271⟩,⟨Z3498,Z6634,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z6896,(R u65 Z31 65)⟩,⟨Z885,(R Z4915 u114 114),Z885,Z885⟩,⟨(R u65 Z1694 65),Z5379,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),Z5910,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z298,(R Z4167 u114 114),Z7506,Z298⟩,⟨Z1034,(R (R Z5043 u114 114) u117 117),Z1034,Z1034⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5473 u27 27) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6154,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4343 u27 27),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1195,(R Z5167 u109 109),Z1195,Z1195⟩,⟨(R Z2159 u46 46),(R Z5602 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6460,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,(R Z4598 u114 114),Z683,Z683⟩,⟨(R u28 Z1409 28),(R Z5279 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5771,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z6688,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z6981,(R u65 Z65 65)⟩,⟨Z940,(R Z4948 u117 117),Z940,Z940⟩,⟨Z1756,(R Z5399 u117 117),Z1756,Z1756⟩,⟨(R u52 (R u36 Z2682 36) 52),Z5984,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4221 u109 109),Z7622,(R u71 Z321 71)⟩,⟨Z1076,(R Z5069 u117 117),Z1076,Z1076⟩,⟨Z1959,(R (R Z5494 u27 27) u114 114),Z1959,Z1959⟩,⟨(R u121 Z2958 121),Z6218,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4390 u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1221,Z5194,Z1221,Z1221⟩,⟨Z2198,Z5623,Z2198,Z2198⟩,⟨Z3353,Z6516,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4633 u109 109) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1484,(R Z5300 u114 114),Z1484,Z1484⟩,⟨(R u63 Z2417 63),(R Z5796 u114 114),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3596,Z6758,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z7092,Z141⟩,⟨(R u28 Z972 28),(R Z4975 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1820 36),(R (R Z5423 u27 27) u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2825,Z6026,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4263,Z7727,(R u71 Z363 71)⟩,⟨Z1108,(R Z5093 u27 27),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6284,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4446 u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u121 Z1265 121),(R Z5215 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z5645,Z2238,Z2238⟩,⟨Z3424,Z6592,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z798 80),Z4666,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u62 Z1519 62),(R Z5322 u27 27),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2485,(R (R Z5823 u109 109) u114 114),Z2485,Z2485⟩,⟨Z3674,Z6811,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z6864,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4709 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1607 28),Z5349,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u52 Z2623 52),(R Z5855 u114 114),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z269,Z4123,Z7340,Z269⟩,⟨Z1002,Z5027,Z1002,Z1002⟩,⟨Z1873,(R Z5457 u27 27),Z1873,Z1873⟩,⟨(R (R Z2902 u54 54) u64 64),Z6104,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4318 u27 27),Z7822,Z436⟩,⟨(R u71 Z1158 71),Z5125,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R Z5572 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3197 126),Z6418,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4567 u114 114),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5244,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2278 76),(R Z5753 u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3505,Z6642,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z6923,Z35⟩,⟨Z901,Z4924,Z901,Z901⟩,⟨(R u65 Z1701 65),(R Z5384 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z5954,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4176 u117 117),Z7531,(R u7 Z305 7)⟩,⟨Z1046,Z5048,Z1046,Z1046⟩,⟨Z1928,(R (R Z5477 u27 27) u117 117),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6180,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4348 u27 27) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1202,(R Z5174 u117 117),Z1202,Z1202⟩,⟨Z2169,(R Z5609 u109 109),Z2169,Z2169⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩,⟨⟨Z696,(R Z4606 u117 117),Z696,Z696⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5285 u109 109),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2390 126),(R Z5776 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,Z6700,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,Z7006,(R u65 Z69 65)⟩,⟨Z945,(R Z4957 u27 27),Z945,Z945⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5404 u114 114) u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z5996,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4235,Z7654,(R u71 Z328 71)⟩,⟨Z1082,Z5075,Z1082,Z1082⟩,⟨Z1972,(R (R Z5499 u27 27) u117 117),Z1972,Z1972⟩,⟨(R u121 Z2962 121),Z6240,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4400 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1225,Z5199,Z1225,Z1225⟩,⟨Z2212,(R Z5629 u109 109),Z2212,Z2212⟩,⟨Z3373,Z6522,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R Z4639 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1496 u94 94),Z5305,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z5802 u114 114),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3616,Z6767,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4058,Z7146,(R u76 Z184 76)⟩,⟨Z976,Z4984,Z976,Z976⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z5427 u27 27) u117 117),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u63 Z2833 63),Z6048,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4279,Z7771,(R u71 Z367 71)⟩,⟨(R Z1123 u94 94),(R (R Z5098 u27 27) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2041 36),(R Z5538 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z6360,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4451,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 Z1274 121),(R Z5220 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨Z3443,Z6604,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z4675 u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u63 Z1569 63),Z5327,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2493 80),(R (R Z5828 u109 109) u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3707,Z6817,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z6869,(R u65 Z23 65)⟩,⟨Z864,(R Z4716 u117 117),Z864,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5367 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2655,(R Z5863 u117 117),Z2655,Z2655⟩⟩,⟨⟨Z290,(R Z4131 u27 27),Z7373,Z290⟩,⟨(R Z1019 u116 116),(R Z5033 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1885,(R Z5464 u27 27),Z1885,Z1885⟩,⟨(R (R Z2925 u116 116) u128 128),Z6124,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z4330 u27 27),Z7843,Z459⟩,⟨(R u71 Z1167 71),(R Z5151 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5577 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6432,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z658,(R Z4575 u117 117),Z658,Z658⟩,⟨(R Z1388 u92 92),(R Z5264 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2287 76),Z5758,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3522,Z6660,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z6931,(R u1 Z39 1)⟩,⟨Z911,Z4935,Z911,Z911⟩,⟨Z1712,(R Z5390 u109 109),Z1712,Z1712⟩,⟨(R u52 (R u36 Z2674 36) 52),Z5962,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z311 7),Z4184,Z7571,(R u7 Z311 7)⟩,⟨Z1054,Z5054,Z1054,Z1054⟩,⟨(R Z1946 u46 46),(R (R Z5483 u27 27) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2950 121),Z6192,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z485,(R (R Z4356 u27 27) u117 117),Z485,Z485⟩,⟨Z1207,(R Z5180 u114 114),Z1207,Z1207⟩,⟨Z2183,(R Z5613 u117 117),Z2183,Z2183⟩,⟨Z3323,Z6492,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),Z4616,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1455,(R Z5289 u109 109),Z1455,Z1455⟩,⟨(R Z2396 u109 109),(R Z5783 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3582,Z6714,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,Z7016,(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R Z4963 u27 27),Z952,Z952⟩,⟨(R u36 Z1773 36),Z5409,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6004,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4243,Z7672,(R u7 Z335 7)⟩,⟨Z1097,Z5081,Z1097,Z1097⟩,⟨Z1976,(R (R Z5504 u27 27) u117 117),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6260,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z538,(R Z4408 u117 117),Z538,Z538⟩,⟨Z1229,Z5203,Z1229,Z1229⟩,⟨Z2222,Z5635,Z2222,Z2222⟩,⟨Z3384,Z6572,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z787 80),(R Z4650 u114 114),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u62 Z1504 62),(R Z5313 u27 27),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5809,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3645,Z6775,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u27 27),Z7207,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z980 52),Z4989,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5433 u27 27),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2848,Z6068,Z2848,Z2848⟩⟩,⟨⟨Z387,(R Z4292 u114 114),Z7779,Z387⟩,⟨(R Z1128 u94 94),(R Z5109 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,Z5549,Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z6376,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R Z4523 u109 109),Z609,Z609⟩,⟨(R u121 Z1280 121),(R Z5227 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2247 36),Z5723,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3451,Z6612,Z3451,Z3451⟩⟩,⟨⟨Z811,(R Z4682 u114 114),Z811,Z811⟩,⟨Z1582,(R Z5334 u114 114),Z1582,Z1582⟩,⟨Z2507,(R (R Z5833 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3713,Z6833,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z6852,(R u1 Z11 1)⟩,⟨(R u1 Z830 1),(R Z4687 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1600,Z5342,Z1600,Z1600⟩,⟨(R u121 Z2548 121),(R Z5841 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4102,Z7287,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z986 52),(R Z5015 u114 114),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z1833 36),(R Z5438 u27 27),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6082,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4305,Z7795,(R u1 Z405 1)⟩,⟨(R u7 Z1139 7),Z5116,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5560 u109 109) u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6390,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z623,(R Z4539 u117 117),Z623,Z623⟩,⟨(R u28 Z1302 28),Z5236,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2256 36),Z5736,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3458,Z6626,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z6882,(R u65 Z28 65)⟩,⟨Z879,Z4905,Z879,Z879⟩,⟨(R u1 Z1678 1),(R Z5376 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2661 u116 116),Z5890,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z295,(R Z4158 u109 109),Z7396,Z295⟩,⟨Z1025,Z5039,Z1025,Z1025⟩,⟨Z1897,(R (R Z5469 u27 27) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2933 57),Z6148,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4339 u27 27) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1175 71),(R Z5161 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5584,Z2136,Z2136⟩,⟨(R u63 Z3231 63),Z6450,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4591 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5766 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3531,Z6676,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z6975,(R u65 Z62 65)⟩,⟨(R Z916 u114 114),(R Z4944 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1727 36),(R Z5395 u109 109),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u52 Z2679 52),Z5978,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4201,Z7612,(R u71 Z318 71)⟩,⟨(R Z1073 u117 117),Z5066,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1952,(R (R Z5490 u27 27) u117 117),Z1952,Z1952⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4364 u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1215,(R Z5188 u117 117),Z1215,Z1215⟩,⟨Z2189,(R Z5619 u114 114),Z2189,Z2189⟩,⟨Z3341,Z6508,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4630 u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1470 u61 61),Z5296,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2411 63),(R (R Z5792 u109 109) u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3593,Z6748,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,Z7064,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z4971 u109 109),Z969,Z969⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5418 u27 27),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2813 126),Z6014,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4255 u27 27),Z7697,(R u7 Z344 7)⟩,⟨Z1103,(R Z5089 u27 27),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6276,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4435,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u57 Z1245 57),(R Z5209 u27 27),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R Z5641 u114 114),Z2233,Z2233⟩,⟨Z3413,Z6586,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4659 u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u62 Z1515 62),(R (R Z5319 u27 27) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5819 u109 109) u117 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3666,Z6806,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z6859,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1604 u127 127),(R Z5346 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2613,(R Z5848 u117 117),Z2613,Z2613⟩⟩,⟨⟨Z263,Z4115,Z7326,Z263⟩,⟨(R u52 (R u28 Z990 28) 52),Z5019,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5454 u27 27),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 Z2885 52),Z6090,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4313 u27 27),Z7808,(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5120,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5564 u109 109),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6406,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,Z4555,Z631,Z631⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5241 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),Z5745,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3500,Z6636,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z6905,(R u65 Z32 65)⟩,⟨Z891,Z4919,Z891,Z891⟩,⟨(R u65 Z1695 65),Z5380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z5918,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z302 7),(R Z4168 u114 114),Z7509,(R u7 Z302 7)⟩,⟨Z1038,(R Z5044 u114 114),Z1038,Z1038⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5474 u27 27),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6160,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4344 u27 27),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1197,(R (R Z5168 u109 109) u117 117),Z1197,Z1197⟩,⟨(R Z2161 u46 46),(R Z5604 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6462,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,(R Z4600 u114 114),Z687,Z687⟩,⟨(R u28 Z1412 28),Z5280,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2321 u61 61),Z5772,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3546,Z6690,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z6986,(R u65 Z66 65)⟩,⟨(R Z941 u27 27),Z4949,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5400,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z5986,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4222 u109 109),Z7624,(R u71 Z324 71)⟩,⟨Z1077,Z5070,Z1077,Z1077⟩,⟨Z1960,(R (R (R Z5495 u27 27) u114 114) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2959 121),Z6220,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4391 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1222,Z5195,Z1222,Z1222⟩,⟨Z2207,(R Z5625 u109 109),Z2207,Z2207⟩,⟨Z3355,Z6518,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4634 u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1485,(R Z5301 u114 114),Z1485,Z1485⟩,⟨(R u63 Z2420 63),(R Z5798 u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3608,Z6760,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3955,Z7104,(R u36 Z160 36)⟩,⟨Z973,Z4977,Z973,Z973⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5424 u27 27),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2826,Z6028,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),Z4271,Z7731,(R u71 Z364 71)⟩,⟨Z1114,(R Z5095 u27 27),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5534 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z6292,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4447 u114 114),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u121 Z1268 121),(R (R Z5216 u27 27) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z5647 u117 117),Z2239,Z2239⟩,⟨Z3425,Z6598,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z799 80),Z4667,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u62 Z1520 62),(R (R Z5323 u27 27) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u80 Z2487 80),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3675,Z6812,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z6865,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4711 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 Z1611 28),Z5350,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2629,(R (R Z5857 u114 114) u117 117),Z2629,Z2629⟩⟩,⟨⟨Z270,Z4124,Z7363,Z270⟩,⟨Z1008,(R Z5029 u109 109),Z1008,Z1008⟩,⟨Z1874,(R (R Z5458 u27 27) u114 114),Z1874,Z1874⟩,⟨Z2908,Z6108,Z2908,Z2908⟩⟩,⟨⟨Z440,(R Z4319 u27 27),Z7823,Z440⟩,⟨(R u71 Z1161 71),Z5138,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R (R Z5573 u114 114) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3198 126),Z6420,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4568 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨Z2280,Z5754,Z2280,Z2280⟩,⟨Z3517,Z6644,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,Z6926,(R u1 Z36 1)⟩,⟨Z902,(R Z4929 u109 109),Z902,Z902⟩,⟨(R u65 Z1703 65),(R Z5386 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2670 52),Z5956,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4180,Z7536,(R u7 Z308 7)⟩,⟨Z1047,Z5049,Z1047,Z1047⟩,⟨Z1931,(R Z5479 u27 27),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6184,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4350 u27 27),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1203,Z5176,Z1203,Z1203⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨Z3320,Z6476,Z3320,Z3320⟩⟩,⟨⟨(R Z703 u94 94),Z4612,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1447,(R (R Z5286 u109 109) u114 114),Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R Z5777 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,Z6705,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7010,(R u65 Z70 65)⟩,⟨Z947,(R (R Z4958 u27 27) u109 109),Z947,Z947⟩,⟨(R Z1763 u114 114),(R Z5405 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2731,Z5998,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z330 71),Z4236,Z7656,(R u71 Z330 71)⟩,⟨Z1084,Z5077,Z1084,Z1084⟩,⟨Z1973,(R Z5500 u27 27),Z1973,Z1973⟩,⟨(R u121 Z2963 121),Z6244,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4405 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1226,(R Z5200 u109 109),Z1226,Z1226⟩,⟨Z2214,(R Z5630 u109 109),Z2214,Z2214⟩,⟨Z3375,Z6524,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4642 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1497 u94 94),(R Z5307 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z5803 u114 114) u117 117),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3619,Z6771,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4059,Z7147,(R Z190 u100 100)⟩,⟨(R u52 Z977 52),(R Z4985 u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1825 36),(R Z5428 u27 27),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2836 63),Z6052,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4282 u109 109),Z7772,(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1124 u94 94),(R Z5099 u27 27),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2042 36),Z5540,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3046 121),Z6368,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4455 u117 117),Z599,Z599⟩,⟨(R u121 Z1276 121),Z5222,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z5718,Z2243,Z2243⟩,⟨Z3445,Z6606,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4676 u114 114),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1574 u27 27),Z5330,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u80 Z2495 80),(R Z5829 u109 109),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3708,Z6822,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z6871,(R u65 Z24 65)⟩,⟨Z871,Z4722,Z871,Z871⟩,⟨Z1659,(R Z5369 u117 117),Z1659,Z1659⟩,⟨Z2657,(R Z5864 u117 117),Z2657,Z2657⟩⟩,⟨⟨Z291,(R Z4132 u27 27),Z7383,Z291⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5034 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1888,(R (R Z5465 u27 27) u109 109),Z1888,Z1888⟩,⟨(R (R Z2926 u116 116) u128 128),Z6126,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4332 u27 27),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5153 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5578,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6434,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4582,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R Z1389 u92 92),Z5266,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2289 u100 100),Z5759,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3524,Z6661,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z6953,(R u1 Z40 1)⟩,⟨(R Z912 u114 114),(R Z4937 u27 27),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1714 36),(R (R Z5391 u109 109) u114 114),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u52 Z2675 52),Z5964,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4195 u27 27),Z7577,(R u7 Z314 7)⟩,⟨Z1060,Z5059,Z1060,Z1060⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5484 u27 27) u109 109) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6200,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R Z4358 u27 27),Z486,Z486⟩,⟨Z1209,(R Z5181 u114 114),Z1209,Z1209⟩,⟨Z2185,Z5614,Z2185,Z2185⟩,⟨Z3324,Z6500,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),(R Z4623 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1459,(R Z5290 u109 109),Z1459,Z1459⟩,⟨Z2401,(R Z5784 u117 117),Z2401,Z2401⟩,⟨Z3585,Z6715,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,Z7022,(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4964 u27 27),Z958,Z958⟩,⟨Z1791,Z5410,Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6006,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4246,Z7674,(R u7 Z337 7)⟩,⟨(R Z1098 u54 54),(R Z5082 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1981 7),(R Z5506 u27 27),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6262,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z545,Z4414,Z545,Z545⟩,⟨Z1232,(R Z5204 u117 117),Z1232,Z1232⟩,⟨Z2223,Z5636,Z2223,Z2223⟩,⟨Z3385,Z6576,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z788 80),(R Z4651 u114 114),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u62 Z1507 62),(R Z5314 u27 27),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2454,(R Z5811 u117 117),Z2454,Z2454⟩,⟨Z3647,Z6778,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4082,Z7212,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),Z5010,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1829 36),(R Z5434 u27 27),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2858,Z6070,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),Z4294,Z7783,(R u1 Z389 1)⟩,⟨Z1129,Z5110,Z1129,Z1129⟩,⟨Z2070,(R Z5551 u109 109),Z2070,Z2070⟩,⟨(R u121 Z3059 121),Z6380,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,(R Z4524 u109 109),Z615,Z615⟩,⟨Z1288,(R Z5229 u114 114),Z1288,Z1288⟩,⟨Z2248,(R Z5725 u109 109),Z2248,Z2248⟩,⟨Z3452,Z6614,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),(R Z4683 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1584,(R Z5336 u117 117),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z5835 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,Z6836,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40652 ok40652)
