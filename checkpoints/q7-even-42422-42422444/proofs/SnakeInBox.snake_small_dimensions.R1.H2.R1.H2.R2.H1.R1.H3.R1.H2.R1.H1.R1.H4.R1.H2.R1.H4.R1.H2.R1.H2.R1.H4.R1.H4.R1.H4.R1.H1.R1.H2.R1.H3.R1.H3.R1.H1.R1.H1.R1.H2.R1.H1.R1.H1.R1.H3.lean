import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37113 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965106622488) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 13758931139) (lf 9150639026026098540640) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 891800692518862880) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 954865381221548043) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 9150404810258172526636) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 6051252706886319079432) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 909835981749305414) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1008898681950502936) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 9150548929844295155764) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 7453223273088327909388) (lf 52232641372183) (lf 52232641372183)) (lf 974935)) (node (node (lf 12550643867) (lf 1080987063388209176) (lf 12550643867) (lf 12550643867)) (node (lf 1107989974220062870) (lf 9150620990736868098106) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 792716003158392854) (lf 15101305037) (lf 15101305037)) (lf 3195163))) (node (node (node (lf 1204359) (lf 954848891969896476) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 6863008542915004121128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1103503963624030216) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7453277330577507614758) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918820095555379332) (lf 1008923973335646294) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046766601) (lf 8634040091381441675308) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 792708306576998408) (lf 6375989319) (lf 6375989319)) (lf 131407411994831)) (node (node (lf 117110136283283) (lf 837768490630152216) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 7822257256844736544822) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 7969849200743446724620) (lf 135804116066455) (lf 135804116066455)) (lf 140754200477940)) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8855464088253328293964) (lf 1531963) (lf 1531963)) (node (lf 14967038159) (lf 909809593470238742) (lf 14967038159) (lf 14967038159)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 9150539916047970631720) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253893) (lf 1103503964429336596) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642281) (lf 7453376415266868084784) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302673) (lf 1080989262411497483) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 7527091336166825705524) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 132507192107185)) (node (node (lf 84023517546404981246148614) (lf 1035927976698888216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833297) (lf 9150539923744552026166) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865689) (lf 7969687075554907602964) (lf 66526426865689) (lf 66526426865689)) (lf 17249018097)) (node (node (lf 6375596059) (lf 6863008536317934354460) (lf 6375596059) (lf 6375596059)) (node (lf 516127) (lf 8855446078252865290324) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 7453232287984164061210) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293511))) (node (node (node (lf 1368199) (lf 963869282075574279) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 9150638995239772962856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 7231754255613330292744) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 8781532989073698357310) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 918820090991050776) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309580) (lf 8412634130898297126964) (lf 26391299309580) (lf 26391299309580)) (node (lf 46734747664404) (lf 6125012663782550487052) (lf 46734747664404) (lf 46734747664404)) (lf 2007267)) (node (node (lf 1677910025) (lf 963886874261880856) (lf 1677910025) (lf 1677910025)) (node (lf 16376045716) (lf 8265096210403906191418) (lf 16376045716) (lf 16376045716)) (node (lf 14832787659) (lf 693636812966674454) (lf 14832787659) (lf 14832787659)) (lf 3244301)) (node (node (lf 6509830175) (lf 8855392004271011168284) (lf 6509830175) (lf 6509830175)) (node (lf 4765294659) (lf 8634103164865969160278) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7453250305681208459296) (lf 15504007331) (lf 15504007331)) (lf 3342697)))) (node (node (node (node (lf 286727) (lf 123154362794008) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 8264916056523206393896) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 8855491123045232099428) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427989127239) (lf 909815091028377632) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000834017446539126980612) (lf 1053954470104891403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128487) (lf 8412634126500250615852) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062962225558880396) (lf 7305631303900850290696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929895) (lf 1071965570348154950) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 1080956277062172696) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 8855446060660679245876) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748119) (lf 7453250294686092181516) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775)) (node (node (lf 12550627475) (lf 1080989262411497496) (lf 12550627475) (lf 12550627475)) (node (lf 450601) (lf 8486457149184428113996) (lf 450601) (lf 450601)) (node (lf 14832738461) (lf 855766397941694486) (lf 14832738461) (lf 14832738461)) (lf 3244321))) (node (node (node (lf 1597587) (lf 1035913683047514123) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 8412535045109425029160) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504384708614) (lf 1103473177566429196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1108012517094375590) (lf 7969849215037097885734) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139275) (lf 1117010364392734806) (lf 139275) (lf 139275)) (node (lf 97318121808009) (lf 8486511174787770613804) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972619) (lf 7969849198544423469064) (lf 14966972619) (lf 14966972619)) (lf 8855513644349823500462)) (node (node (lf 117110136283269) (lf 1008905279020367896) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 8486340043499488362550) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 891789699013197836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105581)) (node (node (lf 720662262378037388) (lf 9150359765465805717532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820293674) (lf 9150621000632472748108) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690018385) (lf 8781623039076013375510) (lf 53332690018385) (lf 53332690018385)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 1008900880973791243) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 8634040089182418419752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14497136836) (lf 1103473178908606496) (lf 14497136836) (lf 14497136836)) (node (lf 13282196226605860044840) (lf 8781541988576371720240) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1433735) (lf 1080990363466727526) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 8486322028001467220020) (lf 102816082649251) (lf 102816082649251)) (node (lf 14430150867) (lf 7305577262904345001996) (lf 14430150867) (lf 14430150867)) (lf 132507124990128)) (node (node (lf 118209782145171) (lf 963872580610506776) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 8634085132875273601078) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384981) (lf 7969714097152671875092) (lf 14564384981) (lf 14564384981)) (lf 3187075)) (node (node (lf 10805829787) (lf 9150404801462079504412) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 8855464092651374805076) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564909216) (lf 765696606027989018) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 1026919677798285323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 7822230229749414133804) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 5534689829625983565832) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458690218) (lf 8781541996272953114686) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5436219409) (lf 1026906483658555416) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 7896161325630509187124) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 1859795)) (node (node (lf 2214797333) (lf 1053958868151468056) (lf 2214797333) (lf 2214797333)) (node (lf 4228309015) (lf 8855392020763685584954) (lf 4228309015) (lf 4228309015)) (node (lf 14966939803) (lf 7010483406417541988374) (lf 14966939803) (lf 14966939803)) (lf 3211535)) (node (node (lf 6509830169) (lf 8855401011470265925660) (lf 6509830169) (lf 6509830169)) (node (lf 13624713411) (lf 9150621006130030886998) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7453277327278972731424) (lf 1876069) (lf 1876069)) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 128649974185995) (lf 286739) (lf 286739)) (node (lf 1017906985415508131) (lf 7822230227550390878248) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15369674949) (lf 9150666050922397696102) (lf 15369674949) (lf 15369674949)) (node (lf 65427854647335) (lf 1071944679627030560) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293082253) (lf 1026937269984591883) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 9150503889449974857772) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 7453223270889304653832) (lf 1695823) (lf 1695823)) (lf 7449960527)) (node (node (lf 29139004497941) (lf 918828887084204056) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 8855464075059188760628) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 8781415867995595816972) (lf 135804250415303) (lf 135804250415303)) (lf 16577650871)) (node (node (lf 18143888236557) (lf 1117019159478976536) (lf 18143888236557) (lf 18143888236557)) (node (lf 434201) (lf 8486466156383682871372) (lf 434201) (lf 434201)) (node (lf 6510338127) (lf 8781505945485701529622) (lf 6510338127) (lf 6510338127)) (lf 3227941))) (node (node (node (lf 872488965) (lf 1116978478555529244) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 9150404808059149271080) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430036163) (lf 134699570298892) (lf 14430036163) (lf 14430036163)) (node (lf 66527500755045) (lf 855777394668585002) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 1053965467167572064) (lf 253963) (lf 253963)) (node (lf 96768366002312) (lf 8486529189186280128556) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040845519) (lf 909801896888844296) (lf 16040845519) (lf 16040845519)) (lf 1974385)) (node (node (lf 954862087049461892) (lf 1080962874132037656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7583703085) (lf 8633995060882726027318) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348821) (lf 8781559983183671934988) (lf 53332287348821) (lf 53332287348821)) (lf 1941725)) (node (node (lf 990879889489035404) (lf 7822230220953321111580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015911211163) (lf 8412679184486756958292) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332622901328) (lf 7231844337501482516506) (lf 53332622901328) (lf 53332622901328)) (lf 3227961))) (node (node (node (lf 7231862348606289805445) (lf 1053936877918584843) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855876) (lf 8486511172588747358248) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14497136776) (lf 1103503965234642976) (lf 14497136776) (lf 14497136776)) (node (lf 58830516477995) (lf 972874282441506864) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 1080992562489983082) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 8264979113515059462196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1761491) (lf 8191020978444014092300) (lf 1761491) (lf 1761491)) (lf 974947)) (node (node (lf 963870385950048390) (lf 1116994970222805016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691421747) (lf 8634103147273783115830) (lf 3691421747) (lf 3691421747)) (node (lf 16711885015) (lf 7453250299084138692628) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 10671579287) (lf 8412634117704157593628) (lf 10671579287) (lf 10671579287)) (node (lf 105015575691422) (lf 9150621005030519259220) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 84669375315994) (lf 7181475939) (lf 7181475939)) (lf 3342673))) (node (node (node (lf 9731907717) (lf 1080962874132037643) (lf 9731907717) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 8633886968994110799916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 6493929528659879837704) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 972881979022901310) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715081) (lf 1116978477548142616) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 8634031088580233429044) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 6272613637970259607564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007253)) (node (node (lf 5972959257) (lf 1026938369496236056) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 9150548933142830039098) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060556288154) (lf 8191075027137100775446) (lf 122060556288154) (lf 122060556288154)) (lf 3326223)) (node (node (lf 88521290514576) (lf 9150593952646429409308) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (node (lf 468429893160960036) (lf 8781442900588476366880) (lf 468429893160960036) (lf 468429893160960036)) (lf 85770966892555)))) (node (node (node (node (lf 1106053) (lf 810733703893778460) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 8486313014205142695976) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289221) (lf 1103464381204840456) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 7453250307880231714852) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 1053958868151468043) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112224777) (lf 8486457131592242069548) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 8781397851398063046664) (lf 7449747535) (lf 7449747535)) (lf 132507192090831)) (node (node (lf 46732801187861) (lf 1026915279751708696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 9150620987438333214772) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 8781442889593360089100) (lf 118211661586583) (lf 118211661586583)) (lf 8121032793)) (node (node (lf 17594132414476) (lf 6641584557038233780252) (lf 17594132414476) (lf 17594132414476)) (node (lf 991273) (lf 8634085144969901506636) (lf 991273) (lf 991273)) (node (lf 15101321423) (lf 891795194960723990) (lf 15101321423) (lf 15101321423)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 1080956277062172683) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 7896161319033439420456) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 1103473178103300116) (lf 15503909063) (lf 15503909063)) (node (lf 66527500754985) (lf 7969849220534656024624) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 1117015860944044043) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 8855473077860397006892) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 5682263784414951669772) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129454063665)) (node (node (lf 47830836387863) (lf 954863182198259736) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 8412670160794827784246) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348761) (lf 8781623033578455236620) (lf 53332287348761) (lf 53332287348761)) (lf 7919747134)) (node (node (lf 4228128799) (lf 8486313007608072929308) (lf 4228128799) (lf 4228128799)) (node (lf 12550750362) (lf 9150548947436481200212) (lf 12550750362) (lf 12550750362)) (node (lf 141302345490649) (lf 720660609754202138) (lf 141302345490649) (lf 141302345490649)) (lf 3162439))) (node (node (node (lf 319495) (lf 918833285130780679) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 8855464068462118993960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1103503967247908926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830449360938) (lf 8781623053369664536624) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 2214731789) (lf 1117024658043895920) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 8855274923874838855732) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 7231799293808627335180) (lf 1728659) (lf 1728659)) (lf 811059)) (node (node (lf 1677910037) (lf 1026932871938015256) (lf 1677910037) (lf 1677910037)) (node (lf 3557187605) (lf 9150620988537844842550) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 8781650059574266019860) (lf 16711950553) (lf 16711950553)) (lf 3293449)) (node (node (lf 14966579351) (lf 9150503880653881835548) (lf 14966579351) (lf 14966579351)) (node (lf 4228259873) (lf 8412724221582542372950) (lf 4228259873) (lf 4228259873)) (node (lf 15369789635) (lf 7305658338692754096160) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 106507) (lf 1008906381149601846) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 7527091331768779194412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 675614717875765256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 8781623061066245931070) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 837761893560287256) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 8412679166894570913844) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 720652911562194956) (lf 52232775720983) (lf 52232775720983)) (lf 8121147495)) (node (node (lf 102815008792731) (lf 1117010363385823256) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465886920854) (lf 9150593969139103825978) (lf 104465886920854) (lf 104465886920854)) (node (lf 1810645) (lf 7969741119849947774998) (lf 1810645) (lf 1810645)) (lf 3277079)) (node (node (lf 123156108132496) (lf 9150611967044938924060) (lf 123156108132496) (lf 123156108132496)) (node (lf 8338874188302428700867) (lf 8634112177562782056544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 855771897110446112) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 128651921014795))))) (node (node (node (node (node (lf 155653) (lf 100064618266648) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 9150666010240467468316) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 9150666047623862812768) (lf 14295802051) (lf 14295802051)) (node (lf 57731273482311) (lf 7969885240535582031904) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42333143932933) (lf 1035930175722176523) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112241189) (lf 7822338316140471222316) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 6125039683181291503624) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 8781560015069509140550) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 1026913080728420376) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 8412724202890844700724) (lf 3288719399) (lf 3288719399)) (node (lf 4353854988144777773126) (lf 7453232280287582666764) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 974903)) (node (node (lf 102815008776339) (lf 1117015860944044056) (lf 102815008776339) (lf 102815008776339)) (node (lf 450613) (lf 9150639005135377612858) (lf 450613) (lf 450613)) (node (lf 15101304989) (lf 7969786155846221561878) (lf 15101304989) (lf 15101304989)) (lf 3244315))) (node (node (node (lf 1335431) (lf 1008892087498440732) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 7822239234749645635624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 1103463281961631756) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 792724800862027814) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 918828891648401540) (lf 1035945571099918422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121824421) (lf 8855401020266358947884) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 7969786148149640167432) (lf 7449731143) (lf 7449731143)) (lf 131407411994799)) (node (node (lf 99516339626117) (lf 918833285130780696) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 7896044233139708969014) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 7453367388276404027404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905708437720)) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576115739) (lf 9150611993433217990732) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967038111) (lf 82470352060438) (lf 14967038111) (lf 14967038111)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 918828891043889196) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 8265105207707556298792) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277897) (lf 1103512760522489876) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044900) (lf 891809488611885104) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 7896026217641687826484) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (lf 141303419363505)) (node (node (lf 84023517546408279848181766) (lf 1053942375476805656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030800529) (lf 8486466144289054965814) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769369) (lf 6493974571253223391252) (lf 66526963769369) (lf 66526963769369)) (lf 17249018081)) (node (node (lf 4228112407) (lf 7822239228152575868956) (lf 4228112407) (lf 4228112407)) (node (lf 4228341815) (lf 9150593983432754987092) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764448) (lf 6494019610548032061466) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342663))) (node (node (node (lf 1630343) (lf 1008905281637974068) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 9150666016837537234984) (lf 100616656707747) (lf 100616656707747)) (node (lf 13758980291) (lf 7453115184498247565320) (lf 13758980291) (lf 13758980291)) (node (lf 131407411765419) (lf 7453376422963449479230) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 954848888546885656) (lf 5435957257) (lf 5435957257)) (node (lf 24741830492172) (lf 8486421107193269551156) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216432660) (lf 6272586616372495335436) (lf 48384216432660) (lf 48384216432660)) (lf 2007251)) (node (node (lf 48929945346057) (lf 1008922871206674456) (lf 48929945346057) (lf 48929945346057)) (node (lf 134152566636692) (lf 8412670162993851039802) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832722075) (lf 8781343815899115896854) (lf 14832722075) (lf 14832722075)) (lf 3293453)) (node (node (lf 2214830105) (lf 9150539909450900865052) (lf 2214830105) (lf 2214830105)) (node (lf 5033730115) (lf 8855464093750886432854) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 7010555469509138186272) (lf 15772442819) (lf 15772442819)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 125353386082328) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 8412490009113151242280) (lf 11476983971) (lf 11476983971)) (node (lf 14295867589) (lf 9150639028225121796196) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 8781559994178788212768) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136196747268) (lf 1080976068271767563) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 2751782921) (lf 8486421102795223040044) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097464460) (lf 7969714090555602108424) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211051) (lf 118754235842640) (lf 7584211051) (lf 7584211051))) (node (node (lf 945840594210685075) (lf 1116985074618007576) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228243499) (lf 9150593965840568942644) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 765688907835981836) (lf 122610110881991) (lf 122610110881991)) (lf 16712130743)) (node (node (lf 837756402579759250) (lf 1117018059967332376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 450585) (lf 8634031101774372962380) (lf 450585) (lf 450585)) (node (lf 1826911) (lf 7969849206241004863510) (lf 1826911) (lf 1826911)) (lf 3277089))) (node (node (node (lf 1597603) (lf 1053928083772227612) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 8486322021404397453352) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511622) (lf 1103478675124649996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1108016365720617126) (lf 8191210143922015158310) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 1026943869403299936) (lf 253969) (lf 253969)) (node (lf 96768366002340) (lf 8634085127377715462188) (lf 96768366002340) (lf 96768366002340)) (node (lf 16040714443) (lf 7453367386077380771848) (lf 16040714443) (lf 16040714443)) (lf 1080995317913600174)) (node (node (lf 810733704834072708) (lf 1026919677798285336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288703017) (lf 9150422830154240180278) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061472918) (lf 909804095912099852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105565)) (node (node (lf 990879889489084564) (lf 6715425576528734748700) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34088820293658) (lf 9150639015030982262860) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690018337) (lf 1071939182069088278) (lf 53332690018337) (lf 53332690018337)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 1026915279751708683) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 8855401018067335692328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118760544960648) (lf 1103486373048336416) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860028456) (lf 909823887121399856) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1695879) (lf 1080990361923141643) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 8633895980591412068404) (lf 129205167022243) (lf 129205167022243)) (node (lf 1745107) (lf 7453151215494289850380) (lf 1745107) (lf 1745107)) (lf 1153054011731837104)) (node (node (lf 118209782210711) (lf 1008908577555300376) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 8855446061760190873654) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 8191075026037589147668) (lf 136903762043093) (lf 136903762043093)) (lf 3252619)) (node (node (lf 10805829783) (lf 8264979100320919928860) (lf 10805829783) (lf 10805829783)) (node (lf 105015844192430) (lf 9150611997831264501844) (lf 105015844192430) (lf 105015844192430)) (node (lf 1153045214430691488) (lf 792718202181648410) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 1053941277911760948) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 8264952087519248678956) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772278987) (lf 5903624711100845686792) (lf 15772278987) (lf 15772278987)) (node (lf 1071986469458493610) (lf 909831583702794302) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731940489) (lf 1035913683047514136) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577771) (lf 8265096207105371308084) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 7969687071156861091852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135256306630866)) (node (node (lf 1677893641) (lf 1080980466318344216) (lf 1677893641) (lf 1677893641)) (node (lf 3691307031) (lf 9150539925943575281722) (lf 3691307031) (lf 3691307031)) (node (lf 14161633435) (lf 7305631311597431685142) (lf 14161633435) (lf 14161633435)) (lf 3244303)) (node (node (lf 87046200935750735069642768) (lf 8412724189696705167388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 8855491115348650704982) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 792721500716531744) (lf 57731139018789) (lf 57731139018789)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 136347495104519) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 7896017203845363302440) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 9150666053121420951658) (lf 14295801989) (lf 14295801989)) (node (lf 4353927054535982596134) (lf 972865487422292000) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 112710479126669) (lf 1035944471588290644) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128485) (lf 7896161321232462676012) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 6494001586253917896712) (lf 5436465227) (lf 5436465227)) (lf 7449960495)) (node (node (lf 46731190542357) (lf 954857684640038936) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 9150611980239078457396) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 7453277316283856453644) (lf 119311441649815) (lf 119311441649815)) (lf 1117028512710705334)) (node (node (lf 15944730714125) (lf 1080992560946429976) (lf 15944730714125) (lf 15944730714125)) (node (lf 991285) (lf 8634040108973627719756) (lf 991285) (lf 991285)) (node (lf 6510338079) (lf 7453367393773962166294) (lf 6510338079) (lf 6510338079)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 774711497837576203) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 9150422822457658785832) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777987) (lf 1103503963892465676) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498665) (lf 8781505956480817807402) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385035) (lf 1053965465221333003) (lf 385035) (lf 385035)) (node (lf 96768365985928) (lf 8634103141776224976940) (lf 96768365985928) (lf 96768365985928)) (node (lf 1071978770998051014) (lf 74773770665992) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856913489)) (node (node (lf 7822230220957683957892) (lf 1116991671687872536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703081) (lf 9150503894947532996662) (lf 7583703081) (lf 7583703081)) (node (lf 66526426882133) (lf 972854491232206860) (lf 66526426882133) (lf 66526426882133)) (lf 140753864851676)) (node (node (lf 1302559) (lf 7896017197248293535772) (lf 1302559) (lf 1302559)) (node (lf 12752216234) (lf 8486466160781729382484) (lf 12752216234) (lf 12752216234)) (node (lf 53332622901280) (lf 7453205266386399789082) (lf 53332622901280) (lf 53332622901280)) (lf 3350935))) (node (node (node (lf 1105927) (lf 1080958476085461003) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 8634085125178692206632) (lf 1368103) (lf 1368103)) (node (lf 14497120392) (lf 1103512761327796256) (lf 14497120392) (lf 14497120392)) (node (lf 60480320979018) (lf 96764003221552) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 927837191354318982) (lf 1080992560946429963) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 8412553066105004310580) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134467) (lf 666609717644263436) (lf 14430134467) (lf 14430134467)) (lf 974931)) (node (node (lf 963870386419851398) (lf 954875276826345496) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959857203) (lf 8855464076158700388406) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 909808493958610964) (lf 15101272277) (lf 15101272277)) (lf 3178761)) (node (node (lf 12819095707) (lf 8486421093999130017820) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 8855491114249139077204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 972862188887408666) (lf 7181492323) (lf 7181492323)) (lf 3277145))) (node (node (node (lf 11342520453) (lf 1116991672695062580) (lf 11342520453) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 8855247897879028072492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 7010438362724686807048) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726117) (lf 104460584615998) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456905) (lf 774711497837576216) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 8855392017465150701620) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 6493974566855176880140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007221)) (node (node (lf 5972893705) (lf 1035945568885194776) (lf 5972893705) (lf 5972893705)) (node (lf 135802505322663) (lf 8412724206189379584058) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960373571738) (lf 720658410730946582) (lf 120960373571738) (lf 120960373571738)) (lf 3162391)) (node (node (lf 1008894837821505680) (lf 8486529180390187106332) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235342531) (lf 8634103170363527299168) (lf 15235342531) (lf 15235342531)) (node (lf 55531914428452) (lf 7305766425083811184672) (lf 55531914428452) (lf 55531914428452)) (lf 98965106622475)))) (node (node (node (node (lf 1204357) (lf 810733698323546123) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 8633886966795087544360) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311429) (lf 1103473177297993736) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 7453277329477995986980) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 1080980467862077524) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670217) (lf 8634031084182186917932) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 7453250292487068925960) (lf 5302214727) (lf 5302214727)) (lf 132507192090799)) (node (node (lf 46732801122309) (lf 1035922479140667416) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040468655) (lf 8855491096656953032756) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068487) (lf 7305766414088694906892) (lf 135804653068487) (lf 135804653068487)) (lf 66528373178456)) (node (node (lf 15944663597068) (lf 8264898035527627112476) (lf 15944663597068) (lf 15944663597068)) (node (lf 991257) (lf 9150593979034708475980) (lf 991257) (lf 991257)) (node (lf 15101321375) (lf 7969885235038023893014) (lf 15101321375) (lf 15101321375)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 1116985075625295912) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 8265096200508301541416) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 1103478675661520916) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 8781505959779352690736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 1035953265466703883) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 5903624713299868942348) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129789796432)) (node (node (lf 47832447000599) (lf 963870381587218456) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 8486457137089800208438) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882073) (lf 5903633724897170210836) (lf 66526426882073) (lf 66526426882073)) (lf 7919616062)) (node (node (lf 6375612447) (lf 8633886960198017777692) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 8781370839695903424538) (lf 123710025179297) (lf 123710025179297)) (lf 3211591))) (node (node (node (lf 581639) (lf 918833285130780683) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 9150611973642008690728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094859710474) (lf 1103503968992739416) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407546245323) (lf 1071953475720249392) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 756690501989793816) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 9150422829054728552500) (lf 26941055131661) (lf 26941055131661)) (node (lf 48384216547396) (lf 7453160222693544607756) (lf 48384216547396) (lf 48384216547396)) (lf 679987)) (node (node (lf 18143619768329) (lf 1035940071326973976) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 9150639002936354357302) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570708) (lf 6493947550754970746902) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326217)) (node (node (lf 14966841503) (lf 8412670146501176623132) (lf 14966841503) (lf 14966841503)) (node (lf 401441) (lf 8634085150467459645526) (lf 401441) (lf 401441)) (node (lf 15369789603) (lf 7453232291282698944544) (lf 15369789603) (lf 15369789603)) (lf 3178857))) (node (node (node (lf 221195) (lf 1035927978913873974) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 8264961094718503436332) (lf 1384489) (lf 1384489)) (node (lf 43985633099844) (lf 5903651732698609958920) (lf 43985633099844) (lf 43985633099844)) (node (lf 16175177933) (lf 1071961172301643838) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 918826688060915736) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 8486466143189543338036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 7969714092754625363980) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 10671595675) (lf 1026943867054456856) (lf 10671595675) (lf 10671595675)) (node (lf 135252682399910) (lf 8855464078357723643962) (lf 135252682399910) (lf 135252682399910)) (node (lf 1810637) (lf 765694407004733462) (lf 1810637) (lf 1810637)) (lf 3293463)) (node (node (lf 123156108116112) (lf 8634112140179386712092) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 8855473106447699329120) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 8781505950983259668512) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85770966892568))))) (node (node (node (node (node (lf 286725) (lf 116557292929048) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 6715389554328785485864) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8855473108646722584676) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616135) (lf 891800694129475616) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 1026932871938015243) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 7896125292435443646508) (lf 3288670247) (lf 3288670247)) (node (lf 1062970472097464516) (lf 6493974564656153624584) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 108858631127110) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403111059) (lf 1035920280117379096) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8486511179185817124916) (lf 4228259887) (lf 4228259887)) (node (lf 4353854988144777773078) (lf 7231889365801174908940) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 7986798679)) (node (node (lf 10671579283) (lf 1035953265466703896) (lf 10671579283) (lf 10671579283)) (node (lf 3691421721) (lf 9150666026733141884986) (lf 3691421721) (lf 3691421721)) (node (lf 14832804045) (lf 792716004769005590) (lf 14832804045) (lf 14832804045)) (lf 3277083))) (node (node (node (lf 1597575) (lf 1026906486007955484) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 7896026211044618059816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664488512300269574) (lf 1103464381473275916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365720846502) (lf 7305766428382346068006) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828892453732493) (lf 1053959969609433174) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 92919941079177) (lf 9150548925446248644652) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 792708308187611144) (lf 7449862223) (lf 7449862223)) (lf 1080995317913796814)) (node (node (lf 117108525670533) (lf 954862082686615576) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 8264979114614571089974) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 7453376395475658784780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140754200461528)) (node (node (lf 121506572230805) (lf 8486276978811053899804) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576050203) (lf 8634112166567665778764) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 1071939182068891670) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 918828887084204043) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 8412679160297501147176) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253833) (lf 1103469879702585366) (lf 14564253833) (lf 14564253833)) (node (lf 13282160193960349040680) (lf 7969885249331675054128) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1695889) (lf 1053968765702455398) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 8264961099116549947444) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704933443) (lf 7010429357724455305228) (lf 5704933443) (lf 5704933443)) (lf 140753663541484)) (node (node (lf 84023517546408279781031942) (lf 1080963973643681816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 797232803100295312) (lf 9150548930943806783542) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691900407449987498008) (lf 7010483405318030360596) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17248952545)) (node (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 8486529211176512684116) (lf 105015911309487) (lf 105015911309487)) (node (lf 9445746397716005191840) (lf 7305676349792728727578) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195211))) (node (node (node (lf 1122313) (lf 1008905279020367883) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 6715425585324827770924) (lf 127004935774371) (lf 127004935774371)) (node (lf 129206375243971) (lf 630578719991365640) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 7969885257028256448574) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 963856087935844376) (lf 3288604689) (lf 3288604689)) (node (lf 26391299260428) (lf 8633995059783214399540) (lf 26391299260428) (lf 26391299260428)) (node (lf 119311307530389) (lf 7010456379322219577356) (lf 119311307530389) (lf 119311307530389)) (lf 2023651)) (node (node (lf 5972893719) (lf 1026937269984591896) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 8486457139288823463994) (lf 1499191) (lf 1499191)) (node (lf 14967005387) (lf 6125039690877872898070) (lf 14967005387) (lf 14967005387)) (lf 3326221)) (node (node (lf 53328528777241) (lf 8412679153700431380508) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 9150611998930776129622) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 7231916398394055458848) (lf 15772442787) (lf 15772442787)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 126452897726488) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 9150359772062875484200) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 9150666049822886068324) (lf 15369609413) (lf 15369609413)) (node (lf 56631493189671) (lf 972865486348484640) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 86321394720901) (lf 1008922873824018516) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046766631) (lf 8633995055385167888428) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 8191075019440519381000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 1071975465952673872) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 810742494416699416) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 8486529193584326639668) (lf 7449468971) (lf 7449468971)) (node (lf 135804653084887) (lf 8191120057635816423436) (lf 135804653084887) (lf 135804653084887)) (lf 16577781975)) (node (node (lf 1286173) (lf 1053968763756265496) (lf 1286173) (lf 1286173)) (node (lf 991287) (lf 9150539935839179931724) (lf 991287) (lf 991287)) (node (lf 6510338135) (lf 8191210135125922136086) (lf 6510338135) (lf 6510338135)) (lf 3178789))) (node (node (node (lf 873787397950718084) (lf 1053928081825431563) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 8633895973994342301736) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 1103486371706159116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 7305766430581369323562) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 1026943867054456843) (lf 385041) (lf 385041)) (node (lf 792726454291169416) (lf 8855446056262632734764) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 882780299124572168) (lf 14966972615) (lf 14966972615)) (lf 1080995317645164718)) (node (node (lf 954848892909928580) (lf 1035926877187244056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62125695672361) (lf 7822338321638029361206) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 8191264172823892541452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007277)) (node (node (lf 990879889489084556) (lf 6862999529118679597084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820228122) (lf 9150666036628746534988) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332689952801) (lf 6493974574551758274586) (lf 53332689952801) (lf 53332689952801)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 1035922479140667399) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 9150548923247225389096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13289160840) (lf 134700912476192) (lf 13289160840) (lf 13289160840)) (node (lf 1925227) (lf 909823888732012592) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 8855256909476329340980) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 666609716033650700) (lf 14295916739) (lf 14295916739)) (lf 140753663541424)) (node (node (lf 819742003734659206) (lf 1026922976333217816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961229026295952) (lf 9150593966940080570422) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272279) (lf 720657311219318804) (lf 15101272279) (lf 15101272279)) (lf 3293443)) (node (node (lf 12819112095) (lf 8412553052910864777244) (lf 12819112095) (lf 12819112095)) (node (lf 105015844192414) (lf 8634112170965712289876) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859683) (lf 7969849208440028119066) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 9740061028098481635332) (lf 1053941275965161483) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875298467) (lf 8412526040109193527340) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772246211) (lf 5682272789415183171592) (lf 15772246211) (lf 15772246211)) (node (lf 1062978719843958954) (lf 7969903271426765963326) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715085) (lf 1053928081825431576) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 8412670159695316156468) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 8781343810401557757964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2040053)) (node (node (lf 2214797321) (lf 1117009263874179096) (lf 2214797321) (lf 2214797321)) (node (lf 34638307581975) (lf 8634040099078023069754) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556353738) (lf 720658409120333846) (lf 122060556353738) (lf 122060556353738)) (lf 3260687)) (node (node (lf 123705863954589) (lf 8486511165991677591580) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 9150639020528540401750) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442500) (lf 7969786161343779700768) (lf 57181383442500) (lf 57181383442500)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 136348502523928) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 8264952085320225423400) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543813) (lf 1103458883646619656) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 8781623044573571514400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 1035944469373550603) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751766537) (lf 8265096202707324796972) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 963864884028997656) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 8634112153373526245428) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415255) (lf 792710505600253964) (lf 135804250415255) (lf 135804250415255)) (lf 2039929)) (node (node (lf 18143888187405) (lf 1117021358502264856) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606745) (lf 8855401037858544992332) (lf 8120606745) (lf 8120606745)) (node (lf 12913153249393488019486) (lf 882787995705966614) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 810740300963545128) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 8855355982071061905448) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430101703) (lf 1103464382010146836) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642343) (lf 909820588586516522) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647179) (lf 1080987064931844192) (lf 647179) (lf 647179)) (node (lf 1400875) (lf 8855464070661142249516) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 972852293282758664) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913457)) (node (node (lf 954862087519248516) (lf 837769590141796376) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91882494582086001678942224) (lf 7896161326730020814902) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603545) (lf 76972793921548) (lf 48934106603545) (lf 48934106603545)) (lf 7449862207)) (node (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 12752216218) (lf 8634040113371674230868) (lf 12752216218) (lf 12752216218)) (node (lf 53332220182560) (lf 720660608143589402) (lf 53332220182560) (lf 53332220182560)) (lf 3195205))) (node (node (node (lf 73735) (lf 819754091852234759) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 9150593959243499175976) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 134701315129382) (lf 1663051) (lf 1663051)) (node (lf 60480320978986) (lf 1071953475720052784) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187857) (lf 1117021359509012586) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 8486340042399976734772) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134419) (lf 8781316788803793485836) (lf 14430134419) (lf 14430134419)) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 963882476215304216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 972858889278717972) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 14966579355) (lf 8633995046589074866204) (lf 14966579355) (lf 14966579355)) (node (lf 516145) (lf 9150639019429028773972) (lf 516145) (lf 516145)) (node (lf 15504023779) (lf 7453223284083444187168) (lf 15504023779) (lf 15504023779)) (lf 3342681))) (node (node (node (lf 11342585993) (lf 954863185621057590) (lf 11342585993) (lf 11342585993)) (node (lf 8486322021408760414342) (lf 9150395803058917769260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 7969669054559328321544) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726093) (lf 1071961172301447230) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 810740295393411096) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 9150539922645040398388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 7010483400919983849484) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 1269787) (lf 1053959967663112216) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8634085135074296856634) (lf 135802505322647) (lf 135802505322647)) (node (lf 122059885199514) (lf 8781370837496880168982) (lf 122059885199514) (lf 122059885199514)) (lf 3211543)) (node (node (lf 123156108132508) (lf 8634103132980131954716) (lf 123156108132508) (lf 123156108132508)) (node (lf 14161633475) (lf 8855464099248444571744) (lf 14161633475) (lf 14161633475)) (node (lf 57181383196708) (lf 855771895499833376) (lf 57181383196708) (lf 57181383196708)) (lf 116557292929035)))) (node (node (node (node (lf 1335429) (lf 819740903148535836) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 8855247895680004816936) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 1103486371437723656) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 792723701350400036) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 1117009263874179079) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046832169) (lf 8855392013067104190508) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 7305703361494888349704) (lf 6375989323) (lf 6375989323)) (lf 132507192058063)) (node (node (lf 99516339626131) (lf 1116987273641295896) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 9150639001836842729524) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 7453340366678639755276) (lf 122609976533143) (lf 122609976533143)) (lf 141303956299993)) (node (node (lf 17594132365324) (lf 9150341751067296202780) (lf 17594132365324) (lf 17594132365324)) (node (lf 8120508441) (lf 8486529206778466173004) (lf 8120508441) (lf 8120508441)) (node (lf 123710025162959) (lf 891795196571336726) (lf 123710025162959) (lf 123710025162959)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 810742494416699399) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130181) (lf 8412670153098246389800) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023109831) (lf 1103486372243030036) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 7305793455477668479024) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723245044590002182) (lf 1053967664244621323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 9150638997438796218412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 6051198665889813790732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129789796400)) (node (node (lf 84022336846697872777953286) (lf 1008906378532012056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318390276241) (lf 8634031089679745056822) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769429) (lf 7010438369321756573716) (lf 66526963769429) (lf 66526963769429)) (lf 7382745150)) (node (node (lf 2080595991) (lf 8855247889082935050268) (lf 2080595991) (lf 2080595991)) (node (lf 516155) (lf 8486511196778003169364) (lf 516155) (lf 516155)) (node (lf 123709890961569) (lf 6272631660065350516762) (lf 123709890961569) (lf 123709890961569)) (lf 3227975))) (node (node (node (lf 1122439) (lf 954862086109429812) (lf 1122439) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 8855473075661373751336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 5460866824533992112136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245291) (lf 882809985938522174) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 810733698323546136) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 7822338320538517733428) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216547348) (lf 675616915288408076) (lf 48384216547348) (lf 48384216547348)) (lf 64877763379250)) (node (node (lf 2214797335) (lf 1080976068271767576) (lf 2214797335) (lf 2214797335)) (node (lf 29140413874196) (lf 9150666024534118629430) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967087307) (lf 693636811356061718) (lf 14967087307) (lf 14967087307)) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 8486457122796149047324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4161142816) (lf 9150593984532266614870) (lf 4161142816) (lf 4161142816)) (node (lf 15772475619) (lf 7969741125347505913888) (lf 15772475619) (lf 15772475619)) (lf 3228009))) (node (node (node (lf 352267) (lf 1080963973643681803) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 43985633099788) (lf 6272586614173472079880) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175177901) (lf 891820485338775620) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 954855485616750616) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 8634040095779488186420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470535) (lf 720652913172807692) (lf 52232641470535) (lf 52232641470535)) (lf 8121147447)) (node (node (lf 102814874558611) (lf 1035951066443415576) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252682399894) (lf 9150611983537613340730) (lf 135252682399894) (lf 135252682399894)) (node (lf 1810589) (lf 7231916392896497319958) (lf 1810589) (lf 1810589)) (lf 3326231)) (node (node (lf 1335331) (lf 9150620974244193681436) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9150621011627589025888) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 7305793446681575456800) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 92368036757528))))) (node (node (node (node (node (lf 548869) (lf 117656804573208) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 7527046293573482151976) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 8781541979780278698016) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 1035940071326973963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 8265060173910305767468) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 7010483398720960593928) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 972886378143219782) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1053934678895296536) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 8634085131775761973300) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748167) (lf 7305676342096147333132) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791)) (node (node (lf 12550660251) (lf 1053967664244621336) (lf 12550660251) (lf 12550660251)) (node (lf 8120623157) (lf 8412670172889455689804) (lf 8120623157) (lf 8120623157)) (node (lf 14832803997) (lf 8781442895090918227990) (lf 14832803997) (lf 14832803997)) (lf 3326235))) (node (node (node (lf 1335443) (lf 1026906483658555403) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 8264961092519480180776) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736546106338197510) (lf 1103469879031496716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 7453340380972290916390) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828892453707908) (lf 1080981567373705302) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 8412724198492798189612) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198023) (lf 8781442887394336833544) (lf 13893198023) (lf 13893198023)) (lf 1080995317913796782)) (node (node (lf 117110136348821) (lf 963869282075574296) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 8412553067204515938358) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 891789697402585100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105589)) (node (node (lf 88521223348365) (lf 8633850931400998748188) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 8855473095452583051340) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 972859989864153110) (lf 1843297) (lf 1843297)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 8486466136592473571368) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564237449) (lf 134700241387542) (lf 14564237449) (lf 14564237449)) (node (lf 13282196222757368004648) (lf 891809490222497840) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1302663) (lf 1053968763756265483) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 8412535051706494795828) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933395) (lf 7231790286609372577804) (lf 5704933395) (lf 5704933395)) (lf 1153054011731837104)) (node (node (lf 100615985488019) (lf 1116992771199516696) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328744) (lf 8412724203990356328502) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622509781) (lf 720657309608706068) (lf 123709622509781) (lf 123709622509781)) (lf 141303889133792)) (node (node (lf 6375858207) (lf 8633895967397272535068) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 8634103163766457532500) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564941984) (lf 7453250302382673575962) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 1026919680147488820) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 7527082324569524437036) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 7969624018563054534664) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458690250) (lf 891817186803892286) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436088337) (lf 1008892084880637976) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 9150503893848021368884) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237781) (lf 7305604284502109274124) (lf 121510599237781) (lf 121510599237781)) (lf 2023635)) (node (node (lf 18143619751945) (lf 1035944469373550616) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309031) (lf 8634031091878768312378) (lf 4228309031) (lf 4228309031)) (node (lf 14967005339) (lf 6493974572352735019030) (lf 14967005339) (lf 14967005339)) (lf 3162383)) (node (node (lf 6509830173) (lf 8634040082585348653084) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 8634112172065223917654) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 7305703374689027883040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309935)))) (node (node (node (node (lf 548875) (lf 126450682494987) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 6715425583125804515368) (lf 15235113123) (lf 15235113123)) (node (lf 13758931077) (lf 9150639029324633423974) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 87967910199328) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 1026937272333533268) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727112241161) (lf 8855355984270085161004) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097415308) (lf 720650714149552136) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449960551) (lf 1071975465952804952) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801122323) (lf 819749693805658136) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 8634103146174271488052) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 765688909446594572) (lf 122610110881943) (lf 122610110881943)) (lf 16577781943)) (node (node (lf 18143888236565) (lf 1080990361923141656) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 8412679180088710447180) (lf 434217) (lf 434217)) (node (lf 53332690001951) (lf 855766399552307222) (lf 53332690001951) (lf 53332690001951)) (lf 3195173))) (node (node (node (lf 1089541) (lf 1080949681536499740) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 8855256902879259574312) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 1103490769752735756) (lf 13893165251) (lf 13893165251)) (node (lf 62129454243941) (lf 7969849217236121141290) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 1035951066443415563) (lf 647185) (lf 647185)) (node (lf 92919873962120) (lf 9150593961442522431532) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040714439) (lf 8781541966586139164680) (lf 16040714439) (lf 16040714439)) (lf 1076488969238724782)) (node (node (lf 954862087519248530) (lf 1053941275965161496) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288702993) (lf 8412634131997808754742) (lf 3288702993) (lf 3288702993)) (node (lf 1777753) (lf 909804097522712588) (lf 1777753) (lf 1777753)) (lf 2007261)) (node (node (lf 990878240020267148) (lf 7527082315773431414812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 32438948806682) (lf 8265105231896812109908) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287299617) (lf 7010483408616565243930) (lf 53332287299617) (lf 53332287299617)) (lf 3326257))) (node (node (node (lf 13221798021) (lf 1035922479140667403) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8412724196293774934056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760544960648) (lf 1103500666699710496) (lf 118760544960648) (lf 118760544960648)) (node (lf 61030076604459) (lf 8781560002974881234992) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 1117019159478976523) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 9150404814656219037748) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916691) (lf 7969660049559096819724) (lf 14295916691) (lf 14295916691)) (lf 140753663525040)) (node (node (lf 963857191810515078) (lf 1035930175722176536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961228892078224) (lf 8486529194683838267446) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 136904298930391) (lf 8781370836397368541204) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)) (node (node (lf 14966595743) (lf 8633913981795782049820) (lf 14966595743) (lf 14966595743)) (node (lf 105015844126878) (lf 8855473099850629562452) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913040483) (lf 891797395594592282) (lf 6913040483) (lf 6913040483)) (lf 3293521))) (node (node (node (lf 9740061028098951421958) (lf 1080962875676033076) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 8486313016404165951532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576194228418) (lf 5903633718300100444168) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1071985919098699946) (lf 909831585313407038) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 1080949679992307736) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 8486457135990288580660) (lf 130303739125925) (lf 130303739125925)) (node (lf 9002984002601856041108) (lf 6051252709085342334988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007269)) (node (node (lf 48930482233353) (lf 1008923970718318616) (lf 48930482233353) (lf 48930482233353)) (node (lf 65424633159703) (lf 8855401027962940342330) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060556353690) (lf 7969714098252183502870) (lf 122060556353690) (lf 122060556353690)) (lf 3293455)) (node (node (lf 123705863938193) (lf 8634085118581622439964) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 9150666042126304673878) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442468) (lf 792721502327144480) (lf 57181383442468) (lf 57181383442468)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495104523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 8412526037910170271784) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 1103463281693196296) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 1071944679627227168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 1053958870097805396) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046766629) (lf 8412670155297269645356) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 747672311913824264) (lf 6376005711) (lf 6376005711)) (lf 132507192090855)) (node (node (lf 46731190509573) (lf 1008900880973791256) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702695) (lf 8855473082258443518004) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 7969786150348663422988) (lf 122609976631495) (lf 122609976631495)) (lf 8121147497)) (node (node (lf 17594132414484) (lf 1117024657037197336) (lf 17594132414484) (lf 17594132414484)) (node (lf 335897) (lf 9150548943038434689100) (lf 335897) (lf 335897)) (node (lf 15101321431) (lf 882787997316579350) (lf 15101321431) (lf 15101321431)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 1026913080728420363) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 9150503887250951602216) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 1103469879568367636) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243881) (lf 8191264189316566958122) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 9150611975841031946284) (lf 58827026571307) (lf 58827026571307)) (node (lf 53331750395921) (lf 5534689831825006821388) (lf 53331750395921) (lf 53331750395921)) (lf 62129856716849)) (node (node (lf 1237015) (lf 918834384642424856) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 8265096208204882935862) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 972854492306014220) (lf 66526963769431) (lf 66526963769431)) (lf 7919747166)) (node (node (lf 2214846487) (lf 8412526031313100505116) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 8855401042256591503444) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025212121) (lf 7969714100451206758426) (lf 123710025212121) (lf 123710025212121)) (lf 3227973))) (node (node (node (lf 188423) (lf 819754091852234763) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 8486529186987256873000) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175202411205714526218) (lf 134702925742142) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 60480320782378) (lf 972874283515314224) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1140957193) (lf 1117021358502264843) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 8633913994989921583156) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 6493929530858903093260) (lf 1728707) (lf 1728707)) (lf 811091)) (node (node (lf 13745439023113) (lf 1008918473160097816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 8634112154473037873206) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 8191327227616722354196) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 12819095703) (lf 8855355975473992138780) (lf 12819095703) (lf 12819095703)) (node (lf 516129) (lf 9150666041026793046100) (lf 516129) (lf 516129)) (node (lf 15772459235) (lf 6494001599448057430048) (lf 15772459235) (lf 15772459235)) (lf 3277151))) (node (node (node (lf 756683911430455428) (lf 963870384875814966) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707362447494) (lf 6863008545114027376684) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 42336231399437) (lf 8191029983444245594120) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 972881980096708670) (lf 15906726061) (lf 15906726061))) (node (node (lf 792721505079361672) (lf 819747494782369816) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062946280693907620) (lf 8265105214304626065460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 7453205258689818394636) (lf 52232775721031) (lf 52232775721031)) (lf 991351)) (node (node (lf 10404224882845061103626) (lf 1080981565829988376) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135801968320663) (lf 8855446063959214129210) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 7305658333195195957270) (lf 1843421) (lf 1843421)) (lf 3227927)) (node (node (lf 1008894837821505680) (lf 8855464061865049227292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 7969849211738563002400) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 125353386082315)))) (node (node (node (node (lf 1597573) (lf 837755296490422283) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 9150395800859894513704) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 1103490769484300296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 7453340379872779288612) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907479523460) (lf 1117009264881107028) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128457) (lf 9150539918246993887276) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 7453277314084833198088) (lf 7449731147) (lf 7449731147)) (lf 132507192058031)) (node (node (lf 117108525670547) (lf 819754091852234776) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 9150666023434607001652) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 855760900383555596) (lf 135804653068439) (lf 135804653068439)) (lf 1153058410315284696)) (node (node (lf 88521223397525) (lf 6641602571436743295004) (lf 88521223397525) (lf 88521223397525)) (node (lf 11511308763640348606488) (lf 8634103159368411021388) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 123710025162911) (lf 8781541974282720559126) (lf 123710025162911) (lf 123710025162911)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 810742499986800684) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 8486457129393218813992) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 134700107169812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 882802289357127728) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187975) (lf 1080989263955099748) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 9150666019036560490540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 6124985642184786214924) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129789599792)) (node (node (lf 84023517438318590189256710) (lf 1026920777309929496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 8855392018564662329398) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287332377) (lf 7010456383720266088468) (lf 53332287332377) (lf 53332287332377)) (lf 64878568783934)) (node (node (lf 4228112411) (lf 9150395794262824747036) (lf 4228112411) (lf 4228112411)) (node (lf 516151) (lf 8634085149367948017748) (lf 516151) (lf 516151)) (node (lf 141302345441441) (lf 7453223280784909303834) (lf 141302345441441) (lf 141302345441441)) (lf 3260743))) (node (node (node (lf 1237127) (lf 954862082686615563) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 9150620980841263448104) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 6272523563778688778248) (lf 13893214411) (lf 13893214411)) (node (lf 131407411962059) (lf 7969876249829001691198) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 819740897712504856) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309604) (lf 8265060178308352278580) (lf 26391299309604) (lf 26391299309604)) (node (lf 396363501956268052) (lf 675616916899020812) (lf 396363501956268052) (lf 396363501956268052)) (lf 2023669)) (node (node (lf 48930482233367) (lf 1117004865827602456) (lf 48930482233367) (lf 48930482233367)) (node (lf 16376045732) (lf 8412634134196832010298) (lf 16376045732) (lf 16376045732)) (node (lf 14967087259) (lf 7969687076654419230742) (lf 14967087259) (lf 14967087259)) (lf 3195149)) (node (node (lf 1318945) (lf 8634031075386093895708) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8486529212276024311894) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 747685506053357600) (lf 15504007363) (lf 15504007363)) (lf 3309929))) (node (node (node (lf 614411) (lf 1116992772206690358) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 8633895976193365557292) (lf 2751782949) (lf 2751782949)) (node (lf 42336164282380) (lf 7969687068957837836296) (lf 42336164282380) (lf 42336164282380)) (node (lf 15906676941) (lf 8781560013969997512772) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 963862685005709336) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8855401024664405458996) (lf 1433647) (lf 1433647)) (node (lf 65427317907527) (lf 6272631652368769122316) (lf 65427317907527) (lf 65427317907527)) (lf 974951)) (node (node (lf 10537361555) (lf 1053965465221333016) (lf 10537361555) (lf 10537361555)) (node (lf 135252212498582) (lf 8855473085556978401338) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305045) (lf 7305703369191469744150) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 2617548835) (lf 8855491083462813499420) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 8855491120846208843872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820014244) (lf 882793493264105504) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 92361661284363))))))
set_option maxRecDepth 524288 in
private def p37113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55602f815482a3017c0a8414f80be053a2fbc6ef0bed17fe37785fe8bf71bbc2fd45fd8dde17f2279c6f109e513be37884ee89d71bc427544f18de213c21b1c6f306c51c8637687209fc31c1c779435f8de60d7a749c0611d253f7e0e5879980be1e627eec5e300593f6e02f81cb02991c7e2a887090e3d376e1ec8dda9fb31a0c242406f81c201ba21fc063087d3e2e1438f8a9faf13442b94f8b81c23e2a7eac36b0f351f1e3d987c6974f01045d3477f8fda1dfa7e9c029083d3f460e580d29f9f08141254fcd887214a27e4c31706991da63b482be8edb0c8435740bd8eda02f25d0c47517412ca61de8b288ebb1d7404449c1877e27023bbc4af01a51dae07980d28ecf015405e80550ece1dac3f687eb0ea61ddc0338fc902793f2e35b84ba9f9309ec1b282709f8f01f47ab4fc58f721d4a7e1c05500fe1d3c7a54fc1880211327cfc3e51f3d3cd679a80bc9e1f0c2478747c58fde1f127dfc31501a53ef602a80bd0ece1fb43a9806b000a3e327ddc34101a53ee602480a09e6f02f479b813e9f6f0dc41e94fb580c20c5c0694fad837e01ec7d64fb3808e029a7d8c5a709793ebe1b6879a9f5b03f41b68f569f570d941e94f9781c2126c7cb4f4b892601547a54fa980aa109a7d3c0bd0ece1fb43e484ba9f4b0c8416a406980aa001c03447718ee202f27d1c049013d3e8602a815b027d3e7e327845c9f3b0fa42264f9b8b5a14aa7ccc7550f993e5e14f874b80aa1d2a7cac76701793e4e02a806e9f2302f43b387ed0ea601aa7c7c4fd0db93e36128825a9f1705843cd4f89877a2882591c3bf16453c2e785806e9f0f056c06f828706061e6a7c2c6010d5d3e0e02a80689f03015401a80689e8716b425e4f1b8d620d323cdc0551e861f643cd82590022001478d4f4380aa1d643bd8f429e6b3cd412f47a58fb21e927bfc31b0d5d3df602f81d90a1e053a3dbc7eb0f6d1f0e3d987c28ebb1d7405e452b817a12f429587669ef30c6c36240d780aa035c7bc4f7b81820d127bcc08700d21d543b042bb874a0aea782c0611e093dde03e82ba9eeb0c5c1a24f738a5e17127b8c7d10f661d923b1c7a50fb21d8a7b7c3bd16e93d5607782f11ea93db6105831d05a91d363a68111022a277a3a6c969023223b200bc7a5002e1f643a64f6b862e09c279fc0c1018e3cfa7b4c4390a593c1618b8f049ecf3cec3d1476f8ede02f27b2c39317053d8e3808f618b1a1cea7afc1d307a53d7619383ce9eb70d541e183aa834f03b40d3407781e201da3a8c0eb0ea13c260608f088f431b3c3554769817a1da43d0479f8fda1e7a7acc2030c1e09823cbc7eb0f2d1d563f587549eaf015c05e8f3702891ea63d087a906691d7e3f7875e9e1b3c3419a4f55808e027a7a9c22705553d363f787a09e6b3cd43cb4f3180b23d323aec7670fda1d723c9c04901451d4601e809e8e9f1f0c05e87510ee11d263c9879b0e921d3c3a987c11e611ef63b580bc8e9702f43b3876b0e921d2c3a987bd1e633cc40354f518fd61ef27a7c79b0fb21f027a6c20304b53d2e1f2842696ff0ae45bf4f4987ca14042164f4782c23caa7a2c05701c20a6c0b080bd0ece1dac3a4874b0ea61ddc7a1c067000604f23d4c7ef0f513d060e683ce9e7f00fc03b4f3d9e6e02f2799cf3301793cee3f587769e731a2c4844f378eee3cd63f5876a9e671db4761813c8f5b1d3c3d64f31800e109a797c68f14dd069e0d38f088ee71fb43b94f2d80ae00cc06f815b1e57019c785c0bd1e161d4a3c2c7e50f093ca60e983ce9e4f0c7c1e74f179e2e1e4a792c1bd02793c8e3f687929e43017403b47818fde1e02780c0c11e013c7e17e820705a91ee63f687b89e3b02f43c087698fde1da23ccc0ff02991de63bc87e50f313c6e09e80671e331dcc78bc7ed0ea53c563a7879a9e2717443294f1186460dfa128c79b017a1d3c3b74249849200741284f0f84060962786c0bd0f4e3c2e3f687669e13011404f4f0780c20c8c782c20504e13c0e0308323040a09ca780c0c3079d3bfe37b8738879b103424243cb879a03341e54efd8de2102c2c284ea9df708343754ef983ca16ca77bc6f70e750d8637983609dcf076c77383ce8e471bb42a887229deb1c2c7784ef38dda1d0438f4ef18dda1c8a777cebf00593bb6380873a9dd7011c1254ee98e061cea773c0d10b493b9637687070e413b8e07a83449dc31bb438f4edf8b0606b276ec0270052179a76dc589012607bc0d64ed9841e0c841674ed78276141276ac31f05993b4e18e82ce9da319d42bd846709093b3e37785f70e6213aa766c3b50772081c18f82ce9d97147428b810a974f017407982a900ed2e865d08ba70c5e18ec5d44ba7975a18c45d34ba197462e8431a8b9c8e4b1d0c3924ec9866a3b1e3c987ed0f4d07ce06280cf03e53b163df8ec38fca1de2760c0cb00593afe10486ea9d7b1b14367831b1d7712c40694eb98e0e1c8a75bc3eb07da1baa75ac0ff02593ace2c0848e83f702fc06381f683eb07ec06081f49d6315643924eaf8dda1c92756c0f506953aae3dc852b8fda1f22292c52b0dce1492754c6f3047617fa753c245046200b2752c5890e65197632e8ea386420b42750c20b05993a7e37186831d3b16043994e9b8dc6048c1b04e998c3e3a4a74bc103021206aa74ac4cd099e00b2749c20b063a09e2748c33105bd) (ReplayFast.packedGroup 6 0x155444a8113101d41ee427908e91970fec26d48c789d6220e37485f6909f41ec465807900fa426c85b884f1105221e2658efc909f060487988cf0afa1bb442787330e8622bc83d88cb110e01ec03f807900fa231c67182c7217d43fe18f83d0909f41ec465807f00fa213c33b90bea10f16642375081899613aa427c84f20f64284465507b8afa43fa45dc54b21e9221e2be90f3119e1bb4443907b1195221e2be90f3119e1bb403d807d110e1ccc84081af03020eb44414887917622bc8429087110d22ee03f807d217e43cc467807f00f219cc33a88bb110e11fc1fe889521b3156487a5081a1e6233c3a188af2142213c04e9080918f15f403f807d0346436446390ff217a232a87fd0f3119e1bb483dc74120f61cca86cd0f3119e1bb486c874121fb19c439950d980f601fc03e90d908ce19d42b985711b8e1ba4333832109621ab2840c07f00f2420444350fb8e821cca87cc6790d9d43de3848ee0a1eb15e426584eca1e70e6c40750f188ce4142877c3fd08fd43b62c68f6321d70f5c2d950e9881613c2873c1810771439626584f0a1c7027424750e184820d8a86fc57b013a06040d750dd8e2214b286dc71106f9436644390851195435e26484eea1ab03d42e081cf1d79434e3a28732a1a31d142e550cf899213b2866c58b1ded432e2a984eaa193105c2fe50c784820d7a862c2c70771430e2c5856ea18314bc2e050bf918e42f63458656a177175c33350b983020ed285bc07b00fa0eb61de83aca16b15ec233856ca16715f485750b189821372857c1810add3b3e2088ecea15b176c01650ab8f6a1f2a854c12509e1429e2ed85d9005942961fd848ea147132c2b650a180f201f484c4fbb86723eea84fc6df0e653dce0ef8f72a13b07bc0f680d2a137213c84cc33105c1425e08c819aa12b08ec1af50938c761c6a848c6ef0e65423e83f8828a11b0b1c1d9435386a60eba845c5571de5422610382cea10f19d433f88c7210622ea842c07f00f24202841c07f00fa41e2840c4b508f941fe03d807920fb079c0cc507b80fe01f433c86711176231c83cc5d10cb13d7e18f83b11ebd41de02c87c11ea23c543de800d04b541d603f849f0fc941ce00d8246a0e315ec2b9506f87ca41b6213906b9f8a01aa3f7c0570a021fbc7628144a0d300d4070829f00d5419e2ee866681b7036c23b80390eb9419601a842720c73f147c150619a62183c692505f807a028282ec1051fb516862d084d10ad9416e0e8810503154166341848ca0af1acc30286948b930da409e45c38b921cac2e150558dd63afc01685d9049d414e0e1836d0279414626885770b2e15b2827c0dd007211e4044504d8e321922825c18b021215b23d4c2d904021ea27a7cf4f1e1d3eb61848203074a0db47d65049839607e2823c54d0b81411627c81449fbb17947ee50438052040c21f90418c2a186c375503f8bce1baa81ec3f307e21baa81dc7c308491da603e830b074a1da278bcf1704b53e7e7cf825aa0730a2c7875037806601b27d6cfad057d40d67a7825ca06712b421f503180be075c069502f83b20532816c6750cd940ae2eb85f6a0530d9c7874fd180be3f42813c5850e6540961b0824c9d77076c75d502386be04d2810c54909923bf280fc3e10849407634c80d2a037096c80cc015084d405e2589002a02b0dd437550138606181c35a86949d770c9c75d4f4f9e9e10aa808c36b1e4a1de412f500f8ce219b2806c36b1e49402e1a983a8a013182c69750079d7e092a764c3030c0e1ad4764825aa00b14040a25003864e1ab2800c11d045200b23b1c3e7087d021e3b180869fff13d4300843e9ffb3afc1274fad9f5a1e8a7fdc60b1ff30f84213479983ae1e627fbc3270eed1ea618087a905793fd63cb87cc9fe719d43994ff1804e0d841274fef8ee63c927f6c3a107913fae33b82f89fd33c640334fe780ce3c647924fe5864e0f423c8c7411d5d088611087910f453f0e078803f1e413eb63cb8f0e9f53056c7924fa1829e1c441bd4f9f9e9e109a7cbc75500d501be02a806e8ecf01843b3475d80f21d727c6c0591f193cd602c8f349f2b01fc7cb4f8789363f0a3a4c05b0e913cb60db8f2c857701f415d4f43892e3d0a7acc07f1f3d3d261878fac9d63016c7ac47ef893a3d2206bc07901ad1fb60db8fa08fd706dc7c347e9892a3ea23f3c6ed1d6101ae02a806a80cf0154033406d80aa01b212cc05904b1022603c8088811701e404542bd80fa0af20bbc07b02ed10a602d8428884f016c213408780f2021a22cc07f08b1109602d8424885b016c216442b80b610aa12ec05904b9098602c826084b7016412d425f80b2097a0a2c057028904fe02b813e8283015c0a0414380ae050a09ec0570279115e03f845688b701fc22d42bf80fa0afa22ec07f08b91c7e376871e8fbb1fac3ee47b18fd61ec23c8c7eb0f211f963f68f948fc71fb43f147b38f661fa23f0c7b30fc11f563d987d48fa31ecc3e847d98fb21f9a3efc7d90fbd1f5e3f287d68fa71f943e9478b8fca1e2a3dac7ef0f691e3e3f7878e9e1f01647874f2581fa015c7924fe381d600f47904f6b80c23daa03bc05d00ed1c9637687249d731bb475c45f98dde17e274cc0611d3109c6030827084f3018413c427580c209d2139c06104e509de030827689db1bc4276414d80be05320a9c05f02a5)) (q (ReplayFast.packedGroup 6 0xe4c490515787fa449a0c7c18f22ae36da8fdc57f09d947e64c4895d07fa25aa8fbd0b70bde17445d251f581de0bc41a551f38e1e175431151f187720b9c76651ef97a20ff45d451ed8b5e12f28f5c1ff061e096282fc0eb20bd47a601f8eb4a3cf081c12551e5899615ba8f1c1d5026947863758eb723bf178401651dd8a7a1c6a22bc3e308e6115a8edc663227d3b4e1058ed2a3b30c3c1b38f34a3af4524375866505a90ffe01d85eb07fd475633a85e308ca199a8e9c3450cfa0d328e8c0f503e207e41a2834d239f160c8e6c7451dad472e0eb83d08d4f081413c46a58d4a034435351c9858e0bda8e3c30501d21ae429551c38a6a14e429d8bc2a35b183c8d64cb183fe32c2681c3651ebd33ae03c807f1a05063e0ca818f19d547060e291ab8a0204fa891c57b091522a689188a8a28317dc37484f08fd70db43f550e38d1a0efc89c506d84063e32798c3091e613b5e33e8732996309f48d94c65996211dc6324dd78f7e3d4476187bd001604fa6c6c5d50bf135c637486e50a5134ee3798ea4991b173c2f64c89861e3eba315c62b0dca189a641c1b7196d31de3b9813c98d71a0c87148a3877a3bda065c0cb004a201243dc1bd2281056606380bf03f20562402c67b0ce211ba1b7d1c30aa2228c1b7816106de031c05f88a303f2470c297806300ba21ec0b38557089a20141fd8dd709bf130c26f487b8196031c02f887a91430054002906c90f716946b8436f818e032c02f805d06de169463b436f818e02fc45181f9238614bc031806100ba31ac1b2813b1142375c2ab8d3b191e320c6448d8d0c160db41b7887b2382321a635c0c7017e07e4065805d18d616946464c6b914646f48d548a3a37a031c06483d12386032c030805f0aa216946358802912719e42fb415980be01740ac487b90f6224c45184c31dad471626184daa387018c02e8450a0cb0f8483251c19fca18aa6c6c0cb018e1c242d24d3b818e02fc02e81e903f23232635c3bf1b1931a60b28c6e82b334ec0ac816902ba31a20acc05f1a760174637815918d534ee0b6816b02c234ea8dfc2610ef205128dec06100be1c2c1bf51ab83d221e26ebc1e911413206030805d190246ac6474c8180c201746eb8c83050632026ebc28f053e375a3fdc85d0ff546ee2be8732900b20140f4888ca373018402f837e8f1f1754314422583fe1eec3e0878f1e2a1f7c112825d070e191a8dbc2a7236b3c8400e827080d31d5c3df8069084946ce1818f8c9fab05847ea47498e92096a8d8c3b505a946be0ff91ad8622096a7cbcf970f9946ae6f782871bbd46a6478839311b9469e35085dd0c453ede1918fb6a34b031406186aea34706f407e8144a343134c8cfc3f70dd5467618482608d931b2439486cca337041c28c8154a333070c0a24a1f872e0e4450f5197873625128cac4ab0cbe464e1fb846ea32342748bf518fa31e4644474811513b54646088811912c9463e49589b702262bb23fdc7fb100a0464400485d90ba206408a882090bb044c088885ca31b017c069518b928218c449f5189810a06728c3c4c9230b1c4437551838aae3bf28c0c5d10bd945fe2c185c6a2fb073488d517b8dee1c6a8bcc731035a06ac02280a2891b119c24651778baa17da8bac7110a4545ce34491718ba6194a8b7c405082a00b27e9c01b1fa545b6018875ca2d73c5c0355169822641ba715c3550786453266cce2b19ba11cc66c4e2b88ea11dc6ca4d8d9b1a0dac7155167896a16c28b2c32905c943de2ac8ee08a9f153c87b5163878638ca8b0c6d706c60434270515f8b12122a8aec6870e713f363868fcca2b715fc2a390cea2b317442f7506f898614d426e4dcd899615ca6d7c49b20dd33d615c865499cb33948ac8d45032633d2672cce51b5d34fe6e68df703223482672cd3f032a33928acc18f032233128abc19319f5455618e820b04e5454e78c813ca2a30c5c10282a304e5453e3479138a29b0ae41d4514b8e4e452610786eaa28f1bac10783b8a28b16ec2d251438c1e10aa8a0c0fd1e6d44fe237857b109d44f618781c70f7944ee0e983b1031544e637f8738a26f03d489ac1cd01a544ce07a81cf01a544c618a82e7225f081c1664e238052444474a812c992f325c652828b1c4544b607880411e41325e14e82850536325a895c4310059448e02f9122a253134485751278ba217ca892c47508e6331a831d0630849058e6678163196d448e03185249b3f03b46664d779b3a367c3038d76a0d71254835842a8f53193c3d45121809604c288fc61f04f1447607184931e6d446e18f80d2a23319d4334511781f603f465c4f3780ae3cda88ac04f0059444e10082dd1eed44462ef910f8e1e1baa886c0c501861aaa885c09505f10af6180820105b20af2884c4a30c0a109a883c1d1020a055279ec1b71e7a050a882c31f0791440e1d88ed4a2031954879c3bb056a0eca179c2f3069f03bc0514347869e030c1a34e3385721a2c71950bf8b1202740d84d7986d235e285bc5cf0bdd426e261853109b9423e1df8ee8a0f715fc39948cf8afe13aa457c70b112b1d04390484f89a215ba09ac101031504be09a801b025d20a63458738901f43cc467880f0e8641ec457480f909e20a403d80790332077c407907b115e15dc2e5480f80f2213c414807b0336203c83f88ae901f213c41490f3119e) (q (ReplayFast.packedGroup 6 0x197633e807b00f201fc674807d1a121b0432e83210762034c0e48cf69097212c05480b5016601fc03c90090e9107ce42088110c4e211423888d303e6235a444c46f099621261f484f083e7210440888d3011a2114238807900fa19e40f980c510a211bc015801f07d20fbc1278cff034201d422641f38cf2210440882f311a6023442284710e621ca4054800f000201e403e81f318fa222464f84ab094e3444683884919fe326c62f806b0ea61ee48848d0e909301e403e8d0b00f6338c686835b1982067c67885c70b5a212410e88ac993f023403e807900f61cc4420884508e20bcc40888d303e631f467180cb0cf2189c394846f02f600ac00f80d3049e33fc0d0833b00fe01f436686870cad31f603d80791da61e2c06884ab094e0b3c168820f030215bc6708ced19ce1b9c850478b88de00ac1fa90af05a507ce3c58841011a204417988d30cf2222403c807d1a1a21142388d0b18fa007c23781f318be010401f8cff06b6330263ec08d00f201f4685884110220bcc4698679111201ec6718d0d108a11c43948c7d095607cc62f8c9b19fe0d6c66081010255326e12482a90d9907ce054800103e601aa63ec07900fa01ec67186790e6211bc2b5802b00520fa41278d0519fe343c09585eb198213c48c7488980f201f413d884b049233fa0f9c0a9016a01e403e875b0fa212f47a185a703e633c241bc01d003e20ce16780d108dd1e2e420881111a63b4c313884508e220cc068832108de0fbc3c548339da6211423882cf005611bc25584a70f1701fc03e862b242e203a0d0c84b106d059e3078748811b210440882f30c4e21142388c9f1112235c0b387310e5203b42e380eb01de030c3138889108a11c403f807d0cf20684046878b1c6e38d46f085ad210622b23c5c0c31da60b3c168820710650686054800100fe01f4053801d008e0b3c71b8e19193638d46f0884b1f2e3d0a0b3c6271112211423888d7108a19e423880a3008a011c01e80a5031a02a400080b100f601fc03c807d18fa38dc6e38e19193635440d0884b1bc2059c03387570f1607ac2d6847c98fb11c40518047007a00740528ed3059e0c7c18a8d23109631f2691c07b00fe36fc70d8e1f03420f646ea4d13830215c264fc841102221142388c9f018a03ac23783e907de113264fc84508e2234c3c980a3003e00f423784a70899212e10d82171095234e444862780f201f431348bd91162214053488b808a4392428c0c3018a0b3c015846e85e72044420807900fa0bcc313c8d310a219e490988bc85e72104408807900fa0bcc3138c9f04260b8c4454c9f80fa01fc70c80791a12211444484711a26029c0228c9e9a2701fc03e807b1b8e01e468481a3193f0d6c6a8462785e6210440890850cf2222403f80791da6189c06182cf05a200741038833068603bc6978ceb1a020a0c41b48338cf201ec03f8079106633ac6748d011a260ec413e8cf7106e324607882ac906719e4422847100f601fc07580a719220ec44194627908220444448ed305e6421433c800d016601fc03c8c9f19d6189c6898dc30492081c13d824f059e34bc020804f0642318c6918d3120d2181c78b462780f601e403f8ce903aa3b4c67586c1062a34bc69882cf0c0e008c107880f1f7e12b43134dc380f201fc680807b19d2075467586791a2609f441b82ad00ba1b246e0c4b11b7b0c840694cf780fe01e468e8d1307b233da64fced30cf22114238807b00fe0294051801d007a011c167831f062a20cc648cdc11b7e324463ec2ad106d20ce03f807900fa068463e8c91055a20cc1718837906e08744194c91993e32441438e1a993f09f41408c9e98fb389c6ed8e2085e7210440890850cf2211444484710152003c00080b500f601fc03c807d095211bc015801f07de15a4127921519c636f46e280a305e603ac6e18c7d052201ac3a987b9084e485e2e98658a42b0b4c907c2cf063e0ed2850c60f0c5a203a842c845111211c446bc8530d0a01fc03c807d05c611fc32c821307f617342fd488b9112214c33c908310952226340867d10bf420c460485191a619f442848119082217c422807f00f2235c33b888b210a11fc44483fb07fa2044907889891af217c422807f00f2428446b908508fe22241fd83fd242e211a408c85f0ab2204246bc88b109619cc428481191ae0e54408488b8d0219dc45e488980f201f445986770ce6212490988ac910b06048f2485f80fe01f485e484580f201f442f86810cf219fc44590991089217e42f807900fa2214341867b10964264460485fa42a217c33b86832106222290ac07900fa484e10e82e290bf211433a908310a1216e08a906e90832104434885f10b619d490a485f90be01fc03c847ca42315a4337485f908221a4909887100fe01e4908885b096a219423f83fb07fa485c42f5211a422484c43886b700fe01f433a865710d92106909887124221a04420521b8e021cda420c331108148662a484eaa42f154c9075215a10621b2908d21110e2484e338867910da420c434521180fe01f490890bd10d9484603c807d0cee0b84420520f8996233a906c31704ed482e10282749143228412e52098bae19cc2fc520782b63222902c0e10e91480e78c8f829e0b0a8c782520187c210a23a4c8a10e9147fe0b0806c84ff07fc13f8258a33b080c8ce51fd8736) (ReplayFast.packedGroup 6 0x344c315403180a6207441a803093570e344d54c1583d223725b0c3210d8d26b61a98b84913f452481f48759a860f546a24835803a006c16a80cd0315207606180c105aa009c0c5403185d215ec247840d00611d860808132832b2c7408dc38d159500c622f82e90af6123c029846308e200c2087c53712c1022e1a989ce806f079c0cb40319a5e0fec82d8175056a115416b87330dda1b7c43a80311aaa1b3c18a82d50046009c10580d302660e040d981c902ae207401b889f032a278c1c389c2806334bc82d82d702360c5416a8023004e082c06981330392055c40e8037022a0464087803101161d8479d8b61182a313a08dcd2f20b60b5c17e86cf040e344c16a80c9019a0bfc18e802d026a03e44d6811b022a046441a803101161d8479d8b61182a07dc6274c158882111c60f8c21238230625b0cc5518ae414c6234835985a30c46198c2b184a20d461449ad988230fc61e8c23188630ec61a849701ba071c35b80571f4d21d639982d7135a0c5417e887504262bb48938af0935b1b7c697905b05aa008c013820b01a604cc1c081b3039220740ab8037113e06544d689ab0786315c2d68c58913f31346288c4b188a312406e849700ae0c3c3ae48759a5e416c15a845505fa1b3c1038d1305aa0c74629405385d215ec23182b505ae06241d882c30e66014c016885d881e123a40ecc41187e16b461b4157986230cc2d68c2680a71b7c22a801900be0184099838100c6018402f805d00a61bb423889cb02ae2d8442e881d0232227c1c38874903b018402f805d0062207460e8c1b06da30625b0cc41187e30f461c8c17092e03740e3830f22d9055e6168c15184630bc6188c33184a30a40e3815701c6128407d8501061e3cda4e5c6ef0897219c83c886a85d315ac0ba857b08be118c15a845501020bb4174848101360254697844b1b7e1c9c4118d3120b62d842fe86e523ae0c741c089cb15a23d6c5624b619ab2272e5b09097139536fe0ba82b508aa1ccc37788231a6235646df8b6186a62d826dfc17510460ad46df811913970d4c4e54dbf9a5e370c066813503ee36fa6e1cd2f05aa034c01381c9026636fe61b8c3d07b230ea6accb0320f22c1a698c2c1030e034a411c8631046425c446444b85da020422585ff1a61355e1c989e29a6305d415a84551a6241e483e89da9aab34b46a8c353217a2da2627cc4f0b5216bc6284d31a0fa277a697c31f2276074c01080d29a5b0d4c5b348c995da41e4578444b85da17fc22548a79a9235542d68d56905f20bc46488a702321a3c2c68d589a5724cc1c6891e889702042258175056a1154695909706a6273c83c89cc9a5705d415a84550582061c0698d2b212e41e44124d2ba12e20aa691c39313f134761c98a009a270c84355444b85d202042b58175056a1154225802703120b5419086c91a2641f485e89bc9a2726ec0f381991375316e68886590db217441d78ad298a71ccc36586ed0dbe314a41ac05901d2071c1b684971e65112e174808102ea112c41a87270d92316c01691490e8e1c2438e8707087e1122688c3ad15ad316e83e881895932b1c3188ac8906b1ccc36587a10dbe1bb489d82b508aa20d4016820b0586416c629c38118a6343c1c6917b158e18ec5664c4f989e16b462d4c538a7a343a41ac81910d621bc0f3868b18a5112e17482ed08961e860e481f688970c843d087270d561abc3a08835005a4524386855b089532061cc8a1a906b01740308819055a079c64088349a1f2c7c85e8b1c9a1b14f429f893288971c9c190844b005a4524357861b0891112e02e80630895342e11c90008ed306fc3b44d0981fe3fc2683c0e323d9341625591da80d3038c0344d0185163f5267fc059227933de071906a8fdf07143f74cf18946415a676c4af208533ae1448ec899d30c0c7c54ce381c63e1a670c6772391327e18b91b6993707040bb4a1f8736287a246c57b09193246378918698fb07148224c6b8946450a62fc319226d235e0e791448b93070c2e448d38e8a1b3a460c67b0d9d0aee18582ba915b039c7a1488b89363d6206bc30d1d6100c601880d6910b15fc865485f8afa344a429c5791109115e24984569097162463548478396053a422c1d71f6d210631790b690230c9488f47e783b63f92366c57d22511b063a187e68cbb19cc85d454f8e86153a313c6611db10bce18e8ea083e70284024888a8343068403c807d05c6211a0d0c847043a224205ac67d0ce219ec05480b5018a439c05240b58cfa19c433d80a908de439c00f80a68153214441b80a2811b023433888110ce62304420867710a6087403c807d05c6214a046c811108221142388627011a235c340885e811b023403d807900fe07cc674807d1a120bcc696867d1da633ac05480d105a20ec468e80b50e6a34c205ac07f00f21a742578d2f101e182c69240a9811a07cc17980a900f2023403e807f03e6342433e8ed30cf201ec674884101860b3c1688207076234040d08343192233da054c07f00f234b403c807f1a5602a4692806300f201f403f8d0900f633a4394865d1a621b347df81d30e6a3472054c07900fa01fc684867d1da633ac33c88410152003c05a80b1016610843608d010492081c13d82cf049e0c84020906118c641dc3f446c1884233ac33c867d00fe01e44258c6300ba1974830862b101d)))) (q (q (ReplayFast.packedGroup 6 0x1b340d6856f0206211c37383b5039a014c0168c5f00960bf20acc04f1095014e030888e806315ec15a8455006215bc37186e909b2022c029815906821b0c23182b508aa0ebc44f434195e242f4579415988c60ad422a81590e9a0d043a08bc91056273c468474d856a1b0e45a8b6682b30ad422a83af1191014e018808b0af615bc26c86e90dc6213c231845500a6056436183af0e9922961de8b6e8e9b0ad4399874d0e862292361c57b08c622a441588d1040e17f424086c30e6522a615a845506821d143a0907918421d0445483931ec626b61de8b7c91530e4c5f2415988c60ad422a8159075e22a20acc46306821d1415a8455135a20ac0ac89cf840e17f424086c2935b41e46ac8ad315f2229e1de8f62903b15bc371873280a700c4045857b0ade213c15a8053114e20743a189ac903b15ec018884f0ade022c02982b510390ebe41583af11a126b67b288b5877a402a453c6e30681207640e89ad114e236445a49ad9ede23641de89ce91b3046484d48d185aa0324016481d96da0ef440e48c58ab2170245ad00b139d229e8058b74903b402c5b640539eda1ba4373845f15ae014c5838e9f0e8a207244dc2070bf120766898b1b077a294c3128b1480a70ef402943af840e309a1a0c57b0e65022e2bd856f09b21ba437386e30982213c23182b508aa0b0c1da873301160d043a28743075e226c4e643af8af6118c22a83af103a00b4415874c905f1a2c77f474d872641e485e8c0c875f1d34016809b10560ebc08c89ff13ce280445389f4875f4294270434185860b0422f82b50682344c1a083bb08c611541d7882f1137227c415802d217a226a417cbbf1ec62ed21d7c3410af6118c22a83af114a20ac099802d00c2018c31690bd105e22d2452d0791856229484d8119217a27da452d079217a2f8a1d7c3bb075e00b404d885c86831d0422f84630af60d0481883bb08aa2294016882b118a41e461083931ec62f92462cc1d072622c67b18bec914b0184063888f86fe0f421d7c8b11ec62292045c57b0ade1b8c39983b505861364374884f08c60ad41d7888f0e861154045802d1056232468788a916362bf458788a78dee14cc849488f88c60eec22a808b005a20ac6ac88a900a50ebe2bd856f0dc61ccc1da82c305821364374884f056a1d143a083af08c615ec1a0845f08aa41e40ac801901a60f1c415886f962621ae1c68ac69057106c12185fc82b304cc0ac802c904b103422643af87762c1c029cf6315f900c615a845502ea00c402987450e860ba41d78825217a05d415a8393135920961c982b510550ebe22a82b51a2242f415a8ad085d30ebc161818908be014c3a287430af6118c22a82e9056a1d3440ed0bd072623623a6c39311a90ebe0298745058606242bd845f08c60ad422a808b05d334c4016809510b9022e43590bd10dd014e1748053106a1d842bd8455056a05d422f83af103a34bc68987330dde022c83c88a70e9a04646a8408b81161d3408c8d2c8e9b310461e87351885014e174857b08be118c15a84550e662094689874d058606242bd80528e9b1bbc00c888f0ec21d32412c57b0586062423185c7104a0d0605f8095068200b2412c18703e11d3603086e10dbe018c31686ef0e9a209446888c502321a3462142e982ea15ec15a845505d2424462d4ad1875a2b62529c68d2271272e0e481f0875f20742e381c90316009c01082d51f7e2d82174c57b08be118c15a845503120b0c39989cb00a734c401680950b8e123c07a8c2c806305d422f845505d200c402988ab20b620747b68d2f075e294c1c9838306f22d32529c741183d0ebe22a82b515a22c1c32c86d9075d22ae23182b508aa22ac52988b110c630a485e88b498531d041c988b694a70b0c0c4857b005a106c24748ab858606242bd845f08c60ad422a8c29115634c4016834118560d045f98a5317fd0d061a0848f185b013c17e4a53985a0bf419e848f14a60fec10d863d0be930b611a838f14a530ae83c90bd17e930a615a84551ab130761c98c00915722c483c88aa80a700c42bd80532122307260fc2b5183e0d4c85e8b76984f10342fe4c1d88aa3072612d07918430e4c5fb4c1d856a05d46ac8c1d183f0d4c5ba4c1da0f20d4c5b94c1980ae3cf2018c2e9081e00c260bc1e70b692f2683c8b6387262f2a4e6c39317a922fe0ba8036915341e485e8b1082b30564400489fa0f242f45e4474da0f242f445f444b8a5e14f429888a8881f15ec22a848f081e112c2068175056a2324696907906a62d8a225c40f08be15ec2478463081a112a361c6c30d9244c42fc46c38d860c8478f444b906a1d8440e856b056a11543d08c1f113e112c3a68746914f0d4c4e6474d8e3a1c243858c210e9a229c1c183910a6224ea225c3fb056a1d0460e833f182e41e42258c19143e23a260bc3fb0896306450f88ec913f3db4393914b113e0b5418a8c1d0e8e305c2208eb8984341e48c788a70a7e14c44b84c1f88aa05d415a8c5a983b0bf410382d518370c84364482b86a62e0a225c53d0a7e262c83c8994881f15ec2478463056a06241618c1b0af6123c20682c3031215ec24783fb08c60ad422a840f0ec200b405f87a10896209408c8c1903ce352c2d48d46904b209483c882a98371154206840f005a223e44b9079111d1fee3fd88a6983304642714c178e82) (ReplayFast.packedGroup 6 0x65443684d1111a220483c839318522f52446c86d09a2065416082b50032206c0188455115641e4446852f0a4614948ba86df0e12472c1da81750ac61ccc3a288d907fa11ec4f28a010a7a27ba4f2c119032e16bc60e48d9975614f45cc488d98522232455c86d09a2065416082b50032206c0188455115614bc291852522ea1b7c384870d23960ed42b187330e8a2364605853d17e5236690b8393180d22ae6148dc50cb21b5c26e8119186d21b60ca82b50032206c018845510da220483c89df176a22ac29788d917aa1d342bb8bbf0b1a3bcc847870b16792366297853711222efa455c39317aa1d342bb87f5177d22065e39217178a196432b85cd0d0e30845b1486d832a0b0c160801900621154436874d0aee158c440852f0f2122a6454921717c214c45f948a997e214c45ef4881856a22a483c888113ce20b44ea4881a0f2046444088aa91670cfc36748ab97261fd45cc48a991522f845f987f513e922a615a889913d627942c687011a95226608c8c3890db065415a8019006211544369079111a22645008bab17da04641fe84c309c1226629787f711231d142bb85c0911b41e468e811907262eac440c3fd09c521b60ca80190062115443687450aee430444081191a4522061c98be510e3130c26e486d9b8a0ad461b839317ee23645f24195856a006440d803108aa23240ca874d0aee158461487fa90d326bc41689b28ff71fec58389bb15fa079c432c5310ed91fee83c8b0315f214c43fd482d8986209e1fe84da8ff3195c32c90790d0e17342e98c4b161906560ca872b08aa0ad43f987f90d9d208e3fb87fa903f2c3c31f8a1a8ff741e44db8b0315f21fd60f3876d8b1a16ca0cac7f5076a15ac22a8019056a1fcc3fc87fb0d0e12ac3b6846f0d9e1c9c88886570329206e1f784a708dd1fee22a82b50fe61b243fcc33f190241e445447f58e9a0b0c00c83b10ade213c37184d907ea1ccc23784a70fea3b023fbc53d0a662f6c83c8bd88feb1d142ad87f08fe72c4c83c8b1c8fe311240218450806315f40c0856f07721b8c26c83f505861ccc2378745018a033c760809703f206b200cc03121ce00623b0c4ab0d5d112e1c78a54881f0e0c4e44353878e0eca0fdc3b303a60ee20abc6f70dfe301a064c38f13390066018801908c6117c1dc8189030e014c02e80631049014e7dd808b045e0bda00cc0310af60ee40c3818902ea1d3422f846300a60064064888d177e2eec5e18fbb01160bdc1138213147618fc8ac40c982ae208420781e70102066200cc03108be15ec1dc818700a615ac0ba874d06a6006402f806301921d84207808110460ecc1e890dd03f5103e00c802305f20bec19f824c83f7112c0fd855b0ff50d4e018845f0772061c0ab40538e8a1ccc36f83b300a6017c03080c9111d014e7dd805305d30c9c36541579f76014c1d983270d91022e7dd802d01360be2029cfbb2216034a018c05305d215ec018808b081e01ec15a845506a61fcc3f881568fe71bbc8694353856a0d4a3f8c7f50fe635421a9c07b0fe21fd43f9835311011fd603d8353103d1fce03d8079212d1fc640d907f10c90ba6018840f00f601e415a845505d241e44489097104d103e03d807910da20b484b889885d341e44344157a17a21c2045c15705d2022a0abc2c3006201ec03c84630af6022c0c481570dde1ccc207809b005a1fcc3fa90970fe1103e207808a82af022c0c4857b08be118c1618031056a11543fb802d1a62026c247804f05fa03d40ab8733081f103c455415780f21bb40ab88b3184a35623fbc7f720f21fe270dc1e703c625ea70cc11f0059378632c8ddb8b9a17da424c02d025621226eac3911315371e06783d09b8b0e4c60544198b0a10648544dbf8b0a36fa6e1c8350816212a41ac585099615bc6e188351b7f36fc08090e89b87117c23184cb0302062404a80191b7f1614205812b09e102560c482c30b0a34c401680951aab10642474d4ba362351e1dd873a9a8b0e444ca4d438dda1d0c3994d2f89a600b2696c53f1329344638183bf0e71343e135862a98b710344254c59873624aa62bc39b125d3156386852298a71c242914c5187ee0fa42fb4b61862a2d8244dc20f1135313e387837a989b12ac3624c4b8e1a188a624c3bb2361311e1dd8738988b1ba43728522988710348bb4c41846e17e261fc1190cb2173436b86d906ba138410983fb0bf930f61c68ac4959b0e345664c399872196261dc52f0a66148c57e4c398dae137261bd0791a4530d62ea8c209867079c0ce4c318b9e18bc2f64c2f846e17fa616c6ff0d1a1cda615c05b0eb930a638485510a45309e15882e7055d30863838622983f0c3c6804bc98d161a3c58b4b758e561b125b7c3bf1ec52db60168b6789aa1baa56bc7450d892b4e07f837e95a328541cc8b0a93ff13540a490dc93ef079c2d949cf82320672468c0e91f4d22d61c7839314c122a61cc8a16913f0e644cc482b8e821b3a3a6c6ed21f51b0e39586ce86831d142e34159a0fa2efa018c03100a7118c2bd809d00a61b0c0bf834102b20bf21a0c46308be15ec04e80530d8605ec0bf834082b3081c0ac88d08d8706bc2b784d90d860bf4103804b11a11b0e18a82d5075f0074098434186820c547df82d501ea007409890be8683008c06482d480a702742bd845f08c60b040c082c321be)) (q (ReplayFast.packedGroup 6 0x3747d347f795c229b404287f70ff205d42b783f5189a11ba3fcd07d03322c0c0ef83408fef1d141dc8b030f1705d483e4195832a41e432b8ae114da2c0c34380850e8a0b8419486ca815320cc0548ed30f16060436681ad01a2033c2b783b50dce211c4474561803220cc3fc85610fee22ac43689df0afa1d344e6486d87263b4c15a881b08aa22a443648ab803220cc41b80a9136215f40c08899826206ba3fbc561003220cc3fc82b51156226476982b5103611543fb48ab88aa006415a88330ff21584464489995362e2c45a8bc68fef41e490b8657178a1a1c3154351951a2cc410e835106b9158600c88330ff202a476982b51036115445485610fee21b45008bab181615f40c081af07fa15bc08684c109c121b683c86590cae27e42e685d30d0e15f40c08899180d1fde2b0801910661fe40548ed3056a0e4c40d845510da26ec2be8181035e15bc3fb810d216121b632b865920f21a1c2e689b710da15f40c088998c5a1b9c2b74561803222ac4548833106e063409987f9056a206c22a88cb0ac22262454c7410f4211bc0158b61059d226655e8bab116a302a3d0c7411899158615a881b08aa41e42b087a10aee309432c8657242e17343438c2117e11e8608c82b508aa1d3483c8bf711321d147b98c388ac3115415a90790232079c3d0872f0ac222644549217187214bc7f0819d010a2ac2454d07907062cbc32c870b0b9a1baa44ccab723122e8a3d0c1e70b4e115415a90790232063405488511da622643d0874d19762adc0428ba29133115483c881b0ade213c37386e907ea2264454846f095618b2465c7f3113641e432b865910da1a1c2e68c20916b0874458c08505c522ae00c88330ff20e4c45547f78a5e115442787f70e8a1702455c45510360ad40ca8ed3113641e4581857720f2195c32c8b0310da1a1c2e68745213e18b20cac18d032920ce0138029106506561c98195113729c45878ae5103f0ff43fdc08508fd1fe641b8c5108de226c760419587261fe40ca44b794e22b940428198832b169c1c987fa8033065400c874d0193158c1dc403197b60f4200cc0c91162006401880c9096e355c4d844b7803203240ca881b08aa12dc1c98ac91786236436f86e10dde2f2c78986870d1e188c5e844b795922bac46c86df0dc21bbc5768f130d0e1a3c3118aee88970e0c5a640c9832a0064064844b177e206c46a874511b21b7c37784b70d9e0cfc45a44b7963a30ec8bd86cf067e207a225c0c9003200c40ca8455089612da434c26b0c5112de25b874511b21bbc4348393119521a645589be896f286c4f8444b8032065422587450aee23641dc86df0dc21bbc0ba83b3077612dc08c819703be171a25bc7451036115443486f70e721a1c34783990d8e188c19f8a18889703240ca84b716c62b441c9844a8193065400c80310b4e12dc5c980c897b7030c068833908de0be400f80a0977f15ac1dc40c996c62efc06489be977f2d8c1c9889e972706545644b63867e08dc17b4ac983ce0ee41d98175077641f41ee808106520be242bc0370226248a25bc1950032115425b885711ab30041c98b0690af23545fb88571735286e1c989b491ab0e4c581885715bd12de00c8031096e22cc6058b1d1756280408c83fd1a5a138a459c39318ad12de0ca80190062115425b88b3119727e442b89d89167079c4348119006e06740ba8081076e0be41dd886090d32c4c573885787fa11fc42b9126896f12dc43448ab936e26bc2e883fd0bda18fc459899890d30e4c22a8823073222cc50b486186520f72411cf130b231a1c36244b7832a00640188727077215ac1c9853d10361ac42c884b7136e208c4d548578426020417d48238e1e0ecc3759195104621a225bc6b1096e164242ac58d1ded12de29e82d70d6211540f38861071a2b1c560885710aa41e478985b30b6a0c3424c83990b261cd425b8f0d07b921860f3853d10361c3c1d986eb232a208c2d983990b1a284c19f86c890471c3c29683710c55164629e845510c216444db89b90c6245ea2c8c591104521861fb82c108de007410480c501420bea411c53d071a2b248bd459185ae0ecc37583bb0e2214f40f3882300fa225c2d985b50732164c2c68591096e0f7443083011e19225e5708ae305871a3c78942c187ee179a0cac195003222ac1608897058622c64e68af085870b0c46588ab056a22c244bc0190586065445582c1056a1cac44689e51162225c5b148b188aa22c41c9921717a122c690b8aee91571d0436782e70bf2465436242c1832a1bbc46c82c3058200644558a1b17262efc39985631802235440d8c4911620e0c5ad89ff16c52efe46a872b111a2d8a5c9c019032a22ac1c98a1a96c745bc2fb85ff07ee090c0164a1b80622c741cc8a1b046e0cfc59ec2b320be0bf2455c1950586006401888ab16c6232c22a82b51679232e4f28d8d00520b9c465846e96c70b0c15a803108aa1cac44689e5167b30fc1c9921713f9279e0ba884e93cb17542fc85f704860fa4760846e9157115400c881b056a0b0416181950dde22ac46cc7450aee1cca465c4ab0d9522ae90b86590cae232c45585cd0d0e17e4315823704e1232e90b86570d0e47cc455c6590dae2c64582853d11963782446c4d9031215ba440c52f0a66279c2688c5490db2c3c90b8b0c832b0ad400c881b08aa) (q (ReplayFast.packedGroup 6 0x26a43a08f130d1e3b944d249ab937e1d04789868f1dca26e242ac85503021b343a68be517ee22fe380858d1a8e0ed242ac9f90e8222ac77289f286a70e4c08b80c90af60d4c4dd81810d9a15bc57e86e30e660ed43a283bb10aa2c1a1a9c1170192117c00c845506a622fc435481d8302207245fc5d110cf196415a90e713550d4e43388bf0ba219647898b2d056a1a1c10c90e706a60ecc4cc8819078a034c5c4c3430d912cb62e8857b0cb23c4c15a8687224e439c1a983b307f620644f3c3c5091e034c07786c8917f267c44cd0e7056a41e2433c57b111a26dc433818121ce0ed418f83c7059e034c00e811b8126226208bc0c90032045c08d8393117e0e441c18942917f15ec45f8745072229944ca48bf823222bc60081e72136065c4f38bec82370064064811708aa046c45f8b2d023215ec22a8b8907062d544558ee5169d2cb622a8b2d117f41e415a8823023215ec1dc88bf02ea087484b912701024292596c57b02322e2422f8455071e22ac53288c314b6301c596826b0e1e1b3c1bd8c5f06812e263a28741165b2fdc84d803713ce2f9208dc01901920e4c08bc117165a2b2c08d8b1d0e8216446884b2d965a315c5328b1c965b1d04437cc571639045e22a811710de2cb25b0c32107652cb64118ac7077e453c5868859871a2c4c383885890df1d143a0886e916b0d0c19d80d290df115443790791e260ad41dc8175116a2b3c53a8b0b077e1d7245ac8b5165a0efc5624b2d8a7a079c39a85b2916b22d43ae8c3c90571c3421c8522822f045c41548c99da60dea415c455104620aa41fc1e703c624a241ec68f160920ae22a88ab161a1c3c62c8858822f1d043a2857b111a117c2318455105641e478982b507720ecc0ba856b0776045c585875d14e9045e15a83b3078a0eec1a9830d0e8a1c9c23881170eba218c34780d3160a1c3c37585e1005a023c42e475d83ce41f416d83dc822f0eec41f883d14d6034c3488ef720fa00dc06a8593022e1d72415cc5916251e861c18b2c8ac315647794351870629f2064c56121ce03241a889b113be206c22a88ab13ba1e844ed8c5108de12ac46a47a188aa277c45589dd10363c4c34383930f42278a1a8c0c906a22bc44158c5108de12ac45489cc90570064064835115362e2c0428af1178e08741728329072620ac5ea478b8a5e11221a8c0c90ac2206c00c845506a2314423784ab11aa23244558b89010a31343a283b90f162ef2464c8ab15310d46064801908aa206c1a888c917252a367728bc4919311544558a8d16c208747898687173a02144644b9d90362e245c687a198421e848c94b6190362f2c5e286ed0f4211bc1fa83f7222230845b08b38951b115454b8a8d153d2e4e5768a8d15e90d461c9835095430b944d1c68706521b221a8ca6915ba2bb40428f130d0e1a3c577847f07f61b24315844d062e0a9c079834481931584873881b003203241a889a313aa269c44089f518a211bc25588a91a39220610e83fd110228044fdc5f30dae173c26d89fb0a5e3f82440c5f50c6217cc4fd86d71102136a4d1c0190ac2439c0648351103611544d18c5108de12ac46a88a90726274e45589fc938b22ac4e949a38032158487380c906a20e4c4d1881b08aa2a840ca89f911561bb43d089f308de1c1c1fa83f72222188c4e28b618d0e3442550c81b08aa27644e887a11e2622ac237868713a60fdc61049a388aa268c4d48a8d8e82208a1a8c81b08aa267c4dd83511437314423784ab11aa22ac4dc4351937611544d789b7032b0ff483c847f05ba455a064c561003203240ca835118a211bc25588a907262eac50d8abc86a300642b080c9032a0e4c08c881b08aa215c1a8808521de302c3a0847f07f61c7c2248be10a5e21c21a8cb9f17560d44376870b0f4211bc53fc3f5233d215e5468ab3157a0ff427184e10a5e13042618c5315410e1e08c8a8d15660ff41c38a7f09c613842978533098245d4550419588aa29c444d8c5108de12ac42b40c98ac2206c00c81950192314423784ab1152235422a839315ca286c598c8ab15752b964558ba89437021484b8175077123566c6862b0d9247cc78240c9832a158400c83930192235408c845514362b940428823212e11f40ce817503be15bc2e384c107ea137423785af0f422fda572c4551156208c568cba31dca2e72532c70b0e41286e08c87450e820ee40ba9097010a00dc5cd48d5823222fc22a8823156e22ac7728ab0917f1d143a083b9117e2aba465c5330a7a2f62447c21d22b20d7436d871909b906562b08019032a314423784ab111e215e5ba8856911f314423784ab16ea223a42bc6ef08aa0ee439981750e8a215c042847f07f617dc2ff9195042623268b286c890af215c56f488f8dde223a45ac38d14c922ae2e9868f0ca5223e1dc873302ea1d145358037022624320cac5610192065242cc721162506560ca801908aa21647898687111e0ff423f808514ea22a63a086c4911f2b9c44b886d8e823b9242cc74d162506562b080c9032920ce8ae86c48443088483c41958ac200640ca47f7912e3c4c3438622832b115440d819507421fdc419822187fa1744789830d08fe455c2f6808501060804889863f044120ce3fb84551036065403e8a67056e3c4c34386910d8a2164358874507722b7c0ba853d03ce16cc2da859320fa) (ReplayFast.packedGroup 6 0x132c22a821510c62c0c7899079107a0ad438791110dd611bc2f080c5005a07ce0f9822105f5085640d867d001215e4265856f02ea214c22a821f042908862bc84cb009e012c278421f90a6132c83c82b515920ecc1dd8f63136615248ba42158cfa26dc0f38ac9006e0ad40868657034313b42978860832b1bb438586ea82b30cfc17e413383be0f7208dc5910e6d045e4558bfc81bb1a3c37f8736819709ac62740a986b21b72041cb930ec100662c085c0802f2b8445588d515c5002600480190cf619e433e87310152005c0418b8b13be2a6c0428bc7043a0b8c15a83b902ea06640ef834102b1020e00b80190cfa19ec0548009010619e44ed84551e26032c34789dc819719e44ed84551e261a1c1c181171385032617289a30ca502d634386c8811b14046684083811a005c00c80090cf21ca422a80b501920874041867b171a19ec3948a650f41032633c867d0e52115454f8ee5034102d65e588ab151902361c98016810702145508f12802f006433e867b015200245348add1362021433c8aed15e219ec56e881b08aa3c4c343868f08fe2bbc1fd86c90c56045c22680f3193d002600c867b103619e433e84550152002400b89f51376269c44089d4802f19ec33c867d0e621ca400b889b0232020c10e881f06ba1b6436d85ef09ba14bc38c8eaf1755020e08c838710ad005e5cf8b0f1566021408c909702ea213c0ce8be103be426c1a08bf2801311540048017032a006433c867d0cf602a404180c90e52115445589f307263b944fc4083802e032400480190cfa19ec05480b5011a1cc404140878fbe1f02041c0850232223422a909702ea11f40ce856f077206d407383f5056a3b4c41b846f242e0b841718133092232c465f40178192006433e867b0152005c33d872908aa020c1c98ee513b1020e33d89c4802f032400480190cf619e4398872908aa005c10e811920f20ad41dc888f06ba05d436d86d5032e13741d981df0a5e0eec75785c50e7616ac5cd401788aa22ac1c98ad08013032408d8215001211541d083fd1e2641e4349915708fe11ec10f911301ba021a004c11b042a0ff400c867d0cf602a406480cb0c02023435883a108aa046423f808307fa17447899079002e1a4c0048f7722ae17b427187a304361f74826401787fa3c4c83c830d002d085608d80190cfa19ec05480c91342046422a9079056a0ee40ba819703c6244208dc0190cfa19ec05480c9019619e439483510e1e0e4c3908ab68197023433e84550196046c10a88ab134908561fe867d0742115408c847f01060ff478990790d261a3c4268017a2ae138410a9113098a131c00b411b8cf619f41618a8a819719e433e88ab1561032600c867d0cf602a433c872908aa0324065811b10b2065433d89af0cf6115483c83bf056a0ee40ba875d15be0e3415b8ae6823708840ca811a844319ec33c8896823719e44558b0c8197032400c867b0cf2115408d80cb1582065456340cb8192006433e867b0152115406581950e1e19ec40d867908aa1fdc8ca8116819719ec33c8ae1136e021433d8679019619f439887f902ea045c1dc83b5095621441e3911a8237046c064c0190cfa19ec05486790e520e8422a899f019229b453382211dca29d20c6c58d0e6d02a639880a921cd046e00c867b0cf2115408d84550032063422a9170831b19ec33c818c856f1cc439488c4831b1a3c08dcae3032a2c3208bc70f0cf6206c33e86230c560fdc137826b08de03141a286c8819319f433c8a6d0ba23cbc3294019819215ec4468019022e0634197811b1362355c410845f08c617f415b87410af622a43678b931eaa1abc24785d50e0e106c0168205088218a2197c18d022e03242bd8455065e0d4c3a0881d07061c8438589c286a7115408b818d065e273422a8117031a0cbc1c989e311322f2a197caf113622264576418d819215ec446801906a6063215bc5ff0bf2106c856418d822e03242bd818d0e8a23143a28455056e27341c9882317950ade578882315d90636064857b0e9a06320d0ca9705862a620c6c4550032032408b8b9d139a068415b852f031a15ec1c98bcb043a449c1fd88ec856f14bc54b8a9b153e2a5478985370d1e2a4c4158a98834311c435889cd177e06841c98bcb113a2f0c83c8f1303ce16cc15b86910b6a164c39a8fa7065e0f725dfc393153d2e765788aed15d62bd40f38f130d1e2bbc430852f0a6e2ba4415c4d11055218634385b30e6a218436441178032032408b857b111a0d4a5c9cf790d9d17f63a08fe1115212067bf86ce823715ec446845f0302439c2b786e91d9a0ed42fe831f0902106c16781ad0236008c8be43538af610341a985ff165b060476649fb8e1e0dfa4d5c7091de50d4e206848f0ea22094031835291db123c3a8845290ab13448ba43538dde103424785f70bfe1ba4372804720a9045e08b80c90af60d4c3a2881d08aa21544d589bb072223b24d5c745104522fe06681f090ab26dc1c888e886a70d4c08b80c90af6006442a89ab13f60604366874d17da22fc60049fb9376269c500821d0e8227ec1fd88c1091e0ca404082e493571d34605485586a6045c064857b0032115442a88991355279e5858f63160126ae22a89ab165a0874411857b08be11543a0883120f23c4c15a868707720e0c893818713920fec4f383b2965b))))) (q (q (q (ReplayFast.packedGroup 6 0x27362c5873a938f012c7e749c58872343a4e1c4b50b6926ee19883dd21e6268474849b787220e0c1c788f69367451c02949b19362132c34949b18afa06048598573081e1fe2349c57d03023b341af8692890715f40c083b510d6103c0e68571090606b24d7c21911e926a61c88988934f174432a46938d26014a4d2c0630eed22f62c488bd090d268e2c381811b992686109835e933f28f41cb896491db1b3c5d3844c91b340f421f4889803a009c44448c9818a1692462c181113122f60d183609177134c75348a989a610c41fc48978a7e225a44fc23b0bf5227626986ea9137223c26e48999d9a0d7a44bc1e90b65223e0868360911304c4076411b8e02163408d46478fbe191a440c68b1a2121ae1dc90ff0769219e19886bc8d270074013869290c710542fd47238e121c8a430c7410e3d0f3633f83cc90b312a42374857856a1952428d0eb1ded213621c8450909317542fd483d8872312a41ac70f106920de33c8d8c906b10e431440ed835606bc07680a290631bbc2ea910e905708f42ff4823871a0e64507469382621a4a410c38f121520662fe8d2a8ff312a42d247f78ba61a2432a47f392660e2c56747a38736249a3d0c12706c11d86219862a8ebb0e6c49446d98db224a429d8af68db3150c29b89268d2717141da81cd035519660be80528caf01fc88e45fd87260e0c1c889468b8b06ac0d780ed03f1164626485872431131e2649218898b163490d44b78ba61a3c880914e88ff1c3c13585d50c4911f638585571de111ee34686350d75112e208821e881f076c1da43f58cfe310a1c3cebf048d0d7634587010e710d6e1c1839112790d4e1c8897c86a30eec065432f8e123bc2161c3bb1ec508be0428c32842b123c0f9c7510899066619886be831b163477c40258dfe1a340c64017829a14b2004c0090af2005c3a284cb0ade061c4468853004a19ec0cc401780121bc42bc82c30e823b5c265822f0ade05d4429801708aa07cc4dd8b0703ce12da0f9c7410af2132c2b7817503e608541c18a65138d08be161822f0011085601b821503ce00dc2d9810d0222163445d89748587005c43780170012214c2bc84cb0ade05d41c98a01180200dc088899483e72e644f781f315550ade33c85fe802f002400b87410aae3aba117c4cb2305069e10e821b1411068646483b2832f1c3c2f086ea822f0e6c49640c98b0a02646aa4053a41e0ee2018c0d11b8d005e00484cb0af215bc0c38175111a214c018801700a6009422a81a1032e274c0cb84550192045a0d0c81b0cf21154628846f09562354572811716620cbc4e94053802e00c433c8009099615e42b78175111a214c231845f082e13c408681a110e626fc02981a7006e2c2a0d0c009099615e4429856f08be118c00b80310cf222340d08053106a2d8c1c7883a8343105c10f885308aa274c2bc8679082e132c27881a7021a15bc0ba8455006e087c08b40958bb608ac2fc40538cf2061c04a8052802f002400b84cb0af2214c0d0856e834f0d040d38eb2843f19e48bb40178062005c1c9800910a6206c33c84551435005e1c98009099615e4429888d0ade061c012803102ea005a0cbc679032d005e40d86790bd211541178c51043e11bc83e84ab002e235404288ab14dd08be33c8455019222ac58281979b1a08bc4f240c98cf200dc08684f1111210741f48ec10117176c11785f88063002442984cb0af215bc0d082c30ba200244298031099615e4446856f030e022c0cb8455004a0adc4ec89f113520874064912707f611e4275852f0b6a07a447842b78012132c2bc8853111a15bc0c38025058600c4045819708aa0adc5578b9b043a021423f83fb117a13c40fa89830256078c1108cee856f132c2bc856f02ea0ada161c00910a600c42658579111a15bc0c3808b1baa065e0ba845514ea0d440cb867b0e8a06661618340832f26fc5898b0b0fe6079c0cb8199021a0b7427883fb224d0d464df8175004a2b9c585832f810a41f2161c1f101ea1b3a045c3930062002426585790ade214c04589b7034200244298455115626e478986870ba2206c00484cb0de21154161846f2222219a161c62b08aa034406286c9068a09ac433408b8062002442984cb0af215bc0c3888d0116068633d840b1b7e13c4022848e811705d422a8025043e079c83e8037011604340d08f12804b0b0c237802b004a007c42442c3818a07c41a0421f94d62b7c0f9c08508fe066c1fd810d09e1022e570808514d900c6045803108be19f400485790de22364265856f030e214c6e18455058607cc4fc8831043d0b0e22a88b7043e2fda045c0310cfa00242bc84cb0ade061c44688531b860e4c22f84630cfa0b0c40c8fbb01160bdc113889e858719f4378845f11b211540f988631606087e7dd80b51e250856297821483e719f456440318cfa00242bc86f111b2132c2b78175111a214c018821f0af2132c0f9844b081e0ade01b810d022213c41fd898b06b6449a0f9c6f10996115415b82b503e6045c56489d283e715e426586f10e1e4444375846f0bc203140f98ec0856f41e490b8659180e1734887421f872600c210ac10d21e900c633e80090de22364429845500621fcc58589bf056a2b22018c00910a615e4265856f042a061c435867d08aa41e415a80310765085633e80090af21bc446c888d10a6) (ReplayFast.packedGroup 6 0x175c62050bd8af2479285dc0e100d542c63ab8f82900f163440350af8822224a43bc58d10ed22de2e786310bdd21e6372837e901321e445b839b101121e640491bd071621e2856c9a704260ad417b50a98e1e0e02852c70f237142861fd844ca1330c848a491b0a12f187c6984ce986d633a27b7c6711edd313e04e8c4e94e315f45384adf8b0a2b7a849c681185d42463a088c0a10319fc864448d8cea12327b9c5771ee530f62be8c3c81171a040454f338af24202423c0ff108d388e0158e22844b0a5c1124dd780ae3cca244c0571bad121e2448731090d418e1b391ea80d3056c0348ec30fda004c001906290f701ec43d508780823bba842c5f7012a45ba83fc39b128541f6119835ea0f3044c26e4ddb863644ca240c4810d890d6626e84db06b20fec6ed86dca0e7033406786aaa0d705246b850618e1e09ac82fc14906fd4166152837e887b10f434e8c4aa0af0cec82ac69f0d91411615486c8a0871b9c085441b8cf2106c415500b86761a6c36440938126122a075c0eb014510262ec84090bed2b365668e3907b637da7d0c57d1f4117f640c85fca0130f3c1bd500186f20a8c2fc8ff18dca0df27f2c26304213f8613383ce96371bdc58d4fd58c3a1baa7dbc3bd12693e9e0ed83ce9f4331242b985a103aa034a7c5c70f0c513e260d881ad02024482098c04d02613e1e6e3802c9eff12c43574f7b805a05f41da4c9f89a60fe244ec71111390ce617d82fd06720b52410cc9f10413de62c685b0993f0e4c64f4f3da29a2fb21d6c2b907591b2e34d8f3d0d953dce2cb884e9edf1a5c3344b678e1a2d9a7b2d1a50d9129de1df83bd14ed3d6e1de83aa987b05fc61e4f59862a0b427a1c4d123093bae0688eea9e7b0c5418d86689e5f0c541664f1f83a2053a78bc0cd1ef53be6780831906893bae06283449db7081c1694ed983a204140a64ec9804e41ca758c3e900593a9609f800b0fc93a861bf837b1d3f075c0a748bb8dde46143778d2b117532c639d8ee919612c6e3808b1a9c6f1b946b883610a46076408e814c9c6b0c8c13947f98ff215ca713c3270d5d3886280887a9c3f175c33c865d0cda081c6a84de188c612126e6cfa106f1371e2be84d902fe371c42c85729b8f15f4624856f08de05fc760417b82f615ba6aacd551d4d37161df8f889b870ef45b54dbf86fe356608386ea9aaf0ef48a74d55823a0d826a8c66d0d360b326a5c11d0059145628a85090dd5351e2688c489a871abc3644d31864a09ca696cb830d1e2e02695c71116cd348e2c38e95005a047c2764d1d8b06434a687c09d22bd2c8e1de8b2299df14f45904cb18dfe2d62595cd1116561ce2566c3d507ae37b250fc7130dd520865668a1f1041327e50f839911e928c651883890716242a518c947072e28c264bc39b071a0e6447b4c93877e2cae1de8b2a9903052c86e4c55992e0a8414e828d1925283e4db8a0f071623d2629c1030dd5307637b8c1c98a3031406781f8989f162482c4c498afa15b23a6c57d0e99310e0ec83788ed3080c3b44c3f877a294a61ec4d90add208e1c9882295632ac41af4c3b895a11424b4c9690a6615044ba4c398a7625aa5dacbd7132e14d45f74a93952614cc2a0891495272a4c29d891292d32ed429d8968986f42241d94853953e2a9429a891c859314a4817852282f30b240bc885290331c541cd881894e306042b948538d26132c0c08053005629c20bcc6930302214c1da805307723b6c0bc85990046446a619c19f0b952c6e37f8be8959b287c4994a718b06214c8438572918b030c06083d091130e4c53348338b16423a417c6f7106520761cd891085930b24462881d11110ebe1c68a78859323141648181076a014c1dc83af0776083c15a8ed3010220bc1c98b1b134e2b343438bc90e1e1892417c82f072642645384c2987262bca612cac106bd2a6e26991a107f127be394848493a7153486848998d0a1cca32cc54d15350ebe32c86930b06014c1d781ae89070e4457a42c98592120a444c6930b06060444480528ac31b9c1bf44838d26160c0c080531132222222fc70b0ac10b2624182c882f305e420742c993a606041da805307720b2422f83c713de2d6a40ec67b0d261d140c0881d0046014a60ec7010e062d1240ec583030220741da83b91db616642cd911a93a71a4c0c083b507720ad418f845f0b36274c42f4bdb8e0e2efa241c69309062f163858bbf8e8643da241c6930b06120c6a1445f8d2606040298edb0046034c22f859910bd2e76317868913e52e664bd853b17b12d8e29b8b629717081c7754b638a8625c2598c58d10a1232e465853717612c3e35c8f0c961b0e444c14aed8e1a1bac572c5df23bd2b7e33d840b09092b762f082650c512b460cb802c959f15044804a098d1628224d8c39b12191fce0c08acf0d9917f62fe87f28d271a4c3788ad113621324388818113652b460c0869310d6103c4294acf8b4621aa563c549219d2b06114823900592ace387826b0bbe10cc3144ab19d9a067c1b04aab87a20c9c191862a954319ec3624a9b8872112254bc4d322212a361cd897a94db16b40cc4a1b93424562504c63b13e527d615a89a693e7456435e82d9134d27be1c5899493cb03a435b83071e19277e2a0853312dd276e33d8ea493b30e341c5896c93ab18f48ac4659804e19624e9c45520f1)) (q (ReplayFast.packedGroup 6 0xe6c573472f8aea213c32f872f1e854a4e2fe861f064a4a4a94bc5410a862eea925c67d067e492a94ac3bf077a2c9a594c3bf16514a3628885070dd5145e28b851b1df52a5654a8276a50b31a464581611add31a60b98c68a5070c9430f9285150e4a3494192938d4e0d7a677cc93077a498c1df8cee9ecf0aec7b391a2952b1a9c159491392262a52948c5210dd5052e0a5928f8e22149a946c61f250a2a1c43092830bf905ee2be817aa50b187c19284af250a10fc945c3f3201e1aba944c58909094a1e4af83931245354e9438d5308ee3332943c47908e6332a942c61f064a12bc92d92849f2f038c7cb8842a50b187c19284af0d5e19b410682792507052c86d528182b6050a93fc3e1221149ee257927aa4fb1bbc3798205049949ee84b861f005610fa93cd1ef180d49de0db84fb028547b624a91ec81f703ec6eb44db898614cc26d52758cc61b12939c3b1079d49c623988430c9e49be3e587c508b1210e2398842a4db0c441478fbca4d73b0c3ab806c9f33038c25e8f991f0549a65f4863f148d499e1fe8b90a4cb129479650f78d2e43da8ebcf370912004c21249dd91d6277408a89b89337266c8eb5263877a0efc592499b83d2078c4cd51d79202079c46d46cb8ce21b2a52cc40d23ad273e04289ce86b3130c1ac418f831e2962930c55321a1220e20888831109497e38a8820a4bb0ef439c525b8ce21aba92cc26b0561064e67981931b5932be3058caea4af32f42f58cc6a4ab16942bb857283d706440f552539ea2109a928c4d10ae9493e01484d720e2062e0c5856ca49b00b40c483b481430bec07780a0a49708cc17b52498c6a1af2923c35f06c2012c91352458e621b12921c3fd230149064c184b512bd48ee2a685970b8121a612986128e5b0e6c1c9892a8dbf1b8436f843910d11c9e393872d0d9d411e318898e94d73c640a04217942a2c0c10c8a6a834f069c5538217149d1b8e91d86e303de1cbc393904701a548fe7e2806ca47b033c393872d1d791b8e36f86e3039e072c29350478b3a411a91dc72f0e4e172a91ccbbd0a86259a91bc53d0a8225f24f1c9e3022a26fa91ac53d0a822602919c14d004e09e2918c62f13f948be21b8450a45b0cec13382b0a1ab1cbc393872d21a948ae6ed86c4a1ab234c86a90d0a45315044b85227858e0b2c12550fb8d1243ec8b950ad865242b2912c2b91d21488e629802ca4431bc41bd837f03ae36fc648814ea43f41c48f1d1e30ad948761c98928a43701140535219846e1a042fc52158b0a105c27552139a5600b26edc4b11bb5483e233885e962b19e4362440f83aa103a56ac553083d29be5378ad505722c52637c1bd036a31ba902c495093239228fdc731035943ce37885790e6503ae2c390f2807b00f407542eb85d60d1a8f2d15b0afe151c8efc04d09d5476e25891649edf17747b751d78cfe17fa8e4c101020615ba8dcc58709e146de1b39186a33f23c41c688dea3272fa44c8853517a1461e187825e9b9301f403d8dc8a3071c3456e91130059059e25181669a9309ac1554d418b0a13ca602c63b230129666678d410322352252bca572306296c531862f14bd295e602918714b218d452b51878c6218ec52e4c058c7218fc3208c04870f01041c35183a306303431b8c06a30718cc31e8c10a28b00cc8a25171853e3e4a8b6c0331f05459619386aa98eb05740b6817118e9452e8a482cca097074c1d8904aa28f452476a51458522019a8a1c3e50936109a89ec55323f544de22a856c87570d541d5418b83aa062a894c1d902a53eb66628cb7197232fc7d68cc0848f010412682470d0217da4f6c9ed03d223aa890c9290b1a249a824c0f120913f6e7ed801b00ed447e105831d04e1447607f8f3f02993f2686980411e3f030c79045c581e63f220d5c5c5039606aa547c1051e3d2a2e07881f8950f129c1f7843e8fc3181c8d7879d0fc21912112c60b044a109a542d077084e2a0e00780151f1929e60f481e711c9299e2339070922303fc0a84889864a09da1d7c5990b810e161c28a91075e2222421c49309752076027824e870b0ebc533881d0e421c2c53c8385122120763a18a870e822a3c3958723150a207454185571d723bc454586e70c5e13ac2088a88903b16343808a8f0a6216c21d7c81d14f2210c1d78a91212a2a2488e87410e862a3c543862f077e2a2c75c85511ec62a1288ec3af1522207453c87210e122a143608b6f150d0ebe40e83ae940f110c1564843940e20741c48a78903b2074548870b112a2a3c1af8843140e447431b8a8a90872074548870b06be0d840258895151e210c84a8a890c5e2a2c559826b158234241bf511d8e1e281c88e8a8f112a2074548511d8e1e210c320863d15222a2411887210e5245dc4188361020645ba889c5df087618a2885c63b22031c6c36885ee95271ba42b7857307ee2162489ca93122e14f44894a95953e2abc29f891c9527150c2a08a9490a72a4c42950ff8de6444287dc4730d7543de2ee8624a1e73a5427550ef88da15b2856c5d1215a17ba875c04f1d6116c62d886b30e6d43a618192049f9703a47e54f9180aa3e42872c0e9066a12ec3e887aea1bf0d8412350d3854a433e102827087ff11cc1ff503986d640e2865c49509f6407a864c49b07ca1092860c1bd027d40160e290049a27198c6894c418cee) (q (ReplayFast.packedGroup 6 0x282e6608cbd19860bd416c8a0aa06b08341058cc1042603cc66182f505b2110c66985fb24ae282e1498a0a8f6b03c4079878b9976191e1ed8cc2811b3aec04645eb840a0a94139442387aa3312043c3e1092a0a3411285eb198603a435c80870c1632fc1928423084a191c2558ccb108642ac1ff464781e201747e880d3196e073c04644238bd600ec1f087bb0f6a0ffc66587c30eb61f043ef864318ba0a3411284ab19861ae421186448c87038c03544238c0a33543058cbf064a01843e1875b1ea2125402d80e920d24abc62e80f101a606cc0e687bd060a3312043c087084d08961468077199e111c66383e101e212545d38cbd24ae00ec14b8225197e0a9c7908363003a34c43008849084e285c48187c1072a191a146c077199e111c66383e119aa07843598cc3174e108c65e407780ee0a32211c29725510a36210878a80ef03c402e849500b6010c146800f002a0f946658643206a12ac03b860b084632fc1928fd101a632dc0d981cf039a334466285a9238e330c831877d0e3205943ea854480ef03c402e8495085613d427d84f7196e33440e58077151e46346ed8ebb04f632e41928cc3198a06fc65f80e92365190e021828d07ca332c2978495084233540f0860519861c64321842b09ea13ec27b8cb719a2072c8948077029e157477a82a7020e13b431591928c871acc30280f10f821f7c826827b1e410a368e58cd50c0a442435987c10fbe413438c827b051a0a5c3218cbf197a17a4959c2052049472e0788495206a109c212860b09f613dc65f8cb719a20c940e584b1231940d6078805d092a1efc3e08f511d863c543e6903520c6330c95992b4a0c703c402e831b1bb6317c0698fd119a233140e48cb7222e0da480250359ea21f343e08f150f7e1f4c078849501a212c466884f70b524ad466187190a8a05945d38f21196e32f413d82a7197e182c83181ff206a33141b291caa56b03a435c84bca56716a466881cf01a60bfc1908325198232fc101860b0512096a958cccf088e331a957c60100fe332c03e8cc103c2335419084ab255b198c35752ab85b209f419a52a98c0a495c8848087810e1912836c3e507c633242218cc69e9f01643b88f8d0f8e005422e47ab894e18aa2c9c07d20d90f061448cd285c70a1435b80e904260c4430784a3150a4aa43d587cd066a12f41e085930e761c043818f4f05c54aa630784a31ea21e5c213801523594a9e0748311050e059a952c0e503760b423d9c4951999157e2af8cc11e621e743d986950c9e452e2b48cca8abf12b40ed805d18460c7c88d83b101e2159c65d81b7196e147482d91070abe0dd4048914aa53b02ac30382891e621e743d990130c9e4a7466552a38d6a181c144830300b207f40068015000a080c660831f059e0b5416b83b1066a32e43d58f510eaa44240358cc918ba4a8c66884a503824a7a951c063095a076c88d8ccd01e212644f281b51975404e80992a189323332675c36507a10b4635a860705120c0c94f807d00f600346608cb919d6096c1d8831f05ae1e7416887b30c9a1a5294fc30300b23e343b78f0d03fa080c3ec82d719821a548818ed50c9a014a936c6070c3649b294ec2891f5f1ad430380b903660c0c66681e11992018c25383ef253a33147d7911b19823cc43ce87d10f663f2c34a84710c9a11ba94ec1c7037e466e668856919713ebe66681e119921ad430380b903660c0c6118faf197206f40e08cb719a214742b2855d150e054c1b2910f04be17743ce8a930fa211c47e54faf8c0e02e42b4856b19a2071465b81051f5e44ec6608f310f3a1f448b5c59309793ebe8598f008fd7333430083030c3601941948c231f7a125424c8497199233546688063097e32ec07b8ebb198a1fac65b81d91f5d186e000800d22d512fe30081cf095a018c30f8cbf19a60c0c14484bf01a633340788c5d2106186c665508380fe124c7de4faf887218547d7814f020e443a25fccd30c3e32fc14483030c020c843518cc100fa080c7988f8d0f3a1f440e784ad087216942d38ccd0d72124c25f8ccb08e2206a832cf9318b9186e30a861b184615943754fafa3364102678ccb702c63eba3d3ccd303c30a740f0458f87b233120f0c605060e1adc074849500b6078421387c11ea21f7c3ec87cd0c8a192467884bd2106163c3de41e18d6e0c1c0748605092a016c00781e108561f047a887df0f9a1ef432484bd0b1f0f042c98ef683c3003c35b830701d2125402d81e10f9a1ef425e858f0e020f0439d41e187c2331c00a8007001e1adc18380e90f4e0cd416b8605092a016c3aa87970fba01ac12d86450c92317465f85e90086419465e82d919823b4c3268cf10f661f8c3b887c9097a07842c785370b6541961528fce8f4f181418386b701d212543d587a70f5e3d443f187d1221210ac6788fcb097a0f7c1f2858d0c9a11c4665885919a1207666183070d6e125413d80e919a64a7483287ad066a0b5c40e50658f821d64884800700d520760b38cbf040a18143ef86450c9217a41cd9065198e0d8440e529d80ca0aca94dc3db19754a2e1468cd291cf1acc6664091812206c2397c61f064a12bc397843f150e4a2a397c86109a21cba471c8e311ce14f4478529386be0d84941c04b02591cbe30f928303b64a4c25783250d5e074c397529987362612943d2870722) (ReplayFast.packedGroup 6 0x3322283c8e719a50a0e65f8cd301e2141c66a8ce919862e9c7908cbd00860a0c92b88e70fc133a66748cc919a61ad4144912d088631f665e92570fc1141e65f8507198633a466484af01e2017463e80d3064e108a674ccd30512021c6748cce810f334c8968ccd088a32f40438cc88a0f334c2838ccd088a08946644507997e141c1b28ccf00ba334c6ed8cd1063603c477182d7199a089466484af04fe317c3b58fd1198233140e48cb7040632e427c8f668a0f333c02e8cd31bb6334418d8fdb196e13e477182d7199a089466484af04fe317c3b58cc1198a0724101836d1ece32e20fbc50701e207dc79050e7999233a603b8ccc83ef09ec1528cbd19a607dc6648511999a021e04380772561141e6698043198e010465e81f7052e33240438ccc83ef017407881cd0646034c66684af19aa1acc2568cd1092207dc661829d01d24b5438c85a9097a1f343ee864b209a18042f5844324ad07de02e80f1039a0c8c06984af054e474c2e286c50e561d140fb8f41035e0ec4873406f8a2632dc96d8cd1038a018c0b0806f197e33a41458cc318be331464480e3199901be2898cb725b633440e284f502c2050c76187571846141c2888efb25ba335496b9097198609ec03752dd838a05840a18ec30eae018c25292df1986317c96e8cc4a5bf0584070829b060e3d140008066a3ff0c5c8a88273197a09ec01991fea5bb0f5466192d719aa1cd466892db8a16235a96bc0f502c2187c8a88cbd00660a5466680e31f6a3f9c0e48cb898fb0734211427f895e03c402e917d064233140698fd1061e073c0e48cb719a20db488b8c7d0ef63c5413f8cbd25ae4b661ea8cc2a5af0aa41738ee298fb31f496ac445199d3fde305860719923fdc66a52d381d23332968c3d919754b3e1d28176a557070c02b836d237e1ef47ab8797002209828dfc00b001a46fa763c6b701d20bfc191831f197e330417183c1197a3cc476392aa8ef309843bc91a291a31adc46852cd836e06e4683ccb706e233123d7c07d0c3e332402d8cd301aa031406080c31a0e3174078876b199a32ec66184950d720c0416c82931e1a0cd40dd87af19a21f4485591ed199d341e66980d500660a6403587530eb2341c3d68cc306020b6419a916d8d723332683cccd1a0e125424c8cc90c3e3352683c0f51976333406a80c10ee61ee4019860100fa308c6838cc919ee1fa427a801322da02dc185830d198a335430b861d259a32dc0ad8501027a33441b287e6a59b0dc46ac8154a2db015479687e5196e06d40dc8cb9198a0dc48834d0781ea32ec66680330c86180410987530eb21d6c79187df0fa245b465f861f19aa334c14c86b30c8a341c92b92c98882333a8b6c20106120a0412d451781e6317401980f51976333406a80c3036e056c9648cbf22da124c24a8517199633241398279150e09ec1b284f500ce3c64940516d81aa03cc62e80f519764b2465f815b036e00cc03e80c50186308c8b68cc9259a09cc13c827b06ca019c796875306161dcc662814306e613d446c516d81ea32ec0798c5d02b606dc03e8055199a035406280c100d214048b684f519a21d4c3ad87550fca1f448c6830d198a335480b86b11f633ec42d252cd81aa03cc62e80f5197600ac0ad81b700aa031421f84f522da1d4c3aa8773231a050c965ccc506ca231228bcc230926125424b8ccb1992334428b8a86a59306dc1848d009fdb056c0a68cb69eef0c0416c8fed1eed4b1e3028cd285eb13d428082f4a0bb07140e081bb196e32e482e8cba8eef0c8c61180270eee1bac695870d04f11dde07c8027026e074c27a832300c21b9430b827304f209ec1b2877702821df476187c30eae4b1466489ff1d76469432f90c919954b160e984af01a64ae406a90648eef32dc0b2815d02c2333c65d8c5d1f3e03c43bb852ca5871ee43b992c306ca0dc465b816102854b0e74c8e931992180421552c1999e3bc40b9871912154ade66986b90652077c07b8075088a333c2d78171053a4ada95fc51d19a13e6e24b8f9aa57b076c3319254a20b0ec40ed9104a577340465f52b981e6330c95c829d19a54ae60788cbb199a03cc6618075088a334c66786b902be16bc95bc90912021d14367873121a14abe32682d49d4b1f343e48f3b1d49472e3c688a08ed701743b551c787ae33127e2c2a1084e3f147c9518d80fa0c2c3de44bf815e02e424a8493092e12646648ccb19a233545438ddb097e330a894c3d71975445675b9114a2130184611914500ce32f40178205006a00b475b8cc69f3f01740788447039e331c2228cc9199a0f8424a8cd3044a0a3466184b101a60bfc1908325198232fc101860b05123e7a855c1b3036e06d465b8cb90a1e04140a750639efa333a7bac1d9029d09f613e81ff0606125407484b109563344665807f1eea32ec0dd878d23653dd603f849500b63dd43e08f511e2a1ef412c81c503820d9465b905d19713dd61f28a0b884e1e363058cd285f700cc6d742f582aa32da15dc20b040a0bd4079831723a60bea111c49919a908361028cbd206a082c669820d088617ec92b8a0b1f6a331c01d8445198207f47ba82d704461e343cf9063039a072466282bb1971418e6668ccf041600ac65d85af149e170c2cf81d503b610fc1dc8cc504da4a527bac205041632f481a8cd3041a110c2fd92571eea)))) (q (q (ReplayFast.packedGroup 6 0x76c65b911723563342046c03b0ea603840468c5c81c3334c01d850701c2330c151903719790386070917080db00ec0728c5d00da0a8c6618cd301c2191c3a991708c8f039401d806d18ba0a8c66183650c8d01b60728c5d06ca141c65e803300da1d4c3b983b7198a0d943b991290f4f072c0e48cb71e4a32e2323c77308460ede0e681d703a632ec7d48cb6841b01dc3c540e58076023603b8e21197500ee7ed808d01ca33247cc803a81cb01dc65d8507019e0834323403b99a61f841b2807719760edc66a8cb70366128c3d3829719860394183803b18311e9e1db8cd50a0e08143d38ccc9fa33b0c3ab8f92876f32dc1db8fd11f32439e0b08c5c9f3332dc03b8f8582ba32ea1dbc0c1003a3c84046ccb718ba0edc0468cb6876f058465d81cd198a073c66883b71fa20a321dbccbb039a33140e48cb90a0e082c66083b7074a23e2046cc5d0a0e037c0ad808d19aa3f441028cbd0066019c3a98773238e06cc0e98023222e04fa046cc5d02b6037c28381b3254202347c28001000600cc6eb8cbd060e0c348e38cc31f3233027c2c15b0a0e023406f81b31f0a019c00591529f0b3e1402a85070366037c0468fe71e5632e418981d3198907de0198cbc807713d428380c103ee333c27d8f2119920104021927b197a333401d8cd483ef1114664850119a2076c0fb8cc48fc3030406691b48a0f033480987e121a6141a3f0d01321ce1f8465b50e7a2fa439c80951b38efa1f0c215517d84f6033413882050a0d439e873826d026e334c14b916b853a330a873c0cd0bd6141e2838cbca027404c66943498692330a809c2a118b93f460668273212e332413883650c0206cc8098cd109423f6c65b85011fa13f6e0eb81cb1fb541b6668901383b6404a323c2970c8d404e0e78fdba38e32ea7e8c1430efa1f0c13b4f9f999e058c0b781cb19753e160b68cbb03961ebe0b08cb684ef140421540c784f609dc0e68cbb018e056c13fce2118b909de662827f04ed19163a987730b9109de62e816118ba331418991c7197607240e78cb919a2129413b8033197a0a8c32280e1198509de0e4911704f649ac2e440c783a632e403d8e2118ba031c13b87af1f3d3886153864684ef076c66884a503a632e403d91170366033462e80df018e38847c28cc8818f031c669408d86ca03040668271223e09dc1028cc1197a01f41868fad0f5e023462e4fad86d2331260cc489183201f40078cc1085a18048aa4fa99f5232e27cfc20519791fb61ec8cc28c8b03f403d81b306d2375a063c0cf018203340638c5d015a0c34189830719823314661820b22fa075c0e981db197632dc65c911719a2056c7cc8cbd00660a640338fe70ea61d641b287730fbe09e43f691c10c0213e46648ccf0882495c47386449f333c141e391309f0b01ec43d876709f200d46678441198d3d9e03180d322360c8c18c8cc1197e330c03e82031fee038494e91b29dc70c441478491095a129c6688ccd1996038c8b5908299ef181491f842a8f5f07340ed8cbb24ca3342046c265003a3c82011c20b1982081465e802319ee187c3d7808d199133de1058cc1040a32f427a802b004633a4664850109f6334466784b11d76145c46b80f699d312bc21f4c7d861a33541808cc30f5e145a450c371196e05847e24849851e182c45047e38952334214bc0f3054e0c5c1398f2119a6010402188490086010492b8cbd196e01dc65d82a702ba0a5c48147e180ee1f7665d86dd86e2471a301c295197913f607a8fd08747125401986430eb61f443a987b901c60e8c66a86b30c0a12f467b8f4b199612a42c68cd08747033c01986430ea61dfc3dc8317095612c46658cd11e96432428084fd0c02182430184f5196e053c9198a8f01f20dc465c8c9b198a0e8c36e47d3996e17161b884228077057c2d78cc700761f4c66484990b8a31747cc87db8d66334a2e2c0e70932191c6638213054e0c5c2e286b1097a1f343db87dd0fb6332c83683ff19a51f6e253820d04e6334c30092570c891f4e27d90cb0f7e1f0c76187d30eb6190c62e8077197606dc2d7815f02860e342a247a783c21acc66180f30f4e010c79047a7998e0f849544779854e19263d38cc28a2301dc94d4507852e334a0fbc0772251021e1f2842680ef334c0088077199207dc04382a50a2232f2141c369196d021e66981f7010e333c873807780ee07de13d8cd3225a0a5c65e4077802207dc66280f100ee33440e784ad1f6a4b6203bc28300ed0a3639a8cd4850700442578283041a425a141c01103ee331413fc2a725b101de66a801103ee1cd4662401180ee333c0088225888a3322008c077199e3e7c6688447198e0a34141827b197e334c078860b07c2128421387c11ea23c543e68f3119820c840088cb71fa212ac6668ccb044a330c074c0e90d72210a008ccbf050609ec669860b00ee333c2238cc707c23e7c66884a1084e1f0478a87bf1d860dac12e8011200901de666828d050609ec65f8cd301e2017403b8cc9095e09fc66083090406141c0698fd1039e07340e48cb719a2331465c8fad09f20db43bc864d1f09141e146832706364b64662428d851a111c6678cd30886439a146ccd3197e33543038311050609ec283828d199e31f41548cc30e3219243ed8f230fc646dc12d92d3198a4a8c3269012851b334c2228ccd051a) (q (ReplayFast.packedGroup 6 0x3304505845b059e3eec355445b997e0c24660830f198a3c341d880290042006c505831119aa009c611866108b633443c184d516da147c085478389b24af222dccbf061233041888cd50cc6332c326830f198a3c341d88cb907420c0c661801105fe282c3b58c5d0042317c65d8ccd017603e464d87830f0e1d543e3845d08b6001c1f291251992110406f8cce9e1b32fc008830f198a0c247938cc0941732fc1878cc505fe00441e7831119aa12ac66584af19920f942588cd1061233041878cc5017603e41d083b11972326c3c18f5114153b8e255865f227d38860b98cce876f12646658d53076e193c1f1926e9a0b181c188828f04b61e743e88ee29833193c660487b9fa204f2009c325006609ec036801119a630640358fb50ea603d41a187b90ee632ec0b68d05196e307c009887b0d59341665d8d05238d344e1858cc09a0b0dc44624c1f997606dc2e492cb02791f560e1875500ae01b48c68cc10ea61ee409b80110016004c3f2830f060a32fc66187d518ba21ec8aa915104f632f46698c191f6a0f5c07a8cba983312bc1d18cc890f7180430f87e919911f5610582968f97070c02b806d02b61edc3e487530eaa1ee43b99281027a13d400580130c8e335493d8cc9092a1fa48c6860122aa33023e4c06d1f051ede0e1805700da00040038003006604f465e877d1e7645443e186010fd2332430f8cd50c8f126418987bc8a8b0a1c85d450799924b1c66483e1092a109c7a887cd0fb622b2244ccc719920f8424a805b00da0044254848919aa141c65d844d00ba03cc3b58fb51f7e0c6465f8cc1198a183c0dc92532319141e664849500da004403b80f518ba3ed465f860f06220722244c4a900220c6c3b5844c88b31f0c663806d04ae332424a91ed07c2407c35886b7084e13dc66a860119a2405c2c742578b5e095c668849707ff4ad466942578b5e334c95a849904ae33521dbc06d1996354c24984b884af018c1ec8cc5256e3aea12ac4af0022089618d876a83a301b465f8cc903fe46b43ce87d100ee32ec3ed91ec81bf037c0b78f82839b0a9c31540e399a60e8c65e40b380fa0b64786408d8912109201dc4990075008e00882ff060e008a01dc1b700ae01b42d786b31d4a12f2011c76b198500466668011092e41b2008cccd00da008c65f81b30076004465d80e318ba02cc0e68cc503ae074c0ed8cb7222e33442d6815d011a333c27c8f37027e0c443be87d51dfe1512046c0e318ba023411241cd802244a2072c15f199d02ce666806d011a33240118cbf00f602cc65c81d103a6075465b8cc519a24aac27c92d481c7004465d8ccd00da008c65f80e300f600040058cb903a2074c65b8cc502b6480c82940e3999a01b401d8023197e06cc669828f1f7a0c3c66281d703a6191c65b8cb901c33e4c3a9877320190046666806d004632fc0d980110396073462e8cb7183e3312036c0e301ce01b201dc601011a33246668023197e033c066803b18ba01dc65d8443088a334c6638ccf0c0e16bc66a80e1011a33240118cbf00b206cc0728a8709ea095405e87d70b4616546684255811a33241f78023197e0c3c1848cc51982074c0ed8d0481cb33340118cbf00b206cc0668ccb1aa60f8c25c87cd0f961f243db87c50fca0ffc22c8309060632f43268cc11986081c17382ce807700ec0118cbf061e095c12a8cc50c8e3f441db403b8c02008c65f8507199e3e7c669828f007600040724507811a33240118cbf0366033c066844119a6331c1478507006a33547c880e180fa01fc66092ad199502366668023197e12540468cb703ae072c6628cbb061e039c0708c5d0f1a1d243f0c28f19a50726145874881c3333424a808d196e074465c807b0366008c65f8059039632ec07381d7198a0c3c3de8f5103b2334406780cd1f361ac43d38ccf09ee10ac63586010d5a3352046cccd092a008c65f80590366023466780e11976039c0e4850119a2076c0ea8cc51972445c187836d00f61ef46eb8f5102b631743d3c44719a63fec66341c9999a038465d80e7092a072466281d319721e9c0ae887a8f4f1e9c66680e11976072466281db19a216b424a80e700d231740468ccf004632fc06783110612335466084470856331c7a887cd097212f46a986b11a251e9e011878d197d072666680e1197612540738023197e0c3c3c692aa81c3333424a8023197e00440e481cf039a317465c8cd1198a038c2808f48811b333424a8023197e13ec0468cbb002207240e68c5d197233140718f48811b13ec6668495004632fc02c81b301ce16bc0af808d0efa3cec3e187d10faa10942158c6b23da151400787bd06064922046c15f004632fc93b80e10119191e0e681d71976056c65b403b804632fc147803b19a23e4c3a987550ee633fc66281d703a632dc65c84f9222e4302072cf9f004632fc02c81b31e5601ec65c81d103a60392283c28f062249b213fd14905a900ee0118cbf036607640ed81cf196e00ec66240e599e23312046c36d198900ee9038cba8047008c01d8cbb00ee072c3d78c5c807700ec046827e818f1cc4367408d82da008e01d808d0ee6039466182a70046331489481cb05061e9a036ccbb00ee3172011c08d0ee601b401d81b303ae074c0708cb7222e3324063813f19aa008c40840e587b60f5465d81cd198903860d981d703a6) (ReplayFast.packedGroup 6 0x2b465f8059020a32e403d806f01f2009c1dd81bf05f6116c3c587850a42124425784b109561dc46648cd119961f1c64d83e5074a1de422e45218f161e1417d845b020a32e40df83bb015a32fc03d810700de009c0088c230a4218048208cc919a61da44088cc123621abc326866319a2332c2508f4e902306fc07c92ce8ed30044144828f19861dac62e46afa362198433186eb0e1a4952290c78b0f0a0bec22d8105197206fc1dd80ad197e041c07c8029004e12742908ccb0ed246c49678cc08a4300a417d85211022332422d8105197201ec03781bf015a32fc02c8107093a1dc43e383e50d5e193422e452185f6116c0828cb900f601bc0df80ad197e01640148107093a1dc43e3878b0f0a0eec07c8027184633444628ccb19360e9466091b10cc21934375845d07ca33242908ce8918b32e43b4887b88de15ec2b7476980b21934331876919811276611887b19a2128424e8cc9199633a4771929090f720443d98cc890231474674478b85f6116c0828cb9037e02b465f805900f6041c0378c23017a1dfc6688ccd092a124c6648ccb0a3a4104543477f892e333217dc45b05f51de632691b119811dde28e82ea8e97181c6694261a032098217dccd5015a32fc02c8105254232e40df807b00de02f43c281bf01f20ef40bb40ad8022308c0568371198a0bec13583d507ae330c8e88cba85f7116c013827304f60bec6648105197202b41b88cc5037e01ec0378ccd092a0f546619151054e32f462e80331f211cd6251827b0ef23174963874a85f702b41b88cc5020e308c1bb86eb029200a430c8ce9087e335425682eb8e6a3342056c107004e308c13c80ad1992073630c86210dd502b66118107004e09e428f8cd504e2041465c806f084202b40e68c5d08b60bac0e08cd10952332c66682fb1039116e0368ccc861711741d092ae85d7308c28f81cd18ba3354251827b0c0201ec3a541cd884201dc0e6878a815b308c083802704f2147c66a8271015a31743bc8ccc815b008400880d301aa308c083802704f2147c66a84a304e209ec3008105197201ec037874b0042004406981c1036a334465d8d9f22662072037c02718460bfc22d82eb19aa0c2c13c806f196e041c28f406f85fe0084008877f05d63354013845b061609e435080d304e201bc66480b701f202b403a8c5d02c200448e0813f19a213d427d85a5199e16ec60f42778022401409e814519a213d427d85a5199e16ec7c240ad85fe00443bf82eb19aa009c22d830b04f21a84138827b0c0201bc66480bb015a00a400d877d1d861f0c3ab842704ee10ac00383e507c2334427a84fb00d6332c66385a5199e317432d85650ad2299c56a90d31b190c2e1758cd508b6308c18584d90a3d0c2e1b282eb19aa116c05b80ad05fe03e4013827304f60c2c6618305198a0dc465b87770f07144462e477782c221ea185d151054e32f462e801319990bae0378cc90efe116c05d80ad05fe009c3438313061a0c1c6628cc119860c2c66583e505f60dc465b82eb04e60a9c62e8cd302c218147e242eba0ce09ac33882ea85f7332413c82711e0a180413d81cd197a0bec62e430b8626331417f801107a21dfc1868cc10cca0c1c6618313198a1a1c037845b015a0bfc0138c2306ca0dc41b986eb196e042465c862304e6454413d82a7197a317401981611fcd01be3bf845b184601bc66581f719aa0c4c1858cc483ef00a401388110c3e197c0fb430b85fe0084008806f1996129c06988c500de332c3bf830d1982199422d8c2306e61364375406f8efe116c05b80ad05fe03e401384550f060d941858cc506e201bc65b877719aa0c341838cc119863b548988677197a419c139829704f631740b080331fd204f23bbccb70052187c67484d50eee042a185c77f08b600a4611831306163354660861f0cc207de6958ce880df0e843c1836508b602dc07c8371196e01bc62e80771976057409e87750f0207dc25784ad19aa33441868c9b198221161d88cb883ef0bfc01080112572034a037cccd016e1e0c22d8371196e0d9407c8161027a3b0c3ab806506c20dcc22a82ff00520084013801103ee335425790970c3e034c13d8ce923fe4b1476584d50a4e01bc07b41f78efe006c0138687061a197466082c70f92093c0fb478388aa1dfc22d82ff0052006c0108027184609e413888110bba419c310827b19aa197433a8cd3060e330c4738f05054e1bac6668cbd18ba3a540198f97083e331a3bfc45b05fe03e4010802700221e0c66a8313061a0c1c6628cc119863db476983b107420b9c65c8cbd108a09c413d833d054e334c0698c5d006633341d1864319921d4c256877f19363342422c45b0f0633541868cc11eda0c4c66283b106e21fbe26c810a8f0f21140a2478388b60bfc07c80270f0612bc25884ab19923344665878704f20d943f78cb70a024014422cec521911fbe013845b05fe1e1c13c8c23020a041c1bb8371198a426468947bb820a0dc41da47878f0612bc66484ab19960f942588cd108b602ec07c8c230c02109c3dd87810f0e0e8464d851f021232e23c3c7830c0212ac66584b119a212bc664845b05fe03e4013801105aa33041858cc507a621141b287ef196d1aa6354834304e51e0e17f845b18461364357851f8c2e3f5222dc2ff0042009c0088cbf06220c0c1848cd51986))) (q (ReplayFast.packedGroup 6 0x3a9445685ab0e12203c31a88b8820b00a4057843f09ea021c65b806f01f2041409f81f71e6d041604387ae81af0ec466040af81560d940438cb7004e034413c836b197d02ae0438cb700ae01bc07c80ab092212b425384af19a2332c6668cd5038a01fc03687711eae1f4427c8ccf0882331c66986b3108502ae04380ab1d861d5c1118c5d015e32fc0828cc3050a058c22080d7198d0a16969917119a506fe043849719a215a42b2810a820b009c0088c23020a0c5c7da92a1037e3332057c22318ba02ac76187570ef63c5403781c9050a330c0578104844702ac3be87d100ee110c2228cbb199a333c22c8cc3020a0954111428580de1f84002c00500d507261438545000b001412c40ab810e32dc014801118460a1466282eb015602e40e281b7037a04146688cbb1972330c03b810918ba072465f8287063e10fc17d90411b3e02b60568cd4863f021c65b80f909ea142c0b1814085f70414661806f00520044611843f0c02410412f8cd50f3a1adc3e88fb0839302ac19181c885d7021c65b80f9027a03948734285810e32dc03780f9005200840e19199027a13d421f860101ca31740b1815b088232ec6638ccd19a612fc01a806d020a0a0c6618cbf0d720a7c30f8f910d9220e4135887c85070a3c30d8f3481cb01dc22280e5197504160438cb700ae01bc07c802905060c5c18c8315197e331466081c300fa041422d87bc8507021c65b806f01f2008400880d30ed6035407a8c5d1976056c0db813d1bae07de7618001216107260438cb701f200a40138c23038a06dc0de8cd1197632e403b856718ba0734139843f04f613d4285816314d63e4a0dfc49319aa332c30f81f70d5105de0438282820b3cec3cb81451ffe467206bd06919a5021e04380d719aa0c6c6618325197e0a141938cc506423304814808701ae33540828cb9064e33141908cc1074a06fc07c81770f29035e04381c919860c6418a8317198a330465f82fb0f2a035c30083672339035e17d8795010e07246618317197e0c64662831519820bac664836701ad0bae04381c91986041418c8cc501a200a421f8ecb05d50bee0828cb9010e07246618319198a0c5466083a5037e03e40bbc78102ed072604381c9197e0b46191842283930f040df8087020a32e403d806f03923344252874b25a6164c660831f23b233120e4d2a125a606fc0e48cc505a2317403b92d085a306fc0828cb900f601bc04380d100520b44664860f23b10b4628e843f0c023ef20e4d2d305a2334a0dfc08701a2030c0828cb900de008405580b9038206d40df8cd11976331475d807718be0c8c66a8c5d198632fc14381c902ce33220e4c011015b3d9c6694087804200440568cbf010e034c06a8375039233541d38ccb074232ec27e8cc305f63ebc66942fb8042004404380d3074232ec6cf81c919aa13f466186b709320dd406a82fb198a02b465f8105197201ec1e9929e8743072466a92a107410f4e0e48cd5015a1d2c65f43a1820a32e40da80ad197e072466a874b015a32fc02c8105197201ec03780210022021c06980d5017a1e141ba82fb198a03e479a836507a60e840bb43e380ee059c62e43a78392335424f80210022021c06980d505f633140568cbf00b2041465c807b00de03e41d38cc907c6052476583d319a20e840e08f1d19350f8e1d38cc90392335424f845506ea0084008808701a6035417d8cc5015a32fc0828cb9020e01bc07c8029087e18041f1925519a10e9e0e48cd5015a32fc307845c83930dd400882fb198a02b465f8105020e00a461185210c1a332c30881c9093a1bac33083d119820d940a48f0f0f2a1f141d341c980220bec0e48cc48c23308c008810705f63314290860d19961804820845d1991183632f81c90dd514861ba80210022021c06980d505f633140568cbf020e041403780291846389c355860120821ac4664845d199621ec23784710fce33341b2849509763fd412f445d86ea0084008808701a603540568cbf020a32e4037849b150a06d465d80770e9231721f1c05900f6070479a80bd06ca1e141e983a119350e9e32685dd08ba33a41f28cc886eb021c0568cbf0ed2334a185c65f10f507261ba83d0810f02b465f928b015a32fc22d80871982124402c8105197201ec03781c9199212b425384af19a2332c66a81c120ea193c3b887530f8e0f8a0e4c0ad197e116c0438cc10406124402c8105197201ec03780f90392335425884ab19a2332c0e080bd0f7a3e343c28f510c1a184464d90c9074e3e3a0e4c2030922041465c806f235a183c3ce85930f8607042908cd107ca12a46654087892202b465f8105197201bc04381c1036a334465d84b1095a01dc66a8cc918ba183c0e44087892203140568cbf00b2041465c807b00de02f43b787bd0ee21e1478a87d91ea21f1c1858cd5010e129c2548cc90c1e148400a91ad04f60f0466186af0c9a3c6c34a46af804e0b5416782e706c600241a645218922109a043c105197201ec0378491015a32fc02c80bd0f0a1dc43e3830b19aa1ef47a880f9004e332c29082d50742326c04345219996124403d806f00b21dc43e387bd0eaa19341f1408799a212b4664860f010d0f8e248845d07ca0f8c6648cc70886110462e8cd31c420a3c7c9430b892203e401384af096212ac6648cd11996326c1f2830a85f7) (q (ReplayFast.packedGroup 6 0x13d40a74087807600443bb814e80df0c5c138806f199209cc1f08086815f0a8466940878c02334c666806d092a2282037c31704e20dc465b82730e1e0d9430080610076308c84b903d039a335466982972542239c62e802d02c20a84666802f00da1f247f387590eb632e43ef87d1209a12ec6678441198e15ac6a940698cee0bf201dc03b19921ecc66680e502723354111845b01c6021c65b806f01f201a465d81b705f501a601d8cc9017a32fc010813919aa02bc6688ddb198601a403b8c5d0f1a43a2034c13919aa02f465f80af19a200840348cbb00ee376c62e8287198501a6072813919aa088c22d80e3017a32fc01d8cc9010e32dc02b806f01f206dc0348f370f7a31740af8f5105d504e622d80e3007633240438cb7003604e46618ccd02ce09ec0bb8cbb00d231740bec0f31e4105de0b3827b01ca02bc66880210272330c07180bd197e01bc01d8cc90c1e01dc89980f518ba12a4775834d18d60a0466586b10f8232f43ec82e718321a520b3c03b199202f465f860f08b6038c0438cb700de06fc0db83e3197504e601d8cc9017a32fc307845b01c6021c65b806f078206fc0db8cbb00ee31749538ccc81cb038c05e8cbf007633240438cb700de116c0728cd50c1e4aac662831919863b1c66640e581c602f465f8087196e01bc07c83270642331466081c306da3f1a071c45b007633240438cb709f6333c27a80bd197e02bc668806f01c606dc65d807703ee317466a828b02cd038e0438cb7017a32fc1b5803b1992021c65b84fb199e13d40578cd100de03e407180e519aa088c0fb8f851bad039605e8cbf007633240438cb700ae01bc307817d0f7a3d443cb826081c702bc66880e5197205dc0718cc3018602f465f8087196e015c037801b0f7a1e5c09c8cd506423304787827b050e3c8462e413980763324037860f0782097a071c0bd197e00ec6648087196e015c037831b062a3354660860f00fa09448ce40bd817a0c74660807d00de0c5c66192d3010e32dc02b8323198a070c3b887c7064a33540578cd101ca32e401d8cc90ad2222c66540ab8156058a05ec0e5197204240438cb700de03e401380111846116c05e80e319aa147c111827906ca3d5c0e182d51989038e05e8ccd015e334422d803b1992021c65b80f9004e095c62e80691976038c300842b0f7e1f0c761875b027209c41b28161028104e60438cb704f604160b08f9281c7095c62e803b19920084013827304f620748a880e3226502f666680af19a2116c0728cb9007633240438cb700de009c0828139017a335412b8c5d0ad2332c03f8ce30e6a180413940bd810e32dc0828139027602bc668845b0076332402b806f01f2088c25880bd1d8609da082cccd08b6039465c8109010e32dc03780f9004e308c0828c5d00ee32ec0db825719aa147c111827906ca375a12bc03b1992021c0138cd3052e07846614105807633240438cb709f6333c66680af19a2116c03780f9004e05f408281b71976095c062828c85ab06241e7428d815e33442dd801103f1095e27a803b1992021c65b84fb199e07dc66a8021226619220fbc4b111ad05f60578cd101ca32e40bbc07f2295041602b8dd70ee21d9c1b287c3000e09e430087e8815f039465c8109007633240438cb7004e308c28080af197e05dc191817d06ca09e4138851f04f6335408292d319863c141538cbd19a63174019816119ed04160728cb902ee05f41b28027015e32fc19182791846042428f8f5f198201f466a8271010e32dc0e2803b199201bc082417d815e32fc0bb8323010e32dc0e2803b199214040728cb9021201bc07c8027184640143be87c308b63d5c03e807f001e3304665842d076218047b682790cca0dcc375417788b6331401d8cc901f2021c65b8177200a3cec0578cbf038a140402b806f1eae4634660831d04460a32057c0af007633240be8cd50c1e021c65b81c50a0201bc07c845b237e3d5a0bec1f71986021c65b81c50076332428080e5197201bc07c80110636116c1118f5704ae0d941b68cbb198a03d41e4817d03e1088e0728cb9004e01f403f8cc10446332a12bc45b010e32dc0e2803b1992140403780f905f507de0438cb7038a00ec664850100de03e496981f718ba01dc65d82d519aa095c17dc15d1e6d0bae3d38cce84af009c03e807f1982332c12b86631f490b569698087196e071401d8cc90a0201bc30783c1037d095e0728cb90762163a0fbd2d303ed088e331818905a907de0438cb700de071468041bfa0ee2a0c21641058e6a3332072c175010e1fba055c5bb03f100ee611803b015632fc26c81cc815f021c1b58cb68157021c65b836b015500ee6668029015e10fc26a80ab06ca021c65b806f0042308c0fb8cd10a16146c01d8c5d02c603940db81c3037a32ec6628cb918be330c37591050b9a0414660413f806a3e5c8a5410598ba333c0368cd308a645c435c829f07f61d643d687df066a0b6438c85f30c95039601480af087e07dc668850b010e00ec62e816300da13d465b806f01f2041432b81bf199500ee01480af087e07dc668850b199e13d40438cb700de03e403b80e51976334c0db803b027e33543be82550fa2095c66141f780da00a4057843f09aa13d40438cb700ae01bc07c858b038a125c0828c5d00ee11140728cbb19a6333c29385c31e6e) (ReplayFast.packedGroup 6 0x1444661831b00b21a740694005841a332466980771976095465f860b000a030c06280d501e61da46618ccd04fa0c0c24a816719062a12002c20d1992334c12a8cbf0c16008c66a8077197601740088277000a330c18d8225199a034c665849509620f9466884271d5622b2002ccbf041a334c02e801105120a34069800519990a360118cd500ee0a3465d427799a61ac402c916d198501660118cd500b20c6c1a642558046335402c8cd300ee32ec02e8011064a22248aa8d310bd64b346608cbd04aa034c66682bb04ee1ac435c834884ef01dc65d802319aa33342588cd100da01f41068cc900b601647cd83011dd6330a12ac07d041a332402d8cd301aa03cc6618ccd06020b641498495161d08360118cd504aa330c1068ccd00ee4adc65d4219a57e32da106c02319aa12bc02e801101a601dc65d802319aa0c9c66282550fd9008e02c8cd300ba00ec01186010c0e181465f8cc922aa3304666806d09321acc1068cbd0082081401683df07ce0fbc66392711995083666980230c0a33243038cbf0c02016410680c3206a09ca106ccd300b2008c300860519923334359849900da181c65f915519820c3403b8cbb0022110c2228cc7199e16bc25e83b70f9e129c3d68fb519860a4c0e8c2d90669008e6668023199e07446648cd303c2330c359806d00ee32ec2238cc7017a141c7a88cd10f9a122410640238432203c0e88cc919a61acc03684a300b601dc65d91ed0f9a1f447a8842708560f9427b8ccb19a209dc25480230ee108660e88cc919a6078466180f30d6601b4251868700ee32ec008862b1f6a08646638447199e47b43e68f51084e10ac1f284f70fc6332a10cc1d119921a1c3158cd30022078466180f31f6a1acc0368077197602f42838f5119a21f34254820d9086332a0e8c1d1086e07446698ccd0d6601dc65d84ad19a216b41068bfb088a170a106c68703a2334c66686b3041a0a9c03b8cbb095a33442d68297057e19f433c8aa917e2086417242bf8d0e1b143a0839917f90a9e03b8cbb095a334466685ad00b210dc52e8a51052f0d0412ec745248908360e88ccd19a61acc343805906521b24106843714b908361948ccd01a2334c1448cbf086e097a0e8ccd303a245ac0e8801101e63ed49458cbe83a300440e88cbf0a22330c0798fb483a301dc65d820d19a2097466287ed041a334403b8cbb03761294011805d002203cc7df81d1198109762528cd300ee32ec00892a519860c643b5420d99a6008c03b8cbb041a02e40dc81b5198a32e4473855e841b0834011805d002203cc7df876b19820c646628f310f2a3d3410183bd057e1a440e8c45b0b25016622d851119860aa465e82a7197e07fc079827b19a601dc65d805d0076004414b876b0922016405b8311061e333466a8cc504aa08942588ff71992332c66883e50b5a109c3df87c10fae3c5412e836505ea165202cccd30022144466182970ed612441538cbf04f601dc65d805919aa09542588cc919a2182c0dd8a8480b3334c008851119860a5c3b58491054e32fc02c82a9197a09ec03b8cbb0c0e46bc3cb82d50f7a06ec66890ab095a33340e88cce85ab334c65f86070d0e01fc40787ab19950a5e2888cc3054e32fc13d8cd300ee32ec17f831b06320c5466a8cc51982181c0dc92a10b250a36193858e850b0c8431542818f86480213ec303092a182c95a87cd1ea21e5c80d408d892a06dc0af84fb011a003c8eb408d82be0232112c4ab044909de65d81bb036a466a0b3c077197600ec2d685af20c63342046c1b709f6023205ec4951ff100166648cbf000a32f413e8cd5254e1e0a002c30300da12441718cd5095612c46658cd1000a1e345424005807600440dd81c5197632dc03b80bd18ba43243e087c31e2a1d6c0b38004816733542558ccb096233441f2807f00b601b42488253040a082c65e8cc1060209dc059876f0f7a1ae43d28f51057a1094213865109fe184a13bc26120b9097e66186b925a612bc2538cd51996097c102820b197a330414987a884bf129c66584ad19a212bc66a92d3007609e4139827b04c2097c3c14261838a071c683425f80aa01fc183849111a23e44892802f07ce3b02128c06519a2125c0369151197a00cc11184af094e33546658cd305321acc0358f970eb6331c3e884bd0b524b22032c4ad0446094466784ad00c201540088cc304be10fc28e8cb702c60a143aa826101a60194669426180da0c8c18e8325198a330466a81c300fa191a12fc06d00560f7c1f383ef198e332c249825f04f645546988cc119aa1adc938425f87ce331c01a83ef19963e5c12bc6b919a5094625684410a16331c54380351996334c1118cc3053e1ae47cb422380223ed4009c0f5197605b48a88cbd006603d465d8ccd01aa00ec111920d1d2609ec0098cc100ce335428b875b0fb632dc3e888ad205e3342111ccd301ea32ec11186dd196d088e06a9151197a0a647c987530ee603d465d83650a2e3c946608cb907ae45541058cc5067a440a032ccc3053e019429780c3017e00ec6118a9507aa33141b992c10566098c88a845281bf00cc06a80df00d632ec14880f51985055601d801109ea13ec65b837102a905de143830325a600ec00887550f2e3e4c0e4816302cf0d940a64139850e4b4c3f540e5996e070c67840e382e63e4a05ec03b0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32dc0e1802301aa0da40564015998a005465f8077010e331c01d807d1982082c03f8ccb004602fc8758cbd00f632e4005800106ca003465b81c301aa001462e80ab198602b40b180af0ea61dcc2208cc9200a15a466840af800a3174148806b8046035403540ad827a3c648a240ab801a32dc011800518ba03d40098cbb04d6056c14a87fe810f01dc005800106ca003465b81c3004603540028c5d010e330c07a8cbb02b6454c7c1408780ee002c0068cb70386008c0438d9f25a1021e1b2800d196e001462e80870ee6058409e4087800a31743a9829b02cd01de666800d196e070c0028c5d06ca01dc7a28cc280ef008c0028c5d001a32dc1b280f5002632ec13587ca802b00341298378801b008c0028c5d002a03d465d816d016601dc7918023002a039406a800518ba308c04383650e2202b465f80ab04f60cf47878cc1001a0c4466a86270dd6472c28c8cc8801b02b465f80771e46021c1b280ab04f63c3c6608023002a02bc0728711016603d465d80d5000a317402a8259001a1f941bd81b5108902ae0568cbf000a317414580aa816733340728495092e4afc66440ab815a32fc043836500ee3c8c011801501ea32ec66680d5000a317402a80ab0ffe3c3c3aa8cc1015e02cc66281b9230e0c3c32386010fca33548d284930cc6332a059c0e50046005407a8cbb07620d840d488210a9e266a057c0ad197e01dc791808706ca3c3c6608023002a44c465e91eb1e023312056c0870046005407a87dc810f004401d814c80ef008c00a80f51976039406a800518ba00ec0088c230ea602b465f80130e1a01dc66785091df602bc7b58fed010d02be011801501ea32ec05686dd197d01de0728023000a317400a80ad197e004c386875301ea32ec06a80bf0076308c0b780df1f0201da056c753000a317414580ab8046005407a8cbb01aa001462e816d1f2500560728015199214746688513199e001462e8cc3015632fc0bb87cd199a125c2d483fe802b330c0558cbf0606001462e828701ca13d405687530f723c8c3c6825b002a10a2056c03b002205340028c5d198602ac65f828701ca13d401180d506ca02b4668850f01c502b6181800518ba0a1c01184a1015a06ec65d8d9f0c860724003903b0f3902b601180d5016502ae6618011007617140a6408784f63e4a011c03b002202bc66481bf004612b466881c5196e053c0df80af1992008c2568cd1038a071c65b4023837e001462e8011015a32dc0e281b719a232ec05580af1992001462e8087197e06fc0568cb70386331400880632236330401187531e4640e2056c0ad01cb00ec008814e8047001462e8023010e32fc14392d31f25038e0718cce815b070466281bf01ca02bc6648063000a31740118087197e0a1c00881c7196e07146688ebb0159071e66680e5015e33240438cbf0046001462e85130a3a333c66885a902ee1f341ff41c1837e02bc66481c3038e08620dfc1c1198203940578cc900c6008c0438cbf0606001462e828725a6015400881bf0f7a01fc66584a701a60c8466a81d10c02186a0e8c087197e1d2c40741c181ca008c0438cbf0606001462e92d300aa01f43de81bf800a31740118087197e0a1c666875502ce331c0578cc9088205da0b3c0350c8504e60db8cba81cb33343bf8cd10046021c65f830325a6001462e8287037e04e40728cc5015e332403184991d76335209cc167015e33242858ccd000a317405c80af1992008c0438cbf0926332c09c8a86837f02bc664803b0022053c28e81678efe3342059c78d037d02be6668023010e32fc181800518ba0a1c96984950f1a1d22043c08705a2008a043cccd00c2008c194800518ba0044669829f01a6021c12f8cc903c2335405984b1095609e46688ccb06ca09843e985010f0e43240018222810f334c04384371991021e3008491000a317401186b90022078466a84b1095633446658f4b1ea21f3495a88ad0b4e07e465d406d86020742011ccc30046334a02fcfed1975008e0028c5d004618040b3820d00460044303860b19aa332418d89a48047008c0028c5d00da017c65b8161101901b6011806100be27ec0118061000a317465f805f196e05841b588028047001462e82a1004633540028c5d002202bc0e08cbf0c560c4403680d308b60c646628087196e070c1b692a10505070605780111f6a10dc6648ccd000a317401d8c23038232f478282050e1e445466380bd006a088e3e1875b0c8502be0028c5d015e083665f822322a232f40e08cc904a23332101cefb04e507060028c5d07463332057c02319aa001462e8011062201b47df80d31982116c18c8f31198a3c8c3a980af1992128c3a440af800a31747c9806b006a021c663844102c501b6188800518ba124422d8749199212b42538ccd19a2332c35990831a0a07040e382031972331466083b1226207fc65e4023800a3174008831b199a034c0368491095e12ac2588cc9199633447a5807f0f823d4478a80af02ce36bc0198cbd22a2008c65f4167800a31741478299197e454465e40af999a001462e84ab199612bc6648f4b0f861d6c3e08f151ea201fc2588cd1092201b418d8023197e18740b380af00d5059e0028c5d0076308c01a803300ef331c65e8059840a4452011c00518ba004467f884919d63312002c01100ba008c66a80050f6a) (ReplayFast.packedGroup 6 0x1baa08ac59b02f5043e01582cd05a60c848ea4105a4fe128c3a740f7804e006c12540f58cf61d1474e40e58e8a41ea071c67d046a0562070d085012a429c8b7882a81bf1a6c80e40d787fa17b205fc5d510c502f61af90db047e052401640bb8da6137205cc5df0876188a05bc029003e04aa059c0b3022604544de40b393c2044457940b1957e2abc25a8a908157470c05585410a862eba057d237247102b6152912c8157470c5ee91c30a7e2ee2048c091130625b42988978812302444ef8962812314f4087408792a6255c29e895e80ff033413940778c5e1aea037c06100b101b663a928480d7047487040698de61cca033c40b1a81019633b866680bf2e9c367405583b6169201dc467205900d639589ee80671a0c687402f8dca0dea011c681046e363200ac3272269004e1df8fb680231cac0d8400d8d06002e2bd848e800b1a9435684ab0cd9000e33a90668003003465b800b1f5a002c1b28011197e00540068cb7000a31740018cbb02b6000401180d50076004c7828cbd006631f40338cc10ea6082c3b98035222e307a009c005000603dc011400b802232fc0068cb7000a31740018cbb02b6000401180d50076002c6618301060a33046628cd3041645c401a87531fde32e2005c011197e00040068cb7004602fc0028c5d0076308c0098055198a00bc6608c7d061a32f466a820505461874005402f80aa33140088cbf002a003465b800518ba000c65d815b0046035401d820b006a32e47f3802f006632f415182e721bd01560118ccd002232fc00a800d196e001462e80031976056c00080bb016e035418987b719aa019c3a987d518ed00d689d91030afa0242008c0010046030c008830f06123314660803524e632e201ac00d196e008c00a800518ba000c65d815b01aa038200ac0052025000e0008023000a317407a8cc306060c1465f8cc5006a000c1488015197900d6000802301ea330c1828cc5060233041838cd5060632fc05d80b7001a32dc0028c5d006a332402a8753258613d40aa8501199e07dc66840558046001462e800d196e0354082403580020c14662830119820c1c66a8303197e02ec05b800d196e008c06a80c5000a317401d8c230c3e3a641b988d902c213d488492c30ea5000600080b9001a32dc01180d5000a317466692bb0f6633240028c5d092e12646688cd50c3e019200ac0230186081413d82730e1e02fc0028c5d0076308c88a829b198e01bc6614001804602fc0028c5d0076308c00a805f197e000413d800306e60a6c14a8cc3197a0814005c05900de331a001c27b000a317478386028003003465b800518ba05840068cb7000604e400180ad0eb21eb43a987b90f3e003465b81c519a206f465c801500be32fc00080771986008c6cf800b06e600d46648055197a01ac660820b0762440c0348f6c80d7008c06a82bd00da193435886b7221a335202ac0231b3e003465b80c3017e001462e803b1846081402c8cc7017a0f848658601084a333c13984f5103a07dc66a40358046367c0068cb7038a33440de8cb9000a317461180650ace0732005c0231b3e077c00180ad0eb61f443ac87df0ea61e7c0068cb7037a32e40e2801500be32fc00080771986030c0088f5f1982002c65e86a70c02334c35c92b5209a16ca005c2011eed000e00a805f197e000403b8cc3001a32dc01180d5000a317402a8f2b005e000c01a80331bae331c65e8365015500060068cb700460354061800518ba004403e807b016200040058cc11972019c1d887530ee63eac09e405f801a32dc945805f197a07fc03587531e460dac12c406b80be32f40028c5d00664a2c035405f800a31740068cb702c201fc661928b002a003465b80230186001462e8011010e017c0de81c5036e32e46688cbb1b3e02b43a98f23015e33249538cd50fce0d941e78f0f01ad02be011800d196e06dc65d8d9f038a33440de8cb92516031405f800518ba00ec6118567015e331c12b813e815f013c1f3802d03fa3afc12d851b0c021d8a056c02301aa0014832405fa516017c0114087801a32dc01180d5000a317403e807b0162330465c8d030f3501fe0068cb7004603540028c5d01ea32ec0db8d0080ef003465b802301ea32ec0db805f81aa001462e80551e1500560068cb7004603540028c5d198a070c02f8cc301ea32ec0ad8015197e1f846444015801a32dc0028c5d0046017c66180f51976056c00a8cc501aa3c1465e803300ee3cb4033800b0c8901de0028c5d1e0a32f40198023001a32dc07a8cbb02b633340e180d500aa09ec88f8cc1231a1d543e4405f802a001462e805f05220a1c0438cbd040a32fa02fc02301aa001462e8055001a32dc66281c300ee1ef43cb87e50ea6017c65f836d0391017e00a800d196e33140e1800518ba015401180d500ee1f943a9805f198e01fc0178033197a02ae1028023018602fc0028c5d007609e4300802d1d620f9c6658cc91f2a334a03fc00d196e33140e1800518ba015401180d500ee3d1a02fc00518ba00d402f4077802a33140068cb7004602fc0028c5d007601f403f8001001633046658077197a081c8758cc7010e017c3a9877302c21722043c0230186001462e827b050e09c465f405f804603540028c5d007600440b380671b3e017a03bccc5000a31740068cb702c2001462e800b001a)) (q (ReplayFast.packedGroup 6 0x57c00384fb08561efc76181650281001e02b800719f636dc70a8ded1c1a01e40de829d05f5001e0db815d027a1dd43be875f0f861f44213800701b234cc69c83391a2d057e23880d5018a41c443d80550b4e124425c87cd1e761ec40af8e4507b6380a0afc15f1bce059414e8719073d057e0db815f0279124670083db1c850dde299853d14850bfe24a849909263a0a13ac5a50ae909861cc88da83d736041ed8d6c81fb298c1988a0c811b126435b84bc801f003c12f407d894646ca007c2a5040a01040078f1f04e5003e137800f054a01860208205204a1014030400f888e110c288807d06ee04dc07e815d001e3a2c74284fb0202374408182a5040a01047908fe3018634d42f5819104c220c4472811d0499003e07e810101f214441bb81b700fa0d942238443054a04f479d8789001e3a1c6e785af03d63f8c694400f81f206dc1b2813d0efa1f0c073810302020a94020927d040a125413a86010856109c27d800f011a147c7478ba7060e395a13ad1551b9209d207ec07d05fe1242046c1b7092a02346eb80fd1ba5124602082a51e410bfe152804124fa081402e80c305fe44521bbc07d09220ddc5d38d8489230f6c2884377854a010493e805d01fe0ddc02c42ff8e1e17aa138c0ff1e7e053a03ec511054a111c2218205223e3c141388f07223a0bfc19285171b56368c6ce8d8f092236146bd849901ce1adc02d81b900fa14aa28bc5171c8e0f6473345178a2e0f64729808d1cad145e739808d1ced144622182a51f8638147078495088e384c020927d040a01745d3825f1e423f8c6f783650186035467e85eb00f21c3c88a80f901fe04040818d731b72147c27d81bd1c2e0c1c7ab45098e1e47cc2ea903d007d141e70b8e050c1e377a0e7c5cb039e1702280c393074913fe4cb8391163d13f65fa858d17c513e627c8ca50d6e32ca27cc6b30d6a328227bc1b71b6912fe6378c7b036e31b225dc4ad1aea06d46b144ad837a06dc6dd44a9858e3faa0c9c3d707760f540c98874894b14cc61c406180c200b4139827109b220c2250c1890fdd12763789026892f002418f44919b4e16bc6d1403f80ba00fc9114489830a168c42740438086107a242c4d10a4d11de37386e50ade1cc4334445d957e294c55d41198bc611b433740b3816623bc08c893088b7116c22e89470a6624ea22ec5350a822d1222dc939166a14ec5a0445989322342216ce8d0d6a3942173c40105cd090e3a285810d9e122c077842c81171a04121808b22dd10b62458fa309090b1616285e51fc9000e23380028137133c04d4429a42a1ba48404425858a17941084423881a0c7220cc02d0bca32420a5c59f02950ba61e7831905d1090e12185f687bf47f41ef4243a14e090c2ff4409877a27021ffc227046a00b21f2c7111e22436a1f1c4c9119d0f861cd892482230f844f1811302222bd21f0c96d11e2046449943df95b60e444a843d3961a2c2a1e8c3bd0e761b547ad40d981b202221e6c3cd1bd61ad470843cd8d721acc6f843c9980614fc5eb43c1a3520f041cd89be87830e448d443b7876e24241c88a1c876f0e3c1cb89308137026c09543af9302079c47743a79806079c50143a5873624c21d1c9a916210e861d08a170722240a1d0c397071e24aa1bac50f20b6213a1b9c17521850db6396836993160e44589418b831615ca1a6c3c31ec507ae0da81ea84b71bfc12d428987ee3b8a13ec28904f90236073808c8693118c927433d8aee0eba19cc4991f950bd601382f481731c3405c42ed85da2e2a191c70d22250c7e2bc90a2863b19cc815431789924792188c05d210d0c3e2688fa0861b3bdc65843098ce23542182c67d06710c06402874c85f712644f242f58036371a175c01b1a110b9e2bd8de085c71bcc8c242d9992e28c216ac6670cda12bc6de42d180963bba0f5c0d903d50afe095812f009a3cca13ac27504e60d9417f8dd6857b0c843319088857719e434e843711a90a9e092811f15c90a7e2c083cc80331d1400c4291852221ba14bc6f923b90a461488296853719fc20b840911261ba42ed91b90832386214cc27322a2176c2fc42978e462bf214ac4530ec61142148c2950aae0a445784295925e0e2c77a8aca85230a44583892f03d22192149c5d50f1e188c192828c8523315c3608b1c851f17342f6428d89621aaa145c3d50d790a1e11b8a58850710e438684c90a45039637880e484f3044c8c442218996088480341ff83fe3a4c1d9427784ee30443478c1284ef1a2c3468c0e84c31c34294425f854a3f2212dc5d30d1e184a12ccfa108d6034c12bc5a302f5095604282e484a31034449422588ce487c26c812d009a011424642238cda199c19086ac84331a3403b420da4561b3a105c58509d5081e29480ff0591080e0c0805284030df41bf8323040507fe191827883fb074c1e841f98aaa1c920fbc5a918590786298882c83a33f7480741cd8a1e2a3a05bc0b70bce3b7400e812a83934a3c8ba81492255071e65684751955071666c8d9283870074013812c8383030c45f41bf88f211dc72541bb8246047457241b188f211dc73541af93ba06bc0898119125906be4b3811115dd011e0258047035d05de15c87f682df0ff42704167820634ba0b1d0ff15a1056e8f18fd682b3382423b8cf882ab136426b8ea6827f1d1487e41398de6) (q (ReplayFast.packedGroup 6 0x1741148ac10bc6057a0dfc407041506de02e81231a9506d607f814e834f35640a74159838e31820a2cc7902da35ca0a1c16102ba323a0a0c577027d04f605181a8826f08ec9044063934242da02ec13700c6017409e814107360e5c1c8883b10e60d7c85282130476233446185cf214217ca0a0c137027a20541cc83930ffa20041af90a5042608ec40688b7101503e63a280f8827b04f41c6839b100504f643f838b102904de8de86c10e4620241b788770716201a07cc67d00d103a62bf926081b7041416583b881ab19fc20b8585228102b620885571dc21ca439588c6811b1b9437385571d9d01f673d8e6f0c9e38c203dc5db040a17e2010c02900420d84685835e80c3069c10b405b8d661ae472c40598b023f6202bc07d028500e62198448800f00e40038061089100e615281b5000e010493e820500ba2e9c12f8f21018617ac1388fcf00721b24457867d11a6185c28f81c509ca156a01cc041054a081493e8007036a3f0c12f8f21018617ac0568445174e1c3c02c82711f9e0b5c30080d5018a0d947f1805d00ae169c007805b01b601ec34386230bbe2b940dd846f01f203a40468039036e04dc3be815d027904de24c87c30fa212f43598e472286393201ccde919e600e46f2408d860e1adc04687cd0f9e3cec3d6833507b60a741cb8f251b7103a607483db1bfe09340ac8e0f053a28d2074cdeb1b9638fc68a815d037e064447040db8e1e01742ee815e80f7016409b81b5040a0a9400380411e42030c2f5825f0e1e015c02d927d1f8611145d3837d04e23f3c7f1800f0b4e03141b2805d22ca180409b86230976177c572846f01f201ec06d81411c91036e24d91430f7e3d4476187cd027a05747088df1256a385a03dce4f07b6382a02bc041054a081493e8007036a3f0c12f8f21018617ac0568445174e1c3c02c813706fa09c47e78601018a0d9479f8fe300ba0bbc17c805701b63db403d83b122ca188c37485df15ca03e4074800b08dd03a6256827509ea05143c3877d050239fa06dd2271e4d01ee38791650c4639247038e8903760ce202bc1b5174e0104152820524fa001c7e1825f1e42030c2f580ad088a1c3c02c82711f9e3f8c17782d70c0203141b28f3f00ba1a1c31186e90bba177c572807b0376002c23780f900ae13d413a405780ae0bfc3df8f511d861f348d1814505f606dc6dc8dad1b6203a46d94057873e015c19987650efa413c8d18ce680af015c7218d271d023804183849f036e036a1cfce3d1bfa39f419cc29d13350cce3e887c708ae3494720847906710bbe02082a5040a49f400381b504be3c8406185eb0e1e016409b837d04e23f3c177805b07723c0217fc4a308550bee8d184f7028909c68bb8509043e19cc886424d8d6a1adc70741bd9ae207120dac205054a06d49058e3500b204dc0de408986560ccc55f40398072124c23a84b91ee20222123c67d11a507ae2a9857f09e5071644e9212812302ac04841b5800e0a9410281b4837b001c7f88361048d06d61b080ac82bf1bac082c4d909ae00b206cc0d916aa0e6451440d9871a0e2452d405980b2097c02082a51e42030c2f5800724fa081402e80ad06c203fc1388a970059016612f8041054a3c8406185eb0e1e3f8c5d3800700b222bc1be8eb90e42111478087290e5645dc2478fcf09520be488683b11526188a056c041049a1754123407999b2071403c8cda80b3016402dc041054a3c8406185eb00ba016c03dc5d515ca0404959405b80820a94790825f018617ac387800724fa081412386eb06c2135c01f405984be01041528f21018617ac3878fe3015a001c93e820500ba016430f86170892091c28f8e9506c2314c0b3812d1dbe156a02cc06100b2097c02082a51e42030c2f5870f000e08148f98fcf049a0b5c1b0805b0bbe188a03cc4791b41016e12f8041054a3c8406185eb0e1e03540628fe3174e02b493e8205007e17746cb8da31b0a337c6b98d611b56367403c8039036a12641838c2a80b3097c02082a51e42030c2f5870f01aa03147f18ba7015a001c102805d00c247cc31180591f9e093495985dd0bbe2b9416b8079023a016a03cc47119b211bc6c9847919b5018612f8041054a3c8406185eb0e1e001c93e82050c3210cc123803f06c1016e12f8041054a3c8406185eb0e1e03540628fe3174e02b400391f30c463f3c2ee85df00b200340af86c908de016c2d3899b00c225640f189d080c318f431f83a680b3337403c805880b71b240af82ff09721f347a8805b0d7225740f189d680b7361c6bf927f1af901666b68da51b0236646ae8d95060e016c0da8104801f1a0c7594007854a010493e820500ba110c223800f015a2e9c12f8f211fc6030c2f5870f00b2001c03080ff18a604042ea86171f9e093436482d7023a048475c8fd308e207ac0af80d91abe36a46cd8d8300f606d4183805b08b1057e1e68d671ad635d424a8307053a439206cc3db1b0e335c6ad86b303221c64501406180820a9479080c300c1001e02082a51e42030c2f58443088e003c00384471d720d844104007826e097c02082a51e42030c2f5870f0c020d947f18ba7015a49f4102805d00b23adc07c8c530202040c2ee85d50c2e35c47e7824d05ae0d5c0908ff11fa6001c06c8491093248140a0c3db1c0d036624a84a31caa0f6c708400788e2) (ReplayFast.packedGroup 6 0x10e44ff800906e2034406280cf087a1a7415384a718a20f3c36485e10bbe3114322854f1dd6474c36280bd0e560dd404b8f8906090dc61b886610c1e185c30e460f8de61c3c21c826d04de27fc05c8c4b005a1ba464080d300e2183a2b3c7270a3d0dc62818197001210e4387862b1f161a7c3748c812011002621c870f0ace10f434e82a7094e12cc36485e10bbe19140048eeb06e202f22b3c43913fe497c3798a970d7609b401685670a3e3a6c94946bb887227fc3158f8b0d3e1ba42a78c8101a601c422686a7809e16de02683628acf10e43878c4b0dd217743228c8106e21b2424881a089f7065c38785030e8a1a9c35e869f0cc21bcc39286bb04da49ec30b84fb0b6e159c7d3859b0db9159e37986971dae159c28f46bb8e4a140c35e869f0e1e1aec7d3837a8e4b140c35e86610e4a185c3a2869d0d3e1554379870f0e6b0d8462992928927007c24947258a061af433087450d3a1a7c2aa870f0dc70d8456992928d77140c35386610e1e0e041e386ba87030e0454783b489f713ec10684510892010c1f591108dbf11443f88f208d7b140c0cb8ad70cfa198435e8361138e0d7a36ec1a706f91af62818ad70e1e065c35386c90cfa3c5c33086bb8ca20dfa2b3c56700a51a9e21c854d08a2112427d87f1041a010c7e985ea8d2b04a4353433986720ed2335c3c709221a4a330c19724bd191637486190a59190e3a28aa08b5306dc1b044eda3be13b2106c7450cf6006410685a8855b1cc439586c6832f140c0cb826b138a0a9c34f82ad0b46034c2af8694855b1844374826b054e10e44ff8c810a12157c03982ad009e11320cbc503032e1c3c135864320ae0a9c1c986450a5e0b0c33086478c8e249429d8ae88c8f14cc2a089268c8b0e4c0cb86430e1e09ac322866107c21c3c1cd85030e2a24ac49384c3104e4a1c1bd83bb0b55191628186430726065c238826b054e415c3a2870f21ee15542c5839b124e19144958179124119161de8eec88e30cfc12342c38b0611c486842a78d3a10dc31541978726065c321875c832f0e4c0cb86430f45065e1c982c30b1a14dc1cd81970c8627dc46e419784d6191c492870f032e0a9c910460d88aa0c7a161c64304d60e4c1cd8927058624a2253c671094d140e322860d0c7618c428146458c1a18fc31d84210c8a1834318863b0a0619ac306863b0c7e1082357c59901a519ae1cd839304d61c3c306863b0cd624c2281c39b131d10861cd89088587130c2c6853708420b0c01744218dee3e2c2108502837b05240de46ab88721c441358ab30c22271456e85dd20d63114016828d00e60c6c227804f05591aa62cb88548d4f048401646a1898641e234dc4c311351a5603a92588d2314ec29989648cdb0e6c4b842e183220b82335c37b0cae0dfa330c5770de2154c44390f5057e040462985dd1525197e135870f06fe032c32bc1d70ca3053c325c0ff06c119260bf87ee8c8f1c3c1b0802106be09ac22b837b06fe0c8c74f41978de2132c0cb91b90826102c201802d221e177417a464584d60c8c38786df0c2210e44e285dd0bc200bc8ed916513fe3b0403982af0a561132306c60d0c8a19041cd89028c8b1cb432186352531190e1af823920fa1bcc387826b06fe0bac10b854f207a3e2a30fc149093d063e07f818e8c3b1bcc7a1461b9b7e3a82309c3bd1ec1184613588348b6316342d8460f86be01bc226460d87362622301c73109d517ae26985448b933b342e2c3610b87040409645af873e06fa2d6c465006916ae3a2867b105d0f8e2a383e2890b165c24245a98e8a16042e543c388da199a1d5c3c31dd2162c1d5817521790cd62c083348b3f1a8435180d2894f1a848d384a720cd11e6295836288e70fec2fa4159818a033c0f8407980f205840ac8c6508e611e46314595996a05846d341ab951e06aa2c9c26300590be634182f88b1f027c243456b81ee0d8a052c0ef014915960428cfa80bb01746e041bd80ba06f20afc05d02bd041602e8104838b01740e2441980ba1062168c05d05a10ffe02e83fe8117017404542d580ba0b52153c05d054d096602e8258841b0174106429b80ba0a6a2afc05d1169074602e81d082ab01740aa40bd80ba02f20b3c05d02cd155602e91908a9f0174572454580ba2bb20ddc05d0375072602e81c882c701740b140df80ba037a295c05d2229148e02e90ea802b017400a452180ba493228dc05d214d146602e86e28a2f01745b6451180ba48f2075c05d01d5142602e918289f7017486a44f780ba376a070c05d01c112f602e8f86897701747bd430f80ba0c3a25cc05d1d6112b602e8d548953017445d44a380ba348a24fc05d1581126e02e91e0892b01748b7449380ba388a248c05d1f7511c602e909c88af0174685442b80ba3aea213c05d1d79105e02e8ea681a70174069402d80ba00b21cfc05d1d290dbe37980f486732a3c1be43358d0601a2199c4c30a66226a17fc6f321f90bee2e88cf48103020422a848685f342b435e42ef82020d82047c05d14ce062485a84670ce20ec40e8866b1d76023c89142d78cea119c01d866b0bba405a138d0b5241e1ba414040db8afa01740c082712166048c06d42818af6119c01d904b0ae109d602e810521de00b2138c3630302483c02390c501d9097e375824d80ba3f7210bc05d1849082e2bd8ff2838f)))) (q (q (ReplayFast.packedGroup 6 0x45dc20a883724be08c40af400b8cf210341fa825114b20c74372800d185e106c070800b01aa4a240bf845308920a9482f8a8682ff103433c83f514b20c74006841b185e094400580d525120a6c07086e90dde156c188817f13fe15a4121417f8a1630f2005c6790015003612885db0bb21ba4206831d14b20fd433c800d082e0914120800b1fc60354229829b036e0c440bf810a81ab027c7aa8f64801b094437286e9081a29641fa86ef0402035418884531fc600341c343118622156a06ac67901aa0a6c20e431184a2176437286e90dde05242898311104913ee4f681e303ce25f220ec0ff0256012c2ff85f9083a146a22bc64b0a350cce1af81f506f24544566419b8dca066a144c1490335090e388837d07ca26cc7d3419b86fe0df403d8e3482b33b7462940098336002422b81588013066c004863102b21e84307415983360a2427d80090a0615fc3a280e90aa6073c0ac855f01d2234c36481c124b5066e28182890486066c35e83328d2321c44b8419b8486066c19946178d2248a45d84333873625c44b28393066631620cdc39b033508364e984f70b81066e144850309f611c4121854d041a1cb44748357111e066c0ba8f7286af23a44ac80851231090e28182890e8a002431883570b061b84121835f05fe084c30b839b12b6455c4c642438012090a36ec6dd176614ec4b346e18a06002414483570e8a19ec69d82428d7b160c3a2923a86af18c4281828900120d5c12186170c620dbc35e86dd8a8214cc4b946bd8736256c416897286af18c400482430c2e0a242a6800909f618c41ab8503051208341cd88eb12b61af41fe87fb08aa4142121c6310c1d020e3a286430cf6020c12146c3800e113a35ec92d20fa246a10aca8704291aee2a1853712e5159676e8d2a8513159454682890aca115c2b286bb16c60e6c4b887f511d11aee14487110de2159427d8549072631641af8361045204842958f328cdb0cfc670445787261e8462c42898aca115c1448bbb07262c0c1998bd888af159435e85650512232c33684c311361cb2144c2890aca13ec1c986bb0e5a1bcc1af836120fa08e411484570d26178c0e246bd8736259235dc39b09f60024281892b0de60d7c83e823904524a4c0e28711031205241dc837f0c4e4544364456b92f614f44b242898ad6159437c84fb0012140c1c982890736253449583bd06c20d7c091822908ae453c0b389870bc60b8a144c39b0726253449583bd0e76162c26886f31e861c4433090db06fe4374133826308623ca42f392510512213c3388b748cc30524949456b8aca002494c45658c62002430a856b0c6213ec00486610e32159230ec403094515961cd861d0a9240844ad8393125a0d7c83e87a10472246c0fa88eb014e079c2b24661815e1984057839b12ce0e4c49686f306be0d8411c8229021a071442884e30b160fec1fe86cd12b64a4c7688edc8cd70eec866456b8c6200242b58615873625f22b5c615001218c4281856b0c1f0e4c08b456b8f4215ac30746158c62002405786150c620024330c39b0c3b2cc44b946158c62002430a86178736259a30ac63109f600242818393022e15ac307836106be043422b839b10a2138c2c583fd1a8e118c4ad460f873623aa2b5c6f703ce0e6c4a783bd0ad516de08285748ad70f7419480b5816a1ce227dc00909f60024318863f0acf0e6c48244fb873613ea288c02b003e092a287ca8f06f113ee48186391309095e2688256894f132c2bc848b831604042b9443d818223221c0c6710d2e1b12185c6e922790026004870f05a2198400483058bc2177c15342d18de2132c37542a78d2a0d82137c7310d85065e37b915c82fb0eec8ae4071800e1132022c5670d9100fe51c8537147500260cb870f0a061c5427d8009007e0344062869d086e0a9c28884a70d92188c37485df02fa156c287925f21b63e9c1af836123e20404168403f89f61c54022855b00e209b413781970e1e140c0be88210de600fa022c197008a187492f404580e200240cb870f0a061ba437085df0c2e1b24330804503b60d7c1b0849101ee0b42022c009008a436a038c00909f601c402a8c430b4901c638784391f160dfc022c4390292143c3f8854e801313ec0cb870f0a061c54004855b008a1a7421b82a702fa188a022c4fb0e2a00242ad8503032e1c3c33086f3060a09bc136817d007f0c2c01f927b0fe2057a01fc6f30e1e140c31186c9086601147b7913106c6314c01f802d009a114a022c5030e1e065c3648623086601c43798045005a314c1b040718de60d14038802d0496314c1b1430b82fa09b4379870f061649ec2288449000e3adc01f8362861705f438786c90616491c7b7430b8de60c2c335873486170ed41d98ed3030e1242022c01d00890c1628184fb0e2a00243308381032e156c379830b0e1e186a038c6f3003a006c038830508a50c2e34f86e90bbe185422884490fe23f8c021854f1e4219ec07986cf0e56122c1858189151e3ca485443818a061c3c87b8661032e002427d87150ab61894364838106fe178421e8f17028e01142a7443d829e124407f856a87031c3c31285e10dd21b2487b86f307020f1c1e2876b0922114c4d981890a9e0c1629585b682fb186430b84510fe205f43644045847e0d8c022830486e30f141e380d28013140c27d81970e1e) (ReplayFast.packedGroup 6 0xe4c208831d034e035400a86f7052618d457d892d0a7609042d88b04848310441204293801200340598411034e002c28041a78476069a144c39f09d509062a988850352133411ec4cf02250356208801081670e6c1c9800d001208f4904823b048218d405980d515dd02ce11e8289048218d4004823d063a0fec006920904760e4c05984db15f50906004823d063a0fec00692090476002c1c980b305262bca11ec241001200341c982990c6a08f214cc009001600341c9909512610a4e26d8afe8513002400680d58ce6175c18e86ef0e1e09ac3c783e71b7e035200ac47f0e1e09ac3c784af00290906006800b00121c3c135847f0f1e12bc8b280cb001908f684a892c8167002400680b30457076c2a6811703cb1c4433f80e10292121208bd05110361aa2059c009001a002c0aa80b304760e4c1d28635022d02ce004800d02aa08ac0598635015e08f41af81db14b217343748291160a24b4571868b1386459c0f2858b0ca626e422a8c48847b0024006815503b629640598635015e1bdc1ca895b12fa263425a89c30d1620a41ec86be8167002c100835f0016002452c800d03b608ac2ec823d0d0217fc07083fb07262bcc27182f5016508f60058009001a076c115815507260a445398b171792173432a82b9096e2b62115c0090dde3d0a100d2351782150c4b541db8e221bbc3399209063a0a2404a852a82ab17543084113847a08ac01640d59b1a025411e802c80a722ac2c59136801b002c00681db0016044c006d25f0016002438780d50ce620c4006805304da05542ea86ef017e057a06ac00924be3634122823101a9014e2ea870f0dde1e3c312843700a5076e3208639073a263a0d4c5fb0bfe1ba430141138736044a0d3c5fb06c617642ed869483370de46e68a8f108e03048bc417f8dca1ba4377820101fe053c06681d702fd044e48286351211029e2ad8452811712542ff406b8ab60a52029c70f20e645940d390a8807f0ddc01f4015a2ca0dea006c5d50e1e10e43c7826d001a1254144829313fd003603885fa8017002433c800b11060034045801b002a01ac120902321c10056005800d08e2497a006c009001a4254004800b0cf2003407088d30e8a2e4c02980a706862b5c44186ef0226175c904869901be0a8c0a3861b06f2074c00a81db208645fc09741138cf2234c1a18ad70e8a1bbc24080cf09623474089418f87260f82089c1f10aee171a053c7450cf2153426a828902924a3c2ce848080a70d0c33c80e10e1e0aec135805301a500360048679001a002c56b88d30e8a2e4c1a291a52412497c118824504a2002433c800b11a61d145c9829906c203fc1bc83bb105d017e2a6884c80a7051c1bf400b801219e402f809501c2006c0058411073e014c08f91b880a7002400590af0dca19e402f84111d5230bc15b831d01c2006c04a839f089600a4089841d02922a3c0a384f10e56014c05382e906f5044e004800b215e1b9420882b70cf2017c070844b005200441bf80a78546001c3648ce9089900462bc84c68017002433c805f01c200a438a800b014e004462082f48023029c004805f033619e4070802900361c5400581130ab6063c54780ff002200f482481a8831f1c54089855b0336017c0048679012a038401480a70036063c2eb9209054a12ec1e382d500ea0aa4188c0df0d910a96904867901c2387c54386492412175c2ad8679012a0384081900b08a20b3403a82a50cd20de434c80df00aa05ea008c29508a203146288ce90021063e004867900be0384014871500160bd40534113814e002402f867901c200a400d80950e2a002c388818f02250a2637785d71a55004658a80a30021063e37786930bae145a089c7110cf203840a4837f21b6006c1f284d5012a3d0414482cd079e3c047d38c810e5e028c58a872b0359029e0cd805f0e2a00240058679014e30bc19f8c4101df08dc07782fc814f1c64004805f212a1c5418880090cf2017c070800b0e2a156c00d80a703ea044c0c783c082271c542ad83c1070e0fec1c983e109c6136c0898926870f19e42fb82b708a61b9482c43118012017c84a80090cf2017c0708149025e135408584a10513436c1f28f288337002433c805f01c2006c04a80d58dde1c3c2ea815e80bf0024006805f215e104492f82b7048a066a02fd25f00120a24904831d080a12b438a8009001a497c14492090bae12a42ad8231063a1254120824501aa002c0fa80a700be063c188405fa4be0d8492f80090512482412282410e2a003433c85d704620a6c254855b063a12541bc8387078e0b5402f8f210e5610f48e442d5852a1144062846b05a90e1e9048e1f1e022a1c36f429ba2aa34c433442898012497c33c829b048a08c41288029095a0a22177c0c505290a26004925f0cf20a6c122823104a2090414482ef1d990cce167831518350a2692f80090536090412287150016029c00681f50512156c33c823104a200a406a8311031e0ccc77c8f010d9233a436f418f951e063a188c39b11b618e44754289801219e492f829b048a08c4128800d0e220a2214dc009001a497c33c85ff082a17e40cdc67908ae066a128c4950a3617da121c149040103560578639048603542a188fc848714f4567417f8bb609cc01740ef9f7203bc7b240d5977a18e451d400d8e1e002437785d50cf2)) (q (ReplayFast.packedGroup 6 0x3ad226ac4390e1a14a41af836109aa4a0a30cc61906fd04ee4c68b5702762f9a330cbc70a622f8232fc6590a62294c5f3465994a62f3232bcbff1ec62faa329c62f0ca3173c06b464b8a9a045a324c887022d19162a7910e8c8302ec38d43738df614cc38d40ef804603ba01bc9f706e600da2b4c56915d214dc57542bb83d60aec11683628b03160432087151032425416c4641871a0e6c49f881901b2286a31fc9250a7a24a207cc57701f118e65c384b5177512e6092811f0a3500ce42584b9006518d659f8b3b187e2c820acc159025918c63a283870a9a274c0e781f08bc32a647158b648b030e3483f41cb847629620a9c6791d5104f60a99107122203040e5813c8a8b1bcc68e4315907e0c5228cc38b131911663728644869315ec1a442258af608920b1c6f302c50c1e1838458885b1ba471b425989a20962110c6f10441056e268815a875b153428c433d8dba464a19bce1b11d207a44f54315982a26d215bc3f90dce18a214cc3370555074e75b804d809a107a01cd07d212a075c01c40f1899e13342f040438576221201cc0f103a600e402180d9085a1c541a240438e8a10e42a6844908a2010c03a867b0b0200640e7842681e3074c01c857f0e8a1bcc3d0855301d2073c0f880f11712132c820845084cb1bcc264915b062e04842a242078e8a0cf201cc2b703a60eb410380d9053214bc2ff838d20fe45648c0821307f60d8c09481210072153c13282111eb20aaa103c207053303648bd42078a5e03641c6907f053246041fd820683a7074c0ebc70f04d60dec1bf81d7062a19422d8c5b1167d074e0e982e88c1b2ab45ff8b4b1c562dda301c4d10a89178624f8362862b1c3c135837f1566052410b41d383a6197c18a41d3862a2acc0e986110bc216a4135870f0cc20dfa277c3eb08990c5618a81d301b21c541c6907f09de1bdc22d871a89df036432c83fb23020a621a2c38d08b50c560e982b781b20e3421b917a850b0e3421b41d383a62acc1b0828386be048424f41d385060d7c1b082290d2a10cc0fe81d304d20a12141c283056e22140f586e70dd2133c2668129005a127c18a42b7857617841148265056e084215dc41308061a541cf913c85070aec387826b05060dec1bf85490cad0aee06c82bb068a10b638d86fb0dfa0e6c49d42bb8a5e0a0c15d431584ca0844751862485071c3c135837b06fe075c32889c523b60a0a15dc3150bc208a415d43158a5e0c541fd803909de0d8c11c839e807300e434a420788721c34264820721ad0c5618a83450bfd0c561c68c051692150c4a1405b80b610b215dc26505560abc108831500ea0d2a15bcea31eb2281c315428d93c227a483788ee802f09a4839828d002d036615d8009192e425400480d90c760ada2ffcb63173116de34584c48b632f4c54e8e2b16d116ae2008394869f0bc41a740d981b200241744345899215243868439040e0d8219ec5531e66221c19e8345080611ba26dd047131112962a48282817f091405f405f894a2edc2a0897680873f4c02f854d0e1a10e426d8042886f10dc29e8543127115ae19882548ad314f42998af68aab0fec79945178a92435a0eec3cb03ea0772279c413009613ca256c33f0959144e1af822d0b51142e19f823324963db415545038872142226dc3eb0591038e04b80e2895b19f459e441d80460a1c07740d981b2107483e82ba830f061c2db44a1830e15ca24bc22d06bd121654a82b088af0d0c87c4437927a150459b4417892a224a1ecc0e105eb00a417a43a5815e18c41d242e78cf60b9a149c6311651036620b82bb212a0a4c004838d01b20f6220bc29307c300241c6839b23150e1e8d28b88842b19ec81085850816085456f41f3950e07ca06cc29300121c54411835f070e18c406c867907c10e1e1cc838687c309141188ecd031209421ecc399070e37148a78a2c874b4a5c2b542e1826a0d82149c2e105261e8415d439d8e1a10e42a484c9040e2b1a1cac35f045216a2149c00905c20a4c15d841d20ae1d141d6839d0aaa162c1ca8ef6873b1a7421b839d06bd0a4e1d282e10d261c5c15d829300120d7c11485a908660e7434387391646131493143a585c20aec21c82930e1a2b741d286870d261c5c00483950e710e9605c85a8872b0e6c009429385c21a4c1498395043e20dc20284ac872b105c1ca439d8d923c143154395871a0e541d283e1073a453436d871911350b8638a82e100120e6c8cf42e185c2107415d8009071a0eb41cd8fb7121e250c49a85ab057224dc4d088b085c3107415d800905c20eb61af836103fa3b34080869f04d21d8424f42e1875a002417083d507b10eb600482bb083a0cec0fe832905c30e6c1c6801307ba079c5928b4914f60eb415c82e083fb0d7c22581fd1d99112e61b835e882f002420b8dc4883b002464b441b86be0d8407b9282882f18fc94a43e18012288431f8b2687b31bdc05a43a5801229f431f8a04873b002459c863f14450e560048b510c7e28b21c3c38d145503be33e833f01de30ba1bbc58b0c190d1625390f485d30e348cb42d58b16125a15dc009103107560ea85a4856f0e3414c41d387663b340e98aaa854b1d144604299873624fa149c009104509ce1028272834f03141a540b386360ac200acc530259003603982ae801702bc31a820080130024005800d0166) (q (ReplayFast.packedGroup 6 0xf2c005823b031607d413780af055214a43c18139159a0e943b586c90d0e44e209cc3cb001607d40c5835f0476016c1378229047202bc154852900ea156c3648361025a1b7c0b381010306037c76e82010272143443d9250840312c425592508307156c2d181dc815f14a40b6405b80160d7c119822900b61e747b7900b0599016e1af83cb03ea062c02d852909aa01b404882a91599016e1af818b0de6156c21c870d00b6001c3a7405b86be062c11c822903ea1cca005c35f047208ec11982130316002c1b087ad0f1204b406680cf0306103c060810303fa0ed41dc83bb056a09ec3bb86ad00b61eac05783e11322438c4cb40af8cb61eaa02dc21304160c0c02d87a3015e294c100405b80b60e6c3b4430383ea14bc222830307c20dac19b83a703c648c21b5c3cd0ed10c0e29686f50e36139a13dc00b06be08e40c58361025a1eb40c183b5077608cc06681fd01823c243c4823b045207d4379827b0c021d4c2ee855b01220054105836b000e136c1818337075e18ec27dc74913050c0e6db8ddd1ade0c0c6f644db9c2634dc3da8dd286d70ac43108450841702442ad81f500da001c1cd814d829a078c3c3414d9bba35bc1b58b4d1ec62d12005c35f0476002c2d6814d09f6082c4c8862f132d082e31d84da829b062c1af82330476002c3ce85ad00260f2c3a381f50de605343b384d5012237dc73b820b075e18ec3d9476783160d7c119800b0f3a177411c86f30ab61c340c9c01506c105360c5852880170d7c11983cb031608e411481f5029a0aa43b381930a5209bc3c18acd00161e8e3b58a530791064e1e581f50ab611140c9826f0f061e641b0816707360c342c5852d0dea1ce4359876987162d720c9c751079607d476c91e903251d9e1af82a9079607d40c587670a5213540488acc8ecf0d7c003818b0de6156c222870d0e9f18ac31485290e9e1a1c3748f690b02162c649873c829b0f2c1af823b046607d40c587690ece1ddc0a68143052605b23bbc0cd018212123b4c52900d91d9e1af8239045207d40c5855b0e670f2c379852902da1d4c3d1465b871a139e3b4845c8327064c6728786832707d40c9840889cb252c7b18948894f2c8c350818d166d121e45283ab8d420e2c59f43338c760ba2137c39b1925062e1af82290472062c021c39f0085062e1af82390452121c0c5879106660aa41b08695073e100c13784ea85274a541498c9286670d843798695073e100c3bb8767089d062e243835f047208cc11486f30aae15240c58361073e04843de82a90d920eac0fe8333064e0eca1d5c24d0d2e287a0c5c36106be15242ab852f090e08ec11484e509ce196c15486c90d0e048434a818b094e11542c083aa8cb715243dc448786be121c1b082290d2a100c799448786be08e411d823304521bcc2ab85490e8e0d8409084e509d2139c3de8751088a001c39986950cb61a1423184868cb70934375865b0e251ef62a483610f7313a4272855706be08a437986950ece11323dbc1e713051ed60c8919e8f67265c4c1897924823de21d5c7b11e262e0c1d58b5a8f630cdc5fb876d17c91ebe5fe858d17d11eb61b085c310d50536175814c8f57251452989408f532a041988b5c8f4f39b4717864f1cf11e965ea914d16d51e8e2c08c9282e705cc6c58161195105ce0b2817318e51e7e20382168f0b0f2c0fa83370eb24a543c28df88f3b16044a8894706aa1e6e2c08013123a25448a689948f3336240ae8df482db1e640b6815d18e51e666b48161190d1e5e69f919e8f2b00a409683608b5b262c1c6893e893b101c2d6849c861319c418486668f1b00a42bc878b88da062a060c0cd01820d2a3c4ced90f320ed23c3c39b0716272227dc3cb03ea004c6fc83af14a613ea35bcde31bf61adc6fa47859bc61ae46fa47839b1e05746fc44a788da129a13ccabf04f2265a3bec8290efa30042c68bec8f0345642fa91f7216e0ff45e6477f8b3e18aa002c2cd000909e65d68bd704f2280a3becc1d0e751dee91780d28233046480b82748ef3119481646538ca6300a3bbc549080610c4227466f8bc619ba329cbc317362fdc3298bfc8eeb111c15847738a3e167c3b8c07505611b0e3fc856e8a1310cc75b86c30c51005e0b385090e1a1d4c00b80b88edf0ac4310844e8ed726445e8853f17f90f261e489968ed31da4533874c8ed3299c3b445a188d616823a6ca530e991da65d68c0d182219445eb474d975222c44fe471787fa2f5a247c72b0e521d44223848e88b311643a6430f84ae1c5c187476788660fcc50f4765950e0fa42244763957e304c5c28e2b16b91d7e5af8b2f173e38ac54447598eb22ad23adcb4716e62fcc8b18aa68eb32d4c6048e2b16f5186637980150a5218623abc70d0a9e18b23aacfdf06c11d4e2ee874c8e9f1c342ee928d0c511b3e33886ce8e9b2d9c2f5802c8e9743f46a1417f8baa05fa3a4cf6312f1196e15b865b0c551c96709815d1b4d16562ca817302ca31e238bc46901a50d9e0a1871706cd1c6637383f886cf0d9c64a860519311c5e0a1816d02c235ac3058d6486070c0c80846e1a3ce1b82002c0050cd11bf67b1890086430c8416646e1849a19a21b3c607195d05160a2836b06ce362a0a2cd791c51050e0a181448dbf00a400f812c80b7016c7478e570d6e3a2a36ecb7f157114a61af83610096) (ReplayFast.packedGroup 6 0x453455b405b8f4a2a7a005c18b0016016c1af82390f5a103c1af823906c204b42bb888c80b7002c360907d00b501a62df85bd00d1016e043805b00161bcc0578951128e0d540a0879a815f021c009800b00b61604338819715ad021e1af823b0016016c04380af0b02324c60e873b0182162c343825d0d920d041948132815f062c005805b06be021c063874507961bcc09f867107021b3c56b82a90d320a542de80af0526050a043c18b0016016c1af83cb0a9a14a426a80870b0218c4649873102e60aa446940878a9a08e43a286f30f2a1b3c07a841f0552114a02dc00b03160d7c1098229047608e402d8087002605344a88997123a251c47883550662307439d81050f3609542c590b512bd05361a280df85d2442c2d640878026153429484d5010e02d64cb8a531321021e1c687aa80b7062c1af82130476016c04380b50b02058406f8c1d10522fb450086a117a902d61af823b00b6031c0c58213010e0f2c05a81730552001c0a681618716116a0a6c3cb028a38e41cd87a8816b062c1af805b042608ec043852f016a0e6c003844501821a1c31580df14a62fa44fe86a117a1037e5f78bd70d42280a063c2eb02a102d61af82130476016c0c5800b045208e404383cb07361bcc05781df03821d542df85bb0b7a3ab47f98279016a030660e8738816b13e40b5816104ea472469e409f9cee38e47148e7104fa3992043c409252a324c04383bf08b5021e885848680b7062c1af823b047208a410983cb0016153429484d500b6021c047c5810d4a09dc73c81651b21021e7b985770b2e0b84244827480b74a545948293216d00de4ca8951132e38cc48e400b83160d7c1098229046608e4005872300b600dc1b087ad0b86103c76683b507720eec15a80df010e1d0433881870cc61b1c19482de810f08ec119872306c204341dd80df019e1b7c3798239010e10fc15a812d042609c47e984490a5e0b7c19891f909c625aa01bc36106be016c009823300161c8c11c818b025a1b7c2e18103011e00dc44a87410dea273404f4037802600dc3d5801309ca037c715851921c6264a01bceb91dca14bc3958103021a004c8e4858b1dd224f401b88de811f0d7c11c818b025a170c02d800b0e4608cc11486f3010e053400987ab002613941aa83a9056a023c2c58ee8811f004c8e4872b0e421bd48ae8476810f1c1c2ee801480b70d7c11c82330316023c2e4808f00b6002c1af818b06c20f2c391823903ea04b436f89110b86040c04388950dea03040b682a9016903063a0872303ea2ca406090330306424442c80c70ae5060e15482a306763dfc1b340c18e82027e2b785750e62313443d4087847608e40968edd0206170c3918911021a08cc11483cb042607d4379815f0dea021c0b682a9000e027c2c580870e75027e1e581f5010e1e0c352856f0aea1cac2bd8a870f0a1e64757852f03061ce435986570d1e1b72043c087013e229429a85b0811f016c005835f047208ec11982290426062c04783610f5a1e240ff85c3081e0ed41dc80c10e8219c493a818681830d8409680c11d5e1cac44640c1819e400c06082b507761c8c1b086df087e04340fa86f30a5e061c1388665002a1bd40c183370326141c1e684fd0e75064e5ef8b4f16de2fc20c1c1f50e72060c85b86050c0e35dc0ae8dd88307060c271906f24cd060e5e78e911531023e1b0805b00161c8c1af8239046608a40c586f30b86023c0a6c8950e8219c437290fd06121b2c16686690d3205342af86ce829b24442ae81dc811f08e409681030b861c8c11d82330452023c7788eaf0dca1ca43958005019a1b0a04fd29510822ca2047c3cb0e4624440fa82130a5e023c04387830f32089436187310e561c8437286f5021a1ce434386b30cd20a3415a83ab154622c45ca408f8a5e24440ee858b010e1cec38087030dfe2d0a043c409252a2ca42e785ef0c5e121a02dc00b0e460d7c11c823303161c1c75c8ee500b60d842e18ecd04661cac11c86f3025a170c00a81030d8624441e5872b0a5e07d40ee858b1526123c0b68409211e129a02dc6f30bba064a005c35f047208ec11982290426062c379800b00b60d843d6812d0b8606cc20781031d9a0ed41dc82b5013e05340c1891311c622c4047808683070eec1008991123a204c4788983102e1bfc4588c1705be0c1c39c414d87761d4c34b888d055a0ca416f80df922e3d8c48a409f80b6062c1af823906c2170c1da83bb001608cc76683b90f5a103c3c4823b045207d4379809f03fe037c03682a9029a1b24343818322721daa0c1c54113b210da0a6c1f5025a040c392818307c205320c1c5270dea02d206fc239025a170c06f41398dea1ce206fc55b0ce208cc06f86c50e56122206fc2bd24a1027e3a986970ab64114036405b80160d7c0c582390466016c09c879d0a52027c03a82a903060c4204fc18b06be08cc11d800b0796016c09c80130416162c11c879d03ea09bc13d82e101be0244177809f0f2d037e11c823b01bd082e10582851dd2251a13dc18b06be08e409c852900b6060a137c18b06be08cc11d8239027214a43ce805b001614bc2ad81830416162c06fc36101be04b2105c201211e251a100c3e122f5037e06f900b0909037e1a1855f01be10d4259844d08c23f4a0c1c1830b8a07720c1c0130b160c3209cc05b06be))))) (q (q (q (ReplayFast.packedGroup 6 0x14005907d0d26016c018805501b5016e00290b9001500a600287f3001500160058395000a016c0b5850b00b601f40058005031600a444a86e70dea1cec2c58c4902f611a42af86c880fb10140a9402980160f2c002805b02d600ac169818b005216045c4808700fa0fec1f483e708021e4c05c8d2d0166173c2f685f30c0a398c7168d1b0c9e0b7455e40b9879639ec734813b0c121ce203ec00b000a016c0b585810f420f2c0c5802b05a600a417383cb010e02e4696807d0166173c06f83fd134217ca06fcb33152238ac5d540b99cc244e48f740298b021e8401480b90866037c315835f000e02440a8855b0271062e005800500b605ac2c087a11926060c3c887230a5e1a6c591416b8ce2178c1e1413b81662e0209cc1730f4e2652059cabb181e38ac5ac407d97aa1a3c5e8405b80b6100402d800b08c6135c45e907080b741f4015807d07ce0fcc44f81390862002c002805b085e02cc0d983f107960b4c09d87590eb61d7c25a81dd08a600f472e81b11a3d04ee1e5807d07e600ac09c84310016001402d842f016606cc3d082d307e200a40ea816b06be084c0ee8ef10dea0d840a8810d027608cc0c583fd040218bc4148ba484032e5484d860c8317062c2d888810c6904ee3d38d8b0cae18bc09d41dd888a1ddc2d28c4883ab1e841af82130f0106ce00587a103062c8c0d987a1111e07720d9c5350025069e10985ee827310cc03e40b3803e00a401586670cde1cc433b82cd019a169413a407da0fa002c00280b3036607540b58723005200ac24a83fb0f4204e41e582d304020d7c1b0821302a204340d3820b08a20aa411987590eb6198403e868b1cea1ae471d42338be6449c2e786570cbe2fe2105ce771cf2362c3d38e650c0a04ea0d3c1831646004c29a81a6840300a401581b3092a02cc342800b03aa05ac3798eb70e3a46ea0eac0b303660fb42c080051842312c3118c9320fa1bd43be87628367002c3d08139016600141af823b040206cc10581d51de1082e005813906be41f40028201089a001c05987a1047606cc3918361021a084c01582d3079614bc0ee820b07f2173437287210e5615b42c582330eb21d6c8b3875e846717bc1e585f30e7a08cc30386051c4908ce11983fd10e22e42119cb3b0bc2062a105c02b003e0412100c5df0e32188a061c0c30909075637386e507f106ce2c0827719260f2c730907d24f2294c3b14139800a0fdc09c8c210e461d9483e8139212a02cc342800b0de646ec38e8a7e8273002c059800502d6037e1f487a107ee18ac625862306be156c00382a30edd02ce00f8029005600142f1846d0cce19bc39487310cee0b3406680d104ea169438f801f000a00a42f1846d0cce19dc33782f300560b3406880cd0e62002c06180a304ea16943ab84d707f20fec797865d07961e843ba82ab0562084c54580df19de0a141e480b502e21ada002c00b072a002c002805b07e210c4059405b87de0e52002c00b000a016c09c867b0b564a2209cc00b072a002c002805b027206cc3528ee50e52100494441b38b56313c09ec3950bc6043e08787788273016c00580050b121bcc3a38ff30d4a04e400585ab000904e600583950056007c2ef810507f1016e005800508c60e52002c687001606cc02d80050f22225429786e70dca1c241b0810d024e0e541fc83fb034e04e2059c57d189215cc25881d4800b016c84a81b300161e8409e86a7083e3f4c01583eb07da0d7c11982010d4a02cc2238eaf0e520012100c6f30e0e126a0d3c18309be2c8a09ec35f06c208a411c811d027a080437387210e5241f40a2c0710c521a94002c22301a2001209ec54f0279031606180c50d5904f612686a480b741f4005805b0f4206cc3438145034e01cc01e826f06be08a411d82a91fa6107c1f582710b020b4c649820b027a0242105c3cb041638e469082db1c5d09be0d3800b00b605140d987a106be08a4003826f012210b464f839484df054c3d08395079609bc13885811926399472f8e771c52182c93c42718bc60c22137c5df056d08061fc8394834f016c22841458016016c3d081b30d0e1144039803d08920fec1af82130476001c7e9841f07d6037c0488cef027b04e416440df8796037c09e8e6d1ce239dc5d08d20827b0a4c10040df80161e841e58323027a0d840a2810d034e0e6c06f425d86360d2a105c3cb14ee39b47388e771a4211d41c242018bea4a5202dc00b072a41f402d41a789c62d0202dc52f03661a1c00587a10ab6134c0d3844707f2178c1b08581021a324c39c86d30daa137402d41a780161e842ad84d30366069c0158687089a0fb4184858119261bcc09c86ea834f06cc00582010d4a178c3d0855b193e111c059c1a7064a02ca0d3c6ad034e1212100c01f0052002c37987a10bd6156a0ffc0df07a225420d9c00b072a0fa43d086f306c2043453f81b308921bd4343852f0e7207760c18871164506ce379919500160e5453f81b30dea1a1c2368581165506ce1f481b283834a541998c9283671c2454d40a181420bda0cbc6870181021e6498086832719c434b8ad6831719645e9418796fa303461f8c0682d7160413b8c93227205aa0c1c3bd077e2c820b5c58104ee34445ac414d97aa2eac4168bec810f2df45aa8c0b06aa021a099c675205a0c8433340af96e23cf4552408796fa) (ReplayFast.packedGroup 6 0x1409e87a100c60594035819702a60d8490d800903fe07d419b8cfd07360d5a0ffc00906be084c8ac90b7131a150c5fc41978afe18c2031c165027a01ac3d08207000a07fc00485ff00c6065a0ffc00502a300240a8413d8de600141af821303fa06c409e852f072a1c442188eb7089104f6004813c836300140fe871100d60d7c11c86f3036107f6002800900d60d7c10986f70e3625a48ac8616827b1c6c36886f90bde4a62035c35f045201ac1b0813b02ca04f41b0835f047208a400286f303fe07140f4824d054607f20ffc71502ca01ac1b7800500121bdc0fd413d80d6059409e81dd8f42085209ec06b06c204f411240e58a1e0ed2035c00500d60d7c1148239073e03940f4821300120d8406981dd22f501ae002835f01ca07a41b086f702ca19c4004871500d6234c0fdc0910e3501ae11486710de60aa40fd804d1fa6148c2f186df0cce347434c806a83f70aa433884530ab61d142a28ad711da1b7c67441e9847208a43798711038a0dfc2f1861e83170aa433884530173156c3a280b915ad03961af823904520594338800503d20e7c0c5836101ca0a9c09085e3192205d6338857902ea09d423684a10d3216920c5c35f03d20594179823904520d84090818a83d30d7c00382a3000a08e411481650ce2002438a86f303d20d840fd81c5049a07f608083b90c4e1b220fdc8d30ab602441778e5707aa0f6c73b8e1318a20dc20f4c6f306be08e4002822903d207142f186e905e60a8c1338165072a07c6388852921b63e9c1e7852d0e5e1b220f4c16506be08a411c81e9000e0a8c38a80a78ce2234c05341ef8a5e45ea0f6c52f0e3507a67e9841f0a4609c20eac26703a1043e126810f005907467948fa70add062e016846d03a105d612683c300590596002818b02ea00140c581e902ca0d7c1b0822902421c4437986950a561c4429786f303a907a61af82390452084c0b28005031600241cf81e906c104661d8811883d3034c0eec52f119e17fc2f785cf032f1aec30a408f824204a4379802d1d6e023a0c5c005031600e4135870f0de617746df835f1566127a0c5c1650a5e0014379819703161c442b282171d6e075681e844883830d242f38f4283673e9c86d418b9342062a0d8c15906c1067e114835e832f059429780050de60d7c1b08213045208e40c581c502ce09340a4928f0cd6436a0c5c7150c2e017e02f88410679060e00d81030292072486d83e51f4d060612681c482f708a4082878b093d05d6387826b007205ce2ee922082e30d7c11480df0896099c6e6416d8582122a009c5850025054638d86f90df60e6c4b941338de608942338363045204cc37486e514ce42d482d81511fe105ae258822282cb054c00241618d1a219a0a9c00922f505468a382d68027102c009413b8d2a19d424e41398bba20f2049c58908ce024c12c40f183c607a44f840b38e8a154c2bf80b281bf033416781fa81b70274200800e81a7100c34a40d180be2ed2063c1352179030e3db88f081831bcc23c40b991da2a1c67484af00560fcc18484808167073c0f885ca814715347e6409f8252010a047c1290511011653f802c802703c4278400b96fa0ae455b40058de6002c0028583002604fc022835f239a2cb2022c0050de6004c07a804506c101f64ca895f1316455c4b6404580260d7c11c804500fa001436087130476002c2c186f3027e16046498229023a023c15486c90d0e0e5460e8a7f09ae31242c5873e811f021c2268eb715aa1142043d03d1d822362022c3610026001482b800b0b060d7c11c8229008a067c04385990b760b0a043c1050add011682b82390452160c1a081050b32166c2af80d3008a1dc203ec00500261af4005403797aa453c5e840138016004c83e835f006e08a41014037802600a400540178e4a05940b88d728027002c1ca8013000a005c01b85810d82324c13b80c0806f004c2c080050d82324c1e580170d4a09dc015854d20fa39e41698037011e05c43aa8dfa80270014360800b06c2005c009811d0e260d7c11c86f3038d00f65cb88711719004e005839500160d84093835f047208ec83e8017000a160c37984d30bc61bac37a854d0862016c01e807d0a4a162c009873a80fb3b643aa81ac8027324c14981830026150438d403d869e028c01e80c2802f002c00b839520fa01f40fe82690ec203448b28b6080fb002c00b802980520e5202dc4010cea00c62329288802f002c1ca8433000a2f6c00580310b02324c1af907d1db60d840938017212a031c1e5805b00fa18ac01b800702e501f60438687221a41cc03e8269000e1dea03ecc93079602cc0b085a7013d016e83e800b06be00c40438017000a2f6c84a80c70b02324c76d83cb0de601f4003805b0c5502ce4ca895113160bec48e407d8b060ac403e803702da16fc7e08898810f0a8c315910d04b900c621985df00160d7c00286f30062001c15486290c561b9c08a877280631144005907d000a00c40f681ef0efe167c22682f307d219ba018c00517b6005c00583610a5e425408e907d06be031c11c82290b061bcc01882f300fa3e74337407d89de147a018c213056218ac18d91f5035a05d413a858b006207fa02dcc93032d00c61e58143038205b200bc00b0de60d7c1b08229047204741ca843b002d00a60c0857d09ae11b42b940058052)) (q (ReplayFast.packedGroup 6 0x2c6c92e40138016004c112800b20fa0484094819f021d004e002907d001604cc009800a80a70854005404d97022df44208b84808b2dac5b8909b16f100d60228034807b408400540298396002a008c70b00e23a82005c01120fa0d7c00582290406002c0148011800a00443858ef10de6002c002909506c21e841af8123023a08a400885510e163a8400381d3010e1132008c011000a002c1af822904260d84091810d212a1e8401c86f3007a1c441118387009a0e5421881d308910136388857d097a3d0c8d0830f1526351c13381cd06fd00f600587a1212a004401c835f042601f411483610246043401e80ab020a15f41178233029a014c06e403d80720044002800b212a1e841b0835f0b0600f4026874521a217040e7884700aa001c15483791eba1b2202acc3b052901361098186807b002c2c186f30022001483e90950f420d841af8229023a048c01e8387009a02e402a8007055204140cd86c9064e074202ac583089a48b454380870dce0454357856c806f370c01b404d870e160c02683eb0a46111c08a856d245a1aba01ec00b00721e841af8213002242540c3401180161bcc008800506c20d7c091811d04520602008c00b00721bcc008800520fa42541b0835f02460474114824d072a00f42368270807b084c08682230e1629940e98a7f010e1ca40a2866680231e84005c00b06be0d8483e823900aa3b342e18005007a1c44379835f045208ec02a85650a56004202ac00b000a0d7c11c86f3045200f40e2871106c2043483e8213007207a40e385e3054606242908f7307720eec15a86270cca3f5c39582ad14ca11743a680ce807b002c1af907d007a3b3411c83610b86002c1af907d007a3b340c4849f000a0d840b880c7027a15e41af907d000a08ec11483610d0a43cc3a3870b0aae023a01ec00500aa22bc379800b02820d7c11d805d007241f41b0810d0472084c29485c30ab602440fa81b107720ed458d80f100da0ad41dd803d000e1ce493c80170c0e377202ac00500160d7c11c8229020a1bcc02a80a70e1606540e385e3031214841e38a650e561b0a053c05500ba02c202ac05d00160d7c11c821320fa0d8401c86c10b860ee41da82b50776015202ec00b06be08e4114810506c21bcc2bc8121054e017409f817480bb15e4005835f047208a408282a708da15cc1b0812104ea3dd4207803920fa029c002810d02320ecc07280070546031c0fa81b1087a033c078814300ba0f32067ca03175a069455f40b18072002c1af823b20fa0d8408680910362070432980f10161031e1af82390452010a053c121073e09340ca800480ab117474881fe807b082c5d189f911622ada005c039000a41f400f800b0e2213441b0810d007a15e484a835f0a5205f410982a307ca0bcc0f88222807b001400f800b06c21bcc268871102b646840678137035201340be826703a2436c82d837523d2213c28e844e803f00143858a651dea1cac2ab852925260d841bf837d02060752005d07d00720d84086921b003e15e42bb909506be084c111822f04162c6c1fd80550016115401c8005212a0d7c1098529007a01f202ac03920fa007c84a85770af20d84086822f06be084c10583fb044601540be818b000e029a02ac03920fa007c84a85770af20d84086822f06be084c10583fb1636088c114872b0dca0c2436585630aba44bc23b818b03ea156c0488687188e2b3200fc3610de6015400f835f045208ec11c816c803f01541b086e7019e1b7c1af82130dca0d84373848b00aa033c1f4889f003e00ac54384550dea00e483e810d00863ccc06381f5036214bc078817b0f6237cc39c873b0f5e181485b400b801608cc4558bd514022eac40f8abc819f122c2378859019e04d42b740c783a23b9c06680c682f726b40f183bd1a5a3c4a02ac361021a00e4002907d0de604dc0d4827906be084c1148239044604fc082817b09160bac8e4846b00aa0df213cd07d026e0d840d48039021a1bcc373848b08da11ac026835f042608e40bd8223027e47242ad81f50122062c02a8acc84df15bc0ec86c282db04140b6815e8353132c3c682828017302c603800b242d05f6371800480f310440d4403d807a001c154837902fa1b2201ec45300f214bc01e41e3877a2e0a0c3c1e3030d088e0c3820b24f2210411142698bca1a52119cbe917a22ea40f08bfc845f2f945e5909b17ed088e38b8bac841717cc36b85cf09c22f420f1c1e324f221046098bad22ae2f5a005c00b1815081e5f48bd10a622ff2059c1dd00ea02ca100d05b0add07fe0e0899683fb2f2c5f2906f1315078e2f991270b9e303a0eec0b30aa60bba0e0ca0303c609e20d8c91d12be23c41178982834b0e9c8c4416587f62212058c5b5137602c201cd07d0071018e016816701fe149a01cd09502ca018c01c800500d71c3c13590f680c70704002871100c60d841af806b1d9a040411c8229005a059406f81a1027a06c206fc71103420f141af822901be0d8476686f315621a4c0d2874522fe16742af874a838300140b2806300d60d7c11483611d9a040411c802d03fa05c409ec229070e034c1b88469085e0c7c226842b2089018e0b2813d03ba0014031871102ca04f437981c106c2047410b867b0802468494441c180c604f403580050de60d840e181c0832f04a42d78694827b) (q (ReplayFast.packedGroup 6 0x43a006c7151042003c006805108e2153435540518c1e003438a882108e20494280400d801e1c54410805104d62acc30888790292153c1ff800c80a30414004860f00a20a5c0c740518c1e003c38a88210a9240840b6807700a20cfc06482631ea505b600790210b9e00240c3400f801e025e0788152801f1c5441080970e1e03ac0c58553001e0144064400f812e062c38a882104d605b445985d1001d025e004809701e245ea04bc60f031a062c2a98715104201440648263044e03ac16288b30d1e025a0c6c18b0e2a20842e7800f8012003c0c3418b8136054a0c3c1a7021d0606133829882fb153421c86a881b7036c2d44137822a0e6409b40bd8e220d7c11683610dbe14a405e8f0306fd05ee08e803280730e6401c416386be08b411f836102ce01340ba811d02c505d61af822d047e0d840b380090a5207bc7e6404d8a9201320b9c009220105c60a481b313fd05b6387817282d7140430781258d1a49241ea8efe82031c6c1c9856880ef001400487150a02183c94386f9020a12d40f68051000a03241318227084a22cc3448076812f1b944fa821080a3025c11a80730826049402840eb804e098c75040c98c3a03aa04dc3930db1019e44281eb0dce1ba426784cd024a164c910400f8aa600142058efd00ce026c00740318cea03240a68675080e00c204ec09d0b1242fc08081ac8133162404c885c82b705ac33341598afa30f413a413188ca10042f188a88203040409841578c7e15042a18aea829b12ec16583b2828b20640028c9682830ca412a41378bde17d42e783fd147d04ce346828b14a5043e1af810e81730e6c05c40af89920b8c2f180ae821f01e4396835f021d04561cd839911f5043e0878715250d043e1af8137026600248bd852f022a0e4c36c8711021d04ee1cd8260826f0d7c099813b026e00248bd852f07260a442aa9180827704dc0998009031e490c4594137826e04cc09d870f0bba0b4209dc133073204ec1c9800922f614bc09b8a190aaa323209dc137026604ec09ec70f0bba09ac910413b801245ec297857f0dee183c2e78c8d07f60f8c27580b30dce1ba428092210d1a21a209bc133022b1c5441080d7801245ec078818f0ca2035c08a860e815f02bc8ad41358bba1842099c13306be208a099c715000a17f208cc1f708f5045e10e8254822b1734308410f8de243d479982bf07f60a3c62940f38a8e192206fc74501bd03b626681be811b0234056409f813e3ff206fc577247501e603c80df019f01e4067835f0e2a2084074c8371a9209ac23f82af01e6097203cc0e900f203b407285fa820b0e4c3ae40ed882203a61af810501d203b40c7410581d24824067835f0c9603c207ec39315dd034e2c18c33077101e6069807901d1034e069835f01d203c61c9864681a70d7c069818f01e203b438d86410df206ba078c0cf241203a4297811681db14f42a0921c81d3034c8bd403f873200fa072c6e9097246e206fc6811b1901e6297807881b3241c4798905121205dc47c40d3a4120362067d2090b01031e29c818c81730e644814089811203f2058c10502c502be1348c90815714541bf40a79f8603a204fc0050de6401a047c67911a5021e8ab8a3681070014379851f1a61017601c805c80fb01f431b8bad010a2afa03ecba9010a2aea02ec90b149a14e452a405b933a28dc0428a0c80ab242425a88fa80a700149234047808e03b2009c013181501060208c54809b3ccc06990f4808b0aec04f802b008900de01b88fe808b0d7c11682a6807b19cc12840218462008201cc0390a8614dc47f4039948614ec48040378a6623f201acfc30b9500a601f8a55149a14c452040218a36105a00fc0f70dc1004e607863314c1002e31b89fc800b002c0eb8004802306d4185400b8026002c3848ef100261544005c0130de60d7c1b080050e16002c1ca811d1d6e40f4008400b8026007c002870b06be08e4114907d06c2002c379802100523b34080857b00720414231852b008a15b2014c03506c20d7c11c800b00524a4a01ac005006a0d8200fc0130016007c002836106be048c114839514ca1ca401b403580261c2c00586f3024204a4750826314ca3bc427480348073425437982290472041481f401f803e004a010c6c1002700e43798013000a41f484a835f045208e401e8711038a0134010824d01be05e40d0827702ae311a026c00506be08e411486f3007a07141b09095001601342f390210dbd01361af8239045200f41b08167001604ec2e18a66807b004c1b0810d212a41f40058039007a1e841ca805b02f207f201ec00b00260d7c114836120fa00f42bd8239020a3b34080821708c615b436f879f0086011621e858e807b0d7c11c822906c2002c09d812d0053170c0818a668027002c009803920fa0d8484a835f024604741098229021e00a433d8395006f041423190710346457a014c27700522e1455f8c0d05f6304a014c277005200dc42089a7181d00de02683bd08ba294c15c8c0e80532df455b92251815004e01e801300a600a41af800506c208e438886f302b1004e01e801320fa00e4005805306c204340418091008a00dc1de84dd10e21b6c0574053807a002c1128360807b41f40298013800a1bcc00980550e2200f41b0835f047608e40ac403d807a015601c801306be084c11d8277009a) (ReplayFast.packedGroup 6 0x13fc0318c3101fd018e08f801180c600340028031002203fc08b8073020622ac22a89a30165045e018806300220034002813100610046387826b019627ec91083c70021018e018800d00c600140a580ff0266001408181170d1e024c1ef4133800a15fc378813f0263132c07f84ff02ca30c2031c00d000a052c018813d0206018c08bc70109fe1a2c78983770e6d024e17d847101f901ce378857f027d018e135870f0afe132c1bd81d106324152018c00d00e600c40318093000a03fc08b84b70205045e00280ff07a604c400280eb0b9e045c1fd83fd02573b449434117800a03ac2f982130cda03f410e89331a1a225c271858b0d9a044204bc0d70255024e048800d000a052c006800521da0f4a03ac0ff09fe035c6188b9d0d1243ec07e82f9250d018e006800507be01cc07f86ff00c6040c347925c80c700340398063000a0f7c04b867100ea402c268857b0126299c0e8905b21b501d6006800500e600c407583df012e03fc03185cf07a64a1c1fe85f30426045c12b857d0b42157c15982ab00ea099c12c411784260014075928707fa044425684e301fa0874686409781fe1bfc27f868d24b9018e0028096806300340028073029a00c407f86ff0266018c08182d501b9018e64885e50bc6152426487110af243d4276816300c60eec4e64031800a0534099800d00e603fc1e9814b022e4a1c56f840b08aa2a1c2268075006205ae455810280632b7c2308371211a00c410a41178b1a1bfc002800d098a1cec34783bb0206423408b8157a1720f0208bc0c7126624741ea8116829b0034002807301fe053408180dd06ee22aa0a6c1570299058e2a484c9098e13b420190db029210620abc54909921bc42bc8f3321ea13b42018f43083217940c1414d800a003404bc09707a5052e580839112f104ce006800500e604c606b84ff025704cc07fc99107222c6204bc09707be0e44453897881af13fc06b862f07222642039c0ff04d627ec0a484390a0601cc226804f055d047e1358611138a12942ee91db005d040e6a2829081ff0034002870f04d60dec1dd89e70e1e09ac1bd83bb001a0e4427d40fd923a0e4453a40eb890625b206dc0ff0031035e58f862f1631032631781328153130c054887081332edc5e088a716d1025e5858b01114e2b6a03bc21d135d006613589fa801f0fec768400d801e001403b8019001a00242f4839b0732025c20d8711000a1bcc264831722b60f8c09083fb04be46044834097800a0e6c1cc800911fe025c1b988fc812f001400680090bd215fc0a9852f06be084c07b84f31f9e3a84373847309d501de0078005001a17a43d0835f06c2084c28880f7009606dc8f38fcf04121bdc004839b073223f403b871106f60eec39c85f522b21a1c1fe89072232045203bc0091d421c3c85b89048033003c00c8097000a04ec37b800d00120e6c1cc807711e6266c1b0810d204206740428114812f003c37b800500121e8403bc39b073223f48ee89008033003c0028009007245ea007c5e9001a01dc00c8097001e00241c9839b121a03240c78715021e4a1c10983fd0be9003e18b915b0256009c127800e812f054c07880770032054c297857f012e221c08740978e2a208400680090bd2084c279824f216e03ac387860e80cf27ec07f8ea0803301dc38a8821001a00241c9839b00ce025c8bd852f01ae4a1c00c892102f20e6c1c9807700ce025c004917b0a5e1c5441080d7250e00644908675026202640a683c507760eb477f80f50d0e036a00cc71510420ef44518eff0b161a1c00c80db938a05aa064d0f101be22cc504850080cf00341c9839b121a01dc38a88210012019c388831722b60f8c08f83fb23023234459860f083209341358193087618b4280868710cd019e03b8715104200240a9852f00ce100c1fd8413094603ac3878c8d0c1d01de03b800d03161c440048393062a03241c9839b121a1c541e085e90de21324810810f250e02140ce809f021a104c28b407780120e4c064818b0b0e01da064c15722f501de0048591158e0fec2018413023e460420c88b280771234176803a80bf0e4c07e8a6902c230a2019cbc905210036019800d00ee032402f835f045a0d8402580050de61c4406d92930a5202f44fd8335038a186422c85b920d5017e00680c900ee00cc1af822d06c2012c379817b020603d402f4103a526040c294835f0426012c37980090e1e27ec003910f0c32173422683fb0be1017e006807706be084c02f815281930034019835f045a0d8402580c902ce15340e4814b0b3a058c248824682c700341af8033042600140be83990ace210421040c9801a001408a807700660d7c1b086f30bd2032433e824715ae2e9c8e792931fa633b422640c9801a1bdc03b835f045a084c1b080050de6002406481630e3625a41cd839922ae23f20b1c70f009604de2ee815e81931bdc38d805f8e2a017a03bc033008a0032028c22d06c2012c021403f8e1e1422019c00d06be08b41b080510f42047401f804b006500fe00686f706be084c0028009026e1c6c0b1803e80a3003437b8005001201dc064805102ea02f2064c35f045a0d8400481ed032d01de00686f706be084c1b0804b000a002403b812d0a5204dc38d81030a5e3f3401f4077801a00141af822d042605cc026803880a31c540fd400fa042)))) (q (q (ReplayFast.packedGroup 6 0x5e02e8077018e0d7c116823f06c20054379800f001a019c003814d0ab60244014801705420a7465182f118ce01b40db81bb007d01b60fa85290b86322c0368c7f032223c200bc015001a01dc063836106be08b402e814d0ab6024411f801701670474058401783ea14a400b80c31c2501760598015001e00340b68a4d00ba43b452a40b3816601dc1b0810d06be084c006801501b502ce0078077018e0d7c00a800d0f42037c109815b14aa26748ac80b314c1037e06f815b842605ca09ac39712bd031e06380770de6003c2f481350a22056c0be817906c105f6063813502b61c4400780770bd2088420d416d8c6605b20adc00d001e005403b85e902b61e8406b80910e1e00a4319926921da2ff20adc00f0bd203dc006801500ee056c319817d0e1e3a847e7804b06c105f69348bfd132205a629c90ec82b3056450640c780ee1bcc00785e9018e05a41af83610a2205e60db82091e8505a60638169026904f68ac813c82eb0e5c4ca416980ee003c2f48169083505ce2f785cf02db0e5c4c84169842617bc2e68c9082cb42dc52f416394be28cc6ab8a60818f005403b800f001a17a406387a106be0d8406b8213021a1c3c06d40c7801a005403b800f0bd20d7c1b0821301ee012c7e790b7018d056e4cd8a5500ba1db45264159872e247206fca5501be29343098a32829f298c1cb8996829b1c3c18282d08053295401490ed149904ce3528132827b26541cb8a60826f0d8403b413586be01da033c70f00cd04ce13b8e5a81b717bc36b85cf17a2081c26e40c98cee11b40ad8158818f3a84387899117fa27f40638be8816719dc05940bb933a18cc4fe40b3858e2b2203bc015001e208200ac70b177e0052039c0db06c2125c03f407180ee236c1c8899880c314c4876401580c21c2c00780b306c20d7c109822d112a02ec391807f026600541cb898113aa25fa00ac0b30e16018423e800f06c20d7c116872300fe2254778852f0176005431e839700e50056385835f047e0d843768071002a17340d340bb8e16225400780b300c20d841af822d021a11f477887230a5e01fc0998071017628ec4388a4280e31c2c391835f06c21bb403840bb801e0324294837d077643b45258a490d1602ec39c41338e160d7c116823f0dda04da038c1bb0a261bac30d83eb086601c2064d0ed147102ce23e870b001e02dc06480b31de21c8c29790ed023d045e3b6816910e102ce23e80c9001e284405b88f50a7e1c8c05940c9871e003c05b870b02663bc4391852f022e216c0644133872223f2098c397125904ae08b8a12823f0e5c4934117872223fa06fc6ff0e02291a069c90507222862030c70b001e17a4030847d112a034c39180d70835036e06b80a906c603dc066cea11e0609cc1be80cd029d035e1af8361024604747e78ea081a7003c05b85e904921c2c1a383b71de21c8c29780d301920e4405940d381a618f41968e1c81a70e5c1c7890c819343b447f40b7816e0e5c1c78928816f24041c88a1480ef0e5c1c788dc80c3084c00785e906be01dc0308391072e084c1af870b001e3bc4391852f016743b450940a9838601fe03f8e3515a63a8203fc37d06f601fc0da409791f60ff447e407780ee23cc10d890c80d724cc4df916916010046233857b216a15c437386e9151e0a041be400f80221c8c00886c1002222bc002800f1dea2994297872b00d6024e1358019151e09bc38586ed0dd2186a02cc68f0e6d003e00888af001e001477a8a650aae14bc395807500b2258c494896f12fe174438080a880b314bc02c8093003243b4064897281272a3c3458f1308aa15c42b984d91ef901668768974805f0e4457f400f80221c8c00886c100b200444578005005e3bd4297800f00d701ac0648063072243b457f406b80620e448768afa801f01ac03a862f0ca2024c4ab800f1919024e3178651004a30c4007895480eb2604039d0ed12ed01ae01890ed12e5018e1c88b0880b300443608011115e00140178ef50aae0164035839100c501ae4b18961004a25aa031caeb15e60094574405992ce0e44577403186a62c12017c70b0dda09ac2ee861a8023004401880df000a003402c810300ea09ac2a68611138a10e4374802f23b645d202cc00d000a13fc09a809680230034002806300b200c40088471070e03f40a580ff02061a3c3828577134e3c4c39b82b908aa162c1ef885f0682272c2b84011801a00c4002801101d60164031806b0aee19c43a2814b09862b5c46986990686157c1b881cf217214bc08884dc80d700141ef8671029603fc3828ad70d0e4972031c059006201ac135870f0aee0dec031869d0d3e01cc1b889fb06863a8454782a50e4e2a4c6df40739e0240c42b081d080c715dc38786430c4a21e45478a9280b30034002801101d600c427f806301fe035c03981030d1227cc8c08f130ca203f41fd845500b24a1a039c00d000a018c06b80ff09fe00440758c310ca20fec095406380e60034002810304d61c3c27f868b001a00140a5870100c501ce006800502961c042ee870f04d6189434380638e720eec1bd40118062001400685e90de20044388854722b60f8c039810300c61d14059809307be324475b85e7041e034c05b4093800a003407f868f012502ce18b915b04d6036c2814073806201cc031c03100220f8c1fd8005001a) (q (ReplayFast.packedGroup 6 0xc400780410cf200bc00a80e10292436c1dd80ff229e040a020c00f000e0da2019c00f006600c4580858d000e2c4c020821f063a2c6406e8290808324cc29c8411022e03aa019c031001e00cc33c814b0e021634020821f063a03fc02c81028083052c208809106b203aa019c007001e3752018c041001e00c40038b1302aa2c6458f8a75000e2c4c1988032808300c4007804102aa003c018804103b613fc07e80ff020605dc25b83de8083001c6ea40358e1e2acc13580e90baa006600c837b0226041c80a40338d1a1afc25a8ae7081a296418e821305220b940409172806300c400786ef029613fc01280ff0e1e09ac2ea861a8063003c0038c0d17ca001c2c68701004a1cec1a88c06802b19e404a86ef0bae0052017c837005309ac19190610225006e5f48b711aae2fb200bc0ed085208f490a400f8e161bb4003802907421c8c3908729001e17548bb80171b19003e003802907421c8c38587210e52006c3958ef10a5e02b445780b7001e1bb40178ea1019a01ec04540298e4622bc007804108fa1c2c778852f14ca1cac39480350dda0384023802f006200a434686ff0066311c1be40338e5606ac0a381b4805f013c0ef8e970dd61734349804f005e011401982910e6e195437f8a6e805f014403a8099022e00ba028c39100a20094616868d14da2452028c96700c225ca023c6ed0bae482421186eb18a60424023404f8b6601162c58c3c80831c8c00380111dea14bc876803f95f20e444b8401392b20e44570400f8e161bb400780130baa3bc439087291b1a45dc01a8ec900de02ac30d40358e161c8439491771b1a1754376826b0f1e36fc1f3811280271c8c009802900621a3437f80b7001e299439480e114ca1cac38584d90e721cdc1dd858b067208041be402980c62602009c723002601c40f380130e163bc4297876d003f04ac1c7811e80371c2c37692090bae0c7400bcec900de186a009c72300261c2c0078a6506720f1c395872901c213640c486c280271c8c00940158bee17e402781c48027003c77a852f14ca1ca404a872b0e161bb4070801321da29e2009c01b0b66162c26c815f0ade2a3c0c28ff11fc221e2007c0070022003c391800707422994395809280232c0c1c8897a801f1c8c003833703ea11f4003918f025e3bd42978d4d001e16d42d9858b09fa004435986a51a9d003e2d985b509fa270c31c8959171e216c570400780ee1bcc00b8007001e0d8408e81230c05003e0038017002601dc007836106be08fc1168167008a14a4051400f800e005c0098077001e17a4132841a800f005c3878077001e17a4003800d86be0d8408e812301ae08b40584007803e005c0098015001e00340148035003a05d4006801500ba01dc387852906fa0eec1b0835f0426019c003800f007e455c09a403f8de603d4341814f0c7a01041ae8978806b01dc014835f047e005c1b0806704da010c009402980ee003c2f4802908350076485801d133900a600b8077001e17a41b0835f00ce04a47e7401f802e1c3c03b86f30bba186c136801f06c2047409180b0803f005c03b86f30e1e177430d826d00261cd437985dd0dd60e7c2678129018207aa00bc01300ee0054379800f001a007c01f87a106be0d840918213021a005c01491cf00a100a63888077002a1bcc007800d0bd2015c7e7837b077600a402e85e9013e03d4260816f026900a652f914f14c1005e03b803f06be084c1b08123023a004c2c1800f003e1c4400a86f3001a17a409f825f049a053c26981670052144c1028347002e0dfc62a87290a2a00d201fc00f00ee007c2f4803f017a106a02bca57009900fe009803f01e6007a01fc01f0e22004c03b800f0bd200fc20d86f322b60484264831704bd00fe05780bc803f004c00a80770de6003c006801f0f420d7c109803f00a203d402b8175026a455c02ec39712d9015e5308087148100fe2f4800f00ee007c3d080730dca0d7c10983610246004c2c180150de6003409f814f005200fc289822d019100fe2c186f3027e048c7e791e7068e005c62a87291fc644b479091fb0b8e0314908401f80260054007800d0bd204dc00f803f14ae05b405d890b149a45a452080a703b900fe00a800d00ee003c1af8213007d01460a7802913aa05d2026c089068e04ca00fc137002601dc007801f06be08b403f86e501f201dc1af822d001e19dc14d821300260054006814f00520144294837907760e5c05a40418b2a01a40a1401f826e004c03b80150de6003c00685e906be106c109804b01ee15fc126813f029e007c014c84114bd007e379857f027e0d1c0258fcf002e315439485530069007652691691481005e1a3801704960a6c0204017803a081400f8c55018a3c82009c077018e0d7c116823f06c2004c059804d005200540068077002e031c1af823f0de608b400987530c020d840b3871109ea003c1b281f5025a14a42e189fb07ca001c02e82a1053a12fc03691f10c32020c6428c71193a329c0ae805680db10e40b8405d83ea242c4cd8a55133a31a44fb858b08b1013603b8017018e0d7c11f86f3045a004c3a98213002a003c006813c802701dc063835f045a08fc1b0801702ce1c4410980150de6003c00685e9005202f408e825f007e05b40098a4122ae05ec51b403f82ca45640ba402980ee031c1af822d009a) (ReplayFast.packedGroup 6 0xa489083bb185a24b41df891f0196002a008c5e90a961bb435884c90af213b4008892d08720e7400b864480533d8c4934021871600360068001004200a41ad8ac5072e0014513402f8bba0014000870d027210e43518629219e0d7a016c723000d00a60038021000200a41c883970e462b0c0028a24805305a4010c0070042155c0008021004e24ec006893d0f223ae44a280251281009e2a5832e80471c042c684c30a621db44388f790e6e1cec0dc80e709320c4c07d85048043001c0008939001a24f439180611275007e2fa85ed0426458200ec6c11215003636080068017000400640078016001a00dc0070d82001c000891f112a1c244938b6f125100364db800c8033174c3478cf4802f009c0de40158e061ce4414868700ca241a009c70b000a1c7c039401192560864498400d923e0e2447a400b800a000416c400980020512003c5fd0003002c0048001000e1754254835e80170004003800906be0d84002804b0462004c25440078012000400280070e460042004c0190002002c00480670e1e1754379826d017e057a005c0010016002438780050019002e0038001000a0044004870f0032043400a899f178a007c778852f00150056004800100ce09b437984930d29002e1cb869080130054000800500161e840048399073600da004c35f000a0d8408e80cd00121bd438d40158002002c1af8361023a012c00a802100020014005835f06c20474066870b002a431c118804b0f42053c00b833d007a013431b820302c5005e000800500160d7c1b0811d019a1c2c00a90c7046204343d08495063a080c0b1801b10e20172005c001000a005c86380290032008c10982450066002c004801d0042048408a813b22f600e44298141011d0076014800b005a000400586f70012005c01182450462001402180390e35002e0198001002e008c1228213003200a4863800500160084090801c8017000400b90c7004600cc7d98213005200141a38089006219cc352827702663464017805b00fa002a018c001002e431c0148033004608c41228035000a084c00ec159003a04d41cb8030806b010c3a390f28067005c00c8001081a19fc002817f0bed00c6478832b04a900b60a880d1024a0cf2014c01700020064002870b011a02a2011c35f0001007e5228a4f00c228f200cc3610001005e0008015800a001c00780118172296c1cb898a801f0014385807306c20484066835e8003000400780348003003c00088af1041000600080110d02003c41080b70e1600548bb8ef10e46110400f8c350d0e131200ac00f016e0edc41080310e46009400f40138dde1ba42ec8711048600b2008c029001f0004008833f001e004c0718015046e4864849851b0566111c221906a802700040088015046e482420e40118002004400980330023000400780150d02008c11b80170e46076c84980e109fe004408184150ba61a2417a88570141005e0008287002b001c1b68723001d004e11b8014801f004c00780012432176c849867d067e08dc17e80490bb200b4904828705ea03ba009c00f115e004a00aca5900f1003e000800f0d82005411b868104820a1c8498c4100f203841fd814b01d6130c17a80eb0222138200ac00f0d82004e003836c8023183c07f400f8002003c340801718820a1c1ec400f800e0db400b8001000e11f477a8011074614bc007801503be12d4009809d109500560038715002200fc00a8f78802f000400c8017046e1a0403c909301c20fec208812f00820244075811109c5010690c86e50dd208dc0c09093082a310434086ef1dea111c0508c2704fe0ce43dd83b1021500660008287002f001c3968011007e0cdc00780158a5e14e477a898a801f001c01f876d00210006000800f000e1cb400a8583002e00643a2867911a615341068ad68033000438a8821000e1cb400b80190c1e010400481610a01005e00086f7000e1cb4004800f002e1c6a00ac00100821c54003872d001e0f0400a9287021e084c12a8329008a023c28040458002010438a8015250e0f0408782130ad5005e38a8821048203c200ac01502a6000200ac001000e1cb438a8821001e14bc00b801501e101061c989b0800300040078035978a2082018c0d3071e04c2017cabf140609545d64029800e0e8200cc02901d10006000800f0456006200ac54d03c9000600c80310cf2003c3a2802f178a0384469845715ae000400a917f084e10ac0ec9000802b13dc61e4001802a0002018c0190dde00d40078bc509fe00c40078bc5029603fc382802f01d61a34035873907760ef485c83de80034a1c07e83c1025e04440004031801e00645e2814b01fe1c1407e84ff005e03ac3468031250e1ce41dd83bd07ae0f7c4e7815680630a7c22a846702d500be00c8241001d0066003800f0d820da200ac3f50029000604280010ea202947d982b2802b0a7c33f840d03e63aca007c015001e208200ac031020a00c40048041003219e40228711005e0054070814906fe094c307825b1165011601880410032011c37b800902020e6c20890af0136448407283150b65006601886f7008a0104004801923ba035402f40458062010400c8009008a1402023c39300610066377870f15660fd413585d50032033a022d17b02321aea020c0310067001c39640318062003c1e940318066))) (q (ReplayFast.packedGroup 4 0x160c17f80030dce1c1c84f91cf120a006447c90b304061664538802b0601003e0088003801e000a008c901000e1bd438387090e16241447f88f70b1a1cec39b834d07761a3c47c83b300a6241a007c74100021bcc4ed4003800e240c430908b1de623fc47e8097002d0006000800310da0022001c0090002001c43088ff001e23dc01a83bf0df90006009899b0036001c481801111fa000447b90e3077e2204688890507ba241c34386b50006025c00f40138052242c3a18bdb0022006c014890b000e241400990e311ed00460048011004e07e43c88eb911fe240400d802512090026004890a800f001c360802d006e00b401c8c5b00661ac4326869307ea036201cc0390a5e001c480899b0eda00f639188fe805b00cc358890100aa00e4297802d1ef223fa019c00700362404019886111fd00e600389010072006c33c89ab0e82046c47f4039800e00b447f8eb9120a009448040378846241a00cc67d11e619c400c8906806b156422f8891106623da019c01b0cf21d0408d40318002283a014c001192d006e484838b000228ba00bc52f238900462ab80068017005c008801b1262023423e892b123e0efc36089290016248c81080288023005c3608010802f00244994011801224cc3918925124e0184494400b801224cc49484b50022) (q (ReplayFast.packedGroup 3 0x6018835f0002002400389030426456448385ef0bea17341fd803a80030044001801b000e240c3178905001e240400087ff005e23fc00987a111f9004e5b780228023000c00d8007120618ec485800f1202241c79c84c50079003e00180128013000c00d80010012003c4808011024e4362008c0071206025c6188bdb1209003e004803d0006006c00785b7120d003e001801b11f600040038903001e240402a801111e61e840cc88fd0d0e1a340f08905027223fa008c0030036000428985e3002223dc1df846d0029004600086f3000e240c3d0889d11fa078447f400f80121c5400e4003801200043798741001e) (ReplayFast.packedGroup 0 0x18005000e008400040038042000c005400787120032001c3830019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37113 : (runProg 6 (evenMask 217) (s37113,get4 s37113 0) p37113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h89 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37113 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1739 100),Z5848,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2613,(R Z7469 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z247,Z4383,Z247,Z247⟩,⟨Z973,Z5220,Z973,Z973⟩,⟨Z1957,Z6779,Z1957,Z1957⟩,⟨(R u126 Z2816 126),(R Z7818 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4761 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5388,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z6953,Z2207,Z2207⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u109 Z635 109),(R Z4886 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1393 u89 89),Z5579,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u126 Z2388 126),(R Z7243 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z5088,Z885,Z885⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨Z2659,Z7582,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u69 69),Z4594,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z990 28),Z5281,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1995 7),(R Z6834 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2863⟩,⟨⟨Z476,(R Z4785 u76 76),Z476,Z476⟩,⟨(R u71 Z1171 71),Z5421,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,Z7005,Z2235,Z2235⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨Z1447,Z5740,Z1447,Z1447⟩,⟨(R u109 Z2438 109),(R Z7278 u104 104),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z5155,Z908,Z908⟩,⟨(R u100 Z1846 100),Z6158,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2684,Z7712,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z320 71),Z4683,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5316,Z1051,Z1051⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z2908⟩,⟨⟨Z517,(R Z4808 u76 76),Z517,Z517⟩,⟨Z1224,Z5471,Z1224,Z1224⟩,⟨Z2258,Z7064,Z2258,Z2258⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z720 7),Z4952,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5771,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2501 u104 104),Z7326,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4277,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5188,Z943,Z943⟩,⟨Z1900,Z6723,Z1900,Z1900⟩,⟨Z2758,Z7775,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),(R Z4740 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5367,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6919,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u28 Z554 28),(R Z4859 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5544,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u109 Z2326 109),(R Z7186 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375⟩,⟨⟨(R u32 Z768 32),Z5018,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u1 Z1663 1),Z5803,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z7428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4022 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),Z5066,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5857,Z1746,Z1746⟩,⟨Z2621,(R Z7474 u104 104),Z2621,Z2621⟩⟩,⟨⟨Z270,Z4539,Z270,Z270⟩,⟨Z977,Z5262,Z977,Z977⟩,⟨(R Z1973 u104 104),Z6786,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2826,(R Z7832 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),(R Z4765 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z5400,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2219,Z6976,Z2219,Z2219⟩,(R u121 Z3047 121)⟩,⟨⟨(R u109 Z644 109),(R Z4891 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5712,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2394 126),(R Z7260 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z5096,Z892,Z892⟩,⟨(R Z1789 u36 36),Z6050,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2663 u116 116),Z7601,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4614,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1008,Z5293,Z1008,Z1008⟩,⟨(R u71 Z2018 71),Z6852,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2874⟩,⟨⟨Z486,(R Z4792 u76 76),Z486,Z486⟩,⟨Z1182,Z5426,Z1182,Z1182⟩,⟨Z2239,(R Z7020 u116 116),Z2239,Z2239⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z699 u94 94),Z4935,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5745,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2459,Z7289,Z2459,Z2459⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z912,Z5161,Z912,Z912⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6298,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2691 u36 36),Z7717,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4698,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,Z5322,Z1060,Z1060⟩,⟨(R u121 Z2112 121),Z6894,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z535,(R Z4817 u76 76),Z535,Z535⟩,⟨Z1231,Z5490,Z1231,Z1231⟩,⟨(R u100 Z2270 100),Z7078,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3318⟩,⟨⟨(R u71 Z733 71),Z4964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u96 96),Z5776,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2505 u104 104),(R Z7341 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4291,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z950,Z5198,Z950,Z950⟩,⟨(R u109 Z1908 109),Z6731,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2767 u125 125),Z7781,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5373,Z1105,Z1105⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z558 28),(R Z4864 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1347 28),Z5548,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u109 Z2336 109),Z7193,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3384⟩,⟨⟨(R u32 Z777 32),Z5026,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1692 65),Z5809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z7438,Z2560,Z2560⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4035 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z859 u89 89),Z5078,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1752 100),Z5866,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2633,(R Z7482 u104 104),Z2633,Z2633⟩⟩,⟨⟨Z287,Z4567,Z287,Z287⟩,⟨Z982,Z5266,Z982,Z982⟩,⟨Z1977,Z6800,Z1977,Z1977⟩,(R u63 Z2839 63)⟩,⟨⟨Z452,(R Z4773 u76 76),Z452,Z452⟩,⟨(R u7 Z1148 7),Z5405,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,Z6981,Z2223,Z2223⟩,(R u121 Z3060 121)⟩,⟨⟨Z654,(R Z4896 u76 76),Z654,Z654⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5720,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u63 Z2409 63),Z7264,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5100,Z899,Z899⟩,⟨(R u100 Z1793 100),(R Z6082 u104 104),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2668,(R Z7658 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),Z4658,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5298,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2023 71),(R Z6869 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2878⟩,⟨⟨(R Z490 u76 76),(R Z4796 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u32 Z1197 32),Z5460,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2243,Z7026,Z2243,Z2243⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z704 u94 94),Z4942,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1487,Z5755,Z1487,Z1487⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7299,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3583⟩⟩,⟨⟨⟨Z87,Z4239,Z87,Z87⟩,⟨Z916,Z5173,Z916,Z916⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6338,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2738,(R Z7723 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),Z4710,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u69 69),Z5333,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6898,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z543 u76 76),(R Z4824 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1239 57),Z5495,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2276 100),Z7112,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3328⟩,⟨⟨(R u71 Z742 71),Z5006,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5781,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z7390 u104 104) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4303,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z964,Z5204,Z964,Z964⟩,⟨Z1924,Z6753,Z1924,Z1924⟩,⟨(R u126 Z2800 126),(R Z7787 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4749 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z5378,Z1114,Z1114⟩,⟨Z2187,Z6934,Z2187,Z2187⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u28 Z565 28),(R Z4870 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1384,Z5557,Z1384,Z1384⟩,⟨(R (R u109 Z2345 109) u125 125),Z7199,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3390⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5040,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u58 58) u178 178),Z7443,(R (R Z2584 u58 58) u178 178),(R (R Z2584 u58 58) u178 178)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,Z5083,Z877,Z877⟩,⟨Z1756,Z5962,Z1756,Z1756⟩,⟨Z2655,Z7506,Z2655,Z2655⟩⟩,⟨⟨Z291,Z4575,Z291,Z291⟩,⟨Z986,Z5272,Z986,Z986⟩,⟨(R u7 Z1987 7),Z6817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2854⟩,⟨⟨Z459,(R Z4778 u76 76),Z459,Z459⟩,⟨(R u71 Z1163 71),Z5410,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2230,Z6991,Z2230,Z2230⟩,(R u28 Z3091 28)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4905,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5734,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u109 Z2429 109),(R Z7273 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4179,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z5148,Z904,Z904⟩,⟨(R u100 Z1799 100),Z6118,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2675,Z7701,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),Z4667,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5304,Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z6885,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2897⟩,⟨⟨Z500,(R Z4803 u76 76),Z500,Z500⟩,⟨Z1212,Z5467,Z1212,Z1212⟩,⟨Z2249,Z7033,Z2249,Z2249⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z713 7),Z4947,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5759,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2486,(R Z7305 u116 116),Z2486,Z2486⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4269,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5180,Z938,Z938⟩,⟨Z1894,Z6590,Z1894,Z1894⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7729,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),Z4722,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5337,Z1077,Z1077⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6909,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u28 Z549 28),(R Z4853 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1291 28),Z5501,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2285 100),Z7171,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3357⟩,⟨⟨(R u71 Z749 71),Z5010,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1614 32),Z5796,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2541 121),Z7416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4342,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5211,Z969,Z969⟩,⟨Z1937,(R Z6762 u116 116),Z1937,Z1937⟩,⟨(R u126 Z2809 126),Z7793,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,(R Z4754 u76 76),Z387,Z387⟩,⟨(R Z1126 u94 94),Z5384,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z6941 u104 104),Z2196,Z2196⟩,(R u57 Z3020 57)⟩,⟨⟨Z628,(R Z4874 u76 76),Z628,Z628⟩,⟨(R (R Z1388 u89 89) u92 92),Z5570,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7223,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3427⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5045,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1706,Z5843,Z1706,Z1706⟩,⟨(R Z2608 u116 116),(R Z7459 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3990 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5054,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1740 100),Z5850,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2616,Z7470,Z2616,Z2616⟩⟩,⟨⟨Z265,Z4403,Z265,Z265⟩,⟨Z974,Z5258,Z974,Z974⟩,⟨Z1960,Z6780,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7822,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4762 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5397,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2210 u171 171),Z6965,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z637,(R Z4887 u76 76),Z637,Z637⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5582,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 Z2390 126),Z7244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z5092,Z887,Z887⟩,⟨Z1779,Z6030,Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R Z7586 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4602,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z997,Z5282,Z997,Z997⟩,⟨(R u7 Z1996 7),Z6835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2864⟩,⟨⟨Z483,(R Z4788 u76 76),Z483,Z483⟩,⟨(R u71 Z1172 71),Z5422,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2236,Z7010,Z2236,Z2236⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨Z1459,Z5741,Z1459,Z1459⟩,⟨(R u109 Z2440 109),(R (R Z7285 u104 104) u116 116),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z5158,Z909,Z909⟩,⟨(R u100 Z1848 100),Z6166,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2687 u36 36),(R Z7713 u104 104),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,Z5318,Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2913⟩,⟨⟨Z518,(R Z4809 u76 76),Z518,Z518⟩,⟨Z1227,Z5476,Z1227,Z1227⟩,⟨Z2261,Z7071,Z2261,Z2261⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z722 7),Z4956,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1566 63),Z5772,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2502 u104 104),Z7332,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4286,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z5190,Z945,Z945⟩,⟨(R u109 Z1902 109),Z6725,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2761,Z7776,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),(R Z4741 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5368,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6920,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u121 Z2952 121)⟩,⟨⟨Z555,(R Z4861 u76 76),Z555,Z555⟩,⟨(R (R Z1340 u92 92) u94 94),Z5545,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u109 Z2330 109),Z7187,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3378⟩,⟨⟨(R u32 Z770 32),Z5019,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u1 Z1666 1),Z5804,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z7435,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5067,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1749 100),Z5858,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2623,Z7478,Z2623,Z2623⟩⟩,⟨⟨Z272,Z4543,Z272,Z272⟩,⟨(R u28 Z978 28),Z5263,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1974 u104 104),Z6789,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2827 63),(R (R Z7844 u104 104) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4766 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1143 7),Z5401,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,(R Z6977 u104 104),Z2220,Z2220⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z646 u69 69),(R Z4892 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5713,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2401,Z7261,Z2401,Z2401⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z5097,Z894,Z894⟩,⟨(R Z1790 u36 36),Z6058,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2664 u116 116),Z7602,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4650,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5294,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z6857,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z487 u76 76),(R Z4793 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u32 Z1193 32),Z5429,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2240,(R Z7022 u104 104),Z2240,Z2240⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z701 u94 94),Z4937,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5748,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2461,(R Z7292 u116 116),Z2461,Z2461⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4231,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,Z5162,Z913,Z913⟩,⟨(R (R u100 Z1866 100) u104 104),Z6314,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2692 u36 36),(R Z7718 u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4699,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,Z5323,Z1067,Z1067⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6895,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z2928 u104 104)⟩,⟨⟨Z538,(R Z4819 u76 76),Z538,Z538⟩,⟨(R Z1232 u96 96),Z5491,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2271,Z7079,Z2271,Z2271⟩,Z3322⟩,⟨⟨(R u71 Z736 71),Z4972,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5777,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2506 u104 104),(R Z7348 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4298,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,Z5201,Z952,Z952⟩,⟨(R u109 Z1911 109),Z6733,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2769 u125 125),(R Z7782 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4746 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1106,Z5375,Z1106,Z1106⟩,⟨Z2183,Z6928,Z2183,Z2183⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u28 Z560 28),(R Z4865 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1349 28),Z5549,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u109 Z2339 109),Z7195,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3385⟩,⟨⟨Z780,Z5036,Z780,Z780⟩,⟨(R u65 Z1694 65),Z5811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z7439 u104 104),Z2576,Z2576⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4041 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5079,Z864,Z864⟩,⟨(R u100 Z1753 100),Z5869,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2635 u179 179),(R Z7484 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z288,Z4570,Z288,Z288⟩,⟨Z983,Z5268,Z983,Z983⟩,⟨(R u7 Z1981 7),Z6807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z2840 63)⟩,⟨⟨Z453,(R Z4774 u76 76),Z453,Z453⟩,⟨(R u7 Z1149 7),Z5406,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z6986,Z2224,Z2224⟩,(R Z3069 u127 127)⟩,⟨⟨Z657,(R Z4898 u76 76),Z657,Z657⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5721,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 Z2411 63),Z7266,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z5113,Z901,Z901⟩,⟨(R u100 Z1794 100),Z6090,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2670,Z7659,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z309 7),Z4659,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5299,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2024 u104 104),(R (R Z6876 u104 104) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2884⟩,⟨⟨Z491,(R Z4797 u76 76),Z491,Z491⟩,⟨(R u32 Z1200 32),Z5462,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2245,(R Z7027 u104 104),Z2245,Z2245⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z705,Z4943,Z705,Z705⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5756,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7301,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z4243,Z88,Z88⟩,⟨Z917,Z5174,Z917,Z917⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6346,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7725 u104 104) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4711,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1074 u69 69),Z5334,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2123 121),(R Z6899 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z544 u76 76),(R Z4849 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1242 57),Z5496,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2279 100),(R Z7158 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3351⟩,⟨⟨(R u71 Z745 71),Z5007,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),Z5783,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),(R Z7393 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4306,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z966,Z5205,Z966,Z966⟩,⟨Z1925,Z6755,Z1925,Z1925⟩,⟨(R u126 Z2803 126),(R (R Z7789 u104 104) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4751 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,Z5379,Z1118,Z1118⟩,⟨Z2188,Z6935,Z2188,Z2188⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u28 Z566 28),(R Z4871 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1385,Z5566,Z1385,Z1385⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7200 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3422⟩,⟨⟨(R Z806 u76 76),Z5042,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),Z5839,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7454,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,Z5084,Z879,Z879⟩,⟨Z1757,Z5978,Z1757,Z1757⟩,⟨Z2656,Z7516,Z2656,Z2656⟩⟩,⟨⟨Z292,Z4578,Z292,Z292⟩,⟨(R u28 Z987 28),Z5273,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z6823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2855⟩,⟨⟨Z460,(R Z4779 u76 76),Z460,Z460⟩,⟨(R u71 Z1165 71),Z5412,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2232,Z7002,Z2232,Z2232⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4914,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5736,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u109 Z2431 109),Z7274,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4182,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z905,Z5150,Z905,Z905⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨Z2677,Z7704,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),Z4675,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z6886,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z503,(R Z4804 u76 76),Z503,Z503⟩,⟨Z1215,Z5468,Z1215,Z1215⟩,⟨Z2252,Z7038,Z2252,Z2252⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z714 7),Z4948,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2487,Z7306,Z2487,Z2487⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4271,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5181,Z940,Z940⟩,⟨(R Z1895 u45 45),Z6690,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2748,(R Z7732 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),(R Z4733 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5338,Z1079,Z1079⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6911,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u57 Z2947 57)⟩,⟨⟨Z551,(R Z4854 u76 76),Z551,Z551⟩,⟨(R u28 Z1302 28),Z5504,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2291 u76 76),Z7177,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3359⟩,⟨⟨(R u71 Z751 71),Z5015,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5798,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2542 121),Z7417,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z5215,Z970,Z970⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6764,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2812 126),(R Z7796 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4757 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),Z5385,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z6942,Z2198,Z2198⟩,(R u57 Z3021 57)⟩,⟨⟨(R u109 Z629 109),(R Z4883 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5574,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7236 u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3428⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5047,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1712,Z5844,Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z7460,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5058,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1741 100),Z5854,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2619,(R Z7472 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z267,Z4531,Z267,Z267⟩,⟨(R u28 Z975 28),Z5259,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1971 u104 104),Z6782,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2821,(R (R Z7825 u104 104) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z424 65),(R Z4763 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5398,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2212 u171 171),Z6974,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u109 Z638 109),(R Z4889 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 Z1397 28),Z5584,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2391 126),(R Z7246 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,Z5093,Z888,Z888⟩,⟨(R Z1787 u36 36),Z6034,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2661 u116 116),Z7598,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4606,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z999,Z5283,Z999,Z999⟩,⟨(R u7 Z1997 7),(R Z6837 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2872 u127 127)⟩,⟨⟨Z484,(R Z4789 u76 76),Z484,Z484⟩,⟨(R u71 Z1174 71),Z5424,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2237,Z7016,Z2237,Z2237⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z685,Z4932,Z685,Z685⟩,⟨Z1461,Z5743,Z1461,Z1461⟩,⟨(R Z2452 u127 127),(R Z7286 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4211,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,Z5159,Z910,Z910⟩,⟨(R u100 Z1853 100),Z6174,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2689 u36 36),Z7714,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4694,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5320,Z1056,Z1056⟩,⟨(R u57 Z2091 57),Z6892,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z519,(R Z4810 u76 76),Z519,Z519⟩,⟨(R Z1229 u96 96),Z5479,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2267 u36 36),Z7073,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,Z5774,Z1590,Z1590⟩,⟨Z2503,Z7336,Z2503,Z2503⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z4287,Z141,Z141⟩,⟨Z947,Z5193,Z947,Z947⟩,⟨Z1903,(R Z6726 u104 104),Z1903,Z1903⟩,⟨Z2764,Z7778,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),(R Z4742 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5369,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2166,Z6923,Z2166,Z2166⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z556 28),(R Z4862 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1341,Z5546,Z1341,Z1341⟩,⟨(R u109 Z2332 109),Z7189,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3380⟩,⟨⟨Z771,Z5023,Z771,Z771⟩,⟨(R u1 Z1672 1),Z5805,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z7436,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4030 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5071,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1750 100),Z5860,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2629,(R Z7479 u104 104),Z2629,Z2629⟩⟩,⟨⟨Z284,Z4562,Z284,Z284⟩,⟨(R u28 Z979 28),Z5264,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1975,Z6790,Z1975,Z1975⟩,⟨(R u63 Z2830 63),(R Z7845 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z440,(R Z4768 u76 76),Z440,Z440⟩,⟨(R u7 Z1145 7),Z5403,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2221,Z6979,Z2221,Z2221⟩,(R u121 Z3058 121)⟩,⟨⟨Z652,(R Z4894 u76 76),Z652,Z652⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5715,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u63 Z2407 63),Z7262,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3488⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4107,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z5098,Z895,Z895⟩,⟨Z1791,Z6066,Z1791,Z1791⟩,⟨Z2665,Z7653,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),Z4651,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1019 u116 116),Z5295,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2021 71),(R Z6858 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z488 u76 76),(R Z4794 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1195,Z5454,Z1195,Z1195⟩,⟨Z2241,Z7024,Z2241,Z2241⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z702 u94 94),Z4938,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5750,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2463,Z7296,Z2463,Z2463⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4233,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z914,Z5163,Z914,Z914⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6330 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2719,(R Z7721 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),Z5324,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),(R Z6896 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R Z540 u76 76),(R Z4820 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1233 u96 96),Z5492,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u100 Z2273 100),(R Z7080 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3325⟩,⟨⟨(R u71 Z739 71),Z4973,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5779,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2507,Z7366,Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4299,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z958,Z5202,Z958,Z958⟩,⟨(R u109 Z1914 109),Z6748,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2770 u125 125),Z7783,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4747 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z5376,Z1108,Z1108⟩,⟨Z2185,Z6931,Z2185,Z2185⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u28 Z563 28),(R Z4866 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7197 u104 104),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3386⟩,⟨⟨Z788,Z5037,Z788,Z788⟩,⟨(R u65 Z1695 65),Z5812,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7440,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z5081,Z873,Z873⟩,⟨(R u100 Z1754 100),Z5954,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2651,Z7485,Z2651,Z2651⟩⟩,⟨⟨Z289,Z4571,Z289,Z289⟩,⟨(R u28 Z984 28),Z5270,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2848⟩,⟨⟨Z456,(R Z4775 u76 76),Z456,Z456⟩,⟨(R u71 Z1158 71),Z5408,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2225,(R Z6987 u104 104),Z2225,Z2225⟩,Z3071⟩,⟨⟨Z663,(R Z4899 u76 76),Z663,Z663⟩,⟨(R u28 Z1410 28),Z5722,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2423 u45 45),(R Z7267 u104 104),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,Z5145,Z902,Z902⟩,⟨(R u100 Z1796 100),Z6102,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2671,(R Z7673 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z310 7),Z4662,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1023,Z5300,Z1023,Z1023⟩,⟨Z2044,(R Z6879 u116 116),Z2044,Z2044⟩,Z2885⟩,⟨⟨(R Z492 u76 76),(R Z4799 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1205,Z5464,Z1205,Z1205⟩,⟨Z2246,(R (R Z7029 u104 104) u116 116),Z2246,Z2246⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5757,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7302 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4253,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z5176,Z924,Z924⟩,⟨Z1871,(R Z6430 u104 104),Z1871,Z1871⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7726 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,Z4714,Z334,Z334⟩,⟨(R Z1075 u69 69),Z5335,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2125 121),Z6900,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2941 57)⟩,⟨⟨Z545,(R Z4850 u76 76),Z545,Z545⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R Z7163 u104 104),Z2280,Z2280⟩,Z3353⟩,⟨⟨(R u71 Z746 71),Z5008,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5784,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2535 121),Z7405,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4330,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z967,Z5206,Z967,Z967⟩,⟨Z1928,Z6760,Z1928,Z1928⟩,⟨(R u126 Z2806 126),(R Z7790 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4752 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),Z5380,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6937,Z2189,Z2189⟩,Z3018⟩,⟨⟨Z599,(R Z4872 u76 76),Z599,Z599⟩,⟨Z1386,Z5568,Z1386,Z1386⟩,⟨(R (R u109 Z2347 109) u125 125),Z7201,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3424⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5043,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1703 65),Z5840,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7456 u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z5085,Z882,Z882⟩,⟨Z1758,Z5994,Z1758,Z1758⟩,⟨Z2657,(R Z7520 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z293,Z4581,Z293,Z293⟩,⟨(R u28 Z988 28),Z5274,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1992 7),Z6832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2857⟩,⟨⟨Z472,(R Z4782 u76 76),Z472,Z472⟩,⟨(R u71 Z1167 71),Z5413,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,Z7003,Z2233,Z2233⟩,Z3103⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4919,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1414 28),Z5738,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2432,(R Z7276 u116 116),Z2432,Z2432⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4189,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z5151,Z906,Z906⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨Z2679,Z7705,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z317 7),Z4679,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5308,Z1046,Z1046⟩,⟨(R Z2055 u36 36),Z6887,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z514,(R Z4806 u76 76),Z514,Z514⟩,⟨Z1220,Z5469,Z1220,Z1220⟩,⟨Z2254,Z7044,Z2254,Z2254⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z716 7),Z4949,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5769,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2493,Z7308,Z2493,Z2493⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4274,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z5184,Z941,Z941⟩,⟨(R Z1897 u45 45),Z6713,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2749,(R Z7771 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),(R Z4735 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z5363,Z1082,Z1082⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6912 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u28 Z552 28),(R Z4856 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5506,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u109 Z2323 109),(R Z7183 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩,⟨⟨Z754,Z5016,Z754,Z754⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z5800,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),Z7419,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4359,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6767,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2813 126),(R Z7801 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4758 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),Z5386,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2200,(R Z6944 u116 116),Z2200,Z2200⟩,(R u57 Z3022 57)⟩,⟨⟨Z631,(R Z4884 u76 76),Z631,Z631⟩,⟨(R (R Z1390 u89 89) u92 92),Z5575,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7240,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3430⟩,⟨⟨Z811,Z5049,Z811,Z811⟩,⟨Z1729,Z5845,Z1729,Z1729⟩,⟨Z2611,Z7461,Z2611,Z2611⟩,(R Z3978 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4014 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5062,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨Z2620,Z7473,Z2620,Z2620⟩⟩,⟨⟨Z268,Z4535,Z268,Z268⟩,⟨Z976,Z5261,Z976,Z976⟩,⟨(R Z1972 u104 104),Z6784,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2825,(R Z7828 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4764 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5399,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2217,Z6975,Z2217,Z2217⟩,(R u121 Z3046 121)⟩,⟨⟨(R u109 Z641 109),(R Z4890 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1398 28),Z5711,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2393 126),Z7247,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,Z5095,Z891,Z891⟩,⟨(R Z1788 u36 36),Z6042,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2662 u116 116),Z7599,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4610,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,Z5292,Z1002,Z1002⟩,⟨(R u71 Z2016 71),Z6838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2873 u127 127)⟩,⟨⟨Z485,(R Z4790 u76 76),Z485,Z485⟩,⟨(R u71 Z1175 71),Z5425,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,(R Z7017 u104 104),Z2238,Z2238⟩,(R u126 Z3200 126)⟩,⟨⟨Z689,Z4933,Z689,Z689⟩,⟨Z1464,Z5744,Z1464,Z1464⟩,⟨Z2454,(R Z7288 u116 116),Z2454,Z2454⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z911,Z5160,Z911,Z911⟩,⟨(R u100 Z1859 100),(R Z6214 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2690 u36 36),(R Z7716 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z327 71),Z4695,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,Z5321,Z1058,Z1058⟩,⟨(R u57 Z2093 57),Z6893,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z2926 u116 116)⟩,⟨⟨Z531,(R Z4811 u76 76),Z531,Z531⟩,⟨(R Z1230 u96 96),Z5488,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2269,(R Z7077 u104 104),Z2269,Z2269⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z725 7),Z4962,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,Z5775,Z1591,Z1591⟩,⟨(R Z2504 u104 104),Z7337,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3670⟩⟩,⟨⟨⟨Z162,Z4290,Z162,Z162⟩,⟨Z948,Z5197,Z948,Z948⟩,⟨(R u109 Z1905 109),Z6727,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2766 u125 125),(R Z7780 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4744 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5371,Z1103,Z1103⟩,⟨Z2175,Z6925,Z2175,Z2175⟩,(R u121 Z2956 121)⟩,⟨⟨Z557,(R Z4863 u76 76),Z557,Z557⟩,⟨(R u28 Z1346 28),Z5547,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u109 Z2334 109),Z7191,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3382⟩,⟨⟨(R u32 Z774 32),Z5025,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1689 65),Z5807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z7437,Z2556,Z2556⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4031 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z5073,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1751 100),Z5864,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,(R (R Z7481 u104 104) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z286,Z4566,Z286,Z286⟩,⟨Z980,Z5265,Z980,Z980⟩,⟨(R Z1976 u104 104),(R Z6791 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2836 63),(R Z7851 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z450,(R Z4769 u76 76),Z450,Z450⟩,⟨(R u7 Z1146 7),Z5404,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,(R Z6980 u116 116),Z2222,Z2222⟩,(R u121 Z3059 121)⟩,⟨⟨Z653,(R Z4895 u76 76),Z653,Z653⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5719,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2408,(R Z7263 u116 116),Z2408,Z2408⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z4110,Z35,Z35⟩,⟨Z897,Z5099,Z897,Z897⟩,⟨(R u100 Z1792 100),Z6074,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2667,Z7656,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),Z4655,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5296,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2022 71),Z6868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z489 u76 76),(R Z4795 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 Z1196 32),Z5458,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2242,(R Z7025 u116 116),Z2242,Z2242⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z703 u94 94),Z4941,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5754,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2472,Z7298,Z2472,Z2472⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5172,Z915,Z915⟩,⟨(R (R u100 Z1868 100) u116 116),Z6334,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2735,Z7722,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4703,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u69 69),Z5325,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2119 121),Z6897,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R Z541 u76 76),(R Z4821 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1234 u96 96),Z5494,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2274,Z7081,Z2274,Z2274⟩,Z3326⟩,⟨⟨(R u71 Z740 71),Z4975,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5780,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7381 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3694⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4302,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z961,Z5203,Z961,Z961⟩,⟨(R Z1920 u69 69),Z6749,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2771 u125 125),(R Z7785 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4748 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,Z5377,Z1109,Z1109⟩,⟨Z2186,Z6932,Z2186,Z2186⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z564,(R Z4869 u76 76),Z564,Z564⟩,⟨Z1361,Z5556,Z1361,Z1361⟩,⟨(R (R u109 Z2344 109) u125 125),Z7198,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3388⟩,⟨⟨Z799,Z5038,Z799,Z799⟩,⟨(R u65 Z1698 65),Z5814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7442 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4043 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,Z5082,Z875,Z875⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨Z2652,(R Z7488 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z290,Z4574,Z290,Z290⟩,⟨(R u28 Z985 28),Z5271,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1986 7),(R Z6816 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2852⟩,⟨⟨Z458,(R Z4777 u76 76),Z458,Z458⟩,⟨(R u71 Z1161 71),Z5409,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,Z6988,Z2226,Z2226⟩,(R u28 Z3080 28)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4901 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5723,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u109 Z2428 109),(R Z7270 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4167,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z903,Z5146,Z903,Z903⟩,⟨(R u100 Z1797 100),Z6110,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2673,Z7675,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1027,Z5301,Z1027,Z1027⟩,⟨Z2045,Z6884,Z2045,Z2045⟩,Z2888⟩,⟨⟨Z493,(R Z4802 u76 76),Z493,Z493⟩,⟨Z1209,Z5466,Z1209,Z1209⟩,⟨Z2248,(R Z7032 u116 116),Z2248,Z2248⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z710 7),Z4946,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5758,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2481,Z7303,Z2481,Z2481⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4255,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5178,Z935,Z935⟩,⟨(R Z1893 u45 45),(R Z6582 u104 104),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7728 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4715,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5336,Z1076,Z1076⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6906,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z548,(R Z4852 u76 76),Z548,Z548⟩,⟨Z1288,Z5499,Z1288,Z1288⟩,⟨(R u100 Z2282 100),Z7167,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3355⟩,⟨⟨(R u71 Z748 71),Z5009,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5786,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2538 121),Z7412,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3754⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4334,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z968,Z5208,Z968,Z968⟩,⟨Z1931,Z6761,Z1931,Z1931⟩,⟨(R u126 Z2807 126),(R Z7792 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4753 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1124 u94 94),Z5383,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,Z6940,Z2194,Z2194⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z625 u45 45),(R Z4873 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1387,Z5569,Z1387,Z1387⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7220,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3425⟩,⟨⟨(R Z808 u96 96),Z5044,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z7457,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z5086,Z884,Z884⟩,⟨Z1763,Z6002,Z1763,Z1763⟩,⟨Z2658,Z7533,Z2658,Z2658⟩⟩,⟨⟨(R Z294 u69 69),Z4582,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z989,Z5275,Z989,Z989⟩,⟨(R u7 Z1993 7),Z6833,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2858⟩,⟨⟨Z473,(R Z4784 u76 76),Z473,Z473⟩,⟨(R u71 Z1169 71),Z5415,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,(R Z7004 u104 104),Z2234,Z2234⟩,(R Z3118 u116 116)⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R u28 Z1418 28),Z5739,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2434,Z7277,Z2434,Z2434⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4190,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z5152,Z907,Z907⟩,⟨Z1817,(R Z6150 u104 104),Z1817,Z1817⟩,⟨Z2681,(R Z7707 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z319 71),Z4682,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,Z5310,Z1049,Z1049⟩,⟨(R Z2056 u36 36),Z6888,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z515,(R Z4807 u76 76),Z515,Z515⟩,⟨Z1221,Z5470,Z1221,Z1221⟩,⟨Z2255,Z7059,Z2255,Z2255⟩,(R (R u63 (R Z3237 u61 61) 63) u191 191)⟩,⟨⟨(R u7 Z719 7),Z4950,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5770,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2499,Z7314,Z2499,Z2499⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4275,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z5185,Z942,Z942⟩,⟨(R u109 Z1899 109),Z6719,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2757,Z7772,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),(R Z4736 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5366,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6915 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R u121 Z2949 121)⟩,⟨⟨Z553,(R Z4857 u76 76),Z553,Z553⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5536,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u109 Z2325 109),Z7184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩,⟨⟨Z758,Z5017,Z758,Z758⟩,⟨Z1659,Z5802,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z7421 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z5218,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6775,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2815 126),Z7807,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4759 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z5387,Z1129,Z1129⟩,⟨Z2206,Z6947,Z2206,Z2206⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u109 Z632 109),(R Z4885 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5578,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u126 Z2386 126),Z7241,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨(R u1 Z814 1),Z5051,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u36 36),Z5847,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2612 u116 116),(R Z7463 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z3979 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37113 ok37113)
