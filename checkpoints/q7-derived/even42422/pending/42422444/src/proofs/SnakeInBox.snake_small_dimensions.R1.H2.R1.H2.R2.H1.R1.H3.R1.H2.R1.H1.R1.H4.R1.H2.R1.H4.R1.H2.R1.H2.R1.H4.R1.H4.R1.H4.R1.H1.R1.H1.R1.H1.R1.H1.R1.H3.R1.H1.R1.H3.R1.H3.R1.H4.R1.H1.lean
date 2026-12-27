import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s17130 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134704670924888) (lf 155653) (lf 155653)) (lf 11215908654132681342992) (lf 1810525) (lf 3211591)) (node (node (lf 10805715085) (lf 7969687071156861091852) (lf 10805715085) (lf 10805715085)) (lf 846779546229620890) (lf 134155788370084) (lf 119857237147676)) (node (node (lf 6936696433977169445004) (lf 8191246172719034187814) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6778691653) (lf 811059) (lf 139648446742556)) (node (lf 1026915284114751620) (lf 16040845519) (lf 3449251) (lf 126459138850916))) (node (node (node (lf 2483101701) (lf 108864000188486) (lf 2483101701) (lf 2483101701)) (lf 12282388627) (lf 1826911) (lf 3359063)) (node (node (lf 10403111059) (lf 5682272796012252938260) (lf 10403111059) (lf 10403111059)) (lf 96111964126363120197550110) (lf 1108016365720846502) (lf 2031736)) (node (lf 10805829783) (lf 12027736546106405347394) (lf 8523817079) (lf 8412724189696705167388)) (node (lf 10994520702001000833058) (lf 48933972369429) (lf 3227927) (lf 8265096208204882935862))) (node (node (node (lf 145140366835721) (lf 5903651732698609958920) (lf 145140366835721) (lf 145140366835721)) (lf 135802505339063) (lf 9371954918371161129118) (lf 3309935)) (node (node (lf 1252030385236402194) (lf 7969759133148945661972) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 7084410014100092207262) (lf 15973761194) (lf 116561118134336)) (node (lf 10625612834976808796176) (lf 14564270279) (lf 206716307161176) (lf 123157516910646)) (node (lf 103915728511147) (lf 12618104419557378146326) (lf 3260711) (lf 7822320312737077985344))) (node (node (node (lf 647199) (lf 6124985642184786214924) (lf 647199) (lf 647199)) (lf 136352328261814) (lf 1859683) (lf 3416479)) (node (node (lf 120409073885339) (lf 7231862355198526914592) (lf 120409073885339) (lf 120409073885339)) (lf 869298094524989600) (lf 1958063) (lf 139652607492186)) (node (lf 11208532131) (lf 1695823) (lf 14093884496544902529118) (lf 116561655005256)) (node (lf 4228243499) (lf 136354476007636) (lf 3522869) (lf 9150593976835685220424)))) (node (node (node (node (lf 548899) (lf 855760903269236748) (lf 548899) (lf 548899)) (lf 12953460911) (lf 6241869853) (lf 3342663)) (node (node (lf 11879456905) (lf 7010483400919983849484) (lf 11879456905) (lf 11879456905)) (lf 12685107357) (lf 7449927751) (lf 136349911810076)) (node (node (lf 8117414157133615890572) (lf 999903583229689918) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377182403) (lf 2007267) (lf 8412535038512355262492)) (node (lf 1324087980348203042) (lf 15101141137) (lf 3227913) (lf 139653412798566))) (node (node (node (lf 13221568645) (lf 972885279906660420) (lf 13221568645) (lf 13221568645)) (lf 20669939748) (lf 8523604059) (lf 3408225)) (node (node (lf 14161240211) (lf 828747003763834900) (lf 14161240211) (lf 14161240211)) (lf 106115691405487) (lf 8121016421) (lf 125355869110316)) (node (lf 12819095707) (lf 126457663250626) (lf 1040503) (lf 9372062967922403770396)) (node (lf 11611234467) (lf 12544200348022960848916) (lf 3195163) (lf 9371972910223507357750))) (node (node (node (lf 13422895236) (lf 7010528434717234380808) (lf 13422895236) (lf 13422895236)) (lf 100617327796375) (lf 53332690018337) (lf 3391859)) (node (node (lf 12215050386) (lf 972878684648833046) (lf 12215050386) (lf 12215050386)) (lf 1581121) (lf 893029) (lf 116561655005256)) (node (lf 106113677893777) (lf 13490495625) (lf 136905573990584) (lf 105565599039546)) (node (lf 103915460059277) (lf 8120901717) (lf 3195179) (lf 8265123235300205346880))) (node (node (node (lf 1433745) (lf 7010429357724455305228) (lf 1433745) (lf 1433745)) (lf 34638576050203) (lf 15369789635) (lf 3539325)) (node (node (lf 837756402579759250) (lf 7969849211738563002400) (lf 837756402579759250) (lf 837756402579759250)) (lf 13356277955) (lf 17114718439) (lf 139653010145376)) (node (lf 11476983971) (lf 6375989319) (lf 140204310388959) (lf 139651399532616)) (node (lf 7449600047) (lf 52232909840411) (lf 3162431) (lf 8412724220483030745172)))) (node (node (node (node (lf 1597573) (lf 101165808181280) (lf 1597573) (lf 1597573)) (lf 12953460881) (lf 6241820701) (lf 3391821)) (node (node (lf 1450129) (lf 6493992581253686394892) (lf 1450129) (lf 1450129)) (lf 864795044787617948) (lf 131407143526599) (lf 1523770)) (node (node (lf 4228128799) (lf 999917876880851032) (lf 4228128799) (lf 4228128799)) (lf 125908377182341) (lf 1859795) (lf 9371783744745506291740)) (node (lf 127005875298467) (lf 1728595) (lf 3195149) (lf 8043735273822407524396))) (node (node (node (lf 11074183301) (lf 1071975466825269336) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 123710025195679) (lf 3457381)) (node (node (lf 117108525670547) (lf 6051252713483388846100) (lf 117108525670547) (lf 117108525670547)) (lf 106115691372703) (lf 197918938923080) (lf 119858981978166)) (node (lf 14966841503) (lf 5973286983) (lf 17114800375) (lf 125355869110316)) (node (lf 12550758563) (lf 9003002018649834406084) (lf 3440925) (lf 9150539925943575281722))) (node (node (node (lf 95118293082253) (lf 7969849198544423469064) (lf 95118293082253) (lf 95118293082253)) (lf 7010591510958326464662) (lf 15101321437) (lf 3424633)) (node (node (lf 50031738724379) (lf 6125039693076896153626) (lf 50031738724379) (lf 50031738724379)) (lf 175926222913568) (lf 1648386740300070958) (lf 139651399532616)) (node (lf 1008911880453079196) (lf 1486237360290619458) (lf 1007725) (lf 139650460008506)) (node (lf 846773498580123788) (lf 53332287332425) (lf 3211569) (lf 9150620994035402981440))) (node (node (node (lf 1695919) (lf 7969660049559096819724) (lf 1695919) (lf 1695919)) (lf 105016045559963) (lf 15504007331) (lf 3441023)) (node (node (lf 981886983952621714) (lf 7453277329477995986980) (lf 981886983952621714) (lf 981886983952621714)) (lf 13624729795) (lf 1958065) (lf 100066027552796)) (node (lf 15235113123) (lf 1695943) (lf 140204243271902) (lf 139652204838996)) (node (lf 16040468655) (lf 121510733373595) (lf 3350935) (lf 9372062998708729348180)))) (node (node (node (node (lf 106663500726404) (lf 972867687720615972) (lf 106663500726404) (lf 106663500726404)) (lf 483379) (lf 14832853149) (lf 3391829)) (node (node (lf 1812127763) (lf 7010528436916257636364) (lf 1812127763) (lf 1812127763)) (lf 69823350956087) (lf 135805726941351) (lf 1785946)) (node (node (lf 4228112407) (lf 7969885260326791331908) (lf 4228112407) (lf 4228112407)) (lf 8412670170696942895236) (lf 2040053) (lf 9150485866255372320796)) (node (lf 126456052375714) (lf 14295916739) (lf 3260687) (lf 9371972904725949218860))) (node (node (node (lf 145136608681988) (lf 7010393326728413020168) (lf 145136608681988) (lf 145136608681988)) (lf 105015777091763) (lf 140202699612319) (lf 3211631)) (node (node (lf 116558702747794) (lf 7305631310497920057364) (lf 116558702747794) (lf 116558702747794)) (lf 140200551866551) (lf 16040878251) (lf 125356808634426)) (node (lf 35736342732817) (lf 5973286921) (lf 17114783927) (lf 102266795671606)) (node (lf 26941055131661) (lf 6376071239) (lf 3293473) (lf 9150593969139103825978))) (node (node (node (lf 94568470126724) (lf 5534689831825006821388) (lf 94568470126724) (lf 94568470126724)) (lf 9076653869361651826838) (lf 15101305049) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 7305631313796454940698) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557171377) (lf 13503584176538181550126) (lf 126458065109076)) (node (lf 1335331) (lf 119860593516738) (lf 1810621) (lf 125357211287616)) (node (lf 3288719399) (lf 136904298930389) (lf 3391797) (lf 9371900862525073948744))) (node (node (node (lf 3288473613) (lf 828747003226963980) (lf 3288473613) (lf 3288473613)) (lf 102816351084699) (lf 6778806309) (lf 100066027552796)) (node (node (lf 15944730714125) (lf 7969849213937586257956) (lf 15944730714125) (lf 15944730714125)) (lf 15235375299) (lf 974899) (lf 119857237147676)) (node (lf 125905692565667) (lf 14966972619) (lf 3187075) (lf 125359358771296)) (node (lf 12819226791) (lf 999920078253867210) (lf 3522881) (lf 9371981937213971415130))))) (node (node (node (node (node (lf 286725) (lf 134702523547656) (lf 286725) (lf 286725)) (lf 1369121227842879504) (lf 6510321755) (lf 3227975)) (node (node (lf 11879456909) (lf 6051252709085342334988) (lf 11879456909) (lf 11879456909)) (lf 855786745484361882) (lf 1099004218327990436) (lf 123155772080156)) (node (node (lf 8117288054694580748428) (lf 972878686393663536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 97926681115941660810297348) (lf 679987) (lf 8412490002516081475612)) (node (lf 125355399856260) (lf 1695945) (lf 3514795) (lf 136354743648356))) (node (node (node (lf 4630585349) (lf 134704671424600) (lf 4630585349) (lf 4630585349)) (lf 12550824099) (lf 6510338139) (lf 3391835)) (node (node (lf 12013723795) (lf 5903633724897170210836) (lf 12013723795) (lf 12013723795)) (lf 96114251527134608588390430) (lf 1071983720075411622) (lf 2080894)) (node (lf 12819112095) (lf 113263121064130) (lf 991351) (lf 8486511165991677591580)) (node (lf 1342097980676988962) (lf 48933972254741) (lf 3277079) (lf 8412670160794827784246))) (node (node (node (lf 9664798852) (lf 7231844327605877866504) (lf 9664798852) (lf 9664798852)) (lf 101717107859607) (lf 1144037465621381278) (lf 3342703)) (node (node (lf 100615985488019) (lf 7969786154746709934100) (lf 100615985488019) (lf 100615985488019)) (lf 9371810785588751483038) (lf 15973564586) (lf 125357211287616)) (node (lf 10625756967207516225552) (lf 13490512009) (lf 136905775325369) (lf 125356540198966)) (node (lf 97318390292621) (lf 1777753) (lf 3309863) (lf 8043681241621995257920))) (node (node (node (lf 647215) (lf 6272559594774731063308) (lf 647215) (lf 647215)) (lf 16644513974) (lf 6913040483) (lf 3441021)) (node (node (lf 120407194820755) (lf 7305649331493499338784) (lf 120407194820755) (lf 120407194820755)) (lf 4765294659) (lf 17114718439) (lf 125359358771296)) (node (lf 11476967587) (lf 5302214727) (lf 14093884496544902529086) (lf 125357748158536)) (node (lf 7449468971) (lf 136354006204616) (lf 3359031) (lf 9150611991234194735176)))) (node (node (node (node (lf 1161964990027153412) (lf 972858891627593748) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 106114751766673) (lf 794717) (lf 3162443)) (node (node (lf 1187977) (lf 7231844329804901122060) (lf 1187977) (lf 1187977)) (lf 12953559213) (lf 7449927719) (lf 139648446742556)) (node (node (lf 1302559) (lf 972885284000301124) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 2023651) (lf 9150404801462079504412)) (node (lf 1324114368627269666) (lf 1646737) (lf 3260681) (lf 139654620758136))) (node (node (node (lf 10000375941) (lf 972886379418288198) (lf 10000375941) (lf 10000375941)) (lf 20669939732) (lf 105785658228184424664121374) (lf 3440993)) (node (node (lf 7748434236364146507923) (lf 7010456383720266088468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691405471) (lf 6913040457) (lf 136350985551916)) (node (lf 14966579355) (lf 1646665) (lf 8523800631) (lf 102266124582956)) (node (lf 12550774955) (lf 12544200349672429617172) (lf 3244315) (lf 8412580091001303466042))) (node (node (node (lf 13422952585) (lf 7010555456314998652936) (lf 13422952585) (lf 13422952585)) (lf 105015642742935) (lf 1585320401457348696) (lf 3252619)) (node (node (lf 12215107735) (lf 999900282413105174) (lf 12215107735) (lf 12215107735)) (lf 35738356162593) (lf 7315693613) (lf 123158724870216)) (node (lf 123708011454609) (lf 119310502109321) (lf 1040507) (lf 125356808634426)) (node (lf 97318390243469) (lf 6510288969) (lf 3244331) (lf 9150566950839874437184))) (node (node (node (lf 1695889) (lf 7231790286609372577804) (lf 1695889) (lf 1695889)) (lf 11585104751532957909034) (lf 15369789603) (lf 3359103)) (node (node (lf 981871590655615122) (lf 7305793446681575456800) (lf 981871590655615122) (lf 981871590655615122)) (lf 13624713411) (lf 16040911055) (lf 136354743648356)) (node (lf 12013854883) (lf 7449731143) (lf 140204310388927) (lf 123159530176596)) (node (lf 11879702699) (lf 104576584825608357357961242) (lf 3244351) (lf 9150593983432754987092)))) (node (node (node (node (lf 1335443) (lf 972865488697360416) (lf 1335443) (lf 1335443)) (lf 864788446912544912) (lf 761885) (lf 3457357)) (node (node (lf 1204243) (lf 7231862344203410636812) (lf 1204243) (lf 1204243)) (lf 1564735) (lf 131407143526567) (lf 1572928)) (node (node (lf 2080595991) (lf 1071975470918910040) (lf 2080595991) (lf 2080595991)) (lf 1026937276696404162) (lf 1859763) (lf 9150449837458353291292)) (node (lf 127005875364007) (lf 696403) (lf 3162383) (lf 8412670155297269645356))) (node (node (node (lf 13221666949) (lf 5460866824533992112136) (lf 13221666949) (lf 13221666949)) (lf 34638307581975) (lf 140202833862863) (lf 3309929)) (node (node (lf 117108525670533) (lf 6125039689778361270292) (lf 117108525670533) (lf 117108525670533)) (lf 140200686117039) (lf 1621361843396968520) (lf 125356540198966)) (node (lf 8191210140627843104918) (lf 48933166964745) (lf 16712130791) (lf 126455380754476)) (node (lf 837765199746654370) (lf 9003002018649834406036) (lf 3522845) (lf 9371900854828492554298))) (node (node (node (lf 85771571798148) (lf 7969876220142187741192) (lf 85771571798148) (lf 85771571798148)) (lf 9076653869361651925158) (lf 15101321433) (lf 3449251)) (node (node (lf 50031738740763) (lf 828750302701420570) (lf 50031738740763) (lf 50031738740763)) (lf 106115691421881) (lf 1648378493358686254) (lf 119860995244116)) (node (lf 8265006124671624773776) (lf 13893198019) (lf 1007709) (lf 109964048269376)) (node (lf 846771849111306380) (lf 66526963769429) (lf 3244337) (lf 8265096218100487585864))) (node (node (node (lf 113261375897744) (lf 8191020978444014092300) (lf 113261375897744) (lf 113261375897744)) (lf 103916399583387) (lf 1859779) (lf 3506559)) (node (node (lf 1286173) (lf 7969786163542802956324) (lf 1286173) (lf 1286173)) (lf 14161600707) (lf 1949872) (lf 105563585773596)) (node (lf 1351717) (lf 1827023) (lf 140204243271870) (lf 125358956118106)) (node (lf 11745452199) (lf 122610245066955) (lf 3408193) (lf 8412724223781565628506)))) (node (node (node (node (lf 1089541) (lf 972868787232243750) (lf 1089541) (lf 1089541)) (lf 3959873587) (lf 15101305045) (lf 3424597)) (node (node (lf 10403094675) (lf 7010555458514021908492) (lf 10403094675) (lf 10403094675)) (lf 69823350956063) (lf 131407143297191) (lf 1835104)) (node (node (lf 6375596055) (lf 8191327255104513048646) (lf 6375596055) (lf 6375596055)) (lf 1026937276696404100) (lf 2007269) (lf 8265096193911231774748)) (node (lf 126456052433063) (lf 14295916691) (lf 3293455) (lf 9372062976718496792620))) (node (node (node (lf 1188989885118226436) (lf 5682263782215928414216) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 101717107957927) (lf 1144037465621479630) (lf 3244399)) (node (node (lf 116558232961156) (lf 7969714097152671875092) (lf 116558232961156) (lf 116558232961156)) (lf 140200551866543) (lf 16040681643) (lf 126456320278586)) (node (lf 53328528777233) (lf 13490512069) (lf 16577781943) (lf 105565330604086)) (node (lf 11068532859376786292772) (lf 6376071191) (lf 3162407) (lf 9371972912422530613306))) (node (node (node (lf 253969) (lf 5682263784414951669772) (lf 253969) (lf 253969)) (lf 9076653868811560468630) (lf 15101304993) (lf 3219847)) (node (node (lf 102815008792731) (lf 7969714100451206758426) (lf 102815008792731) (lf 102815008792731)) (lf 106115288670369) (lf 1958119) (lf 136353669906516)) (node (lf 2617548835) (lf 5033730061) (lf 16376365244) (lf 126456722931776)) (node (lf 4228259887) (lf 136903762026697) (lf 3424565) (lf 8265123239698251857992))) (node (node (node (lf 2214731785) (lf 7010456379322219577356) (lf 2214731785) (lf 2214731785)) (lf 855787295844221098) (lf 6778560549) (lf 105563585773596)) (node (node (lf 18143888187405) (lf 972878685722574886) (lf 18143888187405) (lf 18143888187405)) (lf 1613893) (lf 1007715) (lf 123155772080156)) (node (lf 125905692565637) (lf 16040714443) (lf 3195139) (lf 126458870415456)) (node (lf 16040452263) (lf 999920078253867162) (lf 3547567) (lf 9371972933313251541088))))) (node (node (node (node (node (lf 548869) (lf 1103463281961631756) (lf 548869) (lf 548869)) (lf 11215908654132681342992) (lf 6241869909) (lf 3260743)) (node (node (lf 1187981) (lf 6125039685380314759180) (lf 1187981) (lf 1187981)) (lf 12953559227) (lf 134155788124324) (lf 125354795368476)) (node (node (lf 8117414157133615939732) (lf 7969849220534656024624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 117111478853827) (lf 13651140118577370775602) (lf 9150359765465805717532)) (node (lf 1026915284114751620) (lf 1843407) (lf 3383707) (lf 139653278580836))) (node (node (node (lf 4630683653) (lf 122058139721822) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 69825498701915) (lf 3277151)) (node (node (lf 14161207443) (lf 7969669061156398088212) (lf 14161207443) (lf 14161207443)) (lf 96114251522628260181950494) (lf 1108012517094375590) (lf 100067101294636)) (node (lf 14966595743) (lf 1035941177416278210) (lf 8121147447) (lf 9150593952646429409308)) (node (lf 1342104577880973346) (lf 12544200349672429731908) (lf 3293463) (lf 8412724203990356328502))) (node (node (node (lf 109960827576452) (lf 7305631303900850290696) (lf 109960827576452) (lf 109960827576452)) (lf 135802102669479) (lf 1144036915530023070) (lf 3482023)) (node (node (lf 100066162565266) (lf 7969849205141493235732) (lf 100066162565266) (lf 100066162565266)) (lf 9371810785588483047582) (lf 15168258218) (lf 136352327729216)) (node (lf 106113677910173) (lf 119310502125705) (lf 136905708437720) (lf 126456051843126)) (node (lf 103915460059301) (lf 6510288981) (lf 3326247) (lf 9150485886046581620800))) (node (node (node (lf 1216014783430770704) (lf 6493920523659648335884) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16644571321) (lf 15504023779) (lf 3473789)) (node (node (lf 120409073901723) (lf 7969732118148251156512) (lf 120409073901723) (lf 120409073901723)) (lf 5033730115) (lf 16040911023) (lf 126458870415456)) (node (lf 12013838499) (lf 6375989323) (lf 14093884496544902398014) (lf 126457259802696)) (node (lf 4228243495) (lf 136354476007624) (lf 3359035) (lf 9372062992111659581512)))) (node (node (node (node (lf 1204357) (lf 101165137092630) (lf 1204357) (lf 1204357)) (lf 12953460909) (lf 6510321693) (lf 3195211)) (node (node (lf 11879587985) (lf 7305631306099873546252) (lf 11879587985) (lf 11879587985)) (lf 12953559197) (lf 6912794663) (lf 1409068)) (node (node (lf 2214846491) (lf 972886383511928902) (lf 2214846491) (lf 2214846491)) (lf 117111478853765) (lf 2023635) (lf 9371765730346996776988)) (node (lf 1324114369164197927) (lf 1843345) (lf 3293449) (lf 8412535047308448284716))) (node (node (node (lf 11074117765) (lf 972888578441543754) (lf 11074117765) (lf 11074117765)) (lf 169328146415636) (lf 123710025195727) (lf 3490145)) (node (node (lf 1220629) (lf 7305604288900155785236) (lf 1220629) (lf 1220629)) (lf 140200686117051) (lf 8121016393) (lf 109963377180726)) (node (lf 12819095703) (lf 48933166964805) (lf 974951) (lf 109962706092076)) (node (lf 11745452195) (lf 119311307530437) (lf 3277083) (lf 8265042167208377647162))) (node (node (node (lf 3020136461) (lf 972878683709308936) (lf 3020136461) (lf 3020136461)) (lf 135802505322647) (lf 12986944728738600517664) (lf 3375481)) (node (node (lf 100066162565266) (lf 7969849206241004863510) (lf 100066162565266) (lf 100066162565266)) (lf 175926223028272) (lf 892973) (lf 125357748158536)) (node (lf 864779649745649808) (lf 14564270217) (lf 1007707) (lf 126456320278586)) (node (lf 846773498580123812) (lf 8120967257) (lf 3457325) (lf 9150593972437638709312))) (node (node (node (lf 1433759) (lf 7305577262904345001996) (lf 1433759) (lf 1433759)) (lf 11585104751532957909018) (lf 1892579) (lf 3383707)) (node (node (lf 981886983952629915) (lf 7969741127546529169444) (lf 981886983952629915) (lf 981886983952629915)) (lf 14161584323) (lf 17114718415) (lf 139653278580836)) (node (lf 15235080355) (lf 7449862223) (lf 140204310257855) (lf 125358553464916)) (node (lf 11879702695) (lf 122610379350219) (lf 3277119) (lf 9371972926716181774420)))) (node (node (node (node (lf 1597587) (lf 134702523777060) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 15101305051) (lf 3490125)) (node (node (lf 1543675923) (lf 7969732107153134878732) (lf 1543675923) (lf 1543675923)) (lf 35738356244535) (lf 127008828350631) (lf 1638472)) (node (node (lf 4228112411) (lf 7969885257028256448574) (lf 4228112411) (lf 4228112411)) (lf 954873085387358340) (lf 1728691) (lf 7822320292945868685340)) (node (lf 100067236438178) (lf 6107603027) (lf 3211535) (lf 8412697176895033917484))) (node (node (node (lf 13221798021) (lf 5682227753418909384712) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503578662) (lf 140202833862815) (lf 3342697)) (node (node (lf 85771907383428) (lf 828750302298767380) (lf 85771907383428) (lf 85771907383428)) (lf 140200686117023) (lf 197920146882632) (lf 139650191573046)) (node (lf 1318945) (lf 4899528713) (lf 16712130743) (lf 136350985551916)) (node (lf 1417261) (lf 9002984002601856041108) (lf 3178785) (lf 8412724206189379584058))) (node (node (node (lf 94567664820356) (lf 7969885227341442498568) (lf 94567664820356) (lf 94567664820356)) (lf 9076653869361651925142) (lf 123710025179297) (lf 3506553)) (node (node (lf 10404224882845128286226) (lf 7010483408616565243930) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691389105) (lf 1648386740299874350) (lf 123159530176596)) (node (lf 1008911880453079184) (lf 14698537163) (lf 893021) (lf 116561118134336)) (node (lf 1433647) (lf 66526426865737) (lf 3309873) (lf 8412670170690432434248))) (node (node (node (lf 1187857) (lf 8781316788803793485836) (lf 1187857) (lf 1187857)) (lf 105015911276699) (lf 1859747) (lf 3539327)) (node (node (lf 18143888236565) (lf 7231979450987862016036) (lf 18143888236565) (lf 18143888236565)) (lf 15235342531) (lf 1007735) (lf 109961632350236)) (node (lf 6778298403) (lf 1958095) (lf 140204243140798) (lf 126458467762266)) (node (lf 12819226795) (lf 122610245001371) (lf 3440961) (lf 8486529214475047567450)))) (node (node (node (node (lf 872488965) (lf 972870986255499306) (lf 872488965) (lf 872488965)) (lf 12550856883) (lf 15101304989) (lf 3490133)) (node (node (lf 12013707411) (lf 972878683977744396) (lf 12013707411) (lf 12013707411)) (lf 69823216705591) (lf 135805189808295) (lf 1867876)) (node (node (lf 6375858207) (lf 8781650087062056714310) (lf 6375858207) (lf 6375858207)) (lf 1630279) (lf 2007253) (lf 8412670146501176623132)) (node (lf 1035927981531652258) (lf 14698569923) (lf 3326223) (lf 8412553067204515938358))) (node (node (node (lf 1188989885118226436) (lf 5903624711100845686792) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 105015777091751) (lf 1008928926708908190) (lf 3260783)) (node (node (lf 116558702747780) (lf 7010501419716539875348) (lf 116558702747780) (lf 116558702747780)) (lf 140200551866527) (lf 15235375275) (lf 136351925076026)) (node (lf 53330676293661) (lf 119310502125765) (lf 1144050661371723958) (lf 109963377180726)) (node (lf 11068532859376786243596) (lf 5973270551) (lf 3211559) (lf 9150620990736868098106))) (node (node (node (lf 385041) (lf 5903624713299868942348) (lf 385041) (lf 385041)) (lf 136902151184567) (lf 15101272225) (lf 3375485)) (node (node (lf 120407194837147) (lf 7969732114849716273178) (lf 120407194837147) (lf 120407194837147)) (lf 869299194305118384) (lf 2089199) (lf 139652204838996)) (node (lf 2885984291) (lf 1495254456089526340) (lf 2089087) (lf 136352327729216)) (node (lf 7449485359) (lf 1117015867454554312) (lf 3473717) (lf 9150566955237920948296))) (node (node (node (lf 3288473609) (lf 7231817308207136849932) (lf 3288473609) (lf 3288473609)) (lf 855787295844221082) (lf 13134568224772871192612) (lf 109961632350236)) (node (node (lf 10478164982626875768844) (lf 999900283486847014) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 5704851525) (lf 1007699) (lf 125354795368476)) (node (lf 94569074278532) (lf 14966972615) (lf 3252619) (lf 136354475212896)) (node (lf 16040583343) (lf 990912328639266970) (lf 3195205) (lf 9371981940512506298464))))) (node (node (node (node (node (lf 286739) (lf 738667312957390860) (lf 286739) (lf 286739)) (lf 1369129474381430800) (lf 761947) (lf 3293511)) (node (node (lf 10805715081) (lf 828750301761896460) (lf 10805715081) (lf 10805715081)) (lf 12685107373) (lf 1892455) (lf 126454307012636)) (node (node (lf 8117414155484147122316) (lf 972881985465417790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907571876035) (lf 2023669) (lf 8264961085922410414108)) (node (lf 125355869642884) (lf 1843401) (lf 3178761) (lf 136354877866086))) (node (node (node (lf 11074084997) (lf 972881981371777086) (lf 11074084997) (lf 11074084997)) (lf 837769598262853778) (lf 8523620447) (lf 3318163)) (node (node (lf 12013756563) (lf 6125012668180596998164) (lf 12013756563) (lf 12013756563)) (lf 106115691405495) (lf 1108016365720617126) (lf 109962706092076)) (node (lf 10671579287) (lf 126457663258823) (lf 8523800679) (lf 9371972895929856196636)) (node (lf 11745468587) (lf 12544200349672429731860) (lf 3162395) (lf 8486511180285328752694))) (node (node (node (lf 109960827576452) (lf 7010510420318724866056) (lf 109960827576452) (lf 109960827576452)) (lf 105015642841255) (lf 1843297) (lf 3359091)) (node (node (lf 10604437650) (lf 7969732112650693017622) (lf 10604437650) (lf 10604437650)) (lf 9371806279240076607646) (lf 130857051963562) (lf 139650862661696)) (node (lf 123708011454623) (lf 14564270277) (lf 136905708437688) (lf 139650191573046)) (node (lf 95119232770189) (lf 5973385289) (lf 3162411) (lf 9150539929242110165056))) (node (node (node (lf 1302673) (lf 828743704692031500) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 1876195) (lf 3506557)) (node (node (lf 120409073868947) (lf 972878685319921696) (lf 120409073868947) (lf 120409073868947)) (lf 5033746499) (lf 17114718383) (lf 136354475212896)) (node (lf 15235063971) (lf 7449731147) (lf 14093884496544365527102) (lf 136352864600136)) (node (lf 7449468967) (lf 1794139) (lf 3391803) (lf 8265123246295321624660)))) (node (node (node (node (lf 1335429) (lf 972862190162477082) (lf 1335429) (lf 1335429)) (lf 11879686289) (lf 761941) (lf 3342667)) (node (node (lf 1319057) (lf 7969714092754625363980) (lf 1319057) (lf 1319057)) (lf 12684992669) (lf 61029808136231) (lf 1490998)) (node (node (lf 2214846487) (lf 972888582535184458) (lf 2214846487) (lf 2214846487)) (lf 125907571875973) (lf 2023603) (lf 8412553052910864777244)) (node (lf 10847144912193109418018) (lf 123159128375440) (lf 3326217) (lf 9371783753541599313964))) (node (node (node (lf 13221601413) (lf 999917872787210328) (lf 13221601413) (lf 13221601413)) (lf 20669825044) (lf 140202833862875) (lf 3514795)) (node (node (lf 5704491029) (lf 7969687075554907602964) (lf 5704491029) (lf 5704491029)) (lf 106115691372719) (lf 8121000009) (lf 116560447045686)) (node (lf 14966579351) (lf 4899528773) (lf 7986798647) (lf 123156845821996)) (node (lf 12550791339) (lf 119311307415701) (lf 3391773) (lf 9371846811632964010042))) (node (node (node (lf 9887652997286160605188) (lf 7305766411889671651336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 135801968320663) (lf 1585320401323098144) (lf 3408249)) (node (node (lf 1269787) (lf 6051252716781923729434) (lf 1269787) (lf 1269787)) (lf 175926223028256) (lf 1957999) (lf 136352864600136)) (node (lf 1008894837821505680) (lf 1663051) (lf 1007675) (lf 136351925076026)) (node (lf 792728653582860428) (lf 8120901705) (lf 3178801) (lf 9371972915721065496640))) (node (node (node (lf 1695903) (lf 7453151215494289850380) (lf 1695903) (lf 1695903)) (lf 105016045559979) (lf 15504007363) (lf 3408255)) (node (node (lf 981886983818403986) (lf 7231916400593078714404) (lf 981886983818403986) (lf 981886983818403986)) (lf 15235326147) (lf 17114718383) (lf 139654620758136)) (node (lf 12013887651) (lf 1695947) (lf 140203773386943) (lf 126458065109076)) (node (lf 12819243183) (lf 122610379350171) (lf 3309887) (lf 9371981933915436531796)))) (node (node (node (node (lf 1597603) (lf 101166076616740) (lf 1597603) (lf 1597603)) (lf 450611) (lf 14832853205) (lf 3375445)) (node (node (lf 1812111379) (lf 7010510422517748121612) (lf 1812111379) (lf 1812111379)) (lf 69823350956091) (lf 135805726941383) (lf 1736788)) (node (node (lf 6375596059) (lf 8191327250706466537534) (lf 6375596059) (lf 6375596059)) (lf 1026930679425286276) (lf 1108019663920054450) (lf 8412616103305648078876)) (node (lf 126455515504802) (lf 14698586323) (lf 3244303) (lf 8412724198492798189612))) (node (node (node (lf 1122313) (lf 5903588682303826657288) (lf 1122313) (lf 1122313)) (lf 11437512784544503578646) (lf 140202699612367) (lf 3162479)) (node (node (lf 954848892909928580) (lf 7010483405318030360596) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015911309471) (lf 16040878283) (lf 109963645616186)) (node (lf 35736342749213) (lf 4899512329) (lf 17114783975) (lf 139649520484396)) (node (lf 26941055131685) (lf 9003002017000365523092) (lf 3244321) (lf 8486511182484352008250))) (node (node (node (lf 94568470151309) (lf 8191327221019652587528) (lf 94568470151309) (lf 94568470151309)) (lf 9076626847213796245654) (lf 15101321377) (lf 3539321)) (node (node (lf 10404368998033204142098) (lf 7231844337501482516506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691389089) (lf 13503584176538181550126) (lf 125358553464916)) (node (lf 1008911880453062800) (lf 14698504387) (lf 208915397443676) (lf 123158187999296)) (node (lf 3288719403) (lf 123709622493385) (lf 3375413) (lf 9150539933640156676168))) (node (node (node (lf 1140957193) (lf 6125012663782550487052) (lf 1140957193) (lf 1140957193)) (lf 105015911211163) (lf 1876069) (lf 1277980)) (node (node (lf 18143888236557) (lf 7305766427282834440228) (lf 18143888236557) (lf 18143888236557)) (lf 14161633475) (lf 974931) (lf 116558702215196)) (node (lf 6778363941) (lf 13893198023) (lf 140203706269886) (lf 139652607492186)) (node (lf 16040452267) (lf 120410684874907) (lf 3506497) (lf 9371972930014716657754)))) (node (node (node (node (lf 1409359877) (lf 134703329247300) (lf 1409359877) (lf 1409359877)) (lf 12282388643) (lf 14832803997) (lf 3539285)) (node (node (lf 14161191059) (lf 7305766414088694906892) (lf 14161191059) (lf 14161191059)) (lf 69823216705567) (lf 1108016365720846534) (lf 1884262)) (node (lf 10805829787) (lf 6912811079) (lf 2023543) (lf 8412697168098940895260)) (node (lf 1400875) (lf 14698569875) (lf 3162391) (lf 8412580088802280210486))) (node (node (node (lf 145140366778372) (lf 7969660047360073564168) (lf 145140366778372) (lf 145140366778372)) (lf 105015777091735) (lf 1144037465621479582) (lf 3285391)) (node (node (lf 1237015) (lf 7969741118750436147220) (lf 1237015) (lf 1237015)) (lf 140200551833775) (lf 15973761226) (lf 109964048269376)) (node (lf 53330676293649) (lf 110514274869385) (lf 2039929) (lf 116560447045686)) (node (lf 97318390292645) (lf 6375923735) (lf 3227943) (lf 9371981919621785370682))) (node (node (node (lf 647185) (lf 6051198665889813790732) (lf 647185) (lf 647185)) (lf 12886417590) (lf 1013431976714764448) (lf 3391869)) (node (node (lf 120407060603027) (lf 972878684917268506) (lf 120407060603027) (lf 120407060603027)) (lf 869299194305052832) (lf 1958095) (lf 123159932829786)) (node (lf 2886000675) (lf 1495254456089477132) (lf 69826438225983) (lf 139650862661696)) (node (lf 3154468903) (lf 123159866671304) (lf 3506485) (lf 9371927884122838220872))) (node (node (node (lf 3288604689) (lf 7305604284502109274124) (lf 3288604689) (lf 3288604689)) (lf 855787295844155546) (lf 134155788370116) (lf 116558702215196)) (node (node (lf 103914386186389) (lf 7969849215037097885734) (lf 103914386186389) (lf 103914386186389)) (lf 6778593349) (lf 1007667) (lf 126454307012636)) (node (lf 125355869642914) (lf 16040714439) (lf 3318163) (lf 139653010145376)) (node (lf 1450033) (lf 999919527894007962) (lf 3162439) (lf 9372063008604333998182))))))
set_option maxRecDepth 524288 in
private def p17130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155c2fc82ce933b0bbc1768516930300e44cd89a492fb178c2eb466d83ae06dc0ae89ad034519a6331862d0895050616581408c2b185433145918af625b44e1404f8b22013a12cc02d00a90946128850f04b1199e4dc83208ccb0db44ce466183b227b232fc10f134d196e0ed89d68cb3152c4c041838062060a322c10f13b9181e0ef86068c87153c4d446418a9625f231fc031017915862a5856084d7153c13543eb8a9a0faa136c54f04d9158e2a585628acf152c2b346378cc2197a308c6610c2116be33085ae8c5f19644f2460b8cb218da2fdc6590c1517e62fd85f88bc317ec2f045b38bf616ca316c62f0c591876317861c8c2b18bc30a46138c8a184a318c6450c61141633685048be317c432146358be218d2313c6270c8118ce31386328c4b18fc312400b8cb6002a2fec65b0bf9155e33485568cc7199c2ab465f8cbe155a323c6650aad15ee33185568a0b191c282400b8af6002a2dbc07b0b6d2856134811503c20a824d2c099134915962a585648903146c24043b38a3a0eca242c51b0909120e28d8482876b14741da43b18a3a0ec21dbc51d076d151e28c8546942714cc4b7494d85e225324dec1fd138116de4de8038820711cc00c410182061564080420583b601fc1024141822a273c2db8140939f045411989ce840b0b2c1024a1188aa0542507c455024a110a506c4dd0aed282e4da85ef8c4e17ba307c5f10c1d169e32c85a6941304ac4fd4a0781360062062c12104860312502c12100e5280e033806b088917262e481a48b33009c02340658b320192500c02702ad255e013895693ff02444fec37100e527ee048864b86e601ca2d0c00f0085165e03285970c9616844f480c08bff17fc2c346018b5218024fcc2e706a115fe2bf8064932f077c4cb49f78c02183632d860c93eb07ac039459380ca164c32c8587007a000c0c349f383da01ca4f8c2330b85060623b818093df01f41b189e693db01f41b4848d13cd16762ce806493d7157c15249e9846206524f3c3350af927962c98064830f061c0c546498cc2192428249e3852e1ce24f0c20d05bd277e2c485d293bb01ec0ec85c293b7008c4ecc3370075275e1658206933b157c26b45c3936a189c2e18189000e000c4ce49b58b1a16944da457f8afe06324eac55f054517b631f85ec9343002c03289a10af518262f8860893a700b40e389d182c605f22cac59500c926f64de8140939f026406049af84ca09522f3c6610bcd16de4d785b6939b0dc417483228beb19442fa49cb83da06524e4c5570c9e198432f49c783da2632315c62b0899188e33086228ca7133c27946518ca619422cdc59b00c918663308618938b086411545658a52109c2b249c3843208a24e0c37500e526a610c89a88b9301944d085c88b8f19642e349bf82be123c0c745bf8c9616fa4dec5b70b13192c2c449b38592081a4d4c22912ea09b22f2c66d0bc91176047845d02a916464d48590935b17244d4c9b3040526062c289808c0f057c4db81a30b7a16ee32d85c88aff26b42df45798b76170c2bc857f0b0e181c4d446038b2e01922bec0650b26165c2bc857d0b0e180c4d4c9a9007926ee32586029373170c3138606936f057c0c549b58072000406049b38cb617424d8c36f00e526ae4d58064935f192c2d049ad8c96165a4d5c59912a203022eac57f0ba926a600283208b3f19642cf49a7804201ec4c8c03900ca26442c345ad8c7e16b24d2c1130181268e32c85ba8b53196c2d445ff8cb217fa4d0c65b0b29267e03382128b47168c31f85c0933b030401c899b8b3e19642c349998afe170a0c3c5c300ca15fc2cd417f82fe003c0c3434b869601224cbc15f0311265605080f09327080403285cf132319642c9498f83f226360b081949317004400b817c927300a449c466b8ac6161633585850cbb19742ab498989c615ca4bac9750bc9261e0b5816d0a2d151628c83db0a8926161d385838c3a15042c18654930714742ad49818a42176a4b8c9710bc9176633085d884bb14d428c825d0a8d25fe0b3801892fb14ac2b245e38cda178a4bdc44b0c3219843144979827a0b3a2edc54b0ac916062ed82cf0b0217d24bbc66b12eb19b42eb494f8456155c4a785da8c37194c30d49738a6215ca4b8c66d0c9925be28c85448c4319b4310496d8ca6176a4b5c2df12d30844104807292cf0a342ad496583ea06ca4b1c44b0c571944329862a88ff146c23f4961878e257e1c983a492bb003400a831492b7058c0e281b292b30ab413e49578112010a4a1c2f11285060e05a80130305255614382808bd319642f449538516156a0a7c06b00de053a022c0870089254631f85a2929f194c331416782ca059c28b494d86ee0c8a4a5c531087525261c08072928f049421e49458242053a0abc087008505460ab806702a1152628c854892870ddc1ac494188a2156a49fc2eb126d10fe1b8833b05d20c9221dc43f00de10ea49ec12508ae0dcc220493b86e20d0c192493981160d24022493786de0d6249ac37106860c8a499c557059a197c33085f292630a3c2ad492f82d206ca0ddc54d080e13340dd85cd8aae17343228664925b1454286812702520952495c49b123d0fae20183ea92531934493c66d0cd52496292854087370e641cd80189247150427c82289243153c10d829504d5247e0b481f30339) (ReplayFast.packedGroup 6 0x1ca321c2970c8522de1d588b7045d2cf61a084a282a7047c0a94a87950e0e9a59dc54b0a42272259cc3cd13910d7e209835e8b9304542e445a383ca168a48cc33512312b9608b8ae48cb701fc32d4b3786ce0d424fcc36313f126fe0f189be965f105c597414d8256053257ec0a115f92ade03e8ab6966b0a6432049ed826227b255ec0851579169e09285a692b30a144ac4b1b83ea2c6a497c1f3125d2cce1fd851505012cc61be8a5c965f038459448db83da066a447c161033115e60428056840b06dc102403b807615e20c7c15f031d1e4626687908bef17dc44788da8fff106c1d946d38a5a148c29487fe8813103c36984090cfd2cb629d8465093d1c5e3ea80af0e2d2cae20a8b29872e0fea593c517133a11c62388018964b0b1c1628285050105361bc83f508810236046814d02aa084c20e89309647128c24f824f01992c860b0819c839b06ac0e64af583da065a202c48f15e90e56202839507492c7e2b089290a812bfe0ad8afe9497114c5254b1d89b6128a0e0c1c104252c6e137895a962b05f4241488189ae0b5458a45f781f603d4440444f85a2113c31685f69633143428a825a962f10742ad400b82be002a58ac55d05892c4e119864496230a240754b0f8a46150248cc337067224624dbc15f030d23660ef89b6911b193c30c83aa90ff119424048418c1a16f2253c1e513e1128e253850b094520f641e88d901f2223241ec0fb01ea21fa41dc5210ac120de32785d9045120d641a883d106603dc41d4835906a20dc07c8840906b03ec07a883480770024001803a85c30a2c10682e0961b277c101491d891a122c48e4b0b859a19d62fc86749613156c20f8314960f0a1416f4b058832156a581c46509492c06021800f032912f625d84bd093d29560888a5495ff07640c345798af2062a57ec127018d2bee20c810895f30f343904af782b62bd60f3818a95e702ec05a841f07610d2e014834a876b004400b839b07692bc6037806b02a92bbe2758aed88da127a575c2eb06b12ba629c857295cf261c0ca4ae587d203624f5c11d03d227aa0c7c1df031d2b8e2e285f109a5228e45184d28ce70a143394ae18a6225ba56fc2850ab52a5e27185370ae12356266835c89ef13dc27c88d49457119c5158a97097d2b76232847e9527120423f803515252b6e23381a709810d7e266804d0c8e184c1af4ad9860e0c3c00c4ad785320b3a56ac2fb0769262629b898895a714c42a34ad18a3a273a4c1c41f051a260a45ac4db09e522a645a88a901ee219a567c22b0bc2195c2a04acd8c62177252cc2170455228e313859a9143228442c80f7114523561d3822b116f178430f48ab872e0ff2444c36314b121ee43d8acd116e03e4444487b91aa22ac07d887a959b03d407b8868911f03e44474acb83e605a40cb4ac9866e11ec3b14ac793b6266e4cd80c0958b07b455f4ac38eda0bfc3b0416f82de05c428b4ac183ae166a55fc161032d2af64d4828f00a52aee1b2862e9573079408e8602956f01e403f8836956b04a413b80e89567048c0394ab186fe0c9a557c1eb155d06060da8180955f06fc0b181b2955b0d642634aab806202ea554c1f500e5025604a809910b52a9e29d8516954b0dac24483209547049c05080cc952b0ddc54a42c1825209dc0fa82c0954309dc4b24673854e087413d46718c5a19ca30dc61b0ce12a7e20d855a817b106c1d840b9817a003405c4a9d88ce29fa54dc2fb07492a661cb83b0952f07dc4ad4a9585e20c9218dc51912610c4e189801106352a4e17583149523085c2f082288cc718743314a8f882e0e5c1d94a8d872e0eda545c51b0ab52a2610b8299046d0bb6288848108fe00d41768314950f140c1154a85835625524c2c3c913092a0e23384be9503106407083fa94ff0c2c23f4a7d8a42150253dc46b08d2006253cc39707f129de143855a8beb17d41674a7587922722539c1ab098129c62ab84f50a8129be233848094db06ac13d4a6b855a29a626e8572939327242a04a6786e629961c6807294c726ec3014a6186ce18ba52fc00d02f92976174833d0645296e01780528b4f023c2d34a5985ce0cd401d4a57824a023c3254a5583b60b2c15049d9804601f44ec4a5388da12fa2ffc1db0596166c2f782a080770c842ff803a94a3046411980c0949f00bc02a4a4d869a012a081c4750205292e1f3843c892f0dcc22144918922125c28b49cf883e156a17ac2f505e6145a2e4c1e104d217222d1c233139e168c0c44a4986820c8a4f2c23313c9291e2df8188948b04b40394a4388ae0552520c231019513b62768570947f119c23f44c389ba130a51cc2c3058a0a2451c4a3d88c611f251dc071071d169e22b8152800f09a40f085a70b8e035400381a481ab09a408a80d4947308741404a37855601ca51ac1ef026227ea4a4c131129128ce01a8314937b04b44de4319933a0c62518c37d065128be0ec848b09a525260fe8948945b0df41934a2b88ce1312514c2e906fa0c8a135c21904d5289e1b88322944b0dc41c74a23802e0c5a2fec5190ab50c0e0c585bd0b8a17f431a8303079212ca510c5d5040d287e2438328943b00b40294a1b86e20ca250cc1fd142f0dfc03949ed8ade07f416249e5932e168c4d249dd825a032a4ebc02d010a014a4dcc26705920b024d4c08500a901660158058934f)) (q (ReplayFast.packedGroup 6 0xbe6036899e8473146c1468b17051a146c4e7828d0a3608e42ad4241919a090417c48e9960a29ba3e6c51302ca2e6211cc23902921f34544424189be0dbc5414239851a146c474820d05c20b7c2338263048208e41768516960b119c54988cc91d329bc52f8aab14de297c5828419051a00b408080f102520b7c55788e894bf004c52f4b05851a2a2410682e105be0a9c1314a8988ce106453788e913a2278e01a847e92fb0bac00c48e988ce130426284df05f30be41ac47cd841a0e3a17bc2f706b1072e23387cc83530e5c5c7402d839606a44be802d02fa11ac23f42cf852e0b3a466c467150613140b1888c8c8b23fc482885111d2191446649a984d21a420e5c51b051e2c5c02881a90396121242ac32f10a925f60d484849227241c488855f122525de5b0897d151125d606e83fa8fa31f4439641cb83960e3a494c53b0c371f2c28b43ab8c360eaa45bc8b70fe1248e3a38751052a1d7a39dc9e30e7505561e68154923b0e5c4bb490f8f8e0a5c3d8490184ae029428b47d192021cd20d4c1a90fa124062568732911b131427081b28fcf119c26289d109011f2e10f87ca8fa300bc4d447cd92ea13023e5c221003106a60d481cb00a20a3c28d8b17071d1ef648e89008e930a6414e87488a4f07ec0cb438f871e0dd427943958a4224a2183c5610ace149c3de82970fa1071e2908b1e835300bc147851b090211a458441a7851e137c26d8975097606a40d3819f01b6119c1ca847f09022abc0e38307068e25bc2a487778a6a097a183c48102e60c1c351847f06161a441358bb10d890c1e23f893908fe146c0cb830b060e099458b83e1113a240c48788fb121a213403c848d003a2222183c30706510e5628d828f162e137c4ba80db08ce0e542fe8a6f083e071c23f895d0ec30e3c033808f01e22aac08043958a360a3c4e7839487a3107c1cd801901620eca1cac51b051e2c5c26f84db12ea036c233847f0902071c3e987e702e6257417d819f072a0e3c033808f01e20404056876107a21f9c3bb43d18fce0f423bbc26b116e1ec23b0c5210f950f461e887cc872b1e2c3b0888d072a1dda446c61f0c3a178432a89228f97150444687608f67270c3d943d18f960f4251cc90712060b2c47346df884e10a436f46e188461b8205dc03301751f2e3e584250f99027604e809f0a2d0b0e09182c2946f03c4080497788320fe2135c9c3052e09aa4bac28f08ce146c262837b08fe0bac58283588f8b2e744ba45c992ee15821e8c7cb0f8e0f443e242a982be172213fc39f07f5036e14784670356130406d82a901c21064599827f03fa15bc0988a388553119c0d584c1098a0dec5a6835881b706ac23384c509820dec0d5828f04160aa413f80db09c201ca154c2a9146d082e14780510416074236ec6dd078e1b42360c6c1078e1afa5d8c3c90d812ebe5d786da8f830f3c3e04baf878e1b3a5d6c0e107f92eae28683b0975301a403382c4974f0a64166454784be151a273c2bb09ce15ca5d2c41f076511c623784709747138c54b8a3509e52e86254877a973f2cd45cec97716c12e6e1bc843c9157107c07088aa810303840404b9988fe00d40be49298a8224a42b14b9780de0e3a5cac0a5019125ee31b86298c522e521e8c2fd07a225ec1ca4b95884e112a5c9cad908fd258617e896094eb148c53a47e7881e1f9a4b1c9630a812e46007801706291f9e20584070fcd2a9e28d8465154d13e653885e109f208a23b0c76f095a1d823e9c7d30fc30f141e686da8fa71f4c1e487e08fa71fac1e787d28fc30f1c3f04b8f87ca0ec25c6c37908850206144808104fa048c0824b8b820e09f20aac3cf0d95041e111822500310206082810701020552538c65714e113e627f84f91391185630a88d497130a245454b878a460f3c4e44b0b9616158a252c4a509422e161bf83229707087415c827c970318dc2f982d0968311942414807809a201a2d9cb410b6313d427f8ace845b16c42d9896d0aae13fc1164b7d89962df22b2c2990ac91cbe0bb872e96ff07b42794b7d82ee2a423e4c40b080e1f225bdc417072e0ec454782eb00660c5a5bcc40b0e452d064e4857b09f22d025bbc94d09451c96209840b0e492dd61e18b7514b12dc62058b7096eb02b45474b7388261bea5b8c4130e412c9e29d8b2696df105c1cb803500620eda5b6c21d0505160609e858096d70efc4394b69884e1582297c2170a5e1412566cacd045d2d9e29a83df12dd20de41b892496cb14c42b84b6382ee2d8610b822885f3005c00882f8842713cc0f6809104252a465488556962b0a1410e82a704f90be617c82eb16292d7e1e980af09ed1c6e207841308161c6a5aec4cf150f07fc27949a78532269a27bc4f7150d160614c858089fb0a4c2bb43a98bbe178430e855709fa0ea25adc2b90a7215d241bc217106d1e06256878096b304f43714b5787360ec41d982eb016200625aac6710895281e1d883b305d6281a2fac2950be92d4e14c85f49673148c59c4b51815a08aa40ac26510292d3e281822892eb14ac14c856284d725d41354b4d85d611fa5a5c17102c612025a4c0f5059d2d1e09380a101d52a1e2a0864f0bb2186454345818b0229625a2c4651689198e33183a8968b14cc24f4985872626125a1c5070ab526160578523130917d62fa8924968325b41154b3f823e) (ReplayFast.packedGroup 6 0x40443d88bd11ea2efc47b489185960d6e47888ef06b622420a0c8c701ee23cc47288f911da237403f81408eef22344b98bcd08a615245c08776911b25cc4a9888d1295254e1b9896f1116267c59a488d92e62f341ec8973179a142c5e78a67086214d428685590a320ec449f84bf17a22b7c4a987e7144622325e8c25f0a912f3e59984e109e52f361b9899f0885252e28c855b15e2106c4a546ad90f61adc14e86ac97030a3405c4b3587b2110a4b8c089009524865498312919f0fb45db4883809a02bc07e43a787260f241d345f7924a25c449040f78bee03da33ac5210cd519a61eb87fe8c6b19d459a458f884619a225ac50f0a26127a03bc01d096a01dc31a858e81f3220c46780f91161229e206854f027a2e02442c0f9110920f641e88a6979716b406c4bc98c6a171223dc85f08f621aa5e3c443082a0ff20e1c287038607bc140812900e5014e0d58287039a074c0418052978b0fd44a3472f8e5e1de25e1c51d0ed52f062c38038810b021452d4b9982ee1baa372c3d30dc9139627284f28dc31b7c37086e8939f14ec12d452b8a56152c14e866a92e713744b984f29203066c46d84f284af147414789ce84a7094c12b812d1202031a511c00f14452b9e0fc823d15cd2d960958b98840308045de4af18a3a105c2ad497396ca28d44b948d3882a10740754879883e2bc22b3c033076103ee2368566813f03ec46988788137026c04f83fa91af107c1db48b989b6294a07dc0fb10f121de07d80f510ed22ce0f2818c80ef01dc01e48af86e20c9a33ac67515ad222e1ec896e90fb21f407c80f5111521f643e80fb11ad229e453886c910f221c43048ad8022011a07bc871115e03dc45d48a7917203dc4564887914e03dc459466790d62184436836b02b60b8c196866690f3221c07a8878977f0cb41d1871491a703e44694bbd804200e25ddc467166627ea5dcc16f03652ede1bc8aea93bf0b9c1f4835092cb05bc4b2420193be08025dac467176713c42604bb18676273210dc21b04d92eb609780ca9747175432d49e590d2216442d886113ca218a5cec1d7040d29360458a4c972f05a40f98194971f0ddc178832895ef122c57b85c50c6a12c2531ca63064200240c346c78d8e1ba409e868a89b30db426c4b89882a10bc1fd419b83f6066a27bc0af082213da586c07d161a00f25aec035094a06440be4b2b86f20d6258bc46d09412bc61cd83b089bf0dbc26f84be95330d5c1fc49e1851627824bec03512f91f961e487e514f925de29589769513022c536c1310c9528de0f9807294530cec5144171836605c425f49ad88ce13024b0c4dd09e524c626e84c0923b105c594491b91f608cc48349198a3a105c4b34857852a215a474c50f0a1a0fec2ac827c8103106404048d586d6056c3334857843209b242ac40b0992153c59c4853883e259a11ac21b052a08d23f8c20d09e51f96327861912bd1f461438a6c8f930c2c56e47c18936149a3dfc4191759073614381cc84ff106413f47b7882e2a62338c1d9135919960f486648bff04442ff4667891e199c202444b889619c42ed47af880e15ea05bc03312ba02da3d6c46f06451d865d189888ca302bc4e24615881e258224cc08f138111a621984ec889b04f4206844c871f1094320435392322154429424192360cd442b42398a1a143c05541ad88d20c2423f41a98fca0f1c3f841a78932145a06ec40b167100b6016841f0a3624c406e40bb88d605e4240402d81ba0a3c28d855b0472037401681ad0832107405d81a9034e0d4c00a8760817712144ae80bb04822bac0d3424180de2bc451b41ad81b603720d4c419126e069e0d38a8281bb06a406e83c31512146c1208b17071e2a3c54c803301fe0c24595843108ce0f4453381ad09c213021c7c61503510be61e487c084832a2447441a9835208e406e83c3151209041cb8a8f0ca203fc1fe83fb06aa110c03382f9071d09063e980dc835309045448b8881bb037428d81a904d62e7239acb5d0599190e10c8b9684d70a2458b40dd81ba1bbc5c781a90c2a0e5c06e851b162e0a2423384810f9a05cc28b851f0a82193c2ec89c30f7e12b43d740dd971e08e454481a90c2a0e5c28d8b170512119c06e8a6f02e61d3c135875c81bb119c23f81a90a362c5c1448b8f0c2a119c1888a6f119a27441aa84c1099e13840e3838d084201cc06e8b2a8c2b146c58b82890483119c1208480835306a430a878a8b23153c2c846158e6e119c24081730efe133420584f88c230c241cc83b683532e3c0d48add10fe119418889d10acf136c26041a988ce2e3c5448bb103521f9c17d834f0e6a1df42a5861084d70a5c13586431386067c06785d709820fec49384cf0842159a308c4cd081618520d4c61108ce120c5c78a89035118465448b8f1712184418884670902274426084cf038e0e5414b84270f6e12b43d6465195122a2a308c2fb04722e3c3e88a7d0c9e19442a58611069e2a0c26781c7084224743e484cd0af518463ab8611081623525d8c48303532e240d48240973b119c43f84db119a13044978b768fd7103c20587ea973304c413e4b97852e09b25c7c46715261f9a024c02700912d36256878884ff037c13f4b3383d607c42604b1f955e1302474c51b0ab60a244744b0983d606ca582c0290091267e0338b968fcf119c24089e30fcd))) (q (q (ReplayFast.packedGroup 6 0x19c021805c82b3042c0f4836b077e21cc095809513550176100805d10ea20cc03d8869021601b44718231138e217c010819b032a2e5c01c849b02b2218c2c3858910da078445885c706d221cc09583a310b5238e02e8875106601ec471885f0042260442d812b10e60efc1dd886d10e2126c1a08ab091c7017443a883300f6238c4368335077e01044398587025625062cf865f934a216a100c05d10ea20cc03d8869021601b443281db059604d41188a21136904d641988690596076c03d898d10be008410081b710c624ac48f886d090e12ec444886e80bb20cc03d8869021601b402e813510b604ac439855f0cbe219449d865b0462174c4c68589177a217a32fc83300f604d442d812b00ba21cc1b689410462271c32f494190d221cc1b6807b021626d43138665090e2b1432fc65f10bd24ee03d82cb14160a8a471c06d09362afa0b6c4f110c904d602e810b106604d4436848906d6279a09ac135017e033c099805d00de133c41988051276005c0b6816102d2217c194849d0cbe261c1b388e310dd24ee04c805d00da20cc4a0836710de24ec178810b00de01b4419898d04622b1c435833b0645250604c810b00da165a02ec06d106601740f181e903ba218c434886502d204b4094885910b60adc49dc85f004227a44c042b7938e0adc55748f983ce122c47bc18711df18bc0018bc08be301cc55481d503f207bc431886110ca057c477818b0b8a17c45174409824604c442e840910e523d61c189f291c70fcc556480382d2218c0b0885f11ea126c471880310d923d600b840d115321b41df83bd10e621c409888a891e7126c20648ad83ae0244432479f82ae21a4456879f10c5055e0ed81e902ad22b60eb81e302af219443a809106ea27ca064cb9710c5022642c8089149a21c40258343077a21b2043c19500260322014c08710da00a4526887110ce055c00680c5068b0ef442c4087810e0c0e1a1804a808b0d0c456893a80532184043804510ea0c0c43289570096010c42f832b00520d12181c30310da021c0258a0106560cfc478c85f068b11ec57b404590c2021c2788865060621b4022804b14020cfc23d848510290c0e5268871127221ac1718331091a076404380431402006c42f847b02b60c0a192c32b066e0c94174886a808b0dfc04381f700e62814092885910e60eec4388345008a00445c248ef891a122c4368a1910e923b6087811111cb2164125886891c7238c045883291c7126c436807500420cd401e858d0122175443281d7036e080a0a1c447028523864378b8f10d906860eb81b7040226e40d0481f877e207a46ec1310ade12ec5e38444918f022403940e981e603a245ec11103b618ba458c1e10c0522a61ba856f08a6110a450c2f1126922464028bbd0072217c00d8161004600644ce886a911b219c12188589107216443ecafd10b5207e06688588907058442f84830b412056431885f10ca073c0db8730890705b40b4886302e601ac0448865039e06dc40a833f090611ec3984815802e0c8a401c94916d50b6e16d88668fc312340c547cf8486219a3ddc98d10bd1e7e5cb877d847a219a3bbc59d030e183c0048350851f022c147832b0b310a3e0f3836b091e0a3c247836b137616fc190800908091cee57188d88d6b122c0ec8a2f09a20dac1b683670aba21b4439886f02621ad4001815f10c607d454488330d6200f40c6858d046217544d982c48d6b0bc424581d903161ac449a88328d63268c357c58700811ab60ec88a28c2b122c30a46a993e22162147c63b09a5042608580ca80a30a3c02881088d4b1334354409f813e22a2349c7a90f9e0a543dd46878cfe1e7c14e87aa8cff0a6414b879c8b730e5434445098e761ad216cc28705b1113e20c8974874709a40d2420f8a1208341d1820f041a293428c82650096208c1c3844e8a13146410682650a12146428e85b9089e0f8441145b9870e146c28e83130b71142633f81bf0a122eca33fc20d0a32205230ac1e70b2516e6564881e8b5f1a5c0578676889f14642278bc307921df2227c5190a3a1f82206c37f065110261b6865e87471464132880286b7078c26a4353881a113a196c4db162d0b664aa812904f503e64b9851901f225045e641c98f9a05fa0e0c51309722c920d9c69b0d2604f433b40f981f225bc4b984531799050605380e881f322341b989730a1a143c28585330a6a2f345e78a2d071a115c2298a67026204ac21880f9098a0a0c5db8359002a004455e8af30202011c0a0883d01ee1b7419886ac81f325cc5e684530a92142c5e7838d01f20b640e0414183920d4c33e40f98a162f3c4b98bcd028214cc533812b025e114c22b8a2d111a1ddc08080f902e629bc0d986850cfa12ac34341c98cfa06ee1e3867e83670c4c07b883d03660ef445041b390fa0e8c19686c881f325cc5e6850b179e299c095877708ae050408084f30976133c29a8533123e067c2188131025e042c229838d088e28b428f8559111a108428c80f912b6071456f81b301ee19ec3458b9f0cf106ce08084090dba1b042b0866f0b5e18640dd887b053206cc35788830d4906ee33e86150cfd06ce14c82cb0d6206ec35240f994de0c4c02580f882832af40e4800f03660a242bc40f9828222f407c835b11222adc0a18ba30b7103e608088e111c622c407c8bbe917b) (ReplayFast.packedGroup 6 0xd2e021810900e601d406b88690142216c05280a302d60054402856b0ade145c4398117096e21bc1b283e90b3a183c19fc46d069508fe2b5824d16490426084823d0142029409d837306de0ffc42d836f10de0dcc43983e906e221d4251886106e221b424787748213035c434833f10ce08fc084433f86c208f443080a110b605ac2cd859d0c4e183c1548875067e0ddc215433f8142216c0b58361047a21842ce860f055221bc43a836102d6167430786030b12166c3138a83067e0fa4439837d085721b424784d2867f0d8400a800d06a20b9c172886d10d60c5c195833f0747010441942a986c20dfc1c0837b10da21cc4ef886e81af028442d816b022a035c09d82a906c20dfc1c0837b0b3a21b4439886f0c1e277a154c0d70276028442d8115047a218405280a302d6010c40282a9090e1244436842b10c60e8c25d887310de0da41f48776885705ac0af826911b210362de84098b7606921d1c4b9097613a428b8bc708550aa6021807301ae04ec050885b047a218400a814f05520e8c43742a9802a035c204840d10da04ec050885b02d6045411e8861014602940218073029e167430782e7008620141a883e70856145c25c82a8885715a4222440981ae04ec050885b02d6045411e8861002a010c039814f0b3a183c439840910de0fa41a5c35105ce0d2a204c85b074712ec154c2a910c5053e0a7887306d20d2e206886c829f010c1c684dd088504ee02180751381035e050885b022a08f4430816b0126010c43a834b00ea01cc1b8837310da21cc247855f01ae18f426c40d786e621cc1b7886f07d2017c2d6862501ae10ac07984470276053c42e434b90ea0d2c050885b02d6045411e8861069a166c31383a310e6122c2af816b09b10e8e1a68015146221b45d6823d10c2123c050885b02d60454118857e869b0dac1b388e08697010c1a5853b01950d2e05280a3100a11b428b423d8f9e08f215bc495093a145a0cdc043019505ae0ea8013033605ac0ca41a7811620cc19a804082d70adc43a816b10da066c021880504420d2c27484eb034e02941cf8859088a2daa1a5c19b03aa0d160098196856f066c0ea8013032a07a41a2886882d7066c15b816b033600540f488f310e90d163be819a856f066c0ea823d802606520d3c493034d080643981e58ade23741cf8444833721840b6c1e702da21d20c6c5710a1612fa0acc11b022e220a0abc0c710b104b61b5812393fe21b2074c55d10ba043c11888650086219c11e886902ae24ea04ac10f0126000404a80e90b6d0316434811910b2045443e40878086031a03fc48f064101be1bf804303e2231a031c1f1138100162e289a30c12161c1908005007d017606288668097022c02540438086219402e883312e20174419834d068621c443683b90689010e02e88330052217402188610216076403f806306560d341a1887110da123453183690689018e02e883300ce24e4023859910d611ec00884850ec60cbc49a886c80bb010c430806300f62174090811f0246216442d8869046601742d185a512a2000c4cc858b010e121c459406380c6010c430810b00de21b4246833514c607940ac886880df0634437804310c2066c4398063021601bc47c8875025a21c410089db14ba21aa100c04310c2042c2c3816d157504b60218861033621cc19c80410b122ae4434812d077621620c6c04310c2018c085894d06560cec43580230c2a21d40c6816d83b205b20c6c10b1321018e02f806310ea066c439836906ca21b4437818d0656136c54a418d80c621d402f819b10e60da4436818d0d5d066e0218861021604bc0988859094e21a2031c05f00c6010c430810b06da21cc09781310d5221a20c6c9a300c6010c430819b090e23640c68863040221641198869026221cc1b283bb10de25341a08870840304bc4398365097621ba0cdc05f00862184085820110d2066c439812f094e2162100c13110e6066e1b28b8f10dd01f603f807d10ba00a44194159825a04c45b58858811307741034087807e0cdc19a886b087e21b202ec121023e197c42c4043808601b4043886680870174021815910d9010e1d1804300da120c0cb80890a761254432886710ea0774014885d00fe08c40858805047a08ec43485170596196c2e785e914c20a8c437855f10e60fcc4a14159874608c4014885d008621d442c808910ca01fc0ac816b8efa21a202ec8590402066c20440438696019c007804302d6017442c416b82c205a4431816b10ba047c091885b050621a413484f110c6217c43281cf036e1caa100c85d024621a40928873023e216c0368201032e06541a58487046221d44d285a50c4e1992100c85d024621a408f885b02d605a410088628337066c43a834b00bb200c02e419b906601ec08581e103361f0400080211356217c0ee81e300ba219415b88628f83042c03d819b1302264442d81e9025221a2204c8710776102443943a380ce01b4580434b80da065c3e0886d032a019c1d1834b081221cc3e785a1877e2162204c12f0262049442c805d10b90d2e021834b004e2d0423d869c87471f04436887107460d16439812f06890e8e3e083b910d9080614189a8810f090c04341e186d60d9c436886f068225320cdc23100ce01b40ca8b9702c2218c42f81e3033610242d08832833708c40368195001e)) (q (ReplayFast.packedGroup 6 0x21840508859022602a4436816b091e0dac084813b10ca01f40a78233047e21a209dc10900e202a443680d310c2028442c81130126010c0f581ef10c621a41348233077e0ef44df887310e216f42d48a4b01b1042608480a910da0dac069886101422164089816b0b36266409d88650302101447788328277028442c80d310c2053c433823310d202a4436836b022605ac2cd86270276123c0218880829f02a4436836b01422164089816b012626aa09dc0a910da0dac0508859022605ac049823113560426054886d01422164021807500e60dcc5b540d38026034c084807d15ea2192084c0cf01a60424009813b03e607e40f6886310d221940cc80d48277034c1a24109815221b405088590026010c1b0836b06d221d443981fb093227ec0ce80730442022c0558833073e03a450140d38026034c0fc877d03290356054886d01422164089809302d60ef443883bf10e6166c2f785950b5203541348a1501e617fc1648a1110b9034e06780a910da028442c804301a607ec09d810906c201cc04781a70122022c42e858710ca167c4d282310269042605080a9019e034c0fd813b10b2044c436816b008618bc2c383bf10e60e040d3807281a708e425a849f0a2202aa054c23d1066062424380a90462028442c816b002a034c430823310d2219c084805b0236043c089887310ba216c1be82d70582218c0af818b1346161c0a7410981a621840508859015208cc434816b0312121c100823f008604244ff8864821308f441982010312121c0b5801500fa09341bf81090645093603e82010312121c3568874847f07bc0fa886510c601f44db40d3840202a411880a110b2004c4e58b97032a219443181f900fa21a408c80d315820a542ea8b9c84030804419823d802a24d2100c20100be0d8400a814e840300541b080a110b20c8c0c480a900860d0443883bb10e60434432820107121d8422142018b1a17542c389a300be0d840c480a9008601cc1008861093607e451b887510d2218c044829501a508060c484870152028442c8043046623640cdc8691552218a086c0a110b2010c0864189802a286a086ca35012221a44f9823310c102a61b8801506460cac05489510b160d0c419810d10ca01f4020412d8676276c43540a98142216400a8043100a04b4434818900c2043c089885d10b6029c05483290922023c2f888748313028442c8093018104b6050885901260464060410d8142216404980d703e207b40f781eb10ea218443488630916063c4cc85a514a1035e02189fe81a7028442c816b0126004c021811901a6219406b886103da04344d5812d10ea126c0cb410d83da004c4f440d78142216408c816b046606241b0837d06fe019443988750bda27aa069c0a110b204640b5801501a6216c06b886f033621841198201021a17ac30182a1054a29541b282c90aba217443985a701be24f2100c36106fa0dfc5608873040221d20cdc0d310b602a405380a110b204640098805056e066c038836106fa0dfc0ce8ac110e621d411882018bde27aa0cdc80501a6216c05380a9056e080206bc0d310b602a40538015100a0ddc0cd80d710c1066e1bb8189814221640b5801502be08cc08685cb034904362df8a1f031d034e050885902320a4c0cf8093019e034c06c83e7031204344f2418986fa0ddc43983e910dd04360b580a110b204640868ac10c4e00540c488750402121c269419984620662086c01506c204340c4c49b0651043643a8367128621ba069c0a110b204640b585ab0b5a16240328361002a24d4191883306560102052c5ab0b7e057c119818881430294069887503f6218405081f710c6265c118819a81430294069887503f62184050885b03fa21a40fb886304d2057c0b5840c81a70294069886503d607b44318861021a16f411e848711b108f605280d310ca07b443080a110b607bc43481eb10c609a40518283047a21b424786ba847b02940388201802a0ca2086c0a110b60294069886503de21a40f5886304d207b4430815f02d6102206bc2b70651034e069886110ce090c0cd40d380fa035c052816b021a21cc1b680d28383196c434418180fa123c57f828f10bd053e020832b0645043603e816b002a0034009810d06d60d9c1a6886d10de121c5138a2911420cac435883313b223c42c685d50c66080c0c084b0821b01f406b80a502d6034e2cd85d501a621a408688330052196c42e410d81ae05ac0528071002a010c086886d091e29042bf410d86520c8c24381098656164a069c07100d2034a06bc0a500e201a4050885b00c2045c08a887310d2252443a80d3808617c2052c0a510da010c0848073002a0e2c51340a5814a21d4021810900e601d406b8869047a2184050885b02d6123c1b5810c814b010c084807300ea035c434823d10c2028442d80a5014605ac00a88050696111c43783ff0402053c28b84b90382218c118815f132e16f42df85bb0c1a180c0d280d3067d08061a58109100a010c05080a3014a035c434844710de01cc03a885b02d6024c126823f058e0b1413382c912d2219410385d10b522b9410043ff900a010c05080a3014a035c434844710de121c24883ff10d9111e25b84bb047e145a1ffc043021201cc03a80d710d208f443080a110b605ac1b1810d87fe0434215c08f10b90ffe2bf823113b9) (ReplayFast.packedGroup 6 0x21742ae829f10e6216c22b8441034a05341f38009166e21ba003c1d503f621d40f9886303f221a4013883300fa0dac1b3836d10da21bc439833b10d627642c3858d0baa196c103885d0592115c2d380f3000e044c42d4037805207cc431800500fa00dc336885e806f00a40fd8875004e20cc0f9801302c200dc4be886b066e03ec54a8765091221b201bc161000a009c419802903e607ec0ea8071002621bc05289d910d600d400c82ef098d00a602189b110de00dc014886c806f010c4fe4029808600a43258872805300140138833008601cc1ba8875091207740ac89ee800b21940098043000a00a443080c106e221b424488750702018a014c0050086122c246887510da07c450b4005805221d401388330086012c01b8861094601144fa807310c600140f788d910d216fc4d185870082009c4198337067221ac4388b3103c22ae44394037805221d401388330026010c4f9836100ba21b41b783730f3e21bc439803f138e217c03780cd006d00fe013883305ce02a430285ed066a07b402188050462034c2be807b006e2174125803f011901760f680d68097010c0258861018207b4562885f00ba01bc091405d804e20cc009807b006e017442e406f804e20cc010801300862224437837900c721cc1df888d103d012e0148875004e20cc02181e7008a27d40398863000a23644d18587009621b41b5803a8097009c4198325004e0e8a022c1e7004e20cc021807106c20114091803b866a00ea022c0271066016c01b40298086018a013c02710da004c0218a4d10e20ef40ab40278116009c43a806f10ca0dfc014885d008601cc0ea81fb03ee07f4430886310d2057c0228487031616fc2e9865a804f009c243848910da01160458044804f035449c8a4d10e2009c025866710bd012e06a886d004e0a3c4304027804e012c06a886d06d624e4435832f05c60c84304808b005221740218acb10c6078c06f88ed0b3a01f447a886481bf2b2c43188db111e21940e7885f036e1cca013c0d510da0dac49c886b065e0b8c19089bb099e00a442e80130086128c06f802702c20064237849f164614ec42c89c7172e263c087886510c621a403e88b081bf133c06a84a3009624e404580431682037c1c18a3681bf24e423d804b0116010c47a881481ab022c18140d38236047447240c1808602444f9409591da08c4432807d0026010c3be8869059603044338243048a08ec42c8891012a266a060c8ed046201f40098267043a29542f585ef0b1226d4448824f10b1021e03e85890081017e42c81190d5100fe43482c913a900de42c807d10ca010c01b800513fe21b403d885d00ea00fc5218b6a807f01f4432807b05b62172002c83300fa219402f81f103da07ac43a886110c6122c46c803f10da0cd4002403f906600fc02dc013010d00fe42c807d10ca07b443081ef10d208cc0f88875091607ac43188d91346161c2e0895100b60304000803f06560cdc4e6886a81530cd455240a5808628dc431858d0baa161c305807313e607ec0fc886510ea21a403e836714c2022414d835a807b0cec435802306560dc4021807313fe01d40478865007a21742c3858d0c16175435a81c08143024c439836910da0d9443782f106c2292442e887108921a6a031c09100c5024e021809303e227ea049c85d1066219404980430142218405280a901d2299c1b08043088502a641980930269029642e883306c2010c049856f0886010c53340a18126010c589886914ce15bc1b08442812707ec0fe8861162621a2009c015015221b4052885b00260d841b4836310e604244374013812621840698873015221b4050885900860ef4438801300fa0354432807108a604340f881eb087a21d4431848f031e21040a74013815221b40508859077a21c40698873014a216c009810f023221744348a5708aa01a40388a0f128e0acc06f81528027024c430813b0462050c43480a910da12340498861014a216c0b58013136e061c431815b04ee2a84160885f155e06d4164899310c904ee054886d012604ec4304143815221b4050885901262184119813b891a05ac049857f10c1024e0698873012605ac0f6886500fa028442c81f910d204642ce860f029e18bc2da8071008604ec42e82cb0232050c21e414f814a216c054886d07ce0fd44fc886e8277024c0b581ed10ca01f4050885903f221a408c859d0c1e01c40698873014a216c054886d077a21c422a8113128e21bc1f389f882270de45e2410987ea0d62049c0d310e60354050885902d6024c0098a5710ba043c2cb40d5808601d432540a5814a042443a804303e20354048807281ab04241ba8874814b042443a83750149034e054886d01421682052c0a910da028442c8043019e042443a8865014a035411880d310c208cc434886716d60054006856f13da0b1c169810703ca0a0206ac86501aa21a408488750142216405488a881ab029403e810910ea034c43080a110b2044c054886d02d6010c09d85950b36035430685ef077e0ef4431887310e20aa403984bb10de0b9c1a883e7140610f42ae845505460b2c42e413b81422164021836100e6022c047883316262172052c07d021221d406988610142216408980a910da05ac049804300e207f40fb886910c608cc13480a501aa03641b483e710e613bc222410981a6)))) (q (q (q (ReplayFast.packedGroup 6 0x137400a87db03161f0c2a984f50aa225844b981ff0fba0f3453889630bf2108427e82cc802b13740f8850b0a1e07ac0f7806d00e20aec0d78aad002a01720f7c1ef0aee10d453341ef83e607bc0f541f383e2142c26f41f183d6139c23481eb14d207be15e8a6483db11cc595418b83d60ab453481ed03de10cc21a81eb055a0a14287818b035e01cc0a5896a83df07b40f581ef0a1e142c2b48959008a12fa0f7ca6b03d507b60f582ad141907ae2a786b681db09dc07641e785c623520f2c4150ab5078620b8a8c83bf222c1ec850d0ffd04160828abd0201076e2a687ae83af0f3406a41d5923623220e9c51704f22ee20e7c7670f0612ac3c341c1875208ac27f85030cc506f62358161090106e60268000836f0be41e387c6834f0fcc1bc82f6834b145c0d1c39f073a00620d0c5750026117a0cec02306f629ca0cdc40b16e506660af81df0345017602e8282832b039c1cf80aa828304a413a8140831f10a43fd418b855a0a1413d41898a962a420c3c001118206e446141818372181a093c10115f6049a0bdc1550d9d03f611680fc82b7056c05d8ad882db179c311826d0a060faa0b5c4610c910576233851682b711fc53d817b0909056636d80af0d11055e37e811d0ed9054e48f819d03f626b207ac0f5059d023e34386928027023c009414f8a522da2064c41b019105362ae86d2828714fc369413b882e29e2093c127132904d62a589a6825b20ec1834123883e2d5a054c0a9175d04762088b5e823712bc3c0411385d20bcc1db41118fbe109c3ed410f86762892022c3f500890436018897e821302d405c80330f6d03c60ec87e0809f01e402740e9816602c423840df827a0d4a06bc427089503563158b0e81a714cc5a28b0310fe07ec4c640cd827a18d2064c3d90765004e1ba8012818b147454f403f851600fa060c04d082617340de40a38146089a054c3cf07921b22052c1f9033902861e68b0e812b25a400240938a26088410f8b928123100c1e5858e811b231446188a5107e22ec58988be81170bd419140899586022417e876281130c04561408785162bc203ec6c702a2239a03dc4cd09921e52037c37b15d5018e0d5828703a5018645c80fb128612f202fc4e113810176588827a80b71b9436c405180861b9c1e286da809701ec563404582562e6a021c3cd07921b52020c527098100fe10682dc807b142c53f4029851200a201dcb971286128a01cc2370776190201bc3930602103c1d2402995021efc5b28b8c804f04c4221402383561312010c28915a1004e0fe8ab28013020c12c40078a121d244914005851a0b7a000c0070462008c4308001000a22b406440078046218402d8859004e20cc0108001000a01d40098043001221940eb81db000e218c434886d02d20cd402080291282161a014c277156a2a84078841900a1008e0b68000800f00040ed886903ae218c0ee887503b221843be892a800300140478001004e0014011886f10ba00a4436805b10b201a4419800710c225341c4803d014221d2011c05b10b2009c1b383650045001e01b800500d21eec01388330012219401b800500ea01a40218bbd0b0e16342e385d50072218c102800710d100e62c685d50b0e182c0048865006e0004014886d000a01d448f892b090e21d4044865b059221a45d4855d09a100de000806100b621640028075004e20cc11880370b86218201bc005004e20cc0478091012a2172014c05b10b20014013836b06d2023c011c875012621ca010c08f0009000601b8000800f05740d040018046218402d8859000a01d401388331322000401089ab10be08c4003402380b621640028029004500de002805b10b200a6087842a8047001403a806b004e20cc31786031322161c2df80030082062c195831f090e0c9c436400981220012003c161000a01a40ca4005804600a44368005000e21840ec8027106601f40218371001201cc0fb8863006e180c4db8589090e276421f886a806f0024014886d06e2010c03981fd0189002601b802910da00ec43a802910da0dc40218037001200e45548863000e2184011800503b21cea004c02910da0dc40118005000e21840ec807d008600fc4db8009033500fe014886d006e00ee24388ae8013008c002800710c2076403e8013008600242bf403990d20dc4021811d022221cc42e8a2d08ae2624221403790ea00a4436837100460014003886103b2009c419807d00860cac04386150ba618ec24585f10112135c14d8868804700a44368005000e21840ec8027106601f4021836100b6017c4348aa910c600dc01d8875087e21ac01180390b0e268c24588d88077010c014886d006e21d41b3886f06c20014003886103b201f4013883300b6017c4348aa910c6121c46c894d1346161c0964037806e21cc002800710c2076403e80271066016c02f894910d100de002800710c2076403e80271066016c02f886900860db41b2887510de07f44d84029806e01840144037800e21842468027106600140ec807d007500a6002800710c20764013883300fa00a443a848f06d623da014c005000e21840ec8027106601f4246833513de21bc25d88630d622362004c23302ad001e0148005006e07540fd887503e6218c0fc8869065601c403e80271066001c357807d0086171c2fd860b0c5e22f426a811d022a) (ReplayFast.packedGroup 6 0x12a43c4405b80b612a434e4031823600c408d876280e725a42728072804f009c29d8103043a0a9c58a867301b20e341c2811881b3040c013853b0256267c06c84db12d213ca095c673162a0a9c10e853b07060e2c08cc13b146e03940304103804e14ec08141138a220fe2081c0fb09b60cb43f8892e817b136c3f840a585620abc02540998cd20edc20b843a804f136c01340898a3a0e6c49440278a762bb404480270a760d0419d87b700c1012e1c1838b00e5009e0448383017a108405280890a7614fc118810300a20f840138513049208ec12388c91312110c092812b11be026448388c902322624025849f099e13c40e38a390ebd012e47388c906860cec426804b1215009e052853f0206064c05e80890a760e2c0138073025e26ba081c53b0659009e0138131057e01ca05ec089070602241c58a970a46029429f83e100a214ec13285410c9a188423680fb09b622e41968061146e127c450833b121602f40818515048e113c489807c8207213429d849f063a042c0c98823152e08c428b8391125a237c081824b0586232447380990095040e291853b04aa02fc1e040bd94e6084a052c3870111022e0b88a068113136c04484b5129a22e2044c08b011214ec29f80bd07ca147429f826502aa05ec07480a5093d03a620f851101d20eca05eca970116022428e853f04ca0f940aa80bd02f6040c20f827f072e1edc0b88b26817b14fc13283e502aa2442045c4db017a114c1c28089017a0f0c20d8a9702ea29f432785d90116085425a8a2716a2044a045c53b011214740458aec817b02240c584db0a76127c513839905d202f20c5c41b0a2211bc0b883170179040e0ba8103095e109c3bc4185894612841be87ac811314fc05483e3011105ee0a881b311cd05d63b484af0f090226189853f04ca022448541718ace0eca086c10d076d05be1e686e880eb100c03a416d81620432060c4cd01810576208898482772bf412d4117884e0f340e3411583fe2e9a068c29d071e1094068816d0cdd04461e487d482130f243ec410388520442067c29d124e179432084210436033c48e40e1972e2dda06ac0d50e2903662758aef06ee294a052c37d011501d61e680a480cb29a42b8807500c9026e04d810881ab0f2438c404589ba29cc0d585130a16130c4aa80450ae1029621180d4812f18741d3407f89ba28342b8850d0a1614e41fd82c11261017626e842f00ba039c506850d0a7224c41608b8880eb07d40b8801512c9019626181ed1261006e26e801b12c100c62548764804b13744b0818d097e28d42858a68803714e45748a350ae1005628682f7034e13b2005c54b00161b42007c5530aa225e42fc8a70801725cc0058467006213745498a82801700c407087d307ba002c0568313105216c43eb83010fc5002e0708031002a07ac2a6800b0ab20c4c00783ef07da0f743e98b83105a20a417284dd1172130c4188a2d123e0d9c415881b06a227dc03f400f81c200c43e9800b03d62d6c54b8031002a0c4c070854f0a9a13742b8818d07ba142c54a83f1101620a44178831126220ac407836d123e0b8c04b8117103601fc30080d88017038401887d301c200c40f5810307ba202c400855b14ee002c4c4826f01f5002e26e8831002a10e421b803103d6152c516882b06d60094007801b00ca130c40e893107ea078c28983130506203c26a88290572029404b863905c6002c40d406586d6153c2a681af04e609bc039880f104e01d408a809703d22f2c0324025806207ac26e883110020094289850b08ea0c64534818510520ae4052881903ce206a012c4dd10620dac01881eb05121c5c49881b1035e09cc1378313030a01cc40788271052206403a8115012e07a401282e302ea2682081c01503d613742bb85710a1a141c1fd82710ab503f60d18a990031038600a80e101cf105421785110a160fe425b805c81c300540f58415085e13742bb893100ba09bc5a1403192e600540188a8f07ca07ac00a80e703162dbc1cb841700620edc188802f00c610bc5ad82610d4e038440b40e7802a0e5c20b8031151e14740c581eb01ce119c30881070a2e14e429883e5085e2e2457e826103e22032073c1eb002a14741cb841700620edc5478a77062e0bac177813b07fa10bc1f2853109ce074c26140e182ee1b3205ac979089a00ce1498421141900c600a817b034202b40c581eb00660ebc07080b5006200ac24280630d4e154c2a880fc816b062c00a817b034203840f58531015a0e5c28e85530aa2040c28b80b501ce2a1423386a701fb1afc33e86cd0d9601340bb813d01f9040e11280b481c305ec00a8531072e14740f588ab016202cc081851706ae041a019c015082e0e5c28e81eb076200cc0ae828901c22cbc455812305d6088c0b7415d802a105c1cb83b1006607ac0bd853102ba0ff4073810882bb105c1cb83b10a3a0bac083815d16f50686298841707b206820bdc015072e062c0f581f3129a05ec2178b8916b62bf41308821104a0efc406417b83e6005420b83970a3a07ac1f283b100660bac083817b05120384597816f024505ee1f2817b03160544409867d03de1afa0f9c015082e0e5c0f5813b0f7e0ff421780e707ca04220b7cb8b050215b40b741a1885e068402e41f1904a04ec1df894d104107be09e86ca80bb10bc2b840158a9a)) (q (ReplayFast.packedGroup 6 0x228a0c6c06d03ea064a0abc177100d03860bb804d1125035e266870281a3085c2a5894e807b00f42a2409b865606da04ac52901ad020e04181c2810f105c04d8a8e8027004c00bc02512c213741068209042226c415a8573141a143c2838a090872256400b40798ec2072a021c21704321ce2018c70900f21e8a009ca6f008600c405e8013010e29bc02180bd0062066c53781af0952000c3f884cf09b60382043ca6f008602f401880870027000c29f8013041a1fc44c1809509b6016c0c6408794de010c0d780310006055c3bc874b0dfa1d0c06880870ee5055e537803102ae1de2018c04314de14fc017c3870fe2136c018402b8356014c017802b001a00440f080d90a26068454240d9804606741ac40bd817a03620d7c20d0399038606d8745099214aa021c00314de073c07080430e8e078c1c385e10efe195c05040438a9614840f48043035e246401d41af8a7e07ac264819b035d010e0f481eb099201cc0218b3a83d307ac0d8813103d2102c59d41eb870e03820f4c72f106e1e920e7ca6f0a7e073c06c803113060e1c0f3819b0362152c0f484a916fa1d120f4c54b03362ce43bc41e78e6212a439941cf94de073c06c805b0a9629f43278073036218da04ac28d0129078e39b8b630f09073e29f8a6f03970e1c018406f88ce131403789ac802b005425f41418a22050446b414b8296017a0dec54f0ea100be029802f00c506c626486a482f707fc0bd41af832a272201dc4db01f600ec45c4195832a1a820d0c2d901d5039e3dc83c50f6102061cb80e70101065e0cf85f6832b0f3434d40658f561ed409e870e802f009403280170a1624c2015c0530056018a0c9c05f0981062e264818a802f25845848017126d019626e8064832312bc0c7c3870d29062e26687988157038c055417b8ca619aa0bac4c9099a1e4a0b6c54b0a9e2024388804d0f1d056e41a8333107905262dc868a81c3136c45c80e101f504464a68ab11505007e07b82410d0210a4345401d9212232c11988fc8003007c00e800081eb190c07a89c48037006c08840818a6e020428b4143879a1a0a0a0c0b3016229ea09dc68516b21b0a018c031039d0206287808081db04a407640398a5200e2048c54d0121020628a8081171104261e7810882630f343714127879a0f243d0411788261a12086c4a3167a12845d88baa8207109c08140f3910e21dc44288d081b71d2c254874c818f1d64254875a81771fbc1e987fc815f08940ca409584c60b72035c06900ce01ac0a482c701290296209840b0e0d009e2078026812f104c37f408988262de2040c42f028215d203ec331109d01e632880af012e177a00dc3d50dad000e00d8002809f102c2c2814e808310744b3402788261bda001c003070e009c001804f008205ec20d807901760e6c0d687cb154d01e6006831100fa062a020c0030a7e009c016804f083601e4098854b00820bec2428a5f00f9010602086f506be1cb203ec1ad0a3611fc288850b021901e60d6853b15ba21fc2328b5c809f05ec0138add08ca05d417484db16590106256873306be1bfa01fc38d070a2912004cacb0081000e04480270a3600fc0c78003061629fc0d685110a1605b446b4003831e00fc07980090a7e009c04480930462010c51f830f07c202941328081036a02ec06d81cb00fa2abc4e988fb120622740ec8079009e080c0018a470ba5020651f82fb08ce297c3f389d1018e2aac260808100dd029651f84670a360a345e7855b083202941c1804b15d605144f087e6818f050c02180730a82193c30c85d902e6274426084cf018e257c3d940c780e61f9408b876a80e7102c207876a807f02240138a9d01120e0c29f808907c200fc1c5818f143a01cc06387f1041a0a2c4de894505bd031e57e853f07c2010c05c8a5f018e048407b867680e7002429f83e1007e063c01380890716287405c809300e61fc4106828b02b602ec09d80a503a20b7c12d81f7167e08e2039c0090a7e0f8401f818f02e6009c044814300861c6c4c581270a1611fc17d830f13a2130426780730ed6045c3b8403f808614fc01f418f94de009a0aac1970a4e2dfa093c0a502a901f60cb852715b501ce2a0864f0bb22d3c2c183a48013009c0448add0a760c3c23287c90126146c29f807d0012099412983e100a206440d2843b0dc22442004cadd061e0e0c43f87c901260e2c14680730562051400289e1001205f452f89d1155606f43398127139d01f6013808915ba14ec18784650f92024c28d853f031e099412983e100a2064403e81a508761b7c488418f804e022405e8add061e21fc4e880fa82eb11fc5198480811302240bd415582aa11fc01a87cb02ea096a0aac51302a9063614982d50ca60e520c5c48509020c4453d404980922c14242417b8d2a12b434f4175837a149c3f8817c82ab11ac12d813b8a4e2b14279403f84ca05ea009c2e10fe2004c01f4131969a1da2044c0270a762b7443f8465006a022429f8027005a2b7443f815507ca04c401a853b062a0bb41748b03165a2a9c267823b049201f448688c9077e071a098cadd10fe00d4232853b026202260d684a503220222098cadd10fe00d429d831505da0ba45818aa7048e08ec01f87cc82571b8c1e986d682370c141e84027804e046434e40d981b21e1208cc4a90d3d040e0c787f281b3) (ReplayFast.packedGroup 6 0xa429a8019005a0f94043405d947e0bac1b7851b08ce29bc5758921072e001448e802906462c7420b8019154614f42fe805d00ca150c00e405d80ba1a6a032ca8f01fe021a00ec01d0d1d00ee4f082648053145c0b380a712f9001623380050032125c5e78a66800b0dbc51f8aeb07ea29bc01a88cf05f6119c0d384210032146c23b806d00ce04940978431021e267c1958349068e29fc01484f3099e136c25d8a8b157a0014590803b0a7e25bc287828300860186351868f053a1a42021c0431072227c44b889b11321234032815f179203c2021c077109e212c4238849091a060201dc03502e614f40b3897d013a0414028808d01ee056441b8678800b2a2c53f806700da146c0498b6d0a2e147c29a803b0086001401fc003007d010e5b68abf046205cc1488101015a010c32280030fd622dc2b083ab121d010e00187eb01ce08bc2c885d7124e04b4266879a8077146c04985170a6a29fc0bc89e102aa0144118864500061d743a782970f1500a651f8a6f006a119c28d84f10ab61304013c1c5169605f200cca0d09ba0de451f84f315d610e45dd4015895e11b407d88b909b61d84014832d093e05a417880610d2a0e5c01380150032004c19e80b1013100a60c88761000601d4286850f0a3e01e4056803b0052010c567403b800600ea03cc003007614345d288d709b622e407d835514ba2e5c2514075883e0f0c07480fb1172136c03a812302d204345bb4075883e02cc0b88a8f0a1a0182031c063065e0cdc422406b82ee28f2034c1090351019619a84b280c723ac19a884280bb109c351405b899a013a02bc0691475014e5cc86aa808b0c2c0a0847e807f1aac05c815900ae06e4344403982b202e40c340338a6a146418883ad0612186a018c54b037900be1808696805705dc346402781660c3446b40258a9625ea00dc38d031a00fa00ac11b10f1004e20c827f01f9004629f8477002600bc0084013801a11dc008801704ae1fc400984cf09b6017c0a289e10526016c1ca80bc802701ac0d5820a802311dc0bf8012801b11dc006400f828e052a006c00d02e6003c0088015082602940a18836802b005400684c902e613e43b0816f117213e41e1854b0312191c2ab86310bc208a41178501015a11f417d8127151e0ed449b4015801a05cc00a84c90952022427c801b004a2d842ee85e10bb225b431885570be6076c27d847d05f6009c4b081ff05a204f45d04027878602ec3db87f8804b0f343d3401b879a1c8a00ac4c9095202242a5818901ba1e9a008c00f099212bc04b400f895e13240408017001e12bc20984c9001a05cc0bf8139031202f2007c4af099212a40ab400d8006009c537801516e2018c015800d0a9615343f9871f0fee04f41e6800f0066075a006ca6f004e148c5b8800d0af6191c53a80dd139225b430987e90f4a0f0c52c8217015a006c3fd84dd004a004456a402b94de004c0138523002a2dc4006853f005609840a8813b102100ae2bd8a7501ba27244b687e916ea1e9200ac003002a004c53780270056104c00686ed00ba1d841c38695095a2e1c2a687f4805700542098a6f004e018c006854b02f61aca00ac063002a29bc0138116802b009c5378709042e003400d80150e4d006e2a58b3b053200e432e40158a7e01e2008c511002900360018063002613342aa802714de003400d80110056035c3cb8053027a01d40eb807b0842105c03f4011802629bc0138523011e0044032864f0caa195c2ec85e70c5a17e4022808314b200c414a8b4910ad0046291801100cb04c42a04039924e178c01c40118cfe157432686570022249c2fc85db15ae040c0678064811f148c3908af90e121c3c05085f50bee0a543268657027e178c2fc8235059a19c40cc403180621ed2041c08f12f21fea022c7a50f5200c61e680b4803700345378063003600ac0d8401b803629bc013853f0061006e53780270d6619fc291801b124a0e1c1e786948037193432b89270bf21cd42b140118cae17e432785e70bb203d43ce400d94de009c03185230106003409585410c9e193432a8657124e18b42fc801b09ee00443f48565016a1fb200dc12b0a46154439087090e3a159410b83930e4e192426e804508c21c3c0cb84c0801b29bc013855500c6020c006853f003600c603c86ec803700c4291867f018e0e1c00d40c78a820e5432b84cf09e617e408a400d850e0032018c0310f39020e0138a6f01ae05740ba4063802629bc01386c280a71e5c0c5878d027a16040668b53015a10941e18a8f00f500463d1811d0f4900360e6800d041e0792006c00d00a6144c00880d8804f000c013400d80c6014c54287d1039a020c006812901d6234c0ce842d06aa044a013c013099212a42578157018e29bc0408027026a1d844b0877b0e8a07fc08e8137114e1dbc0f3802b01b504d600984c9095212bc0ab8a6f0102009c09c81350d45055e37f876102ad031e5378013099212bc04080978952009c29f8079034204e2040c0c70ea60e1c3b0875701ba152c3af4027804e066c2098407012e14740ab80810df106860d0854b02f506861c3876882f7149431b85f3053205ec5d341578dea1c041c3854b01ba1bea09cc7470e7a0e1c2a580dd0e8104de0da8b7d0af2055a012c025069e0d7209ac54b026a0a644998137027219d432c81dd06da))) (q (q (ReplayFast.packedGroup 6 0x3c0398697002e1a6c4b78ae107260f1428586a30c5211fc30c8a9a801f1a6c01486a30032005c01e8695084e00b4299800700920444007402d802e1a6c003896e8053005c34d800715c1006600b803d0d2a0f2c34d4017832a1a84016868f003220da005c00b0a621514011400b89921a8c005869b002e12ac26786950a8a0f6c2a487f10025009e33b86a30a9611dc346802b0016016c2678a870181008e2558694803b1a440158590803711dc200840f0826101c34b86770d320e5c1ec80c90f6e02b417d831b0d1a00ac566801a801712ac0c74007803e146400e8add10fe14cc2328035000e1f240d683ad0c36002a003c01d000e0d1c56e401d8786007403986290c3228fc17d895f0d2d007601183db0d2a0444024801d08fe267c22e8063028206ca00ec01d035a14d428c8311075a119c30d401d884e15740118901004e0f6c12f899f00ae032c16284970039009e01183c300e618a430c80270052257c17d803f08fd00a639f82990ea9009e1e180948047008c01480270d3d00a612e83830085009e01183c3007a01cc296801f007a09742a586290d2e18641c9895f0d1e0bec10b816b08fd008e12e800b0d3e0f7c00f897304ba002c08889010d2a0f0c18f89830336109c4cf8031092e133c3de401f92e61a8a00dc4cb00d5005e2a5804e801f03e4120400b95ba21fc06982e90051002629a8544800f2d9c5098add01a60cf4174802910fd001600283db0012001c34483d70e4a1b9c1e180250dde258400b81ff01be1b12004c00507b6132454e86ea800f0f6c00280450dd6132412b83d707b6001402280530dce001c01086bc800f102c2c8400580062a740038009153a000c1e1800501f600540cf86b30d7217dc4c186c2800b2a7434e8009000a12a442a86ba801300840018a9d000f003434e400587ae1a6a000c46700c201741c388b508ce137c193851b14de11fc5e784f312c20e3402f80010082003c4eb8051000a156420a841b08a20b7c05b8599025211640c7801f0526001a002ca6f0a36156c0028a2a800f0f0c02a8a6d0252117c20d80b702b606ea000c05d09e60e3402f810b099e119c23f82fb14de05cc4b08bcf070e22d426f8327004e1564200841d082a106c22c845b08a2296c49f8009157e16640238001016e001c00d800b004609f410a821d007621ec01980d500ab0ce403e403b807601a40a68055107a0ee42e4822880ab035404d8299079e1c2a01dc0f700761c3441b87288077015438987c50e15002e537803b1199001e0998293015203dc0a4400192c225bc287851f0a6a02dc03380070266019414986c10dba03cc41a883d16160004199856303b22c34005866e800f0e344b08bcf09be006c13e800680cf25bc29a896101ee019633c867b0f8a1a2a023c46708fe257407780230fcd002602e838708ce11fc013841b17222574176841500de24fc22c841d12c22f3c45a851b0a92011c5a380ef01da008c0e9853d00120942023c05d071a009c22c846709be0e1c2a4847f083a296c22d841b116a0c9c02380b70152027c426890d066a19f2013c46714de146c2ad8005004e1312002c05d09e60e3402f8467179e11fc1c38005124224fc5368129165101761c3805d08ce29bc23f80051242031458d8bb480c3278c537405d94de119c26281bf0fcd01560e38b3b0fca10a43c8405185562c1a015c02b0d39012e3508ad30d45010e232847f14ba034a01fc50b0a8d00e60018015001900c62138b55029d004629f800300220982014c4650a6612944c6807103f60c8c5a2401982e629ba009c25f0a6a0992005c00b099a18da002c0190a360dbc2338a3f14de00145758013070e10541c68921179e0e5c48e89b1023e0394014845f00c20f6407d853d005b000c3504013947e29bc01a836f15d60014233802d14fe0e2c0218031007200fc4be80130c7e1434233809300aa012c599805080ab030c05540518716014411c80c300be13ca028c38b08ce28fc537803501c6012c02f819315b6274201fc005005a28fc537836f15d60e2c021803108ce00e429a850d02c6064c2278a6f02f20e2c2338a7f007d00e651f8a6f006a146c2338093071629fc1a3896f0a2e06941cf83f702c2058c0bc8b19135a064c27881211556014408080f7000600e43824031947e0bac0188055147e29bc01a846700ca041c02e40658a362e5428b405d82ca028a02ac02d147e0d1c018896f14de00141b78aeb0716010c2338a7f006a146c02a805d12fa068c0d280af00520fec0308a6f0ab226b427881d10391018625d8aaf09e50176537816100a2098c0ea868e80ab119c28d809d1555010e01a8a4f143a05e4009403391fe214448a89170cc22412018c02d0716119c53f8a3f14de00d41b78aeb000a006423b850d0066010c0b18179135a064c02a84cf089e00c4072806102da016a018c8e90062016e34d868d00b61a8a003c0bf140a0b7c003887b0de61c044bb86f080870cec58e850d07160d24195803506de2bac4be8013010a01741fd88e9179e0194502853d0a7e010c2788b1e8087156427982df0976001c02140658c7e08e202ec0e3179e012a019c9c702c222d40a9402d947e29bc1b78aeb000a119c4908057072e105c48e802d02c2022c4c6803307c900b6537800506de28fc57584671242017428d8397123a) (ReplayFast.packedGroup 4 0xc017869709920704000869d099200141e18ae10d46152c32e80030d2e0e84509896f0d3e14d4231852f0d1d000e000869d000e1a8400180150231000e35080010d3a000c00640078a3a00141e18a130d3e00242a28ae10a92004c42980068013000434e80050786284c011869e800f000434e800b004d0016003801f000e001405680010d3a13242a580090b5e077c4bd869a801314a42a580070a32001405680010d3a003c34d81df04d61a5c34880370726086430b861f0a0a178423c89c2800f1a84000869d09922cec35184a90ec21a7a002c0190012000434e800500221a82002c0090a3a001c000869d0992077c34d800f0d4614c457080050d2a12ac048869f0d32138c4c48a97072e2b9c0c2400f80021a7426480248013001c000869d0992002429f81df0096009434d400980021a7426485b30d41001e00386a1001e0064000869d0992005c509869f09561a540048ae10d1e034435140178032001400b401980021a742648697005e070200bc0010d3a132434a82ff03821a5c12b80210039003e00386a100021a7426480b9001e002c00b869f07b21d8434d80250d45005e000869d0016284c34f400f817200040c186770d3a1a340158059009a225400283af0d2a0bfc070400780021a7426485b28003000400b869b000e)) (q (ReplayFast.packedGroup 1 0x1a6c1ec8a1300361a7a003c003081e1a5a002c6a100021a7408c86a100021a7400280390d2d00162078003800a000c34b800707921a82003c0010d3a) (ReplayFast.packedGroup 0 0x5000e000c000869d0816)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17130 : (runProg 6 (evenMask 217) (s17130,get4 s17130 0) p17130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h52 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u38 := (R (R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84) u102 102)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17130 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5939,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1203 u20 20),Z2348,Z3644⟩,⟨⟨(R u71 Z362 71),Z6928,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1498 u125 125),(R (R Z2608 u116 116) u118 118),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z699,Z7615,Z699,Z699⟩,(R u38 Z1729 38),(R u57 Z2946 57),(R (R Z4920 u20 20) u84 84)⟩,⟨(R Z913 u84 84),(R u71 Z2023 71),Z3333,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6543 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1277 121),Z2401,Z3716⟩,⟨⟨(R u65 Z424 65),Z7037,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1574,(R Z2661 u116 116),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84)⟩,⟨(R u71 Z736 71),(R Z1788 u3 3),(R u57 Z3019 57),Z5036⟩,⟨(R Z1044 u5 5),Z2140,Z3425,Z5466⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z6764,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,Z1374,Z2451,Z3824⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z7114,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1600,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4828 u12 12) u76 76)⟩,⟨(R Z779 u12 12),(R u104 Z1849 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5095 u20 20) u84 84)⟩,⟨Z1104,(R u43 Z2213 43),Z3503,Z5588⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6888,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1443 u76 76) u90 90),Z2507,Z3875⟩,⟨⟨Z635,Z7403,Z635,Z635⟩,(R Z1658 u128 128),(R u120 (R u117 Z2855 117) 120),(R (R Z4882 u12 12) u76 76)⟩,⟨(R u65 Z840 65),Z1977,(R Z3232 u64 64),(R (R Z5128 u20 20) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z2291 u76 76) u107 107),Z3570,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6067,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u120 Z1217 120),(R u62 Z2358 62),Z3651⟩,⟨⟨(R u71 Z366 71),Z6937,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 Z1536 126),(R u52 Z2619 52),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z704,(R Z7738 u28 28),Z704,Z704⟩,Z1746,(R u121 Z2951 121),Z4960⟩,⟨(R (R Z938 u3 3) u20 20),(R u104 Z2074 104),Z3353,(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6615,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u43 Z2413 43),Z3759⟩,⟨⟨(R u65 Z431 65),(R Z7058 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1581,(R u52 Z2668 52),(R (R Z4778 u12 12) u76 76)⟩,⟨(R u71 Z745 71),(R (R Z1817 u67 67) u107 107),(R u57 (R u43 Z3030 43) 57),Z5056⟩,⟨(R u117 Z1056 117),(R Z2161 u58 58),Z3443,Z5498⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6820,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1381,Z2461,Z3835⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z7253 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1606,(R u62 (R u38 Z2789 38) 62),(R (R Z4839 u12 12) u76 76)⟩,⟨Z798,(R u104 Z1857 104),(R (R Z3123 u116 116) u128 128),(R (R Z5102 u20 20) u84 84)⟩,⟨Z1110,(R u43 Z2245 43),Z3519,Z5625⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6892,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1461,(R u121 Z2541 121),Z3879⟩,⟨⟨(R Z646 u69 69),Z7457,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1689 65),(R u117 Z2862 117),(R (R Z4888 u12 12) u76 76)⟩,⟨(R u65 Z849 65),(R u7 Z1995 7),Z3254,(R (R Z5137 u20 20) u84 84)⟩,⟨(R u7 Z1149 7),Z2310,Z3606,Z5768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6311 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1228 120),(R u62 Z2367 62),Z3672⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6948,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R Z1547 u90 90),Z2651,(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7763 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1758,(R u121 Z2961 121),Z4978⟩,⟨Z958,Z2083,Z3373,Z5269⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6699,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1341,Z2431,Z3780⟩,⟨⟨Z473,Z7068,Z473,Z473⟩,Z1585,(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R Z4805 u12 12) u76 76)⟩,⟨(R u71 Z751 71),(R u52 Z1826 52),(R u121 Z3045 121),(R (R Z5067 u20 20) u84 84)⟩,⟨(R u117 Z1067 117),Z2183,Z3454,Z5549⟩⟩,⟨⟨⟨Z287,Z6852,Z287,Z287⟩,Z1388,(R u104 Z2482 104),Z3860⟩,⟨⟨Z609,Z7294,Z609,Z609⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2847 u53 53) u56 56),(R (R Z4848 u12 12) u76 76)⟩,⟨(R Z807 u76 76),(R (R Z1897 u5 5) u53 53),(R u62 Z3181 62),(R (R Z5114 u20 20) u84 84)⟩,⟨(R Z1126 u118 118),Z2253,Z3546,Z5645⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6897,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1476,(R u121 Z2548 121),Z3883⟩,⟨⟨(R Z651 u69 69),Z7516,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1698 65),(R u120 (R u104 Z2914 104) 120),(R (R Z4906 u20 20) u84 84)⟩,⟨(R u65 Z856 65),(R u104 (R u71 Z2010 71) 104),(R (R Z3258 u125 125) u128 128),(R (R Z5156 u20 20) u84 84)⟩,⟨(R u71 Z1165 71),Z2330,Z3613,Z5788⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6387,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u57 (R u26 Z1242 26) 57),(R u126 Z2384 126),Z3708⟩,⟨⟨(R u1 Z398 1),Z6973,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1560,Z2657,(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),Z7799,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1762,(R u126 (R u121 Z2992 121) 126),Z5000⟩,⟨(R (R Z967 u67 67) u84 84),(R u121 Z2117 121),Z3386,Z5302⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z6722,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1368,Z2443,Z3820⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z7075,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1592,(R u117 Z2758 117),(R (R Z4820 u12 12) u76 76)⟩,⟨Z772,(R u52 Z1838 52),(R u121 Z3057 121),(R (R Z5088 u20 20) u84 84)⟩,⟨Z1079,(R u43 Z2194 43),Z3473,Z5570⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6884,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1392,(R u104 Z2491 104),Z3866⟩,⟨⟨(R Z625 u5 5),Z7300,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1643,(R Z2851 u53 53),(R (R Z4863 u12 12) u76 76)⟩,⟨Z811,(R (R Z1919 u69 69) u102 102),(R u126 Z3209 126),(R (R Z5121 u20 20) u84 84)⟩,⟨(R u7 Z1135 7),Z2280,Z3564,Z5671⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6922 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1490,(R u52 Z2564 52),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z657,Z7535,Z657,Z657⟩,(R u65 Z1704 65),(R u57 Z2941 57),(R (R Z4913 u20 20) u84 84)⟩,⟨Z897,(R u71 Z2018 71),Z3318,(R (R Z5172 u20 20) u84 84)⟩,⟨(R u71 Z1172 71),(R Z2342 u125 125),Z3619,Z5831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5990 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1205 u20 20) u56 56),(R u62 Z2351 62),Z3645⟩,⟨⟨(R u71 Z363 71),Z6932,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1499 u125 125),(R Z2611 u118 118),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z700,(R Z7693 u28 28),Z700,Z700⟩,Z1736,(R u57 Z2947 57),Z4931⟩,⟨(R (R Z914 u84 84) u90 90),(R u120 (R u104 Z2062 104) 120),Z3337,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6554 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1279 121),(R u43 Z2402 43),Z3735⟩,⟨⟨(R u65 Z427 65),Z7038,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1578,(R Z2662 u116 116),(R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84)⟩,⟨(R u71 Z739 71),(R (R Z1813 u67 67) u107 107),(R u57 (R u43 Z3021 43) 57),Z5037⟩,⟨(R (R Z1046 u5 5) u53 53),Z2151,Z3427,Z5467⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6785,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1375,(R Z2452 u107 107),Z3825⟩,⟨⟨Z531,Z7124,Z531,Z531⟩,Z1603,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4832 u12 12) u76 76)⟩,⟨(R Z783 u12 12),(R u104 Z1851 104),Z3107,(R (R Z5096 u20 20) u84 84)⟩,⟨Z1105,Z2242,Z3505,Z5590⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6889,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u57 Z2509 57),Z3876⟩,⟨⟨Z638,Z7404,Z638,Z638⟩,(R u1 Z1663 1),(R u120 Z2856 120),(R (R Z4883 u12 12) u76 76)⟩,⟨(R u65 Z843 65),(R u7 Z1990 7),(R Z3233 u64 64),(R (R Z5132 u20 20) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z2292 u76 76) u107 107),Z3572,Z5696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6155,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1222,(R u62 (R u38 Z2362 38) 62),Z3661⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6938,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R u126 Z1541 126),(R u52 Z2620 52),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z705,(R Z7744 u28 28),Z705,Z705⟩,Z1752,(R u121 Z2955 121),Z4964⟩,⟨(R (R Z940 u3 3) u20 20),(R u120 (R u104 Z2075 104) 120),Z3355,(R (R Z5192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6639,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2425,Z3760⟩,⟨⟨Z436,Z7059,Z436,Z436⟩,Z1582,(R u52 Z2669 52),(R (R Z4782 u12 12) u76 76)⟩,⟨(R u71 Z746 71),Z1818,(R u57 Z3031 57),(R (R Z5059 u20 20) u84 84)⟩,⟨(R u117 Z1058 117),(R Z2162 u58 58),Z3445,Z5515⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6830,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1384,(R (R Z2475 u40 40) u64 64),Z3854⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z7254 u28 28),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1614,(R u62 Z2790 62),(R (R Z4842 u12 12) u76 76)⟩,⟨Z804,Z1859,(R u62 (R u57 Z3125 57) 62),(R (R Z5109 u20 20) u84 84)⟩,⟨Z1114,(R u43 Z2247 43),Z3521,Z5630⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6893,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1469 u30 30),(R u121 Z2542 121),Z3880⟩,⟨⟨(R Z647 u69 69),Z7461,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1692 65),(R u117 Z2863 117),(R (R Z4892 u12 12) u76 76)⟩,⟨(R u65 Z851 65),(R u7 Z1996 7),Z3255,(R (R Z5150 u20 20) u84 84)⟩,⟨(R u71 Z1158 71),Z2318,Z3609,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6335,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1229 u84 84),(R u62 (R u38 Z2368 38) 62),Z3675⟩,⟨⟨Z387,Z6951,Z387,Z387⟩,Z1553,Z2652,(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7765 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1759 u102 102),(R u121 Z2962 121),Z4989⟩,⟨Z961,(R u57 (R u43 Z2086 43) 57),Z3382,Z5271⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6713,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,Z2435,Z3799⟩,⟨⟨Z484,Z7069,Z484,Z484⟩,Z1588,(R u52 (R Z2690 u20 20) 52),(R (R Z4807 u12 12) u76 76)⟩,⟨Z754,Z1827,(R u121 Z3046 121),(R (R Z5068 u20 20) u84 84)⟩,⟨(R Z1070 u69 69),Z2185,Z3458,Z5550⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6859,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1389,(R u104 Z2485 104),Z3861⟩,⟨⟨Z615,(R Z7297 u28 28),Z615,Z615⟩,Z1633,(R (R Z2848 u53 53) u56 56),(R (R Z4860 u12 12) u76 76)⟩,⟨Z808,(R u117 Z1909 117),(R u62 Z3182 62),(R (R Z5115 u20 20) u84 84)⟩,⟨(R Z1127 u118 118),Z2254,Z3547,Z5665⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6898,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1481,(R u121 (R u117 Z2550 117) 121),Z3885⟩,⟨⟨Z652,Z7518,Z652,Z652⟩,(R u65 Z1700 65),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4908 u20 20) u84 84)⟩,⟨Z864,(R u104 (R u71 Z2012 71) 104),(R (R Z3259 u125 125) u128 128),(R (R Z5166 u20 20) u84 84)⟩,⟨(R u71 Z1167 71),Z2332,Z3615,Z5817⟩⟩⟩,⟨⟨⟨⟨Z35,Z6435,Z35,Z35⟩,(R u57 Z1248 57),(R u126 Z2386 126),Z3710⟩,⟨⟨(R u65 Z418 65),Z6983,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1563,Z2658,(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),Z7827,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1764 u102 102),(R u126 (R u121 Z2996 121) 126),Z5014⟩,⟨(R (R Z968 u67 67) u84 84),(R u121 Z2119 121),Z3388,Z5312⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6732,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1369,(R Z2448 u107 107),Z3821⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7078,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1594,(R u117 Z2761 117),(R (R Z4821 u12 12) u76 76)⟩,⟨Z773,(R u104 Z1845 104),(R u121 Z3059 121),(R (R Z5089 u20 20) u84 84)⟩,⟨(R Z1098 u30 30),(R u43 Z2196 43),Z3498,Z5576⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6885,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1393,(R u104 Z2495 104),Z3868⟩,⟨⟨Z628,Z7303,Z628,Z628⟩,Z1649,(R u120 (R u117 Z2852 117) 120),(R (R Z4866 u12 12) u76 76)⟩,⟨(R u1 Z814 1),(R u38 Z1931 38),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5122 u20 20) u84 84)⟩,⟨(R u7 Z1137 7),Z2282,Z3566,Z5680⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6923,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1495 u125 125),(R u52 Z2576 52),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z663,(R Z7593 u28 28),Z663,Z663⟩,Z1712,(R u57 Z2942 57),(R (R Z4914 u20 20) u84 84)⟩,⟨Z909,(R u71 Z2019 71),Z3319,(R (R Z5173 u20 20) u84 84)⟩,⟨(R u71 Z1174 71),(R Z2344 u125 125),Z3620,Z5842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6030,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1206 u56 56),(R u62 Z2354 62),Z3647⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6933,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R u126 Z1530 126),(R (R Z2612 u116 116) u118 118),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z701,Z7701,Z701,Z701⟩,Z1740,(R (R u57 Z2948 57) u58 58),Z4935⟩,⟨(R Z915 u90 90),(R u120 (R u104 Z2064 104) 120),Z3341,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6559 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2404,Z3754⟩,⟨⟨(R u65 Z428 65),Z7049,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1579,(R Z2663 u116 116),(R (R Z4769 u12 12) u76 76)⟩,⟨(R u71 Z740 71),(R Z1814 u67 67),(R u57 Z3022 57),Z5040⟩,⟨(R (R Z1049 u5 5) u53 53),(R Z2157 u58 58),Z3428,Z5488⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6786,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1376,(R Z2453 u107 107),Z3830⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z7141,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1604,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4836 u12 12) u76 76)⟩,⟨Z787,Z1853,(R (R Z3118 u116 116) u128 128),(R (R Z5097 u20 20) u84 84)⟩,⟨Z1107,(R u43 Z2243 43),Z3506,Z5596⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6890,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2535 121),Z3877⟩,⟨⟨Z641,Z7407,Z641,Z641⟩,(R u1 Z1666 1),(R u120 Z2858 120),(R (R Z4884 u12 12) u76 76)⟩,⟨(R u65 Z845 65),(R u7 Z1992 7),(R Z3234 u64 64),(R (R Z5133 u20 20) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z2293 u76 76) u107 107),Z3589,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6195 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1223 120),(R u62 Z2364 62),Z3663⟩,⟨⟨(R u71 Z368 71),Z6939,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u126 Z1542 126),(R u52 Z2623 52),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7750 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1753,(R u121 Z2956 121),Z4965⟩,⟨(R (R Z942 u3 3) u20 20),(R u120 (R u104 Z2076 104) 120),Z3357,Z5216⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6659,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2429,Z3762⟩,⟨⟨Z440,Z7061,Z440,Z440⟩,Z1583,(R u52 Z2674 52),(R (R Z4801 u12 12) u76 76)⟩,⟨(R u71 Z748 71),Z1820,(R u57 (R u43 Z3032 43) 57),(R (R Z5061 u20 20) u84 84)⟩,⟨(R u117 Z1062 117),Z2164,Z3446,Z5525⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6844 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1386,(R Z2477 u64 64),Z3858⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z7261,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u38 Z2792 38) 62),(R (R Z4843 u12 12) u76 76)⟩,⟨(R Z805 u76 76),(R u104 Z1862 104),(R u62 (R u57 Z3130 57) 62),(R (R Z5110 u20 20) u84 84)⟩,⟨(R Z1124 u118 118),(R u43 Z2248 43),Z3531,Z5636⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6894,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1470 u30 30),(R u121 (R u117 Z2544 117) 121),Z3881⟩,⟨⟨(R Z649 u69 69),Z7497,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1694 65),(R u117 Z2865 117),(R (R Z4893 u12 12) u76 76)⟩,⟨(R u65 Z853 65),(R u7 Z1997 7),Z3256,(R (R Z5151 u20 20) u84 84)⟩,⟨(R u71 Z1161 71),Z2323,Z3610,Z5778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6362 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R u126 Z2377 126),Z3677⟩,⟨⟨(R u1 Z389 1),Z6955,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1554,Z2655,(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),Z7778,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1760 u102 102),(R u121 Z2963 121),Z4992⟩,⟨(R (R Z964 u67 67) u84 84),(R u57 Z2089 57),Z3384,Z5286⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6715,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1363 u28 28),Z2437,Z3800⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7072 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1589,(R (R u52 (R Z2692 u20 20) 52) u56 56),(R (R Z4812 u12 12) u76 76)⟩,⟨Z758,(R u52 Z1828 52),(R u121 Z3048 121),(R (R Z5071 u20 20) u84 84)⟩,⟨Z1076,Z2186,Z3469,Z5566⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6865,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1390,Z2487,Z3863⟩,⟨⟨(R Z620 u5 5),Z7298,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1637,(R (R Z2849 u53 53) u56 56),(R (R Z4861 u12 12) u76 76)⟩,⟨(R Z809 u76 76),(R u117 Z1911 117),(R u62 Z3191 62),(R (R Z5117 u20 20) u84 84)⟩,⟨Z1129,Z2256,Z3550,Z5666⟩⟩,⟨⟨⟨Z334,Z6900,Z334,Z334⟩,Z1485,(R u121 (R u117 Z2551 117) 121),Z3886⟩,⟨⟨Z653,Z7531,Z653,Z653⟩,(R u65 Z1701 65),(R u57 Z2938 57),(R (R Z4909 u20 20) u84 84)⟩,⟨(R u26 Z873 26),(R u104 (R u71 Z2013 71) 104),(R (R Z3260 u125 125) u128 128),(R (R Z5167 u20 20) u84 84)⟩,⟨(R u71 Z1169 71),Z2336,Z3616,Z5823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6479,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1274 121),(R u126 Z2390 126),Z3713⟩,⟨⟨(R u65 Z421 65),(R Z6997 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1566,Z2659,(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z725 7),Z7831,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1765,(R u126 (R u121 Z2997 121) 126),Z5015⟩,⟨(R Z969 u67 67),(R u121 Z2126 121),Z3390,Z5425⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6733,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1372,(R Z2449 u107 107),Z3822⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z7086,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1595,(R u117 Z2764 117),(R (R Z4824 u12 12) u76 76)⟩,⟨Z774,Z1846,(R Z3069 u107 107),(R (R Z5090 u20 20) u84 84)⟩,⟨(R Z1102 u30 30),(R u43 Z2198 43),Z3500,Z5579⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6886,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1427,(R u104 Z2498 104),Z3873⟩,⟨⟨Z629,Z7316,Z629,Z629⟩,(R Z1654 u128 128),(R u120 (R u117 Z2853 117) 120),(R (R Z4867 u12 12) u76 76)⟩,⟨(R u1 Z817 1),(R (R u38 Z1945 38) u40 40),Z3211,(R (R Z5125 u20 20) u84 84)⟩,⟨(R u7 Z1139 7),(R Z2289 u107 107),Z3568,Z5685⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6924,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1496 u125 125),(R Z2585 u58 58),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z678 u30 30),(R Z7594 u28 28),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u38 Z1723 38),(R u57 Z2943 57),(R (R Z4915 u20 20) u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2021 71),Z3322,(R (R Z5176 u20 20) u84 84)⟩,⟨(R u71 Z1175 71),(R Z2346 u125 125),Z3633,Z5846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6047,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1207 u20 20) u56 56),(R u62 (R u38 Z2356 38) 62),Z3649⟩,⟨⟨(R u71 Z365 71),(R Z6936 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u126 Z1535 126),Z2613,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z703,(R Z7737 u28 28),Z703,Z703⟩,Z1741,(R u121 Z2949 121),Z4959⟩,⟨(R (R Z916 u84 84) u90 90),(R u120 (R u104 Z2073 104) 120),Z3351,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6587,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1282 u90 90),(R u43 Z2407 43),Z3756⟩,⟨⟨(R u65 Z430 65),Z7055,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1580,(R Z2664 u116 116),(R (R Z4772 u12 12) u76 76)⟩,⟨(R u71 Z742 71),(R (R Z1816 u67 67) u107 107),(R u57 Z3029 57),Z5046⟩,⟨(R u117 Z1053 117),(R Z2159 u58 58),Z3441,Z5489⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6809,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1378,Z2454,Z3833⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7211,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1605,(R (R u117 Z2771 117) u125 125),(R (R Z4837 u12 12) u76 76)⟩,⟨Z794,(R u104 Z1855 104),(R (R Z3119 u116 116) u128 128),(R (R Z5101 u20 20) u84 84)⟩,⟨Z1108,(R u43 Z2244 43),Z3517,Z5615⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6891 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,(R u121 (R u117 Z2538 117) 121),Z3878⟩,⟨⟨Z644,(R Z7449 u28 28),Z644,Z644⟩,(R u1 Z1672 1),(R u120 Z2860 120),(R (R Z4887 u12 12) u76 76)⟩,⟨(R u65 Z847 65),(R u7 Z1993 7),(R Z3235 u64 64),(R (R Z5136 u20 20) u84 84)⟩,⟨(R u7 Z1148 7),Z2295,Z3591,Z5761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6279,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 Z1224 120),(R u62 (R u38 Z2365 38) 62),Z3670⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6942,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,(R u126 Z1546 126),Z2632,(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7755 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1754,(R u121 Z2957 121),Z4973⟩,⟨(R Z943 u3 3),(R u104 (R Z2078 u102 102) 104),Z3359,Z5234⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6691,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2430,Z3763⟩,⟨⟨(R u26 Z459 26),Z7064,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1584,(R u52 Z2680 52),(R (R Z4803 u12 12) u76 76)⟩,⟨(R u71 Z749 71),(R u52 Z1821 52),(R u57 Z3033 57),(R (R Z5066 u20 20) u84 84)⟩,⟨(R u117 Z1064 117),Z2177,Z3452,Z5531⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6849,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1387,(R (R Z2480 u40 40) u64 64),Z3859⟩,⟨⟨Z599,Z7293,Z599,Z599⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2825,(R (R Z4847 u12 12) u76 76)⟩,⟨(R Z806 u76 76),Z1871,(R u62 (R u57 Z3131 57) 62),(R (R Z5113 u20 20) u84 84)⟩,⟨(R Z1125 u118 118),(R u43 Z2250 43),Z3545,Z5642⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6895,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1475,(R u121 Z2547 121),Z3882⟩,⟨⟨(R Z650 u69 69),Z7514,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1695 65),(R u117 Z2866 117),(R (R Z4903 u12 12) u76 76)⟩,⟨(R u65 Z854 65),(R u104 (R u71 Z2007 71) 104),Z3257,(R (R Z5152 u20 20) u84 84)⟩,⟨(R u71 Z1163 71),Z2325,Z3611,Z5782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6363 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u26 Z1239 26) 57),(R u126 Z2380 126),Z3707⟩,⟨⟨(R u1 Z392 1),Z6962,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1557,Z2656,(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7791,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1761 u102 102),(R (R u121 Z2964 121) u125 125),Z4996⟩,⟨(R (R Z966 u67 67) u84 84),(R u121 Z2115 121),Z3385,Z5292⟩⟩,⟨⟨⟨Z141,Z6716,Z141,Z141⟩,(R Z1364 u28 28),Z2441,Z3818⟩,⟨⟨(R Z488 u76 76),Z7073,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1591,(R u117 Z2757 117),(R (R Z4814 u12 12) u76 76)⟩,⟨Z761,(R u52 Z1834 52),(R u121 Z3055 121),(R (R Z5072 u20 20) u84 84)⟩,⟨Z1077,Z2187,Z3471,Z5567⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6878,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1391,(R u104 Z2489 104),Z3864⟩,⟨⟨(R Z621 u5 5),Z7299,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1638,(R Z2850 u56 56),(R (R Z4862 u12 12) u76 76)⟩,⟨(R Z810 u76 76),(R u117 Z1914 117),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5120 u20 20) u84 84)⟩,⟨(R u7 Z1132 7),Z2279,Z3563,Z5670⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6919,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1487,Z2560,(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z654,Z7532,Z654,Z654⟩,(R u65 Z1703 65),(R u57 Z2940 57),(R (R Z4911 u20 20) u84 84)⟩,⟨(R u26 Z882 26),(R u71 Z2016 71),(R (R Z3261 u125 125) u128 128),(R (R Z5171 u20 20) u84 84)⟩,⟨(R u71 Z1171 71),Z2339,Z3618,Z5827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6538 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1276 121),(R u126 Z2393 126),Z3715⟩,⟨⟨(R u65 Z422 65),Z7002,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1569,(R Z2660 u116 116),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84)⟩,⟨(R u71 Z733 71),(R u43 Z1773 43),Z3018,Z5030⟩,⟨Z1023,(R u121 Z2128 121),Z3422,Z5437⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z6744,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,Z1373,(R Z2450 u107 107),Z3823⟩,⟨⟨Z493,Z7103,Z493,Z493⟩,Z1597,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4826 u12 12) u76 76)⟩,⟨Z778,Z1848,Z3071,(R (R Z5092 u20 20) u84 84)⟩,⟨Z1103,(R u43 Z2207 43),Z3501,Z5580⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6887,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z2503 u128 128),Z3874⟩,⟨⟨Z632,(R Z7358 u28 28),Z632,Z632⟩,(R Z1656 u128 128),(R u120 (R u117 Z2854 117) 120),(R (R Z4876 u12 12) u76 76)⟩,⟨(R u1 Z823 1),(R (R u38 Z1950 38) u40 40),Z3231,(R (R Z5126 u20 20) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z2290 u76 76) u107 107),Z3569,Z5686⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6925,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1497 u125 125),(R (R Z2607 u116 116) u118 118),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z684,Z7601,Z684,Z684⟩,(R u38 Z1724 38),(R u57 Z2944 57),(R (R Z4916 u20 20) u84 84)⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2022 71),Z3326,(R (R Z5177 u20 20) u84 84)⟩,⟨Z1182,(R Z2347 u125 125),Z3642,Z5868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17130 ok17130)
