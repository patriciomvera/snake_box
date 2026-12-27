import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s35691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6845431819) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 954857685714108460) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 1130525562327777302) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987))) (node (node (lf 9740061028098481635332) (lf 139647037456486) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 14630469718) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1103489672254357546) (lf 119311307415701) (lf 119311307415701)) (lf 140204310257855)) (node (node (lf 1812111379) (lf 119853479051288) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 1144034160575987798) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305045) (lf 1130517869235929162) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 15944730714125) (lf 1144008871808172072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559225) (lf 1130534357481406472) (lf 12953559225) (lf 12953559225)) (node (lf 13208400242012121219142) (lf 909828289194442764) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383))) (node (node (node (lf 1335429) (lf 981884783385329718) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 12214517814) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 1130525562596212762) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 909834889216999492) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 123151745089560) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 139653010145376) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 1130514568956166192) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 1946329107) (lf 774704900767809564) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1053962166686482522) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 5460866824533992112136) (lf 123710025195679) (lf 123710025195679)) (lf 3244351)) (node (node (lf 8117414155484147122316) (lf 983080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 1103489670241091596) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498250) (lf 8191093040436098662420) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 1138790) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 100062403936310) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 1130514568150859812) (lf 14966972619) (lf 14966972619)) (lf 206716307161176)) (node (node (lf 1187975) (lf 100063611633688) (lf 1187975) (lf 1187975)) (node (lf 26941189365801) (lf 105559827857472) (lf 26941189365801) (lf 26941189365801)) (node (lf 52233044189211) (lf 134704134553680) (lf 52233044189211) (lf 52233044189211)) (lf 3162383)) (node (node (lf 30238650343447) (lf 116558702215196) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356211743) (lf 1103458883646619656) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401323098192) (lf 936849886690279432) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260747)) (node (node (lf 14966579351) (lf 6845808680) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 1130500273425743892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 8191102048734865047574) (lf 69826438324327) (lf 69826438324327)) (lf 3359103))) (node (node (node (lf 1105927) (lf 6845808651) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 1144014369366786102) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1103490771497566246) (lf 5839167571) (lf 5839167571)) (lf 2007277)) (node (node (lf 3288473613) (lf 116554004594712) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1008922871475208276) (lf 12953460881) (lf 12953460881)) (node (lf 9224362949183415074970) (lf 1103490773510832196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162395)) (node (node (lf 1269787) (lf 85769960734748) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656622) (lf 134702523547656) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 2617548835) (lf 139646433280040) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 1103478675795738646) (lf 14564237449) (lf 14564237449)) (node (lf 1958097) (lf 828753601907441700) (lf 1958097) (lf 1958097)) (lf 9060532248)))) (node (node (node (node (lf 548869) (lf 11543085063) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 94564845797420) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436432453) (lf 1130494776270176282) (lf 5436432453) (lf 5436432453)) (node (lf 2007267) (lf 999900283486847014) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 10469212184) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 15704342614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834291348) (lf 1130517867088445482) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1148555360443547838)) (node (node (lf 5570256915) (lf 123152013983768) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 1144037459110920278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1103512764146368586) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 1279072873654419468) (lf 100062269456424) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1597507) (lf 1130488178260787212) (lf 1597507) (lf 1597507)) (node (lf 61030211084331) (lf 7674737324360576057356) (lf 61030211084331) (lf 61030211084331)) (lf 3457387))) (node (node (node (lf 1597575) (lf 100064887242806) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 1103475378200330276) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 1071965575314260038) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907479523466) (lf 11543085080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 17046683748) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348761) (lf 1103503966308384816) (lf 53332287348761) (lf 53332287348761)) (lf 3383707)) (node (node (lf 5704491029) (lf 981870486713860124) (lf 5704491029) (lf 5704491029)) (node (lf 12886417590) (lf 1053962167626055770) (lf 12886417590) (lf 12886417590)) (node (lf 140202699612319) (lf 6051198663690790535176) (lf 140202699612319) (lf 140202699612319)) (lf 3408193)) (node (node (lf 6375596059) (lf 981890277923356712) (lf 6375596059) (lf 6375596059)) (node (lf 6778560579) (lf 1130517865075179532) (lf 6778560579) (lf 6778560579)) (node (lf 9224444022773874507946) (lf 936849887495585812) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3473785))) (node (node (node (lf 4630683653) (lf 983051) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 8265123229802647207990) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (lf 1007723)) (node (node (lf 1302667) (lf 14630469656) (lf 1302667) (lf 1302667)) (node (lf 35737416572945) (lf 105559962189888) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232909840411) (lf 134705074077790) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 84023517438318590189256710) (lf 128653330300956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417495893667069982) (lf 1103464381204840456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321433) (lf 7453367386077380771848) (lf 15101321433) (lf 15101321433)) (lf 3244369)) (node (node (lf 15101075615) (lf 119853613269032) (lf 15101075615) (lf 15101075615)) (node (lf 1630405) (lf 1103489670777962516) (lf 1630405) (lf 1630405)) (node (lf 13503584176538449985582) (lf 936849887629803542) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 9059893259))) (node (node (node (lf 581639) (lf 139646433148939) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1103496269055787046) (lf 14698586323) (lf 14698586323)) (lf 1941693)) (node (node (lf 5436219409) (lf 116555078336536) (lf 5436219409) (lf 5436219409)) (node (lf 417811) (lf 116555078467668) (lf 417811) (lf 417811)) (node (lf 6241869909) (lf 1103496271069052996) (lf 6241869909) (lf 6241869909)) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 1053928081826021404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 1103489669972656136) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1603340847750594628) (lf 7453151215494289850380) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342687)) (node (node (lf 6644097059) (lf 8043600165833586163756) (lf 6644097059) (lf 6644097059)) (node (lf 1712265) (lf 138001058545686) (lf 1712265) (lf 1712265)) (node (lf 1941681) (lf 6494019616045590200356) (lf 1941681) (lf 1941681)) (lf 10470088732)))) (node (node (node (node (lf 548875) (lf 1053936880133685292) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1008900881242652716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241738821) (lf 138001058578458) (lf 6241738821) (lf 6241738821)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 1008892084880637976) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 14630551642) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641470535) (lf 134702523875376) (lf 52232641470535) (lf 52232641470535)) (lf 3195139)) (node (node (lf 14161191059) (lf 6845923352) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 139646433263702) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001951) (lf 1130525566220091472) (lf 53332690001951) (lf 53332690001951)) (lf 3375413)) (node (node (lf 14832345243) (lf 12885426216) (lf 14832345243) (lf 14832345243)) (node (lf 5033746499) (lf 1130494775330652172) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 6125057704176870785044) (lf 58830516477995) (lf 58830516477995)) (lf 3285391))) (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 954863182332723254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 134702523777060) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7674737355146901635140) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 94564711235608) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 15704457322) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 134702926594110) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 85771907383428) (lf 94568469331996) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 1053965465221365856) (lf 12886417590) (lf 12886417590)) (node (lf 9371954918371161129118) (lf 828744803935240200) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439)) (node (node (lf 1302683) (lf 1008922871206674472) (lf 1302683) (lf 1302683)) (node (lf 14295801989) (lf 1130485979774369812) (lf 14295801989) (lf 14295801989)) (node (lf 7315742765) (lf 7453367392674450538516) (lf 7315742765) (lf 7315742765)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 981901276328181844) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 1008906378800791606) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223377) (lf 1130496976098770982) (lf 6510223377) (lf 6510223377)) (lf 2056411)) (node (node (lf 1433735) (lf 15704342552) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681310224) (lf 116554944135252) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610379350219) (lf 1130511271360757822) (lf 122610379350219) (lf 122610379350219)) (lf 3277077)) (node (node (lf 100065692762246) (lf 954848888681562140) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372719) (lf 1130488177992351752) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272273) (lf 8191327221019652587528) (lf 15101272273) (lf 15101272273)) (lf 3424597)) (node (node (lf 15101075601) (lf 123152148201512) (lf 15101075601) (lf 15101075601)) (node (lf 14027382921) (lf 1130525562193559572) (lf 14027382921) (lf 14027382921)) (node (lf 16040943823) (lf 7453367393773962166294) (lf 16040943823) (lf 16040943823)) (lf 85770966892568))) (node (node (node (lf 1630343) (lf 1144034161180262490) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 12885884992) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1103503965637296166) (lf 1744981) (lf 1744981)) (lf 69826975227967)) (node (node (lf 14026940557) (lf 119852807929880) (lf 14026940557) (lf 14026940557)) (node (lf 20669939732) (lf 1053958869091172436) (lf 20669939732) (lf 20669939732)) (node (lf 794717) (lf 1130534361507938372) (lf 794717) (lf 794717)) (lf 3162407)) (node (node (lf 120407194837147) (lf 11543085096) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369022) (lf 1103492968507588616) (lf 21475369022) (lf 21475369022)) (node (lf 1603340847750348836) (lf 8781316788803793485836) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3375461)) (node (node (lf 11476967587) (lf 11543429164) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 1103490770423824406) (lf 6107553867) (lf 6107553867)) (node (lf 1007735) (lf 7674638258362913259556) (lf 1007735) (lf 1007735)) (lf 1105960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214951990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11074289796) (lf 94566053871660) (lf 11074289796) (lf 11074289796)) (node (lf 5436383245) (lf 1130514567479771162) (lf 5436383245) (lf 5436383245)) (node (lf 2056403) (lf 8191327243009885143088) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 94560953106456) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 1103489672657010736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 12013756563) (lf 8053899288) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 128650914381910) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424664121374) (lf 1103512765085892696) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522869)) (node (node (lf 12684861581) (lf 15033172008) (lf 12684861581) (lf 12684861581)) (node (lf 13356277955) (lf 1130500272888872972) (lf 13356277955) (lf 13356277955)) (node (lf 130307900137643) (lf 7305649324896429572116) (lf 130307900137643) (lf 130307900137643)) (lf 3359091))) (node (node (node (lf 1089541) (lf 1106020) (lf 1089541) (lf 1089541)) (node (lf 100067236438150) (lf 954863184614424630) (lf 100067236438150) (lf 100067236438150)) (node (lf 14027448519) (lf 1103489671851704356) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 647199) (lf 100061329932312) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8043735284817523802176) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 134703463465030) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 954848892909928580) (lf 8043600157037493141532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 1144037459111116896) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 828753600028393480) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)) (node (node (lf 10671579287) (lf 116556286296104) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 1103473178103300116) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941739) (lf 8191327227616722354196) (lf 1941739) (lf 1941739)) (lf 3441021))) (node (node (node (lf 13221601413) (lf 119852807929863) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 1053942375477182518) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1843409) (lf 138001058676774) (lf 1843409) (lf 1843409)) (lf 208915397443676)) (node (node (lf 1695919) (lf 105558888153112) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 1144030862041071700) (lf 12953460911) (lf 12953460911)) (node (lf 122610245001371) (lf 1103500668712976446) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 48929945346069) (lf 8634031075386093895708) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117023) (lf 1130494775062216712) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (lf 3178841)) (node (node (lf 1008911880251736208) (lf 6845923368) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14564335813) (lf 1130493676490096662) (lf 14564335813) (lf 14564335813)) (node (lf 140203773485263) (lf 8191327228716233981974) (lf 140203773485263) (lf 140203773485263)) (lf 9060401176))) (node (node (node (lf 22541666230281) (lf 123154362990688) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 123159530176596) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544200349672429731908) (lf 1130500274902138922) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 14093884496544902529086)) (node (node (lf 1712273) (lf 128649974693912) (lf 1712273) (lf 1712273)) (node (lf 34638307680295) (lf 119853479051350) (lf 34638307680295) (lf 34638307680295)) (node (lf 761885) (lf 1103500669249847366) (lf 761885) (lf 761885)) (lf 3309863)) (node (node (lf 981871590655615114) (lf 94564711235624) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389105) (lf 1103500665089097736) (lf 106115691389105) (lf 106115691389105)) (node (lf 65428391780423) (lf 828752500785184780) (lf 65428391780423) (lf 65428391780423)) (lf 3506533)) (node (node (lf 12013854883) (lf 128654404042796) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1103496267982045206) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007715) (lf 828755801064947750) (lf 1007715) (lf 1007715)) (lf 116553870016523))))) (node (node (node (node (node (lf 90117) (lf 128652189450280) (lf 90117) (lf 90117)) (node (lf 2751766563) (lf 954857687056285740) (lf 2751766563) (lf 2751766563)) (node (lf 1053962173398212746) (lf 1103512760656707606) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13651140118577370775602) (lf 909828290939273254) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9740061028098951421958) (lf 139646433280011) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 103915460010125) (lf 15033172054) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 1130511270018580522) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140203773386943)) (node (node (lf 5570207763) (lf 1053962166686400536) (lf 5570207763) (lf 5570207763)) (node (lf 65425170161687) (lf 123152013983830) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101304989) (lf 1103500669518282826) (lf 15101304989) (lf 15101304989)) (lf 3260715)) (node (node (lf 51129237069837) (lf 12214255656) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559217) (lf 1103463281961631756) (lf 12953559217) (lf 12953559217)) (node (lf 13208400242012121219110) (lf 936849886958714892) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083))) (node (node (node (lf 1597573) (lf 100064618659894) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 936856486981271620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6346382602072256233604) (lf 6711214104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 835684) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 1103496269726875696) (lf 66526426882133) (lf 66526426882133)) (lf 3449251)) (node (node (lf 1946361877) (lf 819740897712603164) (lf 1946361877) (lf 1946361877)) (node (lf 9076626847213796245654) (lf 1144034160576069722) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 7231754255613330292744) (lf 140202833862863) (lf 140202833862863)) (lf 3277119)) (node (node (lf 1302559) (lf 17046683688) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1130512367516958732) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498218) (lf 6494001592850987663380) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 15704342535) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1053942375477067830) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1103496268921569316) (lf 16040714443) (lf 16040714443)) (lf 25233924184)) (node (node (lf 1302673) (lf 12885426200) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 105559962075200) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398212635) (lf 138002669437008) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 47830836387863) (lf 119857237147676) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 1130480481410842632) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212121) (lf 972878683709308936) (lf 123710025212121) (lf 123710025212121)) (lf 3293515)) (node (node (lf 14966841503) (lf 8053768232) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 134702523645972) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438324303) (lf 8191147084731138834454) (lf 69826438324303) (lf 69826438324303)) (lf 3383707))) (node (node (node (lf 73735) (lf 9060679766) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 9371999931821271629878) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1130512369261789222) (lf 6107603027) (lf 6107603027)) (lf 2007261)) (node (node (lf 5435957261) (lf 981901273039798296) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 8634085149367948017748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956382669815962) (lf 1130512371275055172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195163)) (node (node (lf 50029725442067) (lf 981870487385358364) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287656606) (lf 138001058430984) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 128658095751330) (lf 7010429357724455305228) (lf 128658095751330) (lf 128658095751330)) (lf 3473755)) (node (node (lf 2885984291) (lf 128650914381864) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 1130500273559961622) (lf 1613961) (lf 1613961)) (node (lf 1958065) (lf 7305658340891777351716) (lf 1958065) (lf 1958065)) (lf 9060679704)))) (node (node (node (node (lf 286727) (lf 11543863340) (lf 286727) (lf 286727)) (node (lf 6778331173) (lf 94566053756972) (lf 6778331173) (lf 6778331173)) (node (lf 6241787979) (lf 1130496975293464602) (lf 6241787979) (lf 6241787979)) (node (lf 2007251) (lf 1071957877524906022) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 954848888546885656) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 983126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1130522265135022122) (lf 52232775721031) (lf 52232775721031)) (lf 1148555359906676926)) (node (node (lf 10134659219) (lf 1053965465221333016) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 6845923414) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1130534361910591562) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 10537361557) (lf 100062403674152) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 1103472078054785036) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 7674755338759085572108) (lf 59930564976683) (lf 59930564976683)) (lf 3162479))) (node (node (node (lf 1204363) (lf 12886007872) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 12214796342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1130496975964553252) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 936859785516154954) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907278172292) (lf 954857684640038936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 15704342630) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 1130525564072607792) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 5704425477) (lf 1008892084880736284) (lf 5704425477) (lf 5704425477)) (node (lf 12886417590) (lf 9371999951612480929882) (lf 12886417590) (lf 12886417590)) (node (lf 1144037465621479630) (lf 6124985639985762959368) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3440961)) (node (node (lf 4228112407) (lf 105559827677224) (lf 4228112407) (lf 4228112407)) (node (lf 6778691653) (lf 1103500665357533196) (lf 6778691653) (lf 6778691653)) (node (lf 1941613) (lf 972878684514615316) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 17046757502) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 981884781036519478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 1130525563267301412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007707)) (node (node (lf 1433739) (lf 15033171992) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 1053947873035321408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 50033349713947) (lf 138003608961118) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 84023517546408279781031942) (lf 10469965852) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719620923834398) (lf 675614719150833672) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321425) (lf 7674728314962298044424) (lf 15101321425) (lf 15101321425)) (lf 3293521)) (node (node (lf 12953297041) (lf 1053962166686400552) (lf 12953297041) (lf 12953297041)) (node (lf 13356277897) (lf 1130512368053829652) (lf 13356277897) (lf 13356277897)) (node (lf 13503584176538181550126) (lf 972878684648833046) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060024331))) (node (node (node (lf 1122439) (lf 119855827959898) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 12885721152) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (lf 1810621)) (node (node (lf 9731940489) (lf 1053958868151468056) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1053958868151599188) (lf 12282388627) (lf 12282388627)) (node (lf 761947) (lf 1103500669115629636) (lf 761947) (lf 761947)) (lf 3326235)) (node (node (lf 10404368998033204142090) (lf 85769960849436) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 1603340847750594596) (lf 7674512144379207122956) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3440993)) (node (node (lf 3422904355) (lf 819749696892747820) (lf 3422904355) (lf 3422904355)) (node (lf 1777801) (lf 1103486372377247766) (lf 1777801) (lf 1777801)) (node (lf 15906513073) (lf 7010528450110397169700) (lf 15906513073) (lf 15906513073)) (lf 954848891969896476)))) (node (node (node (node (lf 286739) (lf 12214255623) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1008900882584829996) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315480645) (lf 1130507970409906202) (lf 7315480645) (lf 7315480645)) (node (lf 2023635) (lf 1071957877793341482) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 85768618082328) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 14630568026) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 138001058758704) (lf 47834326425623) (lf 47834326425623)) (lf 3219847)) (node (node (lf 10403111059) (lf 128649974808600) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 128649974825046) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 1130534362313244752) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 86322065875085) (lf 14227767336) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 1103475376589717516) (lf 6644359235) (lf 6644359235)) (node (lf 109412288176133265261609034) (lf 6493992585651732906004) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309935))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8043735279319965663286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 138001058660388) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 8781541999571487998020) (lf 8523800663) (lf 8523800663))) (node (node (lf 253963) (lf 94566053412888) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 138001461477438) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 954848892909928580) (lf 100066027552796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1573049) (lf 123153356193888) (lf 1573049) (lf 1573049)) (node (lf 1144037465621381278) (lf 8191029983444245594120) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211591)) (node (node (lf 1302679) (lf 116554944118824) (lf 1302679) (lf 1302679)) (node (lf 116561454579844) (lf 1130488178797658132) (lf 116561454579844) (lf 116561454579844)) (node (lf 893029) (lf 7674728321559367811092) (lf 893029) (lf 893029)) (lf 3375485))) (node (node (node (lf 13221568645) (lf 116557293076564) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 1008906378935009334) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256791076880) (lf 1103478676869480486) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1007725)) (node (node (lf 1695879) (lf 983064) (lf 1695879) (lf 1695879)) (node (lf 11215908654132547092496) (lf 116555078352980) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122610379350171) (lf 1130512370872401982) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 100066162565254) (lf 8043735265026314502172) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691372703) (lf 1103472077786349576) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 8781650052977196253192) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490133)) (node (node (lf 105563720745104) (lf 1053965465221333032) (lf 105563720745104) (lf 105563720745104)) (node (lf 1777863) (lf 1130534358286712852) (lf 1777863) (lf 1777863)) (node (lf 16040943791) (lf 7674728322658879438870) (lf 16040943791) (lf 16040943791)) (lf 100064618266648))) (node (node (node (lf 1122313) (lf 1144034161448697946) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 139650862661696) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972369429) (lf 1130525563401519142) (lf 48933972369429) (lf 48933972369429)) (lf 69826975096895)) (node (node (lf 1187977) (lf 123151745466392) (lf 1187977) (lf 1187977)) (node (lf 169328146415636) (lf 9371999948313946046548) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321693) (lf 1130514570432561222) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 120407060603027) (lf 954857684640038952) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 1130514566271811592) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 7231799293808627335180) (lf 61029808365639) (lf 61029808365639)) (lf 3391845)) (node (node (lf 12013838499) (lf 119858310889516) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 1130512368188047382) (lf 6107521091) (lf 6107521091)) (node (lf 974947) (lf 891813892295540772) (lf 974947) (lf 974947)) (lf 327691)))) (node (node (node (node (lf 1106053) (lf 864791188308672523) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 1144008871808630828) (lf 94569074278532) (lf 94569074278532)) (node (lf 6241787917) (lf 1130517866014703642) (lf 6241787917) (lf 6241787917)) (node (lf 2056371) (lf 972881985465417790) (lf 2056371) (lf 2056371))) (node (node (lf 3020136461) (lf 327704) (lf 3020136461) (lf 3020136461)) (node (lf 7449485359) (lf 15033204832) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 1103490772168654896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443)) (node (node (lf 14161240211) (lf 139646433280024) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 139646433427542) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658223678075989245982) (lf 1130534362850115672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359031)) (node (node (lf 14832345229) (lf 819240) (lf 14832345229) (lf 14832345229)) (node (lf 13624713411) (lf 134702523580428) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962059) (lf 7453223277486374420500) (lf 131407411962059) (lf 131407411962059)) (lf 3391859))) (node (node (node (lf 872488965) (lf 819211) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 981884780365398070) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 1103490771363348516) (lf 14966989007) (lf 14966989007)) (lf 17114783927)) (node (node (lf 647215) (lf 981884780365135896) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 954868682172563520) (lf 16040583343) (lf 16040583343)) (node (lf 15034163412) (lf 138001998348358) (lf 15034163412) (lf 15034163412)) (lf 3244301)) (node (node (lf 116558702747780) (lf 8264961085922410414108) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565801250972) (lf 128650914381924) (lf 105565801250972) (lf 105565801250972)) (node (lf 12986944728738600517712) (lf 828759097586614280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 12819095707) (lf 1144030862041055272) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 1130494775867523092) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726061) (lf 828752501456273430) (lf 15906726061) (lf 15906726061)) (lf 3473789))) (node (node (node (lf 11074183301) (lf 119855827861590) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 100063612010550) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712273) (lf 1103486373450989606) (lf 1712273) (lf 1712273)) (lf 2056429)) (node (node (lf 7600842271574581133446) (lf 1008911876090232856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 8265123246295321624660) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 1130522266477199422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293463)) (node (node (lf 48929945346057) (lf 954848890963263516) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551833775) (lf 1130496974085505032) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806339) (lf 6124985642184786214924) (lf 6778806339) (lf 6778806339)) (lf 3277145)) (node (node (lf 123158188507280) (lf 128649974808616) (lf 123158188507280) (lf 123158188507280)) (node (lf 1712325) (lf 1103473178237517846) (lf 1712325) (lf 1712325)) (node (lf 140203773485231) (lf 8781650060673777647638) (lf 140203773485231) (lf 140203773485231)) (lf 119852807421959))) (node (node (node (lf 79790579942186610048679940) (lf 1144037459715145824) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125901) (lf 14227898452) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544200349672429731860) (lf 134702523826218) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 8053768216) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 119853613269078) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305051) (lf 1103503967784779846) (lf 15101305051) (lf 15101305051)) (lf 3326247)) (node (node (lf 981870491076804746) (lf 94564845453352) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575609) (lf 1103503963624030216) (lf 12953575609) (lf 12953575609)) (node (lf 65428391780391) (lf 828753600296828940) (lf 65428391780391) (lf 65428391780391)) (lf 3539301)) (node (node (lf 15235080355) (lf 11543707692) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1130517865746268182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 828759099599880230) (lf 1007667) (lf 1007667)) (lf 9060401192))))) (node (node (node (node (node (lf 155653) (lf 9060679720) (lf 155653) (lf 155653)) (node (lf 6778298403) (lf 1008900880974135340) (lf 6778298403) (lf 6778298403)) (node (lf 1053962173196812426) (lf 1130534358420930582) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023669) (lf 936849888703545382) (lf 2023669) (lf 2023669))) (node (node (lf 79174032212100) (lf 139647037456504) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 819286) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 1130512369530224682) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678942)) (node (node (lf 1812127763) (lf 119854821228568) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 1053965465221333078) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 1130522267282505802) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 1279072873654468628) (lf 954863182198259752) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953526449) (lf 1130484879725854732) (lf 12953526449) (lf 12953526449)) (node (lf 13208400238163494748198) (lf 1071957875780075532) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391851))) (node (node (node (lf 1204359) (lf 1053942377423388726) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 12214632502) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465223) (lf 1103473179177041956) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 936857586492899398) (lf 2007253) (lf 2007253))) (node (node (lf 702640716170477700) (lf 8053391384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 15704342628) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 1130517867491098672) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 1677893637) (lf 10469310492) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 1053962166686498906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 7453115184498247565320) (lf 140202833862815) (lf 140202833862815)) (lf 3309887)) (node (node (lf 2080595991) (lf 954868679756480552) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1103492968776024076) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234301610) (lf 828753600833699860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 15704612970) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 100063611895862) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1130517866685792292) (lf 14966972615) (lf 14966972615)) (lf 2056315)) (node (node (lf 1433745) (lf 14227767320) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 105561170034752) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232909905995) (lf 134704671424600) (lf 52232909905995) (lf 52232909905995)) (lf 3244303)) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956079) (lf 1103463281693196296) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321437) (lf 999900281473581064) (lf 15101321437) (lf 15101321437)) (lf 3342667)) (node (node (lf 12953313437) (lf 139646433148968) (lf 12953313437) (lf 12953313437)) (node (lf 14027382981) (lf 138001058529300) (lf 14027382981) (lf 14027382981)) (node (lf 69826438291535) (lf 855785094336987158) (lf 69826438291535) (lf 69826438291535)) (lf 3408255))) (node (node (node (lf 188423) (lf 9329115222) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 116561118134336) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 1103492970520854566) (lf 6107619411) (lf 6107619411)) (lf 2007229)) (node (node (lf 3288473609) (lf 1008922871206674456) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1008922872817385556) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 1103492972534120516) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 50029859659795) (lf 981870488727535644) (lf 50029859659795) (lf 50029859659795)) (node (lf 1144019871287591070) (lf 1103486371437723656) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 55531981545509) (lf 7231790286609372577804) (lf 55531981545509) (lf 55531981545509)) (lf 3277151)) (node (node (lf 2886000675) (lf 1144042956669141032) (lf 2886000675) (lf 2886000675)) (node (lf 1777873) (lf 134702523662358) (lf 1777873) (lf 1777873)) (node (lf 16040730801) (lf 7453232293481722200100) (lf 16040730801) (lf 16040730801)) (lf 139647037456408)))) (node (node (node (node (lf 155659) (lf 94567060504620) (lf 155659) (lf 155659)) (node (lf 6778363941) (lf 981879283612598316) (lf 6778363941) (lf 6778363941)) (node (lf 7315529803) (lf 1130500273828397082) (lf 7315529803) (lf 7315529803)) (node (lf 2007219) (lf 7305793449980110340134) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 85767678558232) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 17046683734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 1130525563669954602) (lf 52232775720983) (lf 52232775720983)) (lf 3162371)) (node (node (lf 10403094675) (lf 123153356161048) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 128649974808662) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 1103500669920936016) (lf 53332690001999) (lf 53332690001999)) (lf 3244337)) (node (node (lf 10537361549) (lf 1053942375476805672) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 738667312957390860) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 828744804740546580) (lf 61030076801067) (lf 61030076801067)) (lf 3244399))) (node (node (node (lf 1335435) (lf 14228185172) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1103478676735262756) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 999917876880851032) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 94563771711512) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 983142) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 1103512762401538096) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 83418980732527781374738436) (lf 1053928081825529884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 1144034160576233562) (lf 12886417590) (lf 12886417590)) (node (lf 1008928926708908190) (lf 6493920521460625080328) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 6375596055) (lf 1053947873035026472) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 1130525561656688652) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315742821) (lf 999900282278887444) (lf 7315742821) (lf 7315742821)) (lf 3539321))) (node (node (node (lf 9463472261) (lf 17046790270) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783114616842) (lf 981884781170737206) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1712209) (lf 1130534359360454692) (lf 1712209) (lf 1712209)) (lf 2089211)) (node (node (lf 1695883) (lf 819224) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 981901273039814740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608357357961290) (lf 134706147819630) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178773)) (node (node (lf 819742003734659206) (lf 139648446742556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251527134608588390430) (lf 1130485978969063432) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305049) (lf 8191246156226359771144) (lf 15101305049) (lf 15101305049)) (lf 3342673)) (node (node (lf 15100780689) (lf 1144034160575987752) (lf 15100780689) (lf 15100780689)) (node (lf 14564335815) (lf 1130514567077117972) (lf 14564335815) (lf 14564335815)) (node (lf 110621361574202983892762670) (lf 999900282413105174) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 116557292929035))) (node (node (node (lf 1237127) (lf 1053962168901124186) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 12885737536) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103500667102363686) (lf 14698569923) (lf 14698569923)) (lf 1126034063100707004)) (node (node (lf 1187981) (lf 116556286296088) (lf 1187981) (lf 1187981)) (node (lf 3422855189) (lf 116556286427220) (lf 3422855189) (lf 3422855189)) (node (lf 6241869853) (lf 1130525565414785092) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 10404368998033136959498) (lf 1144000075715608604) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028272) (lf 1103490769484300296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 7969660049559096819724) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490145)) (node (node (lf 6644129827) (lf 8633895976193365557292) (lf 6644129827) (lf 6644129827)) (node (lf 972891882010476680) (lf 1130507970141470742) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1712305) (lf 828759099465662500) (lf 1712305) (lf 1712305)) (lf 85770967367708)))) (node (node (node (node (lf 548883) (lf 12214919222) (lf 548883) (lf 548883)) (node (lf 11544076450) (lf 94564845912108) (lf 11544076450) (lf 11544076450)) (node (lf 5033730061) (lf 1130511268944838682) (lf 5033730061) (lf 5033730061)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 1053928081825431576) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907527) (lf 1103486374122078256) (lf 65427317907527) (lf 65427317907527)) (lf 3227907)) (node (node (lf 12013723795) (lf 8053882904) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8053899350) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 1103503968992739416) (lf 69825364451407) (lf 69825364451407)) (lf 3424565)) (node (node (lf 10537312397) (lf 704552) (lf 10537312397) (lf 10537312397)) (node (lf 5570650179) (lf 1130496974353940492) (lf 5570650179) (lf 5570650179)) (node (lf 109412288176133265261609002) (lf 828752501322055700) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342703))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 954863183272247350) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449862223) (lf 1103486373316771876) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 8191291226307494019142) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 12214255640) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 17046683768) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210438565912) (lf 134703329247300) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326217)) (node (node (lf 116558702747794) (lf 7822239228152575868956) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559213) (lf 1144037459110953056) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 828752500516749320) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227975)) (node (node (lf 1564831) (lf 116555078336552) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 1103472078591655956) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 8191246162823429537812) (lf 7315693613) (lf 7315693613)) (lf 3391869))) (node (node (node (lf 10000375941) (lf 1053958868151468043) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 8634085132875273601078) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712335) (lf 1130500274633703462) (lf 1712335) (lf 1712335)) (lf 1007709)) (node (node (lf 1433759) (lf 17046683672) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1053958868151484500) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 1130514569895690302) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 819742003734659206) (lf 8265096193911231774748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 1130493675550572552) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 123155906789520) (lf 123153356161064) (lf 123155906789520) (lf 123155906789520)) (node (lf 14564253833) (lf 1130488178931875862) (lf 14564253833) (lf 14564253833)) (node (lf 17114718415) (lf 8191246163922941165590) (lf 17114718415) (lf 17114718415)) (lf 1105944))) (node (node (node (lf 22541129293829) (lf 123154362826848) (lf 22541129293829) (lf 22541129293829)) (node (lf 103915460059301) (lf 14227783764) (lf 103915460059301) (lf 103915460059301)) (node (lf 51133264076821) (lf 1130534359494672422) (lf 51133264076821) (lf 51133264076821)) (lf 69826438225983)) (node (node (lf 11879456905) (lf 6711590936) (lf 11879456905) (lf 11879456905)) (node (lf 20669825044) (lf 1144030862041350228) (lf 20669825044) (lf 20669825044)) (node (lf 761941) (lf 1103496271203270726) (lf 761941) (lf 761941)) (lf 3227943)) (node (node (lf 711654513434574986) (lf 981879282806915112) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 21475369008) (lf 1103496267042521096) (lf 21475369008) (lf 21475369008)) (node (lf 61029808365607) (lf 7453160222693544607756) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)) (node (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 7181393995) (lf 1103492969447112726) (lf 7181393995) (lf 7181393995)) (node (lf 974931) (lf 1071957877390688292) (lf 974931) (lf 974931)) (lf 1138728)))) (node (node (node (node (lf 1138821) (lf 954863185621057590) (lf 1138821) (lf 1138821)) (node (lf 11544076420) (lf 1053936878858616876) (lf 11544076420) (lf 11544076420)) (node (lf 7315529741) (lf 1103500666297057306) (lf 7315529741) (lf 7315529741)) (node (lf 1859795) (lf 999903583229689918) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 116553870016536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 15033221216) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 1130512369932877872) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 128650914381848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1008926170010091610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 1103512765488545886) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 103914386137229) (lf 835624) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 138001058463756) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 7674584206371291693076) (lf 131407411962027) (lf 131407411962027)) (lf 3506547))) (node (node (node (lf 1409359877) (lf 1106022) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 1008906378532274230) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 1130512369127571492) (lf 16040730831) (lf 16040730831)) (lf 206716307161176)) (node (node (lf 81605370723245044590002182) (lf 100062269456408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 981890277923536960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 134703731900490) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 1237015) (lf 8633895967397272535068) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1144042956669141092) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 855785093397463048) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162443)) (node (node (lf 14966579355) (lf 123151745466408) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 1130496974890811412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941677) (lf 828753600967917590) (lf 1941677) (lf 1941677)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 9060515926) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 1144014369366769718) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101206673) (lf 1130507971215212582) (lf 15101206673) (lf 15101206673)) (lf 2056413)) (node (node (lf 1187857) (lf 105559827677208) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 981901273710936148) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 1130525565012131902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326231)) (node (node (lf 48929945329673) (lf 85768618557468) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551833759) (lf 1103478674856214536) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 123158188490896) (lf 8053882920) (lf 123158188490896) (lf 123158188490896)) (node (lf 14027366537) (lf 1130494776001740822) (lf 14027366537) (lf 14027366537)) (node (lf 1144045712696787118) (lf 828753601236353050) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 119855827861528))) (node (node (node (lf 9739988966106397196292) (lf 9060679780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511141) (lf 128657088397396) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200348022960848916) (lf 138001058709546) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310388959)) (node (node (lf 1204243) (lf 139646433148952) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1053962166686400598) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 1130525565549002822) (lf 14832853205) (lf 14832853205)) (lf 3162411)) (node (node (lf 981871590588432522) (lf 1053936877918584872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575601) (lf 1130525561388253192) (lf 12953575601) (lf 12953575601)) (node (lf 61029808136231) (lf 882806691430170636) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 12013887651) (lf 139649520484396) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 1103500666028621846) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091)) (lf 119855827861544))))) (node (node (node (node (node (lf 286725) (lf 9329115176) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 94564711579692) (lf 3020234789) (lf 3020234789)) (node (lf 8634058124478159274122) (lf 1130493676758532122) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 972878685722574886) (lf 2056437) (lf 2056437))) (node (node (lf 1138699) (lf 819740897712504856) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 835670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 1130514568553513002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443678910)) (node (node (lf 3422773267) (lf 1144034160575987736) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578662) (lf 123153356161110) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 1279072873654468620) (lf 1008906378532012072) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 869299194305118384) (lf 1130485979237498892) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 7305793435686459179020) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 1335431) (lf 100064618807350) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12214648886) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 1130494776941264932) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 999907981276201030) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 139646432772120) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 983140) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 1103500667773452336) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 5704458261) (lf 954848888546983964) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 1144034160576086106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612367) (lf 7674476113383164837896) (lf 140202699612367) (lf 140202699612367)) (lf 3350935)) (node (node (lf 4228112411) (lf 105558888153128) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1130514566540247052) (lf 1613893) (lf 1613893)) (node (lf 9224435015574619766954) (lf 891813891221798932) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 1106040) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 1144014369366655030) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714439) (lf 1103500666968145956) (lf 16040714439) (lf 16040714439)) (lf 1040507)) (node (node (lf 1695889) (lf 704536) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 8634058116775067467840) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909905947) (lf 138003206307928) (lf 52232909905947) (lf 52232909905947)) (lf 3260687)) (node (node (lf 84022336846697872777953286) (lf 10469802012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 1130484879457419272) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179345) (lf 7305793433487435923464) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 15100797085) (lf 1008926169741606952) (lf 15100797085) (lf 15100797085)) (node (lf 14564253893) (lf 1130507970007253012) (lf 14564253893) (lf 14564253893)) (node (lf 13503516619794991923246) (lf 891813891356016662) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441023))) (node (node (node (lf 319495) (lf 139647037456470) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 12885606464) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 1130514568285077542) (lf 5839151123) (lf 5839151123)) (lf 1941725)) (node (node (lf 5435957257) (lf 116554944118808) (lf 5435957257) (lf 5435957257)) (node (lf 450611) (lf 9371954912317672259668) (lf 450611) (lf 450611)) (node (lf 6510321755) (lf 1130514570298343492) (lf 6510321755) (lf 6510321755)) (lf 3277083)) (node (node (lf 10404098780955983101962) (lf 1008892085149630492) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9371810785588483047582) (lf 1130507969201946632) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 59930162274341) (lf 7305577262904345001996) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 3422871587) (lf 100067101294636) (lf 3422871587) (lf 3422871587)) (node (lf 14564335753) (lf 101165137092630) (lf 14564335753) (lf 14564335753)) (node (lf 1941713) (lf 8191102056431446442020) (lf 1941713) (lf 1941713)) (lf 819740903148535836)))) (node (node (node (node (lf 286731) (lf 94567328940076) (lf 286731) (lf 286731)) (node (lf 6778298373) (lf 8634058105779951190060) (lf 6778298373) (lf 6778298373)) (node (lf 5436432397) (lf 134702523695130) (lf 5436432397) (lf 5436432397)) (node (lf 2056439) (lf 8191246172719034187814) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 981870486713761816) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 123159932829786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 1130534359763107882) (lf 48934106488855) (lf 48934106488855)) (lf 3187075)) (node (node (lf 12013707411) (lf 1144037459110920216) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8053882966) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 1103503968455868496) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 12684861595) (lf 100063611633704) (lf 12684861595) (lf 12684861595)) (node (lf 5570601027) (lf 1130493675819008012) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 8191029990041315360788) (lf 61030076604459) (lf 61030076604459)) (lf 3260783))) (node (node (node (lf 1597579) (lf 1106006) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 8633941017687197483062) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 1130500274499485732) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 1071978769453793374) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 1008900880973791256) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 17046683750) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 1130534360165761072) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 117108525670533) (lf 85769960357916) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515702) (lf 123152148234336) (lf 1515702) (lf 1515702)) (node (lf 1144037465621479582) (lf 828743704423596040) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3547567)) (node (node (lf 6375858207) (lf 116554004594728) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 1130534357749841932) (lf 14295802051) (lf 14295802051)) (node (lf 893035) (lf 1071957876316946452) (lf 893035) (lf 893035)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 116557292945492) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 9371927874227233570870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 1103475378334548006) (lf 6510223439) (lf 6510223439)) (lf 2056427)) (node (node (lf 1302663) (lf 835608) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1008922871206690900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584816600607743361050) (lf 138004682702958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195157)) (node (node (lf 86871553228934) (lf 864776897073512476) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719070564040734) (lf 1103466580228128776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305041) (lf 7674755336560062316552) (lf 15101305041) (lf 15101305041)) (lf 3391829)) (node (node (lf 15101075613) (lf 123152013983784) (lf 15101075613) (lf 15101075613)) (node (lf 1712327) (lf 1130517865612050452) (lf 1712327) (lf 1712327)) (node (lf 17114718443) (lf 1071957876451164182) (lf 17114718443) (lf 17114718443)) (lf 9060679691))) (node (node (node (lf 1368199) (lf 1144034160575987719) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 128655746220096) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 1130522264866586662) (lf 14698569875) (lf 14698569875)) (lf 2089087)) (node (node (lf 11879456909) (lf 1144030862041055256) (lf 11879456909) (lf 11879456909)) (node (lf 20669939748) (lf 116556286443604) (lf 20669939748) (lf 20669939748)) (node (lf 6510321749) (lf 1103512763743715396) (lf 6510321749) (lf 6510321749)) (lf 3195173)) (node (node (lf 87421711769747) (lf 1053928082765594652) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 1130512367248523272) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568224772871192612) (lf 8191020978444014092300) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3514795)) (node (node (lf 11208532131) (lf 819749698234925100) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (node (lf 130857723101360) (lf 7010555471708161441828) (lf 130857723101360) (lf 130857723101360)) (lf 100059182333963)))) (node (node (node (node (lf 548899) (lf 12214255627) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 1053936877919043628) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315529797) (lf 1130512368456482842) (lf 7315529797) (lf 7315529797)) (node (lf 2056419) (lf 1071957878195994672) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 85769960259608) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 14630715482) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1130507971886301232) (lf 52232641372183) (lf 52232641372183)) (lf 3252619)) (node (node (lf 14161207443) (lf 139646433263640) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 139646433280086) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1130525566756962392) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473717)) (node (node (lf 12684861589) (lf 14630469672) (lf 12684861589) (lf 12684861589)) (node (lf 6644392003) (lf 1103478675124649996) (lf 6644392003) (lf 6644392003)) (node (lf 109412288167125515646877738) (lf 7231862348601457147924) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 819207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 8634031089679745056822) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448523) (lf 1130507971080994852) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 8191327255104513048646) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 954863182198259736) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 954868679890862144) (lf 12819226791) (lf 12819226791)) (node (lf 12691900403601495457816) (lf 138001864130628) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3178765)) (node (node (lf 116558232961156) (lf 819740899860201500) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559197) (lf 9371999954911015813216) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 8191093033839028895752) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 1826975) (lf 1053958868151468072) (lf 1826975) (lf 1826975)) (node (lf 56630687883331) (lf 1130493676355878932) (lf 56630687883331) (lf 56630687883331)) (node (lf 892973) (lf 7674755343157132083220) (lf 892973) (lf 892973)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 1144030862645379156) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 100062404050998) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206735) (lf 134702523793446) (lf 15101206735) (lf 15101206735)) (lf 893021)) (node (node (lf 1695903) (lf 954868679756480536) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 116556286312532) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 1130517868430622782) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 13745439023113) (lf 954848889621086236) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117039) (lf 1103473177297993736) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 123158188507292) (lf 1144037459110920232) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630345) (lf 1103472078725873686) (lf 1630345) (lf 1630345)) (node (lf 17114718383) (lf 7674755344256643710998) (lf 17114718383) (lf 17114718383)) (lf 116557292929048))) (node (node (node (lf 22541666164741) (lf 123154362843232) (lf 22541666164741) (lf 22541666164741)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1103478677137915946) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544902529118)) (node (node (lf 1450129) (lf 6845808664) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 1008926169741606998) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 1130517868967493702) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 1008900880973791272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575613) (lf 1130517864806744072) (lf 12953575613) (lf 12953575613)) (node (lf 56631493189671) (lf 7674521151578461880332) (lf 56631493189671) (lf 56631493189671)) (lf 3457381)) (node (node (lf 11476983971) (lf 11543543852) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 8191246171619522560036) (lf 974899) (lf 974899)) (lf 116557292929064)))) (node (node (node (node (lf 1204357) (lf 100064618528822) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 105565330604086) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315431437) (lf 1130522264061280282) (lf 7315431437) (lf 7315431437)) (node (lf 1859763) (lf 891820490707484740) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 119852807553048) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 15033368672) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1103492971191943216) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 1220629) (lf 139646433427480) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1008926171352268890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 1130534363252768862) (lf 140202833862875) (lf 140202833862875)) (lf 3211583)) (node (node (lf 121506572181645) (lf 15704342568) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 1130507969470382092) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 7969732111551181389844) (lf 131407411765419) (lf 131407411765419)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 835595) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 100062269718582) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 1103492970386636836) (lf 13893198023) (lf 13893198023)) (lf 25233924214)) (node (node (lf 1187979) (lf 1053942375476805656) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1008911876090413120) (lf 1450033) (lf 1450033)) (node (lf 52233044189259) (lf 138002266783818) (lf 52233044189259) (lf 52233044189259)) (lf 3326221)) (node (node (lf 47830433718291) (lf 819740902141902876) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738356211759) (lf 128650914381926) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457348688) (lf 891813890416492552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195211)) (node (node (lf 12819095703) (lf 6711590952) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 1103478675661520916) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 9060532310) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1053942375477198902) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1103489671985922086) (lf 1728595) (lf 1728595)) (lf 2056381)) (node (node (lf 1140957193) (lf 105561169854488) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 981901275053113428) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029609626) (lf 1130534361105285182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073)) (node (node (lf 1261056275853246472) (lf 1053928081825906716) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864796144030826654) (lf 1130500272620437512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819)) (lf 3391835)) (node (node (lf 1335331) (lf 139646433263656) (lf 1335331) (lf 1335331)) (node (lf 1777861) (lf 1130496975025029142) (lf 1777861) (lf 1777861)) (node (lf 1958125) (lf 8191327230915257237530) (lf 1958125) (lf 1958125)) (lf 9060515864))) (node (node (node (lf 9740061023700435124228) (lf 9060679782) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 14228062292) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200349672429617172) (lf 1130507971483648042) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 140204310388927)) (node (node (lf 1543675923) (lf 1008926169741606936) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 119854821228630) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 1130534361642156102) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 1286173) (lf 94566053412904) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 1103512759717183496) (lf 106115557171377) (lf 106115557171377)) (node (lf 65427854647335) (lf 891813890684928012) (lf 65427854647335) (lf 65427854647335)) (lf 3408231)) (node (node (lf 15235113123) (lf 954857684774584364) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 1103503964563554326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059)) (lf 123154362794024))))))
set_option maxRecDepth 524288 in
private def p35691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193429a4f598e3a0acc7abc03104b93d56033864f04563b2c0ef8c791ea70acc12e4f518ca2193c21784331e9f32847428c9c9e87163c1c884c907f53b1e0498ec68017023413180e100153c5e7428cfc90233c5c7818edb1e86204463e4f4b8ca219342148435191239546464f4981fa041476e8c0a973b305c7428c1890233d247588f171e863c0c15b864d036a0d941b4831910222e7278ac07b000a051a408cbe904c60a84046806f1e2a069403280e104c60dac150808d10223d2c06d8f4d88420b3a7a5c65b01f217ba408c64f012e20442c78cbe9e2b0dac0378c110e3a3bbc00f803102fe072c0428213186603840228f15013a0b2c35c870b8f621c2a7a4cf4319253d1e04b8f45886e036a7a1c2b71dd13ce679c80bc9e831e7c36b4f3f80de021279ec6d71e771e7c3624f398d8e3cde73b81469e2f0adc78b8f3583de3cce0378234859f02f436482cf0e1f1a743874f319caa17ba797cf2d184206b45ea4f2d834a06a46004f2b80120ef2005c29b0ca2193c1658ec50e12002c03280690d1e2f7c5f986fd1d0a092c794c58f17ed3c9e045808d18153c6607480e516ed3c5e15b80911e1e01bc758865f0cb6193414481b506ca0da41b5830f063203b406d8f111e2e3c6463e8be91926304415081a50116108404880651d8a03947918b629e4b302c0d28bde9e33324c78c8c329d7f02440ca8ebe9e33098463e46d38f5e1b4a78bc64d056e0da41878f19009a3c5a791c04d014d3c8603d80bd1d833b043554f1f892e052a78ec2b700de0c3c1194f1b8f221b9a78cc2b700de19341b4830f01da021478bcc331e2b324c1218b629e2708344ed499d8c9a268c2e0899c92f7193c326897d130217044bd4f0f8c9e07dc12e4f098c9a0de418783609d9b0bdc1b58f0c9d633ac47798cae9d633ac4766865f0cb60afc14482b31dd2333a780c29700ce193405e8ec50d8a0dac34b83610dea0bdc1154eb1836a3ac2770c09101493ace77086f09d633acc17b8f091d9a09fc6578f0f170203940318277191e0a54780864d1d620d940e982b7032a31d45e982411d9600f4378868f0d5601ec667815706223012788c18d1ddd3c3e78480571ccd3c361658e8104553c2e3d786f09e133b34783cef31e053c163d886e29e07197c32d864f051a0a4404a82b31df93c06766865f0cb6193c32680bf018603141b282db01da0a3477fc2911dfb07c412e4efb888214d277cc7af0e613bde3718ef58f621b0a779c1b50c9a0ab4778c37d06c93b367668cce9ddf1944776c09302f13ae630d860f00da01bc1918eb89d9b3b347744eeb81860b8a774c64d036a0dec1b24ee581d6021276ec1bb0e393b363268ecd018a032c76d8c8f1dba0ab46578261189a098c5d7805701460adc63a80d505ee0c446028057042600c438e81951dc93b9e36c87910ded3b966118105034a019c5e98e671702055c01e824101ca3b8e0a3807b0da63b863d786aa9dbf1ec43674edd9dbe333c1bc8caf036a25c43268215189a08f463a8edd061e0da276fc1b50c9a0d9476ec971056e0ab463a8caf047a08546264edb8c9e3b4604a8ed09cdf025c7374ed98d3a1be276bc04d01093b563db87849da71be405e869d0d913b1e3288ec69da30acc12c421d9caa347a10ac21500420872767c64d06223b361bd83609d9707941154ec98a6a347a763c11302f93b161658ec3817a1c24760c7af0d813afe02a80a29d7b19443278431085a3aee67f8e851a153ae632680cf01a20da275bcc4d1d6b07bc1194eb38c9a0d84758c37b199d3916722863c9d5f008c01a82128d531f0435487b38f661962756c0f301091c7632886a7812605f233cc4450a690d8e314867886c30d8c06a836083f71a9c38e41f983f207ec31146a588f61d4c32086a50f553aae279853c8e2b18a438a4ea985e23a9e3d187138f6e1c4a3b5c7a30c811a8e3b586a30f4a18f2752c7a50d461cac1b74ea3857e0dba750c44d0bdd3a7e278853c8c6b18d433d471b8f861c6a74ec5b90cd91c56323867a83eb0bc432c81f50e291d463d387508dbf1a9436f475d8f861d7274dc0f705c51d5e3e187569d33158c3114e978f4e1c5274ac2e105b2036a2b1c0310066158a749c3370cd93a4615982549d1f18f429d8e8d8f4a1e9c3b5427583e209d412a4e8b888a39aa744c06b1d0f03d40424e5b8742396a742c097087e0e842034e83826200c410c4e818de21ebc3844e7f8c9a39f619a866c9cf7031c06b81d4800300240028001084a123c1dd81491cf31cdc73bc7910db139d606680d3006d39ce2b88e718cb21dd40fac7a70f7107ce0f981f50c4539be22084069cdb03cc0d981d29b73112406d4db5887639aa6c7cdb91b1e123c6da4e6b836e14b2734c0f303660752733c0f31ccb01ac0424e63897a193472a8e5683bb042c09941d783ba030c0eb4e6181aa076272fc64d0c9e2aca72ec7310f5e1d1a72dc097087e0ffa72cc54f0cd9395e5b984c916f939460db81d50a8a19b2297c09707363942295c52f01ae14aa72ac1b71ca7152c21d85309ca310dc1ff4e4f89d6192c1fa85af099a19643ae8e4d8f861eca725c2b504b1392631f856b1c8f1e8c3b9c7b70ee519e631f86791c8b1e84721c7c30f81390631684ab0c8138fe31786409c7b17dc1774e3b83ee0ac411d4e3989ce192c28484650999) (ReplayFast.packedGroup 6 0x47c32f865d0c0e193c30c805f00ae121c0d08895912a048c0938958912b23ac0948894a02f14dc29550158e0a0064809c7670d35404660086751809403e1558232a01b18fc805c6590f461edc3da5009817a3b06760807ca00f024c086818b02f540165a8900380d6013c756500180da042c0a84ffb9ff60cbc7f746a588c612c427486a49fff0aac75a4ffd9d1a14f27fdc64f145223440a28a889ff318a431f4ff7836a3bcc76e8f110062007c7818212810f021c62a475f8f6e1d7a7fac64f133d1a8e351853c8f4b1e9c3d24ff38d9202f27f8cc131d8e2fb27f7cbe91fdb3b1c608474f8f6e1d3a7f5c25d18fd3f8e3278fe31cbd3fa63278a6e9fcf3024609861b0c1e193c5ea832705fe28a27f2c37918213f8e1a18a289fc33b2c1a182d08cf718cc287867a9fbb024c3278fdc9fbf06ec1b44fdd84b6096401880d50e393b1e0dc8ec69fb3024c3288fd89fb7024c328803b007a2e7c5e38fd9821a064c0bd4fd781da3afa7dfc7c30f821c52367c6cf0f621ab2349c69312e13ae6605858f18311a4e15f8eb910221a4c62c824116c60afc32d83e90bdd3ae634982bb1d7225c462c823d048230cc5b180511f7d395e72b8b509d730aec32681b506d21a4c75c8edb0c9e0c642ee8235084210f422480311dba3c9c797864d06d20c641b2836b17d2019463e8cc3052a03a41674f49887a036a78fc295052e3142385c065191a32147a481ad1e3d1a4e15f86930e16021a7ddc431085a3eea7eac64d037e0c441b44fd18486309a7e1c10d1db93efe035864d0c9e02147a6c0c70bb925ee326864f1e9a1772349c6930e170aec77446938d26068c385806b12f61c747cfc01f1d593cde2038f25886e17ba4bdc1a31cce3ddc1bd80f303a51c2e32789f90d2602cc0568eb11db63b3c77480cb01b225ec7928b5b04821c2a4bdc58f1e6e09044bd4f37834619443278b4d16e606942038b5100661c72349c2bf0d251bde79b80670d8e1bdc05e85c504613e5e1258f01817a3bd437f46fd8f5e1bf2615cc2b1f2e2e52507c65b1d411a5e328864f190e3a14642468f80ce0a6c05e86c50d2e1bd4360868f0e12283a349c0870d263ac2731c0950566193c12c825d04be077c7804a0f8c9a3efc76546939f863ee414d86510c9e19340da8ee906f6031406580d905660d840e982f702fe3f445078f031e22100c3498f9f01ca3c645ad8b511cc6163c56382c913953e7e7938f9e8d273c9c60c8bf716e6041407286929fa319443268429085e10d47af8d011caa341a507c64d06f60d8417b8ee9056603640658067053619443278a0f07de3a142038fad00663b7479380bd0d8a1a5c37a8fd104822d6c7ca8fd383ca15f41184fd180ce3b2c117857d1909283e326837b06c20bdc77482b300ce0a6c5078b73190e0394120808d1f9f02f47e3cf3b1d953e6e3cf86f4941f05fc326837b06c20bdc77482b301b206d47dc80670536023c7e78f111f36163c5078f9f9f8e09045a68b51020a1a4a507c6510c9e039478c8b511cc6272c1628a0e8d27019c328864d017a3f1c36182410d262d4429a86e31cae05a27cdcbdf1e923e6c7cf4fcf811e05fc0da806705363f2405e86c30d8a1a4c34b86ff0dae1bd47e78bdf1e923e7c0c58fcc9f9f023c033829b03ca3b2c2c782410496098c5a14fcd97be2ef45ad8fcb82ae051a7e4c0e501c22d0a7e3cf2700ce02f436286970dea3b2c5ef8f491f3e321a7e2c23d04822d52615c26904c630aa7e1c06b036a0dec07981d3010a3ddc00f871c9f7306fc1888faa9f6b1e7c3574fab80da054a7cac6510c9e2dcc7428b6e9eb3019c1208f94810f3b3c40880871f6a196c328864d17ba3ee47d540878c9e021c045808d181231440dd8f589f6b03740728b5900d63ed27d5c81117ba3eac7588fbd0536196c328864d036a3ba41bd80c501b20d8417b8fb70a6a076c639848d18de15442f74fc18b1e319a7dfc2f706c20dac1684fbd8ca2193c21784331f77319c7428c629f7306b47988c729f6f019405e8f3d02953ed607280e116b23b5c5c84fab81fa04147d54fb38ca2193424b853518e53ec607480bc9f5f03e42a881da9f5b03940708f191ec22d0a7d5cedd18113ea606b83689f4f19443278fa5812e100a7d1c2ef1f433a9c31f4f9f811e19443268f25181602f436186930dc605a42648f9d8a6a32327cdcedb01ba03940708b5b172a01347ccc091014d1c2e76d81bb0e3a04345de8eef02fe0a6c7888b950086027435c870b05993e5e1308b8e9f2b00f403d4f938c9a186c30781b51dd20c8c1b44f9198ce15f46794f8f8f621ae2761cec305993e3617b8eca9f1719443278c09183215f47428c169c9b180c32c8e4d0f313e2637e824e8d531aa433d4f8799ee3dfc6884f8580ae028a7c1c7b10dfd3cee79d86f49f03019c7b14f7f888a3d6a7bec059014d3dee070826905993de6048804d01453dde32f865d009a013c0d04f7580761a7403f822d0d56005c347873107793d8621b8f609e5710bc2198cf28d431cec05e86a10d951a7637886f90d1e1a7435587391e553dce34b8f718d8a02f27b7c0bd0d821b1434786970d561cd4795cf2b00fd3db63cf87349ed709dc12c4f698df21d9c39c4f6780ce01a46314f659d9e332a7b1c1e504593d860488f5f8ca2193c2014f5d8722125c1e04f5b8ca2)) (q (ReplayFast.packedGroup 6 0xcf417f832720ae41fc0db8983210b022c15181a3018603540318241047e32ac62582e3203240a42f1825f0bda32345d68d1f1a22079406f84291e020922841c1e504be0922840c53708a541fe0db8c20a0af0bfc510d0570c9a28b42898a209f7704f40d880d50ca2186c307864d0c9e30247c981b7064e31746398fbb20f213246338e8518c6125c5108343151941e6328864d20ae0d0c54c4fbb836e31cc7dd80d5027a3e4c62e81b11812022c0d180d70192018c328864f20f2314412e8259006a097c2038c67099241f416e8c5501ca0a64167507d8ca229a283cc1b718e61944326907914e629a42898a66a0f3035409e8f9318ba0a7c0db8c731f76071483c8c5520f70e1462c50798362302404581a30186032403180e5059e097c131826117223e14613507780c608fc01f807aa0eb3ed4386507381860324838c039007602945cf4feb81aa032432781df03ca3faa837cc8f203231327afc0d701923d7a836c29f052a325a835c0d701aa1934327842f0bba347a834c58f1a0d3f6601d803d17223f645dd4fbb8ca2193c7dd5067854e323a832c0d70192018c328864f18823a142038c3d20c70e2424b83baa0bf035c06a80cf01921944327905f19a93ad606a80cf1d693ade17b80d5019e3ada830c0d701aa033c06486510c9e417e203905d806a08ea82dc0d701aa3c56326864f0bb93b8e0318f150ece1be41158013000e3b8a78ac0630d661b6c78a5059886a3af279dcf3b045d415e3288a22a0ab1e443915053a03231fc06b80c90ca2193c2f18cdf0b1e41462018cd4a09f02f436087af0e120b42826c36b2073097c171502fa05a2e1a7efc6510c9e10b42188bf71d0a2fca767cc9705fe2f8a65bc64d055a3f7a649cf410dc930ce328861b0c1e193c03c80771d9e090411f902f1866324c80c8c7d2072032c06880d501b20ab41578cb3063e333c65b8be9029a00c400f8033080e32fc109858f05aa412e7f18a6e996f0a740f2806302ae056c5e28cc7196e41346085039a03231f414e81e500c6186c3078ef301ee32cc18f904b17d2055c0ad8bc5198e32dc81c8c10a09b062c7774cb78356023408283df07ca0f4c65b8cc319760e2c2128ef5803202f477a8690a097023409e806d03663fbc0a681a7006200ac00f80db0842084c05e825f20931b2412487058ece1c12817cecf047e0904817829305460a7482290491de630da824d019208f3bcc63f50458c9e30bc63c8efd812a3bf2817d02f1d9d410e0859036a0770d24326864f0e4a1d9c36480bd086a3af415785dca03307c480c415180da054281bc06d0382053a817c241205e40dc64b837b066540de81d8bc102ae2f8c7638c0d02020ccc197836b05ee048c0d3808b206d40ee19e903aa08307c41464ecf98b23b3c7798ee90576021a767cecf18b240ee81d903f821640f603681b3029d1cee393873aa077186c3078327065d40e63289006a05b0244327827104b13b3e62c8bbb205a055c5ee8ec71d9e302462e808b034e048c199832f06d60e1417b8c55053240de1a481670e4a1d9c374503580ae09dc819c1f1042540c636180bc9def02f477b8166a05f0e14199502d820203fc6048ec717b940ae04a8bb2a03f406c1ba50198c9e0254136825a9e3b07bc78e4fe780c6037c7f3500582ae2f127f3c09d00fa3ed435d4f07820a051a76ec50916693a1e32681bb055a0d925dbc08d049105e67fd86bd02f22edc76e8ec70126197c30d860f0cb606c438e8f11004a3c1c1938bb3051a0aac11a4bb782f21af404981b10e3a3c440188c1e82f31af47638e871fce2f640498651036205e40c58bb702ae40827f3c6bd1ff63f9c1098edd9d8e186c307803103de3b741934ff585860dd27f3c0930ca2007c0d8817c9d0f3fd410086bd0126193c0d8871d1e2200c410389f9183f197c32d864f05220a3c154825c9767193c80f46bda0322ecc80286bd181a3fd41218c0720322ecc02d8241181207bc10c46bda0322ecc35e806b009e3a1a35ecb510d7a3f9435e8ffb0c36183c60f83850641307e35e8ffb0c36183c60f8f0f870a0c7a35ecffb1de61af460f861b0c1e0ccc18f4c1f9ff60c4c60846bd9fea1af4779902100ee01e4609806320322ecc7f382ab01ee0b8c12f8c1f03b6074c29b85510a9205fc0ca8c1b18422e242138453011202743a687270d7d307e5ea81ab0c9e03240db8f0f1842302c793829f183e305c24b8a88983f01bc328864f1d0a306421680bd0d861ec437f824b03be08d235ecef3183e40645d98ff5182603dc8158c091fce08fc151810b180e016c098817f042a086412f827f04da077c5c48c0b1e4e037c01d824b013a1c143b386bca057018c7fd82ab2056409c816807d02b630441898bd4a05b1abc3cf87490d561ebc3c582ab00de40645d9865f0cb60b8c2f685e31836308c15384290b92114c33a8537184208d40db81ef03ee07640ca828ea04f039c813502b807600fc5c48c07205303bc13f82e2a04f17b460d5025812203bc13f8f84a0473bcc606501b8f4a1caa80cd0190666304280cd01b16a230447fd8ff5204240646038385181a08f4604831317aa05641f58c1ea033406c80c8b50a043193c468501f83ee0ac412e5019a032399a80dcffb18223fd4327901b11a140763d18ff8a037055c5ea8313070a30241208c0ca033) (q (ReplayFast.packedGroup 6 0x2a6454684c9092e2fda844c00b205606c4843c17920ff3ae46115073974e2ebc26490678b1e0fea831c29f20cd417e01a823484670bdc1195057a0b610cc21881b71a3d405e2018d009edf06dc0da8cdc9ea3405c2294ebd9e12332a181c00b06063af464b905b10213af618180d701aa3af47a88f15195d3af6005902b060631e414f81b1181a3c9c0d180d701aa018c32886450c9a193c05e86c30f621bfc75e8c9d1d0a328478a8caf0b1e2acc54a824f049a19c426184cb1ebf07b40f585b71c993d2e14f8015002e05b41fc824e9d7b0c0c82d8caf0c9a06cc0db8be319563ade24b867515190c0e82d83029d6b018c7b743038362002c8158f270346018c4088fdf1ebe0c0c005902b10223f7c75b8eb5085e41ca75ac1b7001620448158fdf06063adc0d88f270346018c05e86c10d8e1ebc3c887090e463af433a8c8d06920bdc75a8f4b18953af60d8800b20563c9c4088fdf0346018c05e86c70f221c8c181834a9d6f06c4005902b1e4e068c0318c8f036e347c75e80bd0d821b1c3d787910e121c8c1a48eb71e97090c13082ca8607002c81588111fbe06c479381a301ae032403186510c9e0c0c61181b3036e301468f81051d7a02f436186c50f621e7c371873502da13246858e85080e418c67f430380c606c4005881120563f7c82b8f270346035c06486510c9e417c7a585890b1e163483980bd0d8a1e7c39a9087060641fc60c81b31d0a101c5ea9063182d421e83986750b8206dc06b80c900c619443278d071d0a101c67e8389077941ce328864f086a421a181c64d0ca22a640d8800b20563c9c0d180630c8a02f436186c70f621e443718723069e0bdc0d98303020a059c27682fb08ca2a32830c26113f90c0e005906117ed0bee18182fb1c993d2e79381a30c9a302c7a581b3036e02f45ef8c8d0d8619d43d886e320e21a5c24b8a8ca0e30414838505f9e4e068c328864d0c9e1af47f182f720be3d2c0d981b717be32340828fb70cea125c59584c90d2d417e0d186510c9e397c338867520be41cc37f87b10d8602f4843c433036e3c1a842ce851a0d41ce327824d0586267a82fc6510c9e2a54322842f0986132c05e86c30f621bfc127824d03da07ac82f5057a0563c9c0d18f5f836e304c66e81b31ebe2fb405e81050d861ec4371905720e313240b6505f84ca393282bc1a31ebe19443278cd520be3a1417b8cd320a7125c7db4f2b9e5633fc2158d0aa07733740e08beca05f1b0405e50279ec233527efd06d053231fa005c1b300153eee7938c0b03ca0e5a5cec6510c9e10b42188b9c9f2f178c6064f5f8ca2193c216843119aa3a146694f179e2e0a941538c5c9e2f31d41518cde9e0f3c5c6834ac789923282510c5ed191126a6328864d18fe321c33a84c9164d206e32886450c9a193c33a8a99069e2acc26484c7098216342c48c67060b0c0417c8e4c85fb163c54a400b836e002c0d881a301aa0324031864f17aa2f74600808b05fa3f7c1828bdf04ba00d40f88bd9047e416c60282a510360e5c07280df205e2f8a40dc0d7019e15f41e18bf2872f3b4c11643058016035c06a864d0c9e0c142ee8c04872b03940738be30bca2fea182c00b036e30040d88bd501aa1944326864f1ebe2fdc264858f165619d47c98bec85fb0354064864f03be079412e8bde80173eec17e800b05fe04f430d860f067a0c9c4c182ff054606c40d180d700c60904182907f182230341c29027103640ea182c24105fe06dc510908519960e14655400b9f7604f40d880d5036e421c8448c130116002c120823f1966325c1c28304801706c48448c131f7604f430d860f064e03540db908705fa3c1c659800b072a416c66f43958362304c0458feb027a068c06a80630ca2193c1528435072a3b3c4d4822d0df21d9c3648739017a0e5c06f8cd5173e13248168ac71f0b163c63f49a98ca2193c2be8cd31d0a335426489a8872b0a9403180e5209d002e0d88c130116068c06180d50192018c32781c5070a3b3c072829720b6337c21a8ec504be096463f800b04c22e7c7c28c3686db3a0416842fd827a06c406a9057036e0bf47c98c1285fb022c82b836b1f7604f406a908705fa090411f8f93060b068c06180d500c63fac64b8c3705c6406481485e320a6097c63f8b9f19be0a7406f84351f2d0bf606a813d20ae421c7dd80d70192194430d860f0c9e42241938f0705fa0a5c14e82a521163b3a17ecfeb020a022c0d180d701aa018c328864d0c9e0bf466b80e7084e02f436086c30d8a1ebc3d8879f0d561a4437186f5045a177466f857d19a63a1466a84c902d205fc182800900fd0c1606180c900c641c400c42fd9e0e0c1417e8feb020a018c1ca822d0df21d9c39c839719aa10b4264836c872f035c06486510c9e3a142038cd30712125c21883c0872b035c06a864d0c9e177466f857d079e334a1b6c08b0346018c32286c90d361ba405e816901ca05fc839836d00321ca41ca8397211b1edc3cdc79b0c053c1e7f581050116068c03186510c9a193c846822b0df21d9c36486db1e0e052c0ad849719b6334c7428cd5085a132405e8a4f01ce143c66b85511491423606b80d5019219443278297053a0a9464b908b98fe337c12e902d006a2e7c2f2840719ae103c66a5089827a03547c950879f26337282bc36b1f7604f40d8861b0c1e) (ReplayFast.packedGroup 6 0x193c5809069053e3adc26481a90116018c326864f20d6340408280e7084e02f436187b10dc61bfc0b385dd019a034c063908b2112092275bc4c90016197c32d806d213210f42f28eb71f4e321c65080f901b602445d3828d04c6202a75bc65f0cb6193c04a825904ba036c0f88eb6a13319443279069053e2c04326864f2132177284fc42701ce018c2298509077d426604584c91a02039c0d48063084e02f436187b10dfe1b8c036800b019a031c84582492112059c84ac0fd029d422e0ef81e5046a319a844c17f04be02a404d8ba6a0d313240d4808b20d2345c682cd050d2d41a668084270729419601480daa0bf3f546654fcf9a22022c211905f191a0a747e7505f9a22108c0458e63195640b482bc40f1759405666a82bb1faa32fa75bc0f10521345e04a864f056a097401a86510886101a682c4310992022c328864f16020e56031864f190e340404a8bb3056a039c1ca4b01812e110c201439584ba319c0f882a30607310409ec0bd047e00fc057c6c51f6a01fa005c1b1027a039406f80e7001630345c48c1b1ec21794844400b81ae0354328864f036e3e9c1ca8f15001602bc68382fd1a3d02be005839501ae3e9c0da86510c9a193c54a8a99015e19d418140af8c9a0e543288a9901aa035c09e80e71e2a06cc6028d13150212342878d1b0aa22a3a005c0d501ae002c09e80e7015e3c541ca81b7036a06cc81586510c9a31fc6428bdf191a323c6448675160212341e68c8a872b04f406f80e701ae02bc7d381b7036a06cc06a864d2076405478a9065072a341c33a8d171a0a12345464d17815e035c09e80e71f4e0e5468083cd19e50e5605781b701aa035c005813d01be039c78a9065205640440d990150c9e13242c78cfd072a345c0ad88d0872b04f407381b7079a3442057c1b7036a06cc09e80e701be002c81586510c9a193c1ca80af2052415c54a8a81153241742c786751cbe3adc600505d9a3e125c60250578ca2193c66e8bed19be335c5cf84971ec20c0c57e50298ca2193463f8bdf191a323c24b8675160102be1ca81b7036606d409e80e701be039480a90171d6e397c26480af19553ade8128eb7204f2eb47b08d109d6f193475b5025975e3d846894e5f9a16341c33a908a815f002c815813d01be039c0db8ac7036640540828395015e06c479380d50722132468f8bad0b1e397c6259025038a40a280bccdd19ae2e7c2649026a02b41ac5c38f6117f52b1e6468b95191213247b08c86872b06dc0d9813d01ce03943288395158e405c2f290151955405e3288d11202b125c5404ac7827a03940db80df202a17945cc8cab1ec22b1a80ac13d01ae193c0db80e70192194468884c9202d397e031803f03c64054127413d8362035c06a86510c9e04f472f8c171d0a3c548444e5f827a06c4005902b1e4e068c06b80d500c6397c0d981b5036e417c82b80bd0d861ec437186ff0e7e3c543278651212a3a1484c909d20d2417284ed0691809426634b8bdf20e2323284acbf320d304140b6505d97da2fdc7a59066a0b719d483446cb8d9602f272fc13d0362002c8158f270346035c06a80cf0192018c328864f036606d40db903b20be404482b80bd0d861b1c3d887910dc61bfc391905b20ba3a14832906b1cbe04140b34e5f8c8a13b47af8d07098e19d472f9099069d3d7e27686450c9a193c2c784cb0ce32acc126824f0ce23d7a835cc0109922fda832cd1f09923aea82ec6510c9e33fc67e84c90cea33cc1a7840705ee417282fd05f053e0a8478a8cdea0bf40ac63f8f1520c53d0e8318f42a0af035c06a86510c9e3c5482c8cfd20d6421275dc6510c9e3aea81dc6510c9e334c66e8e8509923352808c6970992323209ec13d21390c0e2c78cd4827b04f4181905b001640ac328864f036a3dbc63f8cdf20222fb424b8cd50b1e132457e4f4398fe0a8466f413d8606415c82d81b1001640ac79381a300c604f40df903b18fe337c15080bd0d861ec439f90111e863352808c00b01ae035406780c90ca2193c82f4303a0ae416c0d8800b20563c9c0d180d5019e018c83180bd0d861ec437186ff213a06cc0db8fff0606059c8508013020204141248bb104be427c7eb8bd904ce2e1a7ffcf270ca2193454c816d020a4042181c17f0362002c8158f2720ae068c031905b20c602f484e81b703661b1c3c887230d8a1e7c39a86c30f621bfc3718303019e428484a90a31ffe429c854825f049241940f18bd8a153030c06480a8a14f19348478baf1d6e2e1a7ffd02b20c640947ff908f175e0bdc852c675069d428e32680990302423c5e98eb71761425684e81b721464252832c1b1001640ac7938249049a078c6268c4b0b1e4192851c65f019e0354005902b213e196c04c828f0362002c8158f2720ae068c031905b20c602f436387910e460c0c06180d5019e424a850c64d191e2f7c75b8c8ca13f07bc11a509da0b6002c06b80d5019e0324328864f2112417e82f8406a137055c03e50998b12163417d509782ae052284ad09501ae030c06486510c9e100c0528ba709922eb284ac00b2056416c8319057060606c479381a3018603540678055209a2e52849c23905c60bdc1b58348a09b018c05e86c70f221c8c36187b10dfe08d411c81df05ee09248268348a123008411a508f98022f445d681050302059a845c6510c9a)))) (q (q (ReplayFast.packedGroup 6 0x19d482c8063017a1b0436387af0f221d1c3918a8d069d42b621b8fa6951b193c3288097080619d4326864f0ca23a145579059086e42b42be8a8d18d542b632690ad18c52a363268a8d08a5409685780df01ce4092857cc75053e416403180bd0d8a1b1c3cf87910e6a1c8c32786511d0a33fc82c90ab215d419621b80fb20ca101a855c063215542be3268aaf069e42b611389a2a157025c328864f0a263dce1dd84c187121012182c26509820c1481590a718fd0c1613284c119be41640d4808b1ee60c1414982b3055240ec62e8c970afa03941208eb4860b3dcc18282faa1530de462c43058ca2193c04b83049fab31ac2be8cf699bf3ac466f4f738982193c32882fb1d0a099482c81a90116018c6478c5118fe0a9485485891ee63f52854c2fb2143025c328864f21413f5636b800b0c9a0da417b870b17be3f5463e44c185f6025c328864f0982428606c8402a0d303940738d059d6e3d846524a8d8a122a32563c65b0bdd206e0318c75195e33c4120858d808201fa260c2fb0b121304181c06f012e194432783030469162604b800b0c9e037407280df01ce2b1c12e802701b610dc652902d17511306132864f0ca20bec04b84c1060a19d41329059011606a419e8f1700c602f436487670f26404462884c78afa172a260c0970ca2193c647830584ba0c0e01a840485f7132413290590352022c68583031036321c17d8cd5056e0ab483490aa85f7132440d8c8706060a4c06882651a16130426390590352022c00580630c8a19343278675156616242c683050556328407280bd0d8e1e44391834f05ee0bec850430584ca132468586751036321c181829301a241640d4808b0016018c63381e5060a02f468282f705fe42860a9906a9a0b018c326834f0e421e7c46a86f500f208aa182c4c918ce19343278675156616342c484c1098e06a432286c70f221c8c182834e9037099482c808b03520c0c149806309920aa465080e501962ecc68582b319aa19d440d884d079e3e42426c0bd0d921d9c3c985ca8607206c13284c91a16130426390590352022c00580630606321c15090a1109a335483480bd0d861b1436387b10f3e1e4437f86f50e46429c682506981ca41a2426c64d0cea213442590a381f2036a850c2650992342c1818c870542206c82c81a90116018c85080bd01ca17b465050a184ca13246858303190e0a8440d800b0c9a1b143cf86f51cbe33541b4836505ee42848538c669cbf1b1c3c88723087233cc0698d0b054206a433a834f1cbe0bdc0a94b019a161934854430384ca132468590590352022c18180e501be32848168ba6903709942648d0b20b206a404580631a02039c5808293017a1b1c3c887232146321c40d8cd5056e0ab4855cc6719421a3e120868e9037196c40d82ab0bdd206e264881b1a1542a67c88aaea147196c15485ee9603132468080e704ca342c26084c720b206a4045800b00c62c041818c87054202f436186c50d8e1ec43cf87910dfe1bd43918d0500de428c66a90a79de62042851cd0b0c9a196c33a884d01b603dc2f74d058542002c3268c671a0a33541b4836505ee4282682cc6703ca0a840d4808b0c8a19d4124824f069e16c42c683048607018c32780951766097463381f1054a0c0a580c4c91a02039c1328d0b20b206a4045800b00c61934069844b076a2c0464382a1017a1b14363879f0f221bd43918d0520760da41b282f72142319c1878cbea143018c7658241197e0de46504d058992342c15081a90cea0d3c17b8239103706a4150881a9603034c06682650992342c82c81a90116002c031864d0c9e2ecc12e8c670062077c0f882a5188202f411f86c50f3e1bd411582f7029a0da483582ff19a90996328864f16020992676c4431f4d09962f08d051a0e130c265808b00c6191468880e7084633b414982af05720aec15a8cab18e63374646824103ca069c05e86c30d8a1ec43cf86ff0dea3b0c1278ecb04ca16441824ced99da3c5282fc24106d94056211806307220ef27e7c063077933b66828d071a220334063844719fa0e4480a8cdd1f9e3234676905f1e590db61b68eca99db002c32683651a0a341c073808b00c633b414a8cab21330de46654ced884633b2828cef319553f3e005864d06d20bdc68880e70116018c3278bb304ba31cc0ef81f1189608fc01f807f0d561ebc346801902ca3f3a80acd05018e033421180e70116018c0d3813d191a0a7c676c0bd0d861ec437f83f50812103c1268ced175a3df612f8f7c827b018c3278bb304ba31cc0f882a3027a312a682c5e11a093ade07280df1731341675b82bb01b2032c26486510c9e414475b82b9055e0a4c06c80cb0982131c26481a9011619443278d0508064052057c0af017942261208396a02b018c3228d011942319c073842703ca090405e83970d821b0c36287af0f621e7c38486ff0dea0b34127822b0b6215741824d059d6e0ad426481a91a093ade2f0864d0c9e177475b9089099206a4045800b0c9a1084223844319e6335480a8d0106d241ac07382f7020a125c7db829520d1422626481a90116194432790891f4a002c326864f19aa3404643836501ce109c04a8bb304b2319c16e8ca10482398a844c08b0c9e0334210844319aa340464380e71766097463381f1188208fc73190699de6328275bc5e10ca2) (ReplayFast.packedGroup 6 0x19443269065055640b468584490bc214c48408d00a05b01bc0b1829f0116069c03180bd0d861ec437f826500161944326864f205a0fd42079091108a093429a825f018e11240538baea0cb40ec2f18d0aa077058c14f808b034e018c05e86c30f621bfc132800b0ca219341fa824f0a6a07942248c74a05b002c328864d0a6a3d9621d84491a25058e1328f6502c53dae04b86510c9e11042014f658ca219340058efa82c70994005857b1ed63d9415381a704ca022c03180bd0d821ebc3a381631ea340ac328864d1ea23d6e0058f5a9ea310ec7a88c8882c73d9415381a704ca405c0b1902d2075414633c8cf2a07709940d3808b2076002c328864d0cf2318a81dc2a700c602f400586510c9a30f404a800b0ca21934327825904be19e436087af0e120a9c64e8241059940b604a82a70116069c03180bd0d8a1e7c37a800b0c9e0ed48168c671f223284120822d045e077c17b82ff04ba2fdc0688152a05b022c03180bd00161944326830518aa2e3c61ec0d90a692e3e04a86c10f5e1aac031864f04ba07c4613803f048601fa182c09500c602f4362879f0e6a002c328864d0c9e15f480a853501b210ec12e8ca503be42220b1c0950116018c05e82650016193c15490190aea096412e825f03be058c7bf8cf30d861ec434886c10f5e1adc0458063187a2e8c01f830482c7022c03180bd0d861ec434886c10f5e1adc5c7803f204e319c5c8839102c5409e031857d047e0e5a5c7c6c30f621a4436087af0d6e022c0318c41171e0e4401d816382c6027280bc2a70116069c03180bd0d8a1e7c39a800b0ca219346438c51202e19e4642501780161944326857d202a394c6444f6584ca15ec0058f651ed73dfc7954f65991e02545d98c75067a3c5c0d3808b00c602f436087af0d563d7c6578241012a002c03186510c9a193c03f803b007e14d45d78c4d01b23daa7afc6c50f3e1bd46478095176631d419e8f170016018c327906f055208fc0f0825d0456009c01882f705fe05346024ebd85fe3b8a625c29905463152557c64d0c9e162615a85dc8af71944326800b07e5131e328864d07e7112429a42fb820a09ae17f8fb684cb1944327826505f609ac7428cfd07e616242608cdd098e3d9479644c79a3e15ec15084330116018c0f284c70afa312c1cb44c18b12022c0d384c08b13037c07390268983193c32880970982283c8558d108983193c3288e851a3e33f421982a100c602f4362879f0e6a1bd42c4806f0d8e1e4439186c30f621bfc15584c11f9e08d411c81df05ee093c2e0834e8983025c328864f0981162668f82a119fa002c0318c7303ca15f4118883d05ee0bfc0a98c0087e7099417d8d1f0c9e19441358e8519fa10cc04b808b191a2ecc63982a50afa16241f98cdd034e2aba2c4c2fb191a09ac0728589055232aa557c097176631cc32786511d0a33f45578eb5189709046554aaf812e0aa409e426b85f609ac0728cab01ce17b46884a8d98e6347c3278cfd0de315f45554575855240b2135c26505f6347c683826b19ba0fcc646858f0aea15ee6398ebd102115d617d864f098e32ac120899e898f002c32682ad21320d921f9c00b00c61934327809517660acc76d8c7304ba0da41b2825f054a077c0f882f706d6312c11f822b0de21ebc38482cb20a109ae13282fb1a3e10bc0458063034e0a9c05e86c30f621b8c37f826b205632342c78f5f049e004c0b3426b84ca0bec68f842f0116069c03182a7017a1b0c3d886ff18e609ac646858f03ca093a135c2fb18e6099468f842f0116069c03182a7017a130c26583f31956090404a82a7017a1b143cf86f50c8a193c761825f04b6077c0f883970456312c2bd857505f209ac72643f3812a1b0c3d886910d821ebc35b82fb0116018c32782a9205a096412e8bad04be077c01d8305813a0fcc0b1c16300310bee13282fb060a131c5468aaf01be039c8539016955f0c1413282fb098e2a3466f82a1012e41640d4808b00c6194432780bd0d821b143d7879f0e8e1cd45578811207641948558cd6955f099482c808b03520c1417d84c7151a337c1508063017a1b143cf87350d821ebc3a3800b05564094834864f0ca23a145579065812e018c8324d05812e19443278d04a0d3335c7848cc2a0cb194432784530a123dca546c1a901160c0c1559069012e1944327830301b2101c01a82ab053e416403180bd151a1b1c33a87910e460d3c7eac2f7046f01bc11b4d0589823f3a546c65b1d42025c328864f2156344a263c2fb21420bec54684c701ca037c07390171de63412263c30504ca2a3466f82a10c9e194417d8e85012e41640d4808b00c602f4362879f0dea131c832909f1faa42ae21b8402a13f416404581a919be0a8403180bd0d8a1e7c39a86c10f5e1d1c855857d213d42ae62e8087810e3162832ccdf19a6318c3478c9c898f099482c808b03520c145468cdf0542018c05e86c50f3e1cd4327865105f63a14855808b03520a8403180bd098e4192855c64f0ca23a14005864d215642a6669836506f232ea263c4c7155d4196005864d0d9331748548364898f1b243b387930542131a812c0970ca2193c8324fd58542002c031864d18d6335c0f2857d06d20bdc1184aaf9de6334a546c2650c9e194417d8e85060a06a4045864d053e409433a8aaf215a2a340738fd4951b)) (q (ReplayFast.packedGroup 6 0x58c04580630ca2193c5ec9071027a337466981a91d0a33542f18f1719be02f436187b10e7e2cac68d50718ca2193c21384231e0d04f609e8bd902c6178c78b907120d1420e639904718e9420607b80daa0e3022c0d38063017a193c3288e850d861ec439f86e3034e058c045864d210641c454c816b02fe42048339098a103002c8408ccea0e3193c3288e8500e21b1c3c88765034e058c0058f5f20e219d428c853921421a5c64583c70812320a840c0f72101428615490a0a14f018c05e86c10f5e1aac03f8007072d4286327809504b207ae16f80da827b2f640b1808b00c619443278421027a337466981a91d0a111c66a8f1719be02f436187b10dc61cfc0f58d1a8817102c726509f881e2e7a68dd06718fe103c2ba8b9e9657193c3288e8519aa0e341e48cd0827b10845ec81630116002c03186510c9e069c68d8f17017a1b0c36387b10f221b8c3b2906f1d0a04f459550998cea341a838cd07191a15d482b4b2b834e10840458c7318ce31d433a85190a6e41c47878bdc827b193c3288e850d861ec439f81630c9a420c84c8cf1027a19d45958b270c6e15742d789cd16462cb411f8e48827b069c21080d9019a058c045813c99e31b0c3d886e3034e031c066816301163aec204840f02d633c45d7817f00b2029284cc65102c62a0209ec13d1a0e419c646508b8cea146a841c6c30f621b8c1325081870a074a837c16320d319443268cfd19fe411e33a8a989a37069c210808b0886111c6798c63054602f436187b10dfe338e15180c7019a022c204840f19c62e8c2ba8059190a420c0534bd982c6022c03186510c9a10945ec85e31e2e346c66e8c5d19be06a42be80bd164e1b0436287af0f3e1d1c39a84530a1e40ea68dcbd90bc63c5c21281630116058400580630ca2193c0d380bd0d861b143d8879f0dc61cd481d80f71a36025c20380290066036c154814f1ffd346e362879f0e6a1b0c3d8873f076a10940b1808b208e3f3c68d8f910afa4196833840f20a331442ba8b909a37347c685848b1a3610241ef8cf0a08f19443268391076e341c6858675164d40ee1da83bb077e0e241c887151f22342a5ecc42502c6022c03186510c9a2f6466e8c5d0352178c66f8f170afa02f459386c10d8a1ebc3cf87470e6a114c28783be9ee72e7c2ba8c7e97b310941da844d0116002c03181a70bc63c5c22580bd1ee62f6406980cd0ca2193c0a79021806610125ecc08b034e018c05e86c30f621b8c06c80cd02c605843278fff20ba04f480c825d092e2f640ef902717b93dce362879f0e6a033421280630ca2193c7b94f898a6e3c3e06380d30c36183c0a98f0f03b530f603186c30d8a1ec43cf86e30e6a0eec132c1a702c6022c0f5c01502d9058e132816303d603940738ab31de630f2784c5e119bd397605e8f3d0291330e326864f16030aec2ee41eb84ca1944326800b03d614d2559c6510c9a395466b4a0f86320da23e0c6510c9a39547798cd68e2b194432786c9812e101a2bcce5d08a507ae132865b087611242f7800b0c9a03640b18265088a42a413284490876196c2f7800b0c9a03640b18265087607ac66b836506f2330a0f5c265089210ec32d85ef02c6099422086c903d633547848cbe83d71b240b182650892337c0f582a10842036406985070116018c326864f0722163c5598aab0af208d455881df0e2a093c7c487c10e021ebc3e1879f0e8e1e8439a84530c7a129c1dd46c982c609940f5844101b2002c32686c919aa0d941bc8cbe8d930994224816319be0364005864d0c9e163c555857d0d9107ae13284490876196c2f7816304ca110406c80cd001607ac2078a0f0aea411a507c1631de62e7a0f5c64d0c9e321c66a825905ba0d920b1c26500161944326816301ce07ac72a85071f0d100e21d844519ed07ae132816301be039c810809101ca30f458080dd001619443278a0f205a100c0f5502d80de0aac06d4a0f84ca110450750218ca2193472a8ba883d7194432685e31caa3404689858f03d530f6328864d1caa3292580c6510c9a39545d48575191129b66478575175d283e0b180e701be0394132864f08763d946808ca5175215d4644858f133e01e481041ed8dfe07b20f5c64f0de231aa0b1c65104ca19340058efb04ca002c328864d02c6108429a416382c60a7c0d382650116002c03186510c9a02f436187b10dfe07ac50781ed20a1283e0f582650016194432687c58ce214d23c2c64d0c9e30f217dc1a701160bea338c445089233fa0f5c26500161944326853502c60a7c04581a700c602f436187b10dfe1e140f681eb00de16fc13280d908763404845824904be283c06380d900de022c0d38063017a1b1c3c88723212507b614f808b0c8a193432784cb0986163c33841eb8f0a16fc1da8163053e022c0d38063017a1b143cf86f50d861ec437f81eb18ce2c047c881e5072e08c41208343194232fc1c28a6c83d70a7c04586450c9e132c261858f049e2aac12685b703da07ac2bc8e4c8f0b0994326864f0f0a1f146858449187b0ae42ee47c584ca002c328864d187a40b23c2d06502c60a7c04581a700c602f4362879f0dea1b0c3d886ff04ca141c322864d2076319c65081e50482093c1248f630b6215742c9857f0f0a1edc3e28677134541960b1829f0116069c03180bd0d821ebc3a382650016) (q (ReplayFast.packedGroup 6 0xe541b68c8c872b0364066864f04ba09640ef825f1e190b4e22480d9027a022c00580630c9a0e541b482f705a631cc6558241052e02f47e38b2a85a704f416982450d5e3c7c14e8c548d5f022c03180bd0d821ebc3a3816308a614dc68d42d381b2002c326839506ca0dac22180cd027a022c031864f0f82097412c803103e2097c5958731052e309c01f824300fe1abc3cf870d05a51cc606c80d3027a002c0318c55194241141c8803f047e01fc35587af0e620eec24b8cf1829e2f8a595c64f01b20334005864d06ca0dac3e0825904be018c05e86c50f3e1bd44bd800b0c9a03641b482f7019a3154822823f1ea91f060318c7918a20a5c120904e872b112409e81630ca20e546398cab092b09044cb439588860364066813d0116018c3278b2b0f8209740f8826518ba325c61b8297048200fc05742658b7e113409e81630116018c32886450c9a312c1ca80bd07221b043618265187a1ebc3d8849509161d1c39f83fb0aba16bc22985950a1e1e0c3e187a10c7a2cb2595c443018e033409e808b00c641b405e86c10f5e1d1c2298f3b18ba335464b840f081209047618b9f1efa33423e0c0c7027a022c0318c7918fe314414c8241017a1b043d786ab0e1201fc166803b007a097c5ca8ebf177904f6005813d20560aac3e0842116563c5482c816300160bf47bf8e5e96572cac21082ab076a10ac67890250bca3caa678cfa71a012cae21084250852108c3c28eba8f8333c459581a71de61f047c24b2b9de62cac678813d055640ac03781630016100c78a908b1ea24212845ccd719be03ec812908b01b5100e201904d215a42bc7e782fca15f335c21c8cd2a15b4134689843919fd420e64484391909413621e844719ed2cae7798cf1027a0aac81581630116002c0318b2b0bc63d0c05e86c30f621cfc8269083027a0aac6788b2b0bc601bc0b1800b1ea319443268a99106619d406d80fb1a252cae678813d2056022c0318b2b1ebe3d0c05e8f5119ae10ec66e4f518d861ec439f8cf11ebe04f4815816301163d44260843b08823d948348d009ebf112421e8d10965733c409e82ab2056058c045800b00c62cac7a180bd0d861ec439f8f5f209b31fc66b8cdf204a41a466a4f5f8116018c05e80c7027a0aac037904d02c6194432690471ebd2cae04586510c8a19343278443087a340466b8c89053e02f454a8a990d86162c2c886730f621b8c0b68b2b02d5424e29a8f84a117060c66a5085a056058c00586510c9a14d417ec6510c9e33f46468d1f1d0a0bf468350838d861ec439f813d2056002c328864d20df14d4260c1630116347c64684c120d2341a678c13d055633c403781630016194407b883301b533c67798cf09977111c65d50698722419a68dc6510c9a2a64547850f150133c668d8cf1034e3e142228cd299e3346c09e902b0bc6058c328864f19e231fc6698cdf1d0a0bf466a4cf1827a40ac2f18f430116018c05e8d1b02c61944326864f19e22a5454c85c11525416e646844519093f3e328864d208d346e09e800b1a36069c0d28fcf17d9346e09e902b0bc63d0c0b1808b00c602f482d86c30f621cfc8348cdd19be110466a83911a3541a609e902b0bc63d0c0458063017a1b1c3c887230d861ec437f86e320b6031c155806f02c63d440b680130492097c8494f51a056323436087af0e8e3d4282dc5e320b53f3e7e78cb2a0b711341da8507089604f415583029f9f01bc189900f006205527c2c1a70352337279dc1630ca2193461e850f15310996362879f0e6a1b0c3d886e3202a3f3c1328cd4827b3bcc09e4a219e7602f2436c29d1d95060e328864f012a3e14436413d827a060c2f68cd68307058c00586510c9a060c21085351441397e32884210c9e3e947954a218ca2193c2f190591a3e10cc217908520d1060e0c1813d1eb6058c328843b1eca100c8548c6a8307058c328864d0bc6420c0d3808b00c604f472f85e31e2e02f40b186510c9a193c0c18e8520de288454a905b15312886038800b1442344464680fb19c52886038816300161944326867510e603dc06d82a9144141be0d3808b00c602f436187b10dfe1b8c0b186511a263d7c07d81e5106605ac124809b02fe097c0548bae83073c5c0b1865120d242a436187b10dfe1b8c0d3816301161944322864d0c9e347c7af81e5152a2a640b5816d04922a4c33981010212041c12f85b10aee39345e981831fae2eba72fc13d02c6194432685e31e2e397c83784391a22411c6894e5f834e022c03180bd0d8e1e443b281631cbe31cc6358c7518df422c24583e518dd397e0b186511cbe42a62be8a929cbf069c0458063017a1b0c3d886e302c6002c32886450c9a193c68f8d131ebe10dc72f8a9521332a640b5816d0b1616443398b2b89f204240838e4c827b04f459584211eb52cae5958c5d027a002c328864d0a6a058c0458445089211046698cdf19aa15f41c890151a364196399903b8f621cfa595cb2b084a10a421185e31d752cae09e800b0ca21934595853499c7025415480da97b3018c81d4b2b834e04f40b1808b00c6111422484411e2e02f436187b10e7e2cac6318c6718ea0e448324b2b8116069c03180bd0d861ec437f8449088a11040698b2b19c633ca595c08b034e018c05e86c30f621b8c0b1800b0ca205b454980fd020a15f40a78c04827b) (ReplayFast.packedGroup 6 0x15ec045806306da04f4084902b1fbe02f436187b10e7e058c328864f0982335c66f906919aa025c85544c18b1a1254083857b0116018c1b6813d021240ac7ef80bd0d861ec439f86ff0dc6058c00586510c9a20cc0b6816b002a004c080817f0492097c1318261158e13043578fcf20dd1abe5e98baf189a016c39844c18ca2058c419864d1532022c063843b086e1304839867501462f4c02d8c4c8b1b041c084902b191231f42c683cf190916362c681092056041c6448c7f092a15ec045806306da04f47ef80bd0d861ec4371806f02c6058400586510c9a1abc72a81531ffd1abe81586510c9a0c4c29a90288b1b04248158107191231fc24a8c8f0af6022c031836d027a3f7c05e86c30f621cfc0b186510c9a10ec82384c0892b041c2bd808b00c60db409e810920563f7c05e86c30f621bfc3718495020e058c0458651106605b40b58013020205fc124825f04c609842f08bcf175231143c2805b018e028a24ac2b9205619343278c89087a1772084c1070af60db40458063092a3c5c05e86c30d8a1ec43cf86e30dea1abc0848163020e09142018f170ca2193c54a8fa70b1a1dfe7e08c748b1b041c2bd808b02c605b407e86511062193454c800b00c609047658f6305ee1f040a6909c82131abc083857b0116018c24a8f17017a1b043d786ab06da042466b8cd318ba09041e2858d19a1042635781070212318c1e78c6a8213041c2bd808b00c6125478b836d027a058c328864d04822b1c3cd80950efe04244e687c18ca2193c2e08a9482130db4120808b00c602f436087af0d56042403f479b8d5e1254083813d02c6002c328864d057a323c34b8c8508060fbc038901705fa19d443990a28eff025405e86c10f5e1c243278a21072e0bdc0ef907904b6097c16546af820e15ec0458063092a3c5c05e86c30f621bfc37186c10f5e1aac1b6813d158e1abc09e816301161944326864f152a2a64419816d02d62a4c009810102fe17041248bd31036097c131805d175e1cc607880a28d5f125478b81070af60db404580630c9e1abc62e8c7f19be090404a857d072e1c2e0ef825b04be3b0a357c163027a041c24a8ac70af6022c0318f17017a1b1c3c8876506da1abc63a8c510e163d6c6378c728e1703645c746af82c6041c24a857b0116018c78b80bd0d8a1e7c37a86c10f5e1c241b6864f04821abc04a8ec305a2097c83c825b05ee077c11546af8ca242a4647467380c602f4362879f0dea1b043d7870904823f822bdc1a715663e1224ac5e106da041c0b18651092a31aa1b6c107027a058c652836d0af619cc4088c55195e1944854436d820e04f4652836d0ce70f3c64e436d827a325c0d3857b020e058c1b68ca50d5e10ec7ad436da0560db22bdc13d020e1784652436d86da31e2083c107084a10a421190710af63aea205c2ff14450996328864f1e9d041e226813d0cb6041c2f740878482021a084c08b00c602f436187b10dc6058c01c8005000e00ec0b48109175e05fc12f80aa8213022c03180bd0d8a1e7c37a816304823b1411582f720f1041e132800b0c9a041c15d836902121e141878cba821304f40848cc30016193415d836905ee022c0318449088e318c67e8241052e06a473180bd1f8e3212084cc9d088e330a083c265027a058c04580630ca21914326864f0e161cc481587851fbe112422184471f0a33cc67e8cd3190a02f43618a9515321ec42c585910ce61b8c0b68109020e102a398c2650e16002c328864d0e62424c132870b0e62022c031864d0c9e1dfc62e8aaf04820a5c63f85dd01960314761825f04c609845cf8c3700ae029a3bfc2650e1616fc0b1808b00c61944322864d0c9e0a6405e86c30f621b8c54a8a9902da04240838a930aba18c42c0908d0efd1cc60b1808b00c6193c06680d90892111c7c28c6319a60a8c12080bd0d821b143d7879f0e121bd476182d104be41e412c82f71d963212385c5bf027a058c04580630ca21914326864f192e32740d38e85088e2abc650878518f2312c54a8a99017a164454986c30c621ec42c086e30efe05b43db8109020e1e6a132c44d027a196c13285ee8d5f19443268c9718aa32bc65582d38cea15f4593426585a619343278b0105a61e1400586510c9a424c09e808b00c6099483680bd0d821b0c3d787b10d561b8c0b1808b00c605b4002807f186601f21b6c08b00c604f483680bd0d861ec4371816300161944418816d01fa04146784265827a09941b68c4b052e31721b6c26505a6193432785890116018c05e86c30f621b8c36087af0d56058c628824100fe00140b64265827a325c63c8d170af6099465542d3889a04f432d85ef05a60364005864d08920db47c28a0f1e590db6221844905a640ac06c813d02c6002c03186510c9a0db41b482f7061e0c6438586af052a1c3454046af8d5e332a386ccab092e2f8a385c3b5191a321c5ef83910e16125c36e873b07750db6221844905a6031c06c80d3019a04f40b1808b00c60db483680bd0d821b0c3d787b10e8e1b8c84884530e1a341c2078bad02d605fc052470d8a723cec66d8cd508120f7c668436d88861124169902b027a022c0318c7f191a31e46438299017a30f42458c8b08120f7c64142d3889a04f432d85ef01b204f400580630c9a112416980b703523e146398cab06ca0da4120836b05ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc33a82ff14591b663288093001605f408680fd1d8e021c0bc8063011e10bc2c78c51177a2f7c0ab82ff028e1b643c886c7017a037c7888b949103021c0b186510126002c0be810d01fa3b1c0318c8f1a3e2ea404690590db21e443638a61017921ce043800b182e112c03890a08f370c0c00586510c9a14d42f18f170606021c00580630ca2193432781630f360fbc04b840700660e2438e8c2318423e2c2198675077a220c39a879f0d8a02f406f873f1ec22e223cdc60f0bc60ed478b8303010e05e4005861b0c9a3cac3cd88811d8e19c419382a90d5e02345ec858f1f22341c5fb867510e52f663288093001605f407e8ec7010e058c602905d18ea0bfc7db8a6181be2b1a440c0870016193460d8c231812308422580fb0cea15f404a82a91102036a3cdc5e3076a3cac04381631e2e0c0c0bc800b00c6194430d860f01ce1e6c0498ec702fa19c419380fd021a0aa43578a61011a02f4362879f0e6a1b5c5ec8ba9092e3ca23cdc0e7076a3cac0438c23181230642be813c8ce319443cd444b810e421a181c5e3010e05e400586510c9e03641818b2702c619c48159063089642b4841858f186633cc21c8d008897036406985e3205630047638651019a002c0be803101fa2c9c21083b5201e0bdc22590250e7e34445fd8c89092e309e0468fb6889717b42254c01810e05e40058c1b1846409475c4671810e0c0c593816301b203342f18179001619443278f170ce242b46008ec702fa00c407e810d04ba420c2c78c2718673a148128cf6984f2ecc39f843919e5300660d8439182d2c9e06c80cd010e05e400586510c9e10ec7b28441183634040be858f0062097464446718bc60c0c06c80870016193433890251a26306c6358d110afa3b1c33a8bfb10e7125c58b4671810e058c2f18f1701b203340bc800b0ca2186c307864f0ce23b1c0be8327006203f4086825d1766037c3578ac70b1e3c445d346af991a283c439467188420364066808702f2193c6118c0918323ae404790190aea09746038b8903be037c813430381b2034c06685e3001619441818671164e1a5e0be8031046919c604383030ce2058c2f18f170d2d19c606c80cd010e05e400586711efe1104357858f19e51a5e073842101b2033400580630ca2193c5938ec702fa00c407e810d04ba2ecc1f78e850d2e318c5f98bcb011a0bfc0ab8f3897671084043817900c601cc04680bd0d8a1e7c36b8ba90b1e319c5fb8b2b17992ea60318c0517a62cac63a407388420364066806300e61a846288bdf011e0bfc05e8f3d1f992c9e04381790ca2193c60b8c231d0a3ae460c8575081e2e22181c0d901a603342f1800b0ca20c0c0be8031046a1bde06c864f019a1944005817d0062097408680fd1d8e021c0bc861b0c1e0c9c59384410dee2e3e0d58c0517ee1dfe2c78bde8def418c0738421010e05e403186f7141e023405e86c50f3e1b5c3bf80630afa30145e98b2b85fe3f2a37bc0e70842036406680630c9a04f46858c670d422fdc5e681e5011a1bda593c3b50c9e0334328800b02fa00cc226840508952b1e7888bae94c3021c0b1906300c6193468f8c8d18e630045e8808d0afa079437bc2ff02ae1bdc5304a0f991e15f462848738c9a323c6288bdf0cea0bfc530430381b2021c0bc8c2310e640ac1818eb890e7021c61182a701ce10840bc8c090afa283c75c844110e5283e0438063203215d46038b89047e3dd2439c087184630242be83b5054e039c226842100c619340b1844b184219d444180bd0d8a1e7c39a8d049037125c84b47c1854631423cdc09302fa0094840473f810e002c06f80e717523c4460d421d810e11240b18443084203340058651043a30646838c671d8e05f45fb80fd05fe414a1fcc08718163b1c5ef86510126002c0be810d177a055c01e817900c6110c22484470d42323435783f9092e01f41dd87319df21aaa2c6c087001619443278c1318fe024c2c646af810e002c328864f182e163464246a1810e002c328864f1832321c2c6cf5702f9087604383f502f1058e0d581af18023b1c610413d80c6023c3509014820f317466f86510c9e334c2be8b24810f058c3288997010e058c32880791191021e04381630ca21934327810720b204f454a8a990b860872083c5e1020d15ee29a8cdc8983098c4f94107810e041c00586510c9e130467b8e851a0210b47c344c1810e041c21584311a023dac6884495a0f241f21b6c6510c9e3c1a0b5c6510c9a087209ec087020e19443278d13085e397c7428d00821310845574087827a058c1b6810902d620440438651132d0e560318241072905ae084836d020e002c32682bb06d205ac14a84950bc20bdc0458c6b06321e145fd904d1ebe04140d29052892b0db40b5829500161934084840385760da417b836506d6060e031905e82d7042415d836d020e1784005864d06d20bdc1b2836b00c6193c644809517663b6c12e8c6b04be077c12082971e1904261b68107027a058c045800b00c61944327857b021240ac7ef80bd0d861ec437186ff0e7e12542c684c102d6335c66f8cd31d0a33540c1858f20ce005400b8169049605fc12f8263173e03c4054416b88063f7c2bd808b0ca2193c54a883302da05ac5638013020205fc124825f04c609847d386af1f9e163c17e8f7f19e513062c68495020e) (ReplayFast.packedGroup 6 0x344417f8675092e291a0b5cc4b014e0fbc0438063184630346048f8b0866039412090a70d3a003c11640a78c9e194474280870016018c2218d170e2a00cc1cd871d182a303460b8c091e4e0104072824100fe1aac3d786c1017a10942f08c1a80e7021c0bc8073014e40ac2258ec7171e01cc053902b08961944049800b02fa043418188831d8e418c031864d02d62fdc5e68c87007a055c046821d017a108482c85351a0d08760318ec082d701cc053902b08961944049800b02fa043418188831d8e418c031864d011e05ac05e8421085a10bc764416b810e05e4815867300c61b043d786ab02d6163c10e8bbc82d71b043d786ab00c608745e940a7814e01cc1818087001619443268f17098a3b1c0b581ab02c619e45f9416b860601cc0538f17098a1944049800b02fa04344418ec702d62ea4132416b80e63c5c18180a7098a024c76388830ca2002c0be803101fa0434182867104ee10b4217842302d6344a13bcfdd04be023c3288093001605f408680fd1dde05fc4418ec700c602f436086c50f5e1e7c35b86ab0dae1abc2c88fd917ba2eec04e8157172201ec13b8fd08b23023c2c846af80c62f8c5e08b2b18a919c636c8f5b11011316043800b1846112c6068c19182e3024047842f098a3dfc0b144c58482039404a808700c6193c05e86c10d8a1ebc3cf87090dea13145ea82ff0e1608aa262c24101ca025432784c50062096c12f82cc898b002c038814e814f01cc181808702f2029c815844b1d8e220c5c7844b0ca2024c005817d021a3b1c83183b51e56018c2628671190e2fdc5e6808d007a055c80446718ca2002c326853520c6018c04780bd0d821ebc355808702f23b1c3288093001605f4086843b164e19c4207858f158d131622586510126002c0be810d01fa3b1c1da8f2b010e05e403184c5011e02f4362879f0dae19cc357858f20ba425c5e946af80c62ef440d8c8c8ce71dfc60244c580c6321c5fb8bcd1a0e02340ab84971cb912fe6508c790b1e32ba053c0730606021c78b80a7097e058c4bd86f7164d12fe18180731e2e029c3288093001605f408680fd00623b1c441864d060a14d40398f170606029c0498ec711061944005817d006203f40868305076a3cac0318673017a1b143cf86d710e601cc1818f17014e3b1c33986510126002c0be80fd0c36183c1938883076a3cac25f84c51fba164612f85908ce70ed40478d0b17ee341c7c8849710c1164612080631d8513166508ecf17c61c340478fb6897f029c0498ec711061944005817d006203f40868305076a3cac031873f0d5e2204650808d03ca3e4484443058c9e036412e8bb2814f0ed479580870ca2193432d8c230896306460480a71e62058a053c57d011e021c606824101ca19341828c210cea2782039c0730f0a01cc4bd830300e6029c25f8093001619440be8025006613141e18c62898b0c0c03980a7097e024c763800b110619440be8025021a00cc62584c504820f0c2c5cbf314c22f2a262c3030786327225fcc4b010e002c328864d1832302429a8087155e302c0f281790b1616440478c0d0482039403186510c8a19340b18c21173a0e5c05e86730d8a1e7c37a8ecb0c720be454c84c5097e3932053c0730f0a01cc0538ec712f60c0c44186510126002c0be810d18963c5415a873f19422ea66338bf7179a0904530c2ff02ae3b8a4bdc08700161944326853502c5220e0058f111d6d1cfe1c8842b011e312c3288093001605f408680fd1d8e018c05e86c10d861b143d787b10f3e1aac34886d70dea163439f887397ba2eec7d990968e7f1944049800b02fa043407e8ec700c6079400c803d17822ec412082ff1d9516363288093001605f40868ec718f22ef45ef858d18a1029e039808718321e141818087181a002c328864d0a6a021c60482411e2a0ad460581e50856023c14c80e502f2018c328864d02c602f436086c50f5e1e7c38486f505a208ac1a183f5153101ce18180870016018c328864f019a034c06c8421087a1124223873f02c6029c763817d006203f4086825d0f3601cc64e8cf317e62f2c0478157017a1b0436287af0f3e1aac36b8f59028e08cc63140738606036406686510016029c0be803101a608d4039479ba0da3f7c63c46718e7e018c5de8bdf043b00f484d407381b2193c066865100160c0c053817d0062097408680fd1d8e021c2248163087a1cfc2108063189601cc04680bd0d821ebc3558671043a32846338bf70b1a2f32338c73f18d62fec5e78ca50b1b055c7ac421d8606312c043844902c610f439f80d90c9e0334328800b014e05f4018825d1d8e03f40868073011a186c30783271dde087424a840f1e22073c68d8bac814f021c2248163087a1cfc21080c701b203340058063181a306460d8299011e02f4204840f0d8230545c487af00b2029c3a3825f08a625ec29b836d86d6076a181c08702f2002c03186510c9e178c1818c131fe2337c049817d1fb600cc0868bc702ae0db404682a10b1e33542038421086e110439f8cdd035a40221b6c3030b1a0aa463f43038bc6002c328864f06060db481582ab0ce23e94225436d8606021c00586510c9e1e6c1b680971d0a101c60b803302f90db63cd85e31e2e0c0c00586510c36183c32688731d8e19c4193853505523b1c043864d02c6220436c836d18ce)) (q (ReplayFast.packedGroup 6 0x334c66f857d0b1e2aaa1c4c60f0bc6186c04383270712319c5fb8d0b1f220e5617f8a2687130fe42f1861b0c1e021c1938651072a0e2451143958c9e0e5463a858f1fc631641c28a6e872b193c17f8bf3180a19cc37843898c9e0e22160c61b0c1e0c9c1ca84c90582347a1fcc5e30606186c3078087064e19443268c7f18a22f7c64782ff07f20ed433c86510c9a323480884038cea293a1fccc85141e289a1cac651092a288c5408385119205145f4438987ea28a20b5c61b0c1e0c9c005865116b22d345b38e570815021e04385e302d609da0bcc1791cd90c167bb8084860741fc35e42c18b1e2a3213bc00b0ca2193c5ac8b731702163c54a8e571efe1bc45b742479f3e05320bccf771d5905ae0368f9f029d029e37f86e30992002c32886450c9a2d645b381e52132093a043c06d010e3c9c00586510c9a2d6c6438c0b18a2019c0538c8f085e05e411980bd02d6002c5ad8c0b00da1974646821d1d5a3ddc1e883d50aa639a2119c6510c9a1b1c3c887651f3a002c5ad8c87191e10bc6058c7f0ca2193433a84c9043a146428d890709520f54645417980162d6c6438c8f085e3144033806d010e19443268179017a08cc0b5ce5502d63222119c00b16b61974646821d08720f542a98f0e843b323c6428a0f135105e6647842f18a2019c63f86c50d8e1e7c3c887350eca05e482d8391141e0ef20bcc42f0cea13247c48518814f01b42f280a7191105ae0718b95016b013477240a7990e002c5ad8409081e320c5ca80531dc9021e043829f053a3172043c7c118fd01ce124801303ca05b463384c918e5002e0398ef30016021c10e8072801701cc043800b205602d41c48f111e06029c3498ff71855029e04380730712204400580b501260adc0378eef0c9a0d941b481cb01b6112418c80a717c606b465540b580e6021c005864d056e0da418c902b014e3cbc132844a810f01cc00586510c9e02d404b80871d8e05f4019840701b23e4a043c0b5012e05ac05380ad016e01cc043800b0ca219343278c09181a05e460582b306ca0da412e836b05ee00d41ca840682f305ac0438c0d181209040398179046626747584233814e02b405b80730016193420140b580e6002c328864f016a024c0be80311ea6194405a8093001605f400f803102d601cc0438179060612fc7888f030d26084c61540bb8f221b4205ac16b014e02b405b8073010e002c031864d0c9e30246068241016a025476d82b304ba097c1b2836903be3b3205ac087014e02b405b80730016193422584031815029e03980b50176029c1c4821d99da204205dc0bb00e5029e05a80970016194432780a702fa00cc20380d90465029e05a816b0c9e19447428073010e018c6048c17181a090414b80a71d6210cc2be8fbb1002398a05ac073016a02ee13b8ef3110502d6039821d0016193415b836906320d94815806f0ca20c1405d840501263bbc7e1817f0712204478881cb1e06036c26280b5052a1a4c5de83f90582055c44f40b5816a021c0bc8bc118f22e6401e8157048e3f9a262cbe3052a2f7a202c073010e302c14a9022860b01cc10e800b0c9a0adc1b2806f00c6194418280931dde05f47e180fd0396036c2108405017a023404786a0880b01cc005864d056e0da418782f700c61b143cf86d7080a40140a3440580e6002c32682b706d20c3c0438fee87133bcc039430580e60874005864d056e0da4187808718210876039861b0c1e087413b8ec711063a1c65b8379064509de0728073010e408a10ec073043a0a4c13b8ec71f2509de039800b0c9a0a4c1b2808718120a5c7f28c0c843b01cc00586510c9e0874049817d00623d4c13b816b00e6021c0bc864d060a3ac425f8fbd0b8609044d14305843a0c0e0398ec705763e4a13bc21d00e608cc1598277011a023c6434277810e05e40b58073043a08cc15982bb097e3ac403180bd0d821ebc355858d0b1e1a3c63342339d8e3e4c039421d82d601cc19e8087181a3064604821d085e108c7848c1a843b09040438c19011e01cc00580630c9a02f473186c50896302c3cf82bb0dea3e341b4416b80e6021c005861b0c1e1934156836506d20de47f6832280e7021c00586510c9e01cc609809302fa00cc0b5840519a905ae04380731fe2304c3288093001605f40868bc702ae03f401280310606220c0bc808f02d631748158c7f0f36163c66f82b9046608740d68cdd04cb11243c2421d80c6087405e423388421e1210ec0630d8a1e7c36b8233028d05ae04380731fe2304c005816b035a33745598f11213d05ae1818073192e021c7f88c130ca2024c005817d021a2f1c0ab88831eb21aac3d786c1052e023c031864d017a1084216857a80e70c0c043800b0ca21934039816b00de40ac3cd8ced043a193c3288e85012e021c005865b04ca305c0be80331e6d09963278651012e002c13b8265204205f2132c0870016018c328864d181a2f547938c2301ca10cc05e86c50f3e1cd4132871507120eec24b8535184109de00582650e2a00cc0a742658cb63c920b5c65100e6021c005864d02d6087677d816282d70c0c625864f0ca201cc742809707de021c005816b04ca305c63180e51d8e05f4120810d0b1505ae18180731896029c3278651012e002c30d860f0c9a05ac763817d064e00cc20386f7086e11045fd8c6b1a26) (q (ReplayFast.packedGroup 6 0x69c045800b06d6029c5b98c671942341c03582fd00ce4164620823d058202d45d341539882328432f864d0cb6321c1449060814f01141b580870016194432680a704ee096c5ac8c7300d6132433a886f016a054a12dc27701ea0dac0338153072a002c72b8b7d0cea194432689cd206a3f120a9c42f01ea025462581a70116197c32d864f02d6034406280d502a60bf4148830504b50b0613480e11d89054e0058b7d1f9219d405e86c70f221c8c1a682f702a60b0213bc0f506d6312c0d3808b00162e0468f806b05fa416413b80b5175d09de62680e104d20b1207ac0950016193c5af80f305fa03d4119c021009a307c12d40f5801639945af40a7808a021c00582c70592029c07a8b5918a231cc201838900e63f3a053c0450cbe021c30d860f0cb6030c0d981c5064e029c16082fd05123de207ac045010e0b1c164842f0c36183c11980f5064e0e5416040f5885e08cc0768091010e011415e86510c9e01b406d80f504ee163c2018073152903d60058b5b01ea10e4201423380ce011416380871896069c045800b07122e545ad80f501c2100c21c823301790b26005865f0ca2196c5c08c8f1a3e0bf42648289189a09844f942c780162d7c63c851708050b1663a8c4d00ce08f476242498ca2193c5348a6f0992163c68f416b812a197c32d864f1dfe0962084c43b0bdd041e04586ff03da09241318bae810f04243278087056a193408341098cb6197c022864f010e025415a825904ba07c414880ed004e008462581a70116042406d843d088e3d9c0b58ee5056a193c04a825d03e2096412f800b16b23c647e28ec282d7002c7728b5e810f1934327808701aa041e06b85dc814f0114053838902d6145c08340a78cbe196c146861b0c1e0c9c005865116b631e46288c8d17be132417f830313d1021e0228c4b034e022c005808716e6319c643806703ca0e546438ca100162dcc32f86510c9a196c1468ba704c603844f9824913fa1bfc3d886c3017a14546838e551a02109467984190796339a043c0450ca219340438e5507a2145c1c48395014d01ce28b80f90ca2193472a8c4b034e022c32f865b099231cc03380730f621b0c379871f07e202f416283f7058e0b2476582fd06860a244fe43f78c9e0fd453742c580d619443268e551896069c1b5834905ee054c203407381161b8c37f83f900e5029e328864d1caa011462581a70116002c5ac816b1cae2df403381e5085a029c3d886c30de61c7c05e82c5092a29a417b82c91d950b1603681a7011619441b5834905ee053407e816d0dce1e443818249058a265a1c4c0451896069c045865f0ca2196c327828d09820e2413180e113e620244fc84c907ee31cc05e81e52091130600586511cae13045a1451781f219443268e550016197c32d8b5f1956132441982fd051230bc4f982671e462e621e8c6510c9a395462581a700162d6c63c8c51191a019c21684c9072a002c5ad86510c9a395464680f901162e5407080bd0d8e1e443b2857503aa14dc2a885171916122c1e88c848aeb3ddc73344c58d8e02f2043c045010e131c20144bf88463ec2202c3f513e5100e1ca810687f3097c7bc8fd702fe2f440808166872b01340358ee4820f197c328865b051a041c1c4840f194a344413184c913e50e2632f865b051a19445cc8bad099227cc181cc2b05fb014473340879896069c045800b16b22ddc5ad8b5f00ce03a421181e5017a1b0c3d886e30dfe092412f826304c22d0c5aa809100ae3f5c0768b47014604040bf8166808b011460c8087060615d45c4800b16a210542078c1507ba306a043c2bf1f2d011602280870c36183c0d9832719660e1419442d380a23a22022c087036e011210ec58f2095011630d860f043a0c9c2f1804507ae0b0600586510c9a2d645a68b811cae2df417f8402820f32242078b94808b022c0438f670bc63cac1608cd518ba337c6698feb072215f40d98bed020a041c2c78c7f1ee6406461b804500321a443d887331eba3dba083c5e3020e13240db8cdc858317b430780870bc6186c1608c671a163e440d98327072a2fda160c087036e186c307821d064e178c16080f50aea0b4c20284bf09920fe483d8494843b06cc04340f5843a3232043c08700160e245b34087810e193c04a82a904ba009c2ba80f5098a0f5c00582fd16e5131607d843901b50e2604380950c9e0aa41c4825c87f30bfc1fc44bf8aea091425f84c520a2103c63544bf8ca2193c25f8a4c898b15f467b840f174512fe1fa8a5e85a7344c2078a6c81eb021c32780950552097401385750bc60b4c07a830485a7002c5b982fd05a6112e07d840b8876036a1c4c0f507110b4e00586510c9a2d645c08b6f1cae0b4c5be4405a0ae34421fccbfb081e2e1a1c4c027060b008404242fd80162ddc2078b42810f193c04385e30606069c7c28cd518ba31fc66f8f7f0b1e1bc466940878016021c2f1830307f20e2403882fd16ce32cc07a8385060a074a17ec61b0c1e0c9c328864d05fa319c5fb8d0b05fe28b433a86791a0d0bf61da861b0c1e0c9c328864f080a0bf42058a950ce6163c17f8c7488170ed420286510c9a14d420342fd8c36183c19383b5088a101c17e84951f9e0e146674407899241ac17f8c72880b1944326864f144628a4264858f0f8a347a1c4c3f90bc6193c1c48cd518ba) (ReplayFast.packedGroup 6 0x52a0a4c0650291051e0328146849f023412743fb811e0fea33bc6470ced133e32584ce849b023412641ed8c9a07b236cc7a70ee91a263db86888daf1edc376465d8f3e1972368c7af205d17963d785e48d8f1ebc3c546c58f5e1cf2361c72f0e591b0639787188d7b1dbc3b646b98ede1d4a35bc7970f111abe3cb87808d431e5c3bb467b8f8619ea34fc7c30f051a6e3e1877c8d331c9c3ca46978e4e1da234ac7270e991a4e3b387928d231e443b2468f8f221d6a303c7b10c0d1a363d886ee8cb31efc32c468b8f7a1962344c7b50cb11a1e3dd86588d0b1ee432c46038f3a180a33dc7990c05006634f80188ce71a6c00c46718d32006232ec6950031181e34880188bcb1a3400c45c3834e0a7c1a445a980ce21b22d3c6470cf516967f18fe88b4702547484275812a09d21ffc09707fd02ae04880aa8803025c20045a18c9e168a11dc06f047508e6037823884bb025412e4255812a095212bc09504ad096604a82588b231934345458d8c9a1a1a2c5c64d0d0915ee3268688890b189424244dd8ca213722bac64f0b4d137e32884de89c3194427044db8ca2136a0aac06d02a902a604880a8829f01b40a744898c4a1222241c6250905121e31284868a2f193c2d245158c9e16a2271c64f0b4105de049817682eb024c0ba417b812605ea265c65109c5058e0d38162898f002c7ca44c380de38ea260c00b16f912fe0058b72892b002c5b7440780162d7a202c00b16b1100e0058b4c87f3002c5a843f780162d9a1f8c55f006d0f4619a8288878706cc7d5424780da06cc1234389809a01b4772434d847a0b32182c70905990c0e2a58db4814b024407680a4859306dc2a481d4858f15240eb425b80e20f0a124c1b70a6908ce2a4821d836e14ca0f6c5cf0d1505f63b3872482f319ac1c3415383563b8a0a6c7270e8902f63d786e0810b006480986f8808b02140228093001619440d8817d004a007c7568b7316ce023c0d88eef031605fc7888ec7001619443268b5f169a3f245a18b47053201940d58043029a027435c87b10d8612fc05e8b77085a39545be414d8016097c1318fdd16b5021604282ab00de0114049865103621a5a05ac033076502163288045012606c40be801f004a03dc763861b0c1e0c9c00580b5010a2d9a05ac651012606c40be801f004a03dc0b08ffb016a0214083c00b16c502d607b8385010a125400583f516e5028e1058e48808b01140518c1900162d44079806f010a01340298b89082a3052051c0a3008a002c5b380f319aa01bc042804d00a62e7c20a8cd0814708cc022806f0c36183c0518107066605e4190814d016a333a0a6c2b900de186c30783210471041e05180f30466011481581530f36069c793806f0cbe196c1b5838705fa0214144801f009e01347bb8249029a0cbc17b83490e4a1c8c38f87670f221ec437487430e06041c6508bcd174e30ac0c08930820f069c328864d04b63d2c72a821d020e419c84e410783da32bc62681e3020d096e0d3908f09923f3c84e414d80de06cc189814c8493028c022823580de03cc0428021057208d2051c23302a60114815800b0cbe194432d8b5f0492028c12d899714d20b0c4f9828904cb07bc162425b8016099472b40a3808a0b1401080a28493002c328864d0cb62e04798825a814740ac12480ed0122002c5af806f0cbe194432d82b9058a07bc5aa828904c2028c4f981c51b72395a162c2b91e6509260058b5f16e6197c328865b0c9e0a345a18263080a27e2119c045205601bc0058b5b01e6321c042804d00a62e5420a8c8282a7011481585e31e8609241198152816b02d465f4233855601bc848823282a7069c8158f2700161944326864f16e62e0412d858f036e395454a81ed1efe1ec4361815300162ddc0718b430c9e2e042c7884501ee0aac037865d0c0e186411a8021006a10240528b6b032a0f7c24283b2849303dc022902b00de002c5ad8ed7008a002c8158b5b049203dc155865f0cb60b14022902b070a31f2162c28f05c50b060d980da84ef00d41d9424980de0144756423381ee3cfa10ec423085e344a0b5c0c3018e14d20a9c64f1e5602f403488430b1e33fa039cf01049d01160398045181230340058b510cbe196c17e8233180e302c144823d01eb09844b84087812a392a039c0450ca2193432d807319aa03d4798808681eb021c0db84c6810f317466e84c9192e002c5b382fd186e08f41198c97186e197c328865b18fe0a24130897480e7021c022865b0ca219347988072816b193c10e40a78996130c7264073810e0114005807316e6342c68386750466002c5b982fd02a501ce0538087008a002c05a80f500e605ac5be823381e601ac04a864f05fa08cc042416b885e312c0d386510c36183c32684c90cea12544388327036605e4045800b02d603b40e981db02fe065429b8b470a3204043b481690e4e1baa0b5c6510c9a21bc0b58fc9018a02f40ed86c70a6e1e443b2851880e7011404380f5014e02d4328861b0c1e193c12d82c1191a100c2c7838904922a547f1827700e50b060228087014e02d42648fce84ef06cc193425b8016395c7e78b7c81eb03d416340b59896069c045800b0c36183c5c08caf18ea347c03580670992125417e82f7064e31340d98e6d03c208f40bf822b0df21d9c374909502d1029e04380451896)))) (q (q (ReplayFast.packedGroup 6 0x3216152822c990704dc0988505090531fe06b80c703b531f61cd83fe98f318ec2c644d789ae1a9a63ac4c902d931ce0d782a7214931be0d28105029531ae03281ad1fe5319e26c8e5a98c70a741184193832604ea62ec24b0e0e1a642e34c55839a190a3b1c4430b360e9420046b78d6e1d8a628cc511126049c4ab4c51824604a447347d18fa204a43eb47eb8246049c3f54c4d80de3ccc01680da98971e8c3b98568988b15642b44c0b8bea17dc60548418c760d542bd48198bee18fa405c1b5170d02d600f80b481972fec1978819019600b411d87f51016089c420480b9016024400e8095005a37e46bd8267042e3782620c757093530f604b809309fe137a61bcc371aee10246b94c37881e10546e94c2b812200ac00e8093181213fc615468b8d1614f2536c62d14d91ebe2dc87ae8c07180c619c6b908f130be048802b003a024c615c1370341305627d8c1498470bc436087ad0c81203e2d9880e984312e42414c1f8ad6306e350871697f70cd4048809505ba2fea60cc2e702460bc260bc2e705e1305604b80930a3e137a609c3f50b2530461fa84cc9813025c04984fd1811303623084a508f5302e23d82f10eab1b043aa4c0988d21382603c335180b024400e8095005a300610c828e97f716f41464bf78d0e1a842b44bf3851e2fb600e802d043107ee0fd863e8f5f025c04a87ae97d318bc184864103f707ec3d64be38b9e17ba5efc2b117bb07dc7994bd985563cd25eac1fd03fe188a5e9c42b07220f0483283fa8bcb019c0f085e497a310bc1c8857d07812f3e2be83be979b023c21686d097970a8c0d78f70978f03940738df097830154077c0ef04e23e625dec1bb02e92eee07b8bb3836a036a5d8c0f7175f06dc06d4bad855209b45d4c1f104a92e9e0da82ad06fa0d7a5d1cfbf0f412e7e723863e973b103c5ccc4091ac92e566b6815b1aa92e461ff8514971f03e40768d6a82cf0694082816697130ab41af468b8d7a1a2a3b2c0490ec92e1e04a82b301b51b3e23b86cf00f92e0607f81051aad1b3e367812c96fb16f47cc4b7780ca39725b9c1a502ce324c0a44b6f80be08625b5c05f006d2d9e14a81e304c2092a5b1c1b9022605525afc1bb05660d7a5adc28101de3e625acc5570ad52d5623084a108f52d46280866c969b1404241413b821a05d209ac13b003e04d25a3c46909052d0e36c878696570ce42de866c964f142c563c4e70a792ace27e8469090928b62d68a2c8bfb1d3c3b985690bfa11e2557c469090d2aae30082f08ea31d843a8847a951b18a43204a2789e6289a0f5c2d703d52a062eb85d5038d29be2eb80da839b406c1b841c7839a071c06d4a6d894628a2534c33d06e1298632c85f10c81297e16e85ee949f0cf4523c5cf0b1928b6047808d0b2d28a68058640944f022c0448186944710ec22e80da8b2f15642cb4a2180ce1ce47b68ed91ee2003c1164a0f812203b406d49fd803e084a4f4c0591dc127861de873100fd102e0db80f908151b9e03284970dce39e40a549cd80820ef4398807c93530ecc1ef84fd090926760ba8eed0236136a4bdc6ab00fd25d602c8f9887e315841f84931897a14b244fc43b0a6521be07b886e9107141433648818c76162a439c08d053e3bda039c08d053e01ca437c0550e5d21b61c1866c90c30a047cc48439cce06cc00f814e903717542c547c5855a03dc3e2481188c61332404c1e120ee2006759822a8f8b0df417147c380da06fc06d47c18a96076a1bfc37f0cd91efe17b8faa8f7b01f43ddc6b50f731a5422947b78bb2162a3dac1bf055a0de4188835e8f6316e43d7c5cf0a2d0b0603682c08f4f03540e945eb8bd619b23cfc5570add1e761508f708f3712f40b6479983860d7a3cbc0551dc11e2e07780570f151e560d381668f2706d40e94791867216f4147444b855a070c225478b84fe3e623c0c1c30f011e261c583ba8f0b174406d431786360c5c3114783888a096a3c0c2bb1b711dfe2dc85748efb02f40b447779dce08c23bac1491cee19c23b7c19903360a162f3866c833b06743364283850a0a0c336419f81e2067c770476d8da21b2c355873b00fe1da600483ba8ecf125c0a5476588ee04b23aec17f026102ee05d86708eb71a0c1b047538732096a3a6c02704251d1634183688e87015c77041f383e6086a39fc0511cc91cf634183648e6b0dec194472f832a3b82396c04d1dc10a2e2dd8288850f0a2c33482868e4f0134392c0ed1f311c8e15d835e8e3f1d74266471986d60d7a386c0f11f311c2e2dd828c873f06640cd866c873b0e7c1ce86228e0706a436846ff80ae0a147cc46f98216053a052c055032a029237bc5a90de63e0c12743258066053a18ec31d0c2a0c9237acf6907790e5e03383968de3019c51046a98c8e1aa209ec42b0279060e14b81828d3b01a434e46ef811e419a376c08f20d10bee15182fa8dd701a47e946e7885a3d72371c0891fcd0d8e32383628dc3016c741400b8016395a31ac6470c6901fe031807e80f7018c03d408180c6020203ec06300f9020e03180828b2f19242cb45958c9216522c9c6490b25133632584cc82cf022c0b3422b80ce08aa125c08d049505a6045816882db022c0b643bd80d20ef204ec08901390eee03483ba878301a41e043bf80d20efa118c067046108b6033822c845f019c117414b80ca) (ReplayFast.packedGroup 6 0x3f8e2fd85f7145128f6316862f14793f861cd84009fbf117c3008f2e9fbb081c1774fdb88be120a797cf2f090d29262758a489fb308047d14fd3840e3dca7e8cff919a739243d185ff19a5330e2fb8cc29f9f192c8064e638aae398a7e6c6470c5216cc2788a289837306c5ac42f3841a0bca79bc50b1e6d3f2e106820b12ed3f26106820b12fd3f1e289850b160d3efe315862d162d0bce3428e970db20bcc7df856e9c8f391c31e4fc3823e305a7e0c207139d3efe1d3811f090d3ef62788fbc925713e44954fbd89f2259a7ddc4f116693ece27e846900be016c2434fa78b5a3e9a52fc5bd14bd3a96752863e973f16b45cf8c449867119456b477998661de27d8c46115fd38f63608e3c9f4f1564105856a99ef0b9c67b4f9f875617f27cec51316053e5e7888fa49f2b16bc7744f9389462c227c8c12718153e362d986889f17330c5ac4f898f46048c66e4f878416260234dc69b0f413e062ab862b1c913dfe17386390cf53df660d82f49ef31b0c7fa4cd599aa38fa38bc2e71ef21c5c1774f798ab21a842b54f778b1616fc2c94f75889a16fc2f74f7385ce0bba7b7c55d0b82164a7b5c5590c922fda750c2bf1d41285e2d985b7142d3da630984dc9ecf12b47b2c12918153d8e27a84f909e22552776c3ab1cd9302e6058eec9ec316bc76b4f5f8c5618fa7aec4011e2310dc7884f5b84162d627acc6470c523d5e2d9900c9eab10dc2004f538b66312a555c63b0af511f6555847c9e4f3c9c5994f518b6628a27a7c50f0d153d2e32485af0d113d0e2d686889e7f19242ac85ad1ce339c42b54cd585ce335279ec2bb0bdd3cee38982f105ce289279bc50f15f13cc63c386d918893c261a18f089d2318b47484f2f823e0bc2796c2e705e53cae09382f09e53407c32046a5824e1a922cbc5ad0b2d3c9e2508b0e9e4b0ccc6184f2383d617ba35cc6b90ef13c1e22182b504ba00d436447c79e0e1f1a776c6410f461c4c3a78eec9dff191c77f4cfd8d121a143d18e9719fa18fa78fc71105dd3c661ba901b0c7d3c5e01182189e2b18143364f11888617ba787c2db05213a36746864297472e8c3204f0d8d820bc2784c1cd1c7d3c1e3d28ff89e0706c40e94f018d0a3a5c60b4eff8d12407223fc12908fe1d563aa82f49df707dc158825c9def129c4704eef83620762776caab08f53ba6323862914513b5e80586429d5b0cac6624e91894e28a2678c00b19e126a602f89a890e7069c4394073834e01ca600c6611801002607380089797019c5e546e7835a1b9a1a7c29f069d04f6073813c830703940c14b5589de2d526f6c0671bd931d60d48c7496fb03c45be4bcf88662f3a5ddc2ad17752dce0828b7299130a7c5db46ef885e1bba376c42b0dd91bae15086ea8dc700ec3714c218a023082430c05f1d5918d60de8e908b33044c64444c1868618d224ac0f110c1002e067806b00e2125432880d30c9a002c29a84c089af06f426b4275856609d20cfc055033d095e2cc827b1dae3e64010802304ae03642004ee58afa1a7276bc0c5018e095c01a84009d9f112415a80da9d9b047c17a4ecb8972154a764c1ef047530360938c0c9d8f0d5463c4ec1841216d45ac4ebf855608e275dc031003e086275cc1ef046d2786072869d93c21a72631c1e518c53ade02d81389d67140424244d78236135a758c1e1054608aa396c0eb0e593ab613690329d5311a426e46778c5219da440c36511020d7a748c44109b214c2744c0f703a6076c1718b2b8a062caa743c6110c12185c30e81f91d0b0aac7994e83811604140d28ef495cb129425484ab15c939e673e81d29cdb16cc2b44c4b8c56155c625863e9cd3033c060818b03a9398e2d98e489cbf155c31f87a30ee642343298568990b15f46424e4589d2118c23c46779c8a19da685c1e11a1524c62a389309cbb0bdc5af471d8b960de438e4e578482201272ac6130c420c9a726c1ad092e05221b9c3732036190a725c2f7065938ee0e787d09be3030400d8f988e9b006c3a64ded811a07943034dd3997619b238ec66f06cd1c560e783328807033c012818f02e9002e28380d3019e01b40358029004a194420187150e3a125c005885a9b731ea43214db583c208aa6bbc18d1dc135ce31686409aa33aa431f4d4f9dd20112693c1e5072d347e60d85709a370a747c04809847e202268bcba31ff1344e1348ec29a233e6c1164d0b847a322a683cfa1182d3416012801b0c4a04da680cd4f082a349a67fc59f04b933f62fb82f083d307a40f3867a99ef18f433d87a099e71cdc7b68e771ee200340a44cf1804a006c3368337026133b62ac85ad0ad5339e81d86f299bf0a8c75e4cdd8e260bd266dc6010bee126266bc6290ced32ee0698029197533563d18cd38e260bba65dc5b90801278600b800713c11fde65d87f699a31aac77c83ba999f01dc77a4ccba0ee1aac11486d0939b0e2c4e64cc398360bba65fd075059932ee4298227103932de038806d00d63544699848f1a9932be06780c103b532ae42f881f044e1fea652c2311dce052a650c1db066e075264ec71305e11fae13682e28fa31fac3e84c978a5a15ea406c20704162032649c4ff0cd9323e120823f1bd93236037806d06aa0c725aac12716a930063328c0080131ac439b83bb001201f2645c297072d1a7634e822c991306e40a74c8783c2)) (q (ReplayFast.packedGroup 6 0xd2c114449d8252305a248c6270ff621741058e6286970d2c1dcc4a709661f621a5c63b0c4e184c32087a30e260d2c1dc84910fee006c0128131028a1f8460b87d109fa121c1d38f530fbd124640f87d90fda0b9c1c9434b8c76141c19b834b0922207c28488208923141c19b834b105e14240a287dc877320bc284883086971814309800b09fe374c8254229869608a21c9c4b3210d0d2e1c987fe83f71ffc0fd834b0727143c425434b83f608a641a886683f70184313863b0452207c1738cab03f60c2a114c63b0cde141c3ff80610c4e129c28885090a1a08a4411886b05ce35cc5f487a30f421c4c38d830b069611841dc885286970dac24882a30eae127433d8393077a1cdc82a834a89230a8c036806b16960bbc1a5823f03c2344439042298ffe144403084a70cde0dac313806d00d6124432087a10f561c6c3ab86bd093a1fdc173830b17d215dc113822919ee19545a58c23069600f43908fb500fe039c2a047f78c762052248c7ff0a1218ec283807100de01b423084911b7e1ff41dc87f68ffb01c4036806f1b7e18ec41082270ff90ee63028613077121ee2be867690f32e8c17f8c411ae5216e03682ff1b991f3e3ff887b0a1e142c42d43b989fa136c26e8cbb10f1018606980cf00de01b4431887d00c236f443b85330c76209c0a287e280c321f440287e300da01ac00d802700c234c411f8225843236ea030c8630f9e1ffc06980cf00e201ac0308145027e050c4138c8d10fe14cc4bd8221044a35141dc8e2690fb201443187cf0ffe034c067807100d6018400d80271a6621fc43e82190416370c1138221044a209c31d87e30a6625ec09f81431bee0ee469b4dc381a6033c038806f1bc6125c6f385330c760cba667c5051d250ee61db83b900f2333a699c32f0ffe034c067807100de01b4035863b10fe14cc4bd8dc11a6637542be82411bb6178c6e1497b910a143c43148798016033c012866d066e05d243bc07100de380424b8e088bcb00fc2f2897a90eb0f7c24347ff8ffe21e443a88770aae18ac2d980a2810b07840428eb080131094004434f834e0d3a2c9c5ad0b2516562d685949e0f167c7834c458b5a3112847c64720dd2d1e27e8b469997019c66540a78c96029a79cc0651e7133ce0328cf2a11715f437a8c8485b7010403e42d585b60b5406d4f4981f23d22844c1d120f907360e6863ea10f048c6114a6f8baa29ba79ec2ad1e7942162eb8590a107148c40d507f855e2ec283ec35906ae036a6a1cdab1a86055c6e54f0f813e3c3a83dc093012e138283ccf050d5941de2788e908d4f06c435350739f4a0112833c5d320ce17ba838c62b1f413f9e7f38a12a0df192c54c506d89e213ac547506b8b6e1a1282bc1b520ae076a01bc097006d41a627a8992a0c70364831506785520abc2d0506585520952775c0d51dd5418e06382e2a0c3178c2d049fd806227f257fcaff07ea2c6201bc39b006d417e1cd8f1107fd417607f8148a0b70b74148504f856609727e3c58f04953ec61d183fe963f3f1c57f850f163d38566a18e150482381a0b7c16f03660472619c4ff08de05cc6198e759fe21382619c4ff2096137420081731ce92b7e6198fb115bd05c60b884dc9a6b413c5384c8f807a01f246bc8d71a6a323c6f050598646045c3115057818a030c1b25053840e2682823c06f01a2411a7a6c0590e1934ee0628f4c91af34ec121823d1a7121ee43d88710a12219a456c8d711591c5e38b88ff0a2623ca483c9070a1223f269dcdfb191e34ea828c05d026d413e1a18a2a821f043c0888622a09b0bac18f504b89fe136a41ac8350a1e20ba824c1e500e5411e03680cf06ca0c724e2c62d13893fae1998feaa08b18fc7fc8fbe959b16ec19c864f0a0619b23e3c7c719ad2aee04f828c91e30ce404f82db051922b64568aba91af235c25188d70962236246fc8df094612c44784ac588da10024ffd045094612c447c48d7956e12ac46b48df91c612ac56648ad958a129446f48ab9156128c25888ac915727fc25588aaa08b2b5425588ea9167280c50584a5116540ce27586849fa308347e8502fa0060fb22c9c5590b252af62318461157940a627584f515bd409e291859095032a042c54c3388c630ca812c5050909408e48484ab1605408625384b311e9407e0a28be6a03b129c25988aca0370cf45f44cc3998615aa7edc3a71fb54066255890e8adf16d42b74ba38c522e8a6dccdb90ad5310662087a08adf083434286d91d2e0bd4177811f0bfe15bc2434a6d89ea29b2722c6b91c8936e63508db89e633cc42ca4cf78c5e33da80bc4b1094623ca809c5d70396036a38fc71f0ee1404627589c69e570b9c7954f87841a3e1a2b7c3a70add1c5e285850f11e116562ac85948d53082c38b46318c621aa2807c64b0c922c82804c2270b051ade35b8592a00b22c40a28a06942f16bc50b4fff822e05427fdc4411f493fde76f87329fd33fa42704ff1888210027bbc5071eed3fbe0f1865d0e022eda7c8c4b11f213fb6283857a95b713d456d4fe38c5e4032392c72503412b6e27884eb15b5298653086c11fc60bba40cc81905dd2b9e57384b311dd0c1e173862f060d054e6e58e071a8638546d58e1b05460bfc0ab80e502a53fae0a7831c9fd311042994fe7916612a45054fe5889239aa594c64b0c922ca2530c7ad14c1) (q (ReplayFast.packedGroup 6 0x37366228b9f0ef617dc7864dc39c8e31126e0c65716a936fe326866c9b7713c427c89449b1f0ba409082f097df189445b8129110d0bbe1778bf117de039c4e64d8989b239aa6a9c5b30fd9353607380e5194534de83a82d085df2fe42f68be083cf07840f382ee99af2bb410589b899a718bc7d08f72911b3f2c7e08a108eb317fc177456d9df21d62239c47319ae12c4259815d1a6e334c672888d072a073c2b6833317360fa46a2c419198133963128ae1041626c2669c0f319a6339269bc47319ae12c4259815d0c4a2d84199888d039e2b3a66bc12719ad34ce02f8d1184ee0862672ce6505fa014c61c4cd78c4a29fa669c39505fa2e2c1f48419188515b60e78333196a0f8c5b0447391f6189447088f508ee11cc2b688f68e631cc412c4cb7a0163d7a5d1c5b5174515b62ab862b0c7e397c3d182ed0ee615b2446c625111a32dc258812312a1330e355807a997f155c5fb4cbb81ce0b6a620c1f1006d00be0178c40990316b47b54b3f8cc218242d08c8118be33946708cef0b1e15f459f4cb78c4a2b5c0948960995718bc0e6495b824e256a64ec155191b00c411d4c418c4a00741d9490f896223d2446c625111a04a447049078cc6182c066907b0a591c5e38b8907121d18e631c90089847027c14841f589ee07d2441c6250672220a104c20919d930461ae814e97d30e8c26a86c8837f0c7c19181bf20b2053a5d1c20d0fd917f62fe876a96ab082c3f64b4b8402392258ac0f303a92b1e224907e93c300ec0574835906a090c165497b8c5216d47e849198c4a194427e866c9167142c66b48ab8cce19ac146471f89d2118c2ac83ab1cda0fd438f488580ba120a43fc465182121f658a8919094a2bba43dc4331dc921e615a825c90e341f42bd486b81f2154a41ac03f1069217e01f807c90bb08e4799831503f1216e01d809c820b04140a4485397aa0952425c4bd107b110463e483997aa168a165d075059520d6121807a9063123c25a482f807601f2416c5ab1451209e0e08faa904b10a42198d889047023414a82611d89013e0278136904310fc1d0825a8023004400b8396900b0e6c7f845cd886a17323ffc06500ce0c2a1e8c5bd07a11ff627d851f09b91fee15c82388fef049c64e47ed8fda17cc66147ed99a618fa3f4c12909ee302a3f3c0e5197e01fa3f2c50108b23b2a1d2c61d09ba13841d28ff08fbb11041ff47d5915622ca3e7cf110ba2138a3bbc4f91dfd1d9e27c8ed6806f017c01b475d852e2782367c5b3167519560d8809301f23d12319c1b102e917960da8ef0815f018c05745c582d241e403e45a7835a123482e457388621e22286c425091e1e2224cc0950562036a12cc42b07220eea0ffc25904aa07fc2714493807a1b3a1bbc3770cd912460d687668773173c2d0422989fa3aa2030c82f0ffe08a41dc8061028a1f52233ce0705fe386a1dcc4a70fb90186030822905ee01b41978dca80c301843ea43938b7a39fa112c33d1fd907a6072807e80c308a40a282f700c207a4037806d00d60cbc4028d31047e36f20f4c14505ee01b400d8027065e0892030c22905ce07a40a2849f00c21ffc7208be90f560cf435e857b0a0e3a7a1a4c23f0bc908a606780c103b60d2428380cf01a614b40f487ff00160e4c3e98827095239043d187ab0e9e1af45aa8eab103a1f9c31284fd04510e4e3ff87d500c201bc0368355064e0b9431088471c8218b41c987a30fd21d3c27f8b55105a1894005806f00da0d5442383270fe2390431682e50f460e4c3b987130fd20cdc33685ab1e5e0e9c41c820b0ae10d260f48caf10822052114c337045219b20f4c83d077201840f48847105e0d243ff80d3019e14cc197884b093e35cc3d087571c861e8c389862d00e201bc03686470a1e169c33b833d0b7e0a9c2e2832705ca124c2be84911baa12641f281ab08ce38d4073850d02ae0bc2286c7c91e710ee60f48847105e0ee41a4449380e201bc0368e0f1b8215cc249867a87730bdc1974349893e1ffc6b987a11c86034c067853307720d2442543b9893e1ffc06980cf0a66212c6b987a11c8601c4037806d0a1e169c7138e09067a21ec18e8822869301bc28786330b4d07a61a480d3019e14cc3ff807100de01b432a86470eba18a41dc8a8d0f42390c417850f0b4e32dc71b8e111bb2363c28682a3092621ec07f81ab02ae051c0f4877687730ee43aec7ff0eba1f74431475d8caa0d2406980cf0a66218c3ff807100da143c65b8dd91b1e055c3f146558692219c3ff87e5095222146b987a30f561d3c35e8b5510ae2acc3e78ac710e10d264258025003604dc1a4882e8c67216c70443498fda1f3c06980cf0a660d2406980cf0a6632dc3ff80c100de18cc3f184a91c22076c1c28e571c3118ce038806d1b9a38b42478e268693009400d875d004a006c09886330ffe129c0378e1100da37640388e37092621e406780c103b6062c1b58ddf034a041432a81690dd22e8c0be82a30691195625386330ca91fb623480d3019e14cc27e8e6909b91f7625487e280c30184657472188660784845465589ce1a8a1dcc3b90ffd1436037806d1c220bfc6ec434b8b3e1002114c5ab09e21a2432485b9104907ee278868880c301843ff822903f60d2a248c07100d635342be8d52869713c431386a284531ffc253849110bd07ee3ff806103f6) (ReplayFast.packedGroup 6 0x357c12180e905362f7c16682611ab9321e0798b8f1a42090c607c03f19dd22461bc8d608c6b05546aa450d846a356c14b806907d60f8c6b68d650716358417e8e671ab200e41f481e1047a35ac21280e90a1a3a0c39987391aae3e0c76c822b05ee0bfc6b1889106f62d7c6ae42358a6208d46b845318b7e14c46aa8c0f0c6a357a607c3e31aca10cc68487890e723b6407982d31cca35640108e85170a2e0c6ad82a50afa07841188d6105fe0e146b182ad0e9306d4744463581e6399407983e31aca3424219806b004601446ac86351ab60fac6b683e90f1235ac3998f6d01d23e0c3a4845308e614e46b781b708823fc424c858716ce357231ac23d15c215f439c8ed9190d14c66078d7101e606cc5c28b830a62357c733801d0c6a03647448ce3870a358231ac06b205a338c6ad86f51ab914c66b884331a1203cc1f18d6507160eec7b68749089a06cc1f580e91ada091c22984730a6e14e40ed81d51ade3b1c19b84410a6218d426881a09a1334244218d549a13123c1f58d6c99df039c03f434d84c20d32672c3131ac131761508c5c99c30e441c68d670796359266bc08d1a4d32f611e82411ab23484658cc03181f0fa46b54c0398020bf46904c0181d20a94120887a97e7161c2e34bf19aaa2e5475e4bef97be357203ac4330afa079404682a500ce422c1de87330e723db476c86eb05ee01d44128f70976f2d8c6ab407580ea37b407e8150904b068c7d546f587c635941eb83e91ace20942be838b0dea1bac17b824695c315f41c58433078122460f18261176d042606d8a6f0212206a3fcc6490ff1222e4458891095a225a458c5b711611a6e25884b315c116167af869b0b092f6e69a8ab490bf38fc52e45858aae16120b8c4ff02e11fe63258a948d7f2e746d9447385de36dc20a8d6a85df10642048d68823b04746f482991bd5047614a829f1bdd027614c80ae809f0b7404e8e1905ba047402783eb1d59013e16e811d0656091c5f2804f178601ac239848f091a32e466481b705dd047616e8333023a0fac662411d809e2f0c035811d08e640f4302860d17ca0c84247848d036a32e466482ef888a0bba027c11d009d1a3620c8cb488af111c162803504b50b7e6018d451735013e312804e813b0b74199809d04e20244346811d0c4a0b5c16e82df1c6e31ec81e8be508ae339435dc4bb1989115e22b85ed0a6e055c01f86631982039c35d85530f7a2ec421280711971115e29b8157007e108422b87bd19811aee03185491992109c35d86ab10bd1aee66481ad01fe023436986d120ba393414f829d054221dc65c8cb1199a111c5dd42df832a2f6a108c6250975027616e8bf1013a0b7c16e825f0dc605fc3128333026a1afc71b409d8422039c2de86650d1a00fc16f82dd04be0ccc5f887f9013a1aec7da807f047e386c62b47f9866618940bf81d3026a38dc0ab81b317c9084616e833304211afe0c08f03181d1a3634682dd17e22fbc34686bf04da300416e87f90832300a5f7c68d0d7e09b460086250f721a3416e8bef17e30ccc5cd4bef8d1a1afc1368c0105ba2fbc5f88bf3082a300e1998cb497e70ccc65e4bf19eaa0ccc6604bef84da18242de906097b7015409c47f98c4a1ee602f83b28e5f0bdc37546bf85ba3c92346c2dd04fe3c9213bc625004209da177c66505be16f40f58ce301222fca08ec2dd0666047466b801f05be0bbc06f872f17350bbe012802b05de07ac08e8cd71d7630c401f82df05ba097c2108625026a21bc0ed817f173614dc22b809d19821ee435f42ef99ae3aec618803f023a042c5f28025005600c4302860d0c4a0b5c12f80d7026a05fc5dd8195064232c45cd823b01be027462b86bb047e0bfc7cd8eb0842317b4660411d804a00ac01886050c1a182c16f82d705ba0ccc71b868d05de04745f2821101b605bc0dd8321196208ec5f782ff18ad0846177868d19ae0b741998ebb1862389c66285ed1982039c10842ef822606cc012802b03d6108416e8333181e335c7138cc50bda3304073806301fa198c302866505be0b5c17781da8d1b335c16e83331c6e389c66285ed1982039c03180fd004a00ac33186050cca0b7c16b815717ca044c16081b3181e108463f82ef83a615240bf8a81034209c463d836510e632c2108ccd7007e108407e8033003e00c431282d7057e097c1e9807d0d561ab43698f0b0766178c799821118062fc45ed857d05dd08461088c6118be39342048c7108823192108c68d007e018c312823f03c208446778ce107560ea43fc860699df39346428cef1a3a10242208d089c6f0ccc5e14e2799ae0b7c16e85ed093e03f4019801f0cc6389c2a981b71c6d1ef607387bc9c6f189419981d319822f0c0bf80e702ba124c1d98cb49c4f183430581db02de075a672cb3308e5335e00f82df05ba389a599ccd719ca128c599820b13a9335e31284a1094e335a71ac44704b538b61958b609c4f399470c4e1b97be2f641474e1986662d82600c03500463002708c0e710be0b6c61c4cf396ee33cc707c01507751d462318751099937de08c81749bcf134441e4de3821604da0fac12903e9377e2818dbe9067192c4194791812202543c84ddb89723aca428c4f509d6214235bc3f50b5e1adc2664dd989f613826eac097012a1dfa69ec3431a79374e32485af09f21a22354c5ad0d51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe621083fb07220e346b383c91ac9029e2108031088e11242218d671ade35a426483911c6d01ce0898d5701fa14643a08f1b00e611242218fc11add01ce015802501ea036c3a08f1b0a3217340898d57034e32346ad80fd00661e0c7b580731ad237bc3cd8e6e80e700cc28c8f6b1c6a359c2e681131aae022c2f281a7191a356c0338115022e00ac01280f501b61e0c365814d1fe61c143a090551e3603f40188b8517060e44672825d0bba3574337867d03ca0d3c644862300e605b418082f90aaa16c40534ce580ce03d45c28b830b0e0fec25e8fc70c4616746724fc78cfa14d27b5c5190b9a044c6ab8c8d1ab600cc015802501ea036c3c187411e3603f46b78f6b1f8331d46b44fa187f60e443c74f6b9aae10046f7c0670b0e167c672d0491ab91e0e3c18d6f08621e3e71a8d668f0703d471a8d67084a35ac3c1842b1ad11e0e22e8ff10b9e14ca3a0c5190b9a044c6ab81a7191a356c033808b0bca13146f785190226355c0d3808b0bca32346ad80670b9a1314015802501ea1084348cb8f01b51736012802b01ea03745f880db087a35aa28cc1131aae069c6468d5b0bca03f4012802b006203d46b8878301ba2fc406d8d6b087210ec21b8d671ade35a42be8675099214643c787410b9a1bb42c3825d1ab914665f88d6b087635bc21b8d69099202c478d869102d214640bf85371cf51e0e6b881131aae022c2f281a7191a356c033842f1fe61a4c76c87831ade33946f5c57d1ace20841e78d6907922e646b54ce58cea32346ad85e5006203d42e6858704ba35743df8c628f0710bc01987831ace209c6468d5b0afa019c0898d57011617940d38ff31db20bdc63182310de235740f08cbd1ab22eb46af442f886610bc6f54c8d99ca323271bce3707f53d1607a8faa8bcb17941498f0380623cca2f2cd5b052e357c01585e50546358c0128bba8bcb356c14b8d5f0546358c14985e5054a35c414e8d5d052600c42ec825c9a6b06b40d48d349de310fc12d4ee5829e355275ec8211ad20f245ce4eb58b1e35722e5c3670cde172a637c2a5092e15f46374d2788520a9c7b848919ac61cbe0d58d55034e349a286c0f5029d07a612081e8877f0efc0d78d6311220ab407a8b8517063a221dfcbf1086601a4150808d098a1b443658e770d561cec1df857d1ab62f6475f8d5905ee00fc03f850d1aaa125c7078490877f0234150843300d22fc47f98ed90d961cec07a8eb5077e35542868d5b0e5e3eaa754cbdf1e6635740ef8d4585423f1a5c0cbdf1ab506e604682611d85068e76c8c6281eb3bc46b580f51e0637b207acef11ad62fc40dc80f51ab6068c11a81b3036206d46908d551aae2e046b1808b05460bfc8538f3904823aa46a28d5e97e3039c29841b99e06359c0dc83d71a4106e60dc80f51ab60a8c7a241b99e06359c06b8ee503721d4c6b241b99d7a03d46ad80670346010416d8bf10d56089c36986d1011600346ab814703723552772cee51e073c0c7788d6b084a03d46ad8235036206dc0da8d211aae35bc6b180e7092e0bea758c2ff1d613bc677883e91a413bc67788f45836a358a778cf031de23aa4786c5e11ae13bc607a8d5b1de209047974ef181ea356c0d18cdf1d3f03947974bf19d7a03d46ad806703463c840458d57037206ec5f84bd597aa09725f8cbf11ac539a60728531846a348207ac0f501aa14c46b040f5846a03d46b88d551d3e348207acef103de07dc73485e31aba35646af828701e939a606a82351a423c347548d711e6a39a2797c5ed1abd3c360d180d51a423cd45ef82391ab239a46ae82f704862dac6b8808d0542357c6aa85ed1ad637bc07381b117023ce2781c1b31aa93bc606a8f329cd335641218e689d533aa475ec1b317293aa675e81b3036206dc0da8d551aae35bc6b18e9f1ab63aa417d84971dcb0f4c6b34ebd886a3af46b781c1172914c618985309d7b10cc2148d67079a35aa74fc0651d3e3aa607280e71d02357a1dfc497077d3a7e0da8d63054e06dc6b78675086a06c46ab808b03460354262905504722f7c17b834f1ab93a062f68d6a9cff130c0468d5c97d3039c0574b9189aa2e445f44e639cca3482684c0f71abd14c611d803102a114361558bd904722dac6ac423587ae359c2988d711cd214c46b88235084a091e2f08d6a846b0f8c6b282351ab614c46b88bdd1a121e2428687391aaa3b6412382f71cc60784115823d1cd3178c6af4e6385fa3562009c1ab00ca0bfc6528f711f6e3e6c0098230994b00340078ca49cbf03a414982b70566356c6ae8c03197a356468d8e810699395e14982ab055a356c6b181e505fe31be1188ee718dd0c666aa83191ac520d614a826105991d6e1bc875a8e330a5413087191069391e24b86349c7f0f3c6b54e378b0e097214fc08d053e3dc2713cb8f1bdf10946f6c4231bd7359c6f4c8211ad12dae11f8d610626356a1cec39d16d536de0d58d61062635526d9c113029d35162f18d709a6b3554693c5991aad2f761498295052e35745ee8d5a993b110c6b483e3173902760348d5f01d2090c01f807f0d563c2c04e8d5b052e0784600822b1ae20bdc22484431ade35a45e68bb7835a06a45db8d54813b357c0748243007e01fc359870f0d563be42108d1d1ae211242218d6f1ad2023c12c84971aaa32742cc83191aae358c0d3809c9a3b) (ReplayFast.packedGroup 6 0x146c25e84c907fe35a217dc0731aaa16746ad80a705fe358c17b8d5f00f20e346b8831b1ace03d421887451add029e6af80790636359c012802b01ea112c6af80a71ac639a41c68d7100e635540d2808b0636359c2f280fd1f6e125c2478d6f1ada0b1e22486830465029e03c8e69071a35c42ce8d5b00e635540d2808b0636359c03285e5006203d4348903105f60b1c81d8497091e35746b78d6d014e09742c3859f1ad20e441fd84bd0a9214b2348c31b1ace009401580f508971084212869080f339a41c68d710b3a356c0398d55034a0c6c6b385e501fa00cc07a80d905760ad46b18d5d05fe01e4163816d086210ac25e8d6f1ad21b242ed8534871b16746ad80731aaa0694045831b1ace17942be84330dce1bac6af8e69071a1ba469082ff0896358a375c6e701b20c6c6b3859d1ab615f40398d55034a03f407a82a9055a35746b181e51cae0bfc637848f0dd61ba46b78d6d0de62fc47828d6b126205b2373c31b1ace16746ad857d00e6355407a86e70dde39a43728d5f0aab0bfc6b185551ac11bbe18d8d67086616746ad857d00e635540d2808b00ca17947f986cb1db21cec37486ef1abe32f41c68c851a42005c00383c1028a3c82377c0731aaa16746ad86e91ac20bfc6b1831b1ace10cc0d285e5011601947f986930dce15f407a871c8dd30c6c6b3843300e635540d285e501160194365873b1fe63b642ce8d5b0afa08c2373c31b1ace10cc2ce8d5b0afa01cc6aa81a5011601942f282f70dca0ef67f986cb1db21cec118c231002e0ef2372c31b1ace01cc6aa80fd004a00ac07a80dd17e2036c6b5843b086e35bc3738d688b3b00c42ce85c39cd23a146af459d8b3a00c478182b1056e35746b18fd5058d167618d8d67004a00ac07a8433084a35c46b582b91e910b1e18d8d6700e6355404581a501fa17947db848f1ada125c6b780651fe605f48188f050f2a170c0bf836b058d10e621c8d6a8aab0de41af444b855a0acc6af8d5d1cd2090466b40fb80e63554012802b01ea03ea18dc0330636096a07dc44b01f6358c81682ff1ab50f562048c671ad10c6e0398d550bca03f42108445087e10e46b78d691ad606b40478bf107aa0c6c5bb43d5887235ac5f880731aaa019421084451ade06b42f2843f1ad2023c36886ab0aaa05142468d6d078e0f546b282db1a4115560398d550bca03f42aa8421088a10fc21c8d6f1ad235ac0d6808f17e23edc2468d6d078e2e62217c42f00fd131612081e9085f001c115442d856e3c0a18dc2351a420f4c5ca42c39dce318a127cfd51f6d01e6374817d0e0a1b947cd81e505fe322411582c30b8501ce01980791ae21e3c03980791ae20ae46ad824f056a357400f80c5055e357c17c85a905ee3d1217cc2411cc5093e03980791ae20ae46ad80670226355c15a8d5d03ca0abc6af8e6905f2036404585e501fa00cc3798f9b1f063c147b8824f02da10ac2c3842c80f3131437980730636357c1558d5b00ce044c6ab82a91aba079417c808b0bca10bc818859d1ace15f464286f51a4201e4467459d80e603642aac03304b513160898d5700e60c6c6af82a91aba0aac6ad81e505f203642f280fd00663e0c782824f02da161c2c7842d897a1b246b4431b8636356c6b083131e890c6e18d8241197a34841eb8d66871b39a42be8d0b1962356218dc42f06350d3e1e78d66863739a417c81131aae022c2f2807301b200cc07a825b1ace15f43df86f085f301cc06c80c50226355c2f28033004a00ac05681a9034e35bc6b18781046a2eec15b8d711a42357c6ad824104b621ec6b3407380660be4039825b1acd01ce0398d71069e00ac01280f505f2036c6468d5b0bca0374180c23510f63482039c34f01ea01cc6b18c8d1ab6045c08a85e5170a2e0c18d838d0b0e0c04311859d06d2357417b81e50ded0c0607a80730602358a1c6c31b05f201cc5808d6286370d3c015802501ea0be406d80dd00e6358c6468d5b00ce044c6ab808b022e04542f2803300622e145c1867f0d06188c6b781a9063635a42168bcd09923fcc36587091db205341c6825d1aba16a417b835f06d63a541688d5e871b161c7d0434f8056009417c80731ac632346ad834f1ace0f5c69082411776357a1a7c0731ac632346ad838d069e35c21c6cc8d1ab6178c6af82410a610c6e2cd8400860319fc18d836885f301cc6b18c8d1ab6019c0898d570116179407e8421071a0be41808d67098a0d3e65e834e86030be46468d5b071a0c046ae842100e6358c03381131aae022c2f28445087e111c6b78d691ae206a426486cb029a1bbc6708d2104820d3e6b087b51abd0be66468d5b071a0c046ae81131aae045c1a78d67088a10fc2238d6f099635a46b881a90992163c17c89ca869f32346ad838d0602357421080670226355c04585e501fa0d3c262cd710892110c6b78d690352131478d8c74869f079421081131aae1794642857d0df6335c39d81a9069e35bc1c88519888235a21c6cbf11ad608d474f8d20860301cc6b183011ac20c444124301884232346ad80670226355c04585e51fe61b2c349814d014e35c4180843f1ace15f45f9803104b90d3e21083bc8603044c6ab808b0bca10846468d5b00ce1b2c0a680a70062097417ccd691ae2108404585e500ce1b2c0a68ff30d26161c17c84c91ade11146b3857d0b8d)) (q (ReplayFast.packedGroup 6 0x3b643558f6d0776391c24582f7044235b204ec2bf01b203d464e809d1a4104666b884491ade01a45f8842103de07dc6ac8d5d052a06e407dcbb7035a06bc18c40a797e20adc15882b91ac635746b881ab011a349a03cc241052e39a400980f51f6a3e6c04184c5172a0bdc0aa407788660a6c73480771aba023403c8d5b197a21ea03ccd6d1e3a3ae46b183131aaa2e5424781ab19e501de14d8e6900ee2f7c65e8d5a80ef21ec5c0407385723132015c50d002700cc18d8d6700f2355c0098421086210ac08d8d6e8027052c07d80131ae20e340538d6f023201dc1278d5b0636359c0398d5500ca1794012802b046a2b1c6908d5f0eda05cc39c873b1db21ad42628141010505ce18d8d67002635c40538d6f00ee112403c8d570066096408dc11b1ad1052e0098d71049e356c0538d6f004a00ac11a8ac71a4209046af401382e603ec0538d6f004a052c6af807700e635541278d5b0232179418d8d670afa004c6b1802b046a2ec41be8d210882418c5e7823f1ad21ce46ac869304da3ad42e3417381f6029c6b7831b1ace093c6ad81190bca0c020a5c31b1ace093c6ad80a71ade03ec012802b046a102c6908c011ad503ee03b824f1ab60c6c6b380731aaa17940b980fb045e35c42be80131ac60ab41598d5f1aba32f472f8d1b1ad61bec39d8bd115c235a42978d6481f7036403b824f1ab6029c6b7831b1ace01cc6aa80fd015a2fc47348d6b1abe03ec15782a9029635c46ae86db0afa068a117c077049e356c0398d550bca03f415d82b51ac635740d582ff184d05ce03b824f1ab6029c6b780791aae01cc6aa85e501fa13646b4808f02e608bc6b882bb1ac606ac135422f82e601e46ab80a71ade13646b484bd00ee093c6ad831b1ace01cc6aa85e50afa004c5e98d630b1e0acc6ae417381b201dc0538d6f00e6355407e80ad17e239a46b58d5f01f60abc154814b1ae2357436a903b078101de1278d5b014e35bc18d8d6700e6355407a848f1ada01dc5f88e69023235ac6af80d90a8e03ec15782a90a5a35c46ae857d18c6339c1e040778636359c0398d55091e35b41278d5b014e35bc03c8d57004a00ac03b81ab1ac608d42a482c71a4235c40b9840b1ad630046af8bb106fa31fa0b9c549018a03641198e6b06ae05cc7774077849e356c18d8d6700ee358c11782ad05660aec6af8d5d1ae202340f2857d197a322a117c22f071a0be46b8422f80e635541278d5b045e35840a282f700ee358c18d8d67091e35b40538d6f00ca179407a8f710d963ed434c83b7077a0bec6af875b06f2172c6b842fb84820bea1dec24f1ab601e46ab80731aaa01942f2803119ae0e5c6ae81e10b462d7c6ac8bad04be0dac7628d5e876f089c118c0830a6108be03b8d630636359c0398d55091e35b40538d6f077a0b1c6b840778636359c0398d55091e35b41278d5b00ca179407e82ff045e0ef46b8838d1ee240c479c8fb51f3608c41db8077044310bc17d4077849e356c0398d5500ca03f4110860700ee0bea118c0731aaa17940328f711f363db41278d5b063608c46b343bd849e356c18d8d6700e6355403285e50afa0ef417cc31b1ace093c17c8d5a845f093c6ad831b1ace08bc0468d5d056a35c417cc57d107d08be2168d5f018a093c6ad80731aaa01942f2801f1ee23e6c1178d71056a357417c85a8845f0c6c6b385e50afa32f4117442d849e356c18d8d6700e6355403285e5055e0aa46b88d5d0afa02347698c62878301e46ab831b1ace12f426c86ed1ad1093e78182b11aba02342f282ab1abe39a40398d5500ca0adc6b181ab0d96053415c8d7101b2029c6b780791aae0c6c6b3824f091e35b42a482c31cd635a425e86ec849f3c0c1558d5f1cd201cc6aa82b71ac606ac1588d5d011a179407e8031049d0b0e2208d88846f110408dc4d907fd0466012802b01ea03745f880db087635aa053c0a71ab610b40538d5b0062170c6b1811b0636359c07e80731aaa08dc2488f41014e356c0d6849700f2355c08c80650bca00c47db829f1aba0ac41c6823b1ae20c8431d867510d1046e18d8d6701fa01cc6aa823709223d040538d5b035a019408d829f17dd046e03c8d5702362e145c18e691abe0aac42e4237814e356c17b8031046d029e0398d55014e0bfc2258d62814f029c6af831b1ace0f046b8857d058601cc6aa81ad092e179407e86e5194a3eda225c0a71abe0bdc6b0837906610b0e18d8d6700e6355407e82a9055a35746b182ff058612421e0c0a71abe01cc6aa81ad0636359c24b85e501fa03d415785cd071a3edc17b8554871b00c4046808f1aba33fc6b440a7814e14c2008c57d197a0042053ce6900e635540d6831b1ace125c2f28031048200442be8d71014e02340478d5d1ad20ad467f40a780e635542f281ad1ac20c6c6b3849701fa3edc17b82ff0e6a358a008ca2100220f0203cc0a700f10bee1f58d20814f0e346b88025005603d415785cd21020e346b880731aaa0694045831b1ace01942f28421088611243658d691ade1cec0534079871a35c40398d55034a022c18d8d6700ca17946af8e6905f61b2c39d8079088611246b48d6f014f0e4424b83ba80f3357c73480731aaa06942f2808b00ca0bec36586970b3a356c05382ff1ac60bdc03c838d1ae203d43a28d6f06d20c6c6b380731aaa125c0d280330cde) (q (ReplayFast.packedGroup 6 0x3484120823b1ab501e600882351a4204645c74039800600ac6aa8d63046a348412180391ab60bfc3f740399cfe000e6b180030072356a03bc549058501d66438010807300e40468bee807300ac6aa81ab0022037406282351a42018c36886ab00ea001401c8d5f1aca04f408c4075971e004201cc02b1aaa06ac11a8d2100c6004406e86d10d56030405f8013170a2e0c0028d5f1ac20c3418a800d190e3562006c1ef0739001607b801080070bdc0158d551ac606ac00880dd046a3484031800319be20241208d591abe00343688f390d56001403e400d802200ac6aa80dd046a3484046800d1aba051c4308e771aca1ac416d400385ee00ac6aa8d630356004406e82351a422e545c780f71abe090401c8d65078e359c07d8003001e20040f440398082046405786ab001e3c2c11540118022359c03b8039088a34d46b7403980ee00446b380710072356c03a82351a4203d40158d55035606b46b18d6f170e357403c80a7172a060c2a4836c80f300446b382351a4201d401c8d5b048201dc0158d550356358c07a8071170e357414b8e6900f21acc38782cd069a097c6ac8eaf04b501e611a8d2100ea00e46ad82411cd2020a03bc0770022359c03a80391ab60a5c11a8d21048239a403c8d65008202bc0478de880f301dc03a80391ab60a5c11a8d211cd2018c03c8f710022359c0478d69087e1d4a03cc2351a4201d401c8d5b048202e46b58fb5023235940088d67078e01e208cc04119dd01de03b8d6b017300441a740779bda004600980f500ee02e400840a785ee004c07a81410c69027600980f502863b9203bc0391ab601dc6b5809d046a348403a8241052e39a434e4011829e004204ec57d1e1900466aa80750072356c14b82351a4209047348063013a35c42be8433002220fc1cb86f10da2001c0a28cc2813b091c03bc3b500ea00e46ad8297046a34841208e6901ea300404e84251ae201dc6ae8095056a036c0368d55014e1f2c07dc0630da23dc4057876d0d563e6c0038083028a08aa053c1ab01f6358a03bc0391ab608d46908075048230046b883b5013a004c03b8d630576029c07d8d550f86024c6ab81a9023503ee15d801301ea2e145c181a5035a355c6b7809301b6177c201866d0322134c0bb40a78072356c0f2808d084a08d46908075052e09047348063002603d43688f710eda1aac7cd80830456051477240778072356c0f2808d084a08d46908075052e09047348063002603d43978f711f3608ac17f8ee4807303ec15c8d7100ea01dc6b582b11aba023415b8d63052639a411a8d2102aa356405384291cd208d46908eb9023207bc01c8218814f01d403b8d6b1d7a359c0a68d65046a348403a8d611cd203ec15c8d710562357415b81551ab201dc6b5842901b2018c1da838b07da3ae418983151aaa029c7b683bb092e35bc2c6823280ef03ec1588d5d057235c403a8e69046a34840aa8d591ac20f3c1f280771acd055601f824300fe1acc3878834829b08d469082431ab207bc5b741199b6e02ba07dc06f00ea08d469080f5023235ac7a38d69029a359c07d813d848604f20a6c1191c7d03ee08c8d6b00de03d41f780fb1ade10ec24c80db1aba17846b8858f0bc2179c28b880281f710ac04781191ad601d473482351a4217846b8829b01f602bc01f813d9e6a356208ccebd1ace01d415f82351a4203d479a8d59007e090c67786b30e1e34747998119189901d66af80751e5e055203ac5ed02e6359c11a8d2101ea35ac03a8d69027a357404a902d1ab6178c6b88b9d054a07dc430823f1ab104f66b3814d046a34846b580751ad2405439c8ed9037207e46ad829d18c6068c09e82f7104a35520fcc24500ea35a40b980f51d0e01cc81685151ae2163c42241b980ea35a46b38d6b02e603d40dc8d5b055631320dcc14d046a348480a87331f06079414e813d0bc635c44488d45055a40e20d1c425046a34845f880631ac20de46b1889105fe0a7c7cd8c6280eb05cc07a8097205a356c6b58d67046a34842f18d71054a07dc11f8d5900ea0b743a68e9480eb08d469085e31ae235ac15281f7047e35642f48b85170601d4336827d042901d611a8d21054a07dc11f8d59034635741df8d6f084a2fc40a680f51bce35941c589cd00ea2e542a181da83470aa43f541739ace05340b986670cd606e42f185ed1ae235ac0d18e1b1ab5068e12f8421046a348415281f7047e35641368d5d077e07940d141f7846a34845f8887a8373338c83141739ace2e145c181b920c617a40b941b98bd2097c0a68421046a34845c28b830bc617b46b88d6b0cda09bc13e8d5d1ab2078c1df81a398ba35bc2c7851882e70dfc6b041658f7633ba0a6c5e31ae205346f58d5a82ab0f246b2882105de35aa0a6ce8117be357407a85e31ae20a8404682ab189a05546b382351a422f646ac803f1e66077c2108e8700c6004c5f883bf1ade11042f4877f1ad20e442c7817320c6097c70d8ea906721c043838f8302ea19740a690311aae05943764173846a34845ec8d59007e0aac79981df1d7e018c5c28b8305ba05cc5b58d551ac23a0c42e84d71aad05ce789897c82ab3af421c414b83f23cca08dd0371add02766b38d5b0236356404e8d71180214c208dc29700d22fc4210801301ea300c6b88443089235a46b7808f072234d47f986d11ee2) (ReplayFast.packedGroup 6 0x1bd6037806d0d821c4c3d687291c820dc440f833d0639119e25c806086cf211c41586f501a2033c060806f00da076c25c86f705ee0d9c37d84671b951bee06880cf0dee0bdc1b3882b095601b403588671a7a0d0c0ad8dc48def411c40a46f580de01b40358025003604dc42b80f50c52127c3208f090f5a20743618a6906391bce24090508ddf1bbc6f946f180de01ac46b46ef8afa37d2376c4590bdd1bae2808eca8dd314042a9426ba0fa09aa373c62b0c5e262a249c2b309251b9628284888db7311434ecb430b250da62c5836889ab13542208fb08d3312e408dc501091102e608d80b88d2f119455c424f986e093c6ba84191bad1a4e2c685348d23128c25689bc8c6b10a4229461f836e154a30dc459205d0bbe2bd82ef0aa517f602b82188bf313c449545e788ba17ba2f2c647156917362dd856104a616821a5c4430695172e04a8ece8b87022c38141bb837637da2d4cf9d1669169e02983b28b47168c2d388c1094622e22d3c4a5096229122d1c8b7146212ac51c459d8b1a2b1c2bd458f811a0a547b845858b6616dc50c45738672252a2aac5cf0b15151e2d988928a8715ec35e85071d5508961128c548a63110c1ff451b9e7a0d9228cc5b304f114560198023027105060a0812911c5143643581d289af135c091895a89af23b4094889689a718ac2c244c596aa268a0a5c61f0295126647385ad11d5107e12e8286882f1d8c26d44138826105c20f8d8a89271854306861b0c422f520bdc17b09c1124658f8b2c828716cc0a142ef81f20bba23fc4e90ea1112e275887e888b06dc3e044398b721f3a1dfc031077d10be19b8f0e830f13cc0c3442d884a1e22205c0df105d0f4616e83d08807032448343d582b2169a1e0c48b0ae50ee62dc83b8872f16f41cb40f181e227a2179c5b505e5054e70a8152877f007c61943bd9a0a33c21dbc5b920cd0e763148fbe872f0cd482d438d8b5a3cc21bcc4f71ecd0db610a821903e222aa1a7c0ed13d10c8e0768d76820b0694082432184c6216a18fc0e11a250c6e0dd8b86863306bc33a884c84730adc11c431589e20eac25685fc861b12cc7468eaa860316f444142fb9ffa35ca17cc527103509b62de82dd04da416a0a1c4f51f3d04fe0a1813f1de90bbe21e800e85c718945a842db86b631e20f9cfb303e502ce19a80b2859b384c6c282631c2d0b1e4ce84de8563149c3db42af8c760c7c60883228553116425d42a395b212c447e414b86420c8c15b814a853f0adc11d429d8aae3bb2135c26b0af509e610586870cb21a8436087590ad509d62538d7284db085410c85bd208109ae1c38ac70b1905ee0ba817b037a136a12dcd4b081e3522127cc371ba1091e06287a6846b03b4054423189ee11fa117c5cf1d8d02c639986ad077602c403e422d886e0ffa110c101092507e6151823f17d107de677842519a1079602d80570341078605f80c903b106e634285f90ad1068e2d985af167900ae19a802a8323110c63e4183963e2ce20bbc64f1d3905ce2e9878482ab17e4724414d8c5a18ac57d41478066008c0984141824e048c4a9411b95ca046c25884b3159d04f604b8441175d046e5728b0715ca12bc56b41199b9236a40ab8d4081f7121c25d40b98172243447684a111f503d66a180f51b1a057469840f582b6056469740b98172405c47240b9895a3bda059c2dd070d0036037800c814f11a43148ab3090e127c1d38dc2813b0b9c84340838416266203cc4a3007101d62dd8882807311841d584f508f100ae2de89188027070c2994011884e06bc368400f85762eca003ce9305c5001645a88d50686230a001c003002203dc5ee8d5e8007004471380051ab6000c6b0830f0e6900160018d6106f608d469080f5000e35640f0801101ba0314001803900261aac785822b05ee003c0028d5f0e323574116802b1aaa01d45af8ccb034a355a007c0071ab2078401c80130d563c2c1158d610006004406e82351a42018c05386d106f6003a009c0071ab208d4690803f007200446778b8e800f00e400880c1046a34840098079171e020c35581191aca001c37d8f9b0e760274046808f1aba31046b4409d846a3484008802b171e04646b28b9501ba018c7b8809d078e359c3b48cee800f00e40088b8f01061aac00380031ac20dec725822a800f08d4690800719dd020e00182351a4200ac6aa80791ac20dec01c801101ba018c0098b8517063c2c00786d1014e069411585a91aae077c6ae8bbd0b4609d40c882790cd9003e046808b001e35746ab8e5d045501e601c801101ba00146af807906d634dc01c808280f300146af8039000600ac6aa8011018a08d469080f500ea01e40d68d6f171e02cc6b38c010e7a35c2059c011005635545c781ad1ade06946ab80c70ea60f546b240838022037411840798072004406e82351a42018c36886ab010501d60158d550022037411a8d21011a022c0598d5d1aae39747714039802208d469082411a11000e0088d090022037411a8d2100c600ac6aa8d63035600e47b88f9b0da21aac0018d5b05fe1312001c003005635546b181ab046a3484031801101ba00e436886ab018a3b2403a8d588073000c6b1802b1aaa004406280c100260234047800f1aba35a401c8d5903e200dc6b280b900f21aac78580fb1d92356a07dc2ff045502e600880c5046a)))) (q (q (ReplayFast.packedGroup 6 0x12ac45e4369887610f41b4484d8a4a1baa423c2970fcd016e1d8805b091116a679b85a8908b18bc3158a56907f3dcc512483595221424542482f95ce12b47c9482b8b5e2cc2412c649133d207e27a84eb15b9207627a8a7a902b13d440a48038c56200a40ac4f912ad1f2e2d7893c8d371a6c3e5444b954a2a142258a90901b0cbc1c3480989f2202218cc4350631202e54184ab11952026278893a8f2b13d43ca48038c5a18bc520441789f6105a3a1c7430511105e3088416900303b414647f18f7e2aca0ddc51f037615ea3f7c4eb12c51fae2788a9a8fc704d400147e189d628ca0bdc4fb02f51f7e1038cd48fb319244fc44178c3a147c20b80c08faf0d6c2eb8c788f2b13e44934563935a26942b189a68d231a443ca47d394ea129c53c47438e860a323e8c0c701ae07622b1c64914d9043e2b1810e8d4f18ec1ae86a68f9f2a1425588cc8ed31da44878ad08f9b1f3456984ab11d11f3625884a311ed0bee28782fa8f97242425688e68f9316cc0fd47c389f619b22d4c5a916391f0611484410f7d121e24283d9090d07fe0ff85168f7f11a427e817b021a13823ddc96d0136286a3dbc4eb12a509b619a826c8f6b0d741ad87a788aa116c06d479b89b6198c3114795935e129c4d8478f86b6036a299c533037a13822fec2890bfa0a323c2c04f1dd51e0e44284848f03285c344477f8c52139c2858e8e85470a8c25184ab11dd1de63bc8b09096623f23bcc4a7203107ce23481f28edb21042248ec68a6b139c29a476b85323b0a3b4c4ab0946239a0f9c6250ca207ca3b1c6470c922cf23adc64915490d4e1a980da8eb3143c095475585ce3f623a9c33502ed09ae2e785b904d6291a3a8c5cf03da0c0c52f474d8c4a333a29ac4a70a6909ae135806e8e93048c67e47458db60a1a2cac7710d3e1652177c2ef0b151d060628e608b3b0df42ce473d8e7a1d0420784091af91d0671084191b0101860308d0108121064692473d9b0638ac20a8e228d4f14942bd41a18d4e068239cc57b1fca163239ac3a70dc91cce1d38fdf19ed1cbe0e887068e53149c2c842d985c20b640e48707204e036a2e5c62d2019001e00385ca85df001c177459d800e167218dc007063504f6003813c82e7001c0b94721800e3d1a01bc007006d003e003800e8213001c084471d800e21c216ac00705a91c66003907c8e13001c8444655800e1952383c00714dd1c0e00390128df7001c40546f7800e2ec237ac007170d1bc60038bba83d7001c0f546db800e283a0e3c007038d1ae600387808bd3001c74a40db800e036a2efc4f51f21166e3aa8c0c8a6b142417d449b8a3e1ff456284de85670acc5234467800e0cdc27f87af02ee181417c8a47039641f21f8c0070c762a02069c5cf0a3e030406981ed0c2618ec1dc8b5f0ff9046627a83ab023217cc2fa87791cd90ef60a1876a8703082c2ab837f85ce3dfc78f42ff84ba21e4159858c855f001c8418a231e4509ae159864d03fe084c41c406f8f6201bc1dc425b87ea1b6a10bc007039609aa109c6131f6213543db40d389f6147c30e861109b6166c06040d186e23aac19e850703d9033e00383f08183147c2c540399dda1ae401c406f8abe1f72036c5bb0cd901ae1be874880c3096c691402987161c82003c0070fe1009e2d98136804b16bc609401b847a2d5a005ce770011001e030806d0016001c19a82dd0b7a0b8c00d82af077a38ec035401b80da0cd4060801b0a063b841364007800e116428085031be2006c01483b3004e085c01281330fa220346cb8d9d0832000a003c00b01a2030400d8027019e0cbc10986f101a617a44068c31000d01ae037806b05fe0dfc695823d1a590dfe11f82431b45033e23380cf01a7006c0128131004e084c036800b0bd2203406987d1176a0dfc6ca40d380da002c312886c819f006c01284670262009c109845900da002c06980cf01821bc440682ff0fa2189425c8ab30dd60e0429a8e510bbe3b1a233c1cf00d90d9e2588f64862b048c6a842ff80de01ac6c88d290482364a178cb2b1f310b9627e8aae855f009c00d821883f33c2c35581e882a712f41ff406d866601b209bc64b206504ae25382fa824b02b403e41198b660c52038c5b3197d01b6038811900da1f5c03084b9024a186c34c412582321f8c1d387df1ea61f82036c11910560494030812b023e01bc0368137093e1f8c3ec862d1ae611843d686c303f2141c15782f102a621dc6de41538f9201c403682e50862371c0a9837085e3039479442e580fa3ed45e58370855f01c4036806b1a62125c69f41f9893e35cc3d686c30f421d5c316849b06e2054c2a48876826f1f8c09b87d882a701bc036833d05fe0c743e941378c5a128c6b987ad0d8601bc036806b1e520dc415f833d02a504962388119004a006c09288470fb204dc2518daa824b127c09287e2823301c4036806b004a006c08c8471026e03d4657854903f2218c0938d8d1b4e125c6d641f980da01ac00d802508e204dc07a849f024e049627a8c0a823320ac067807100de01b403580250036211c15781370f9a03d424f8faf0232213c72087a30f5a1c4c3618371067a0c7440e8c1719aa05141a081251b8e34c46de842503f10abe4238367105601b4035846701ea047c157862f1a0d0abe036806b01ea047c03780250dea0bc440a82e5055d) (ReplayFast.packedGroup 6 0x1f8215cc2b90b1911d62788a48837318fc3d187a50ee606e2147c4a30779024604a8091051d0e3e2ae85c10c710d0e2de8c04862b13c4806430b8f2207ac61180da85f728b42c9859705423fba12dc61510f2124c2c641bb8376188a0fdcabd0d2d056632485590ad23f6c33d41439ba6253a081c6491e85011e2348e75045100160a18005008e22fc2558a42808f0014023814313fe18bc31f87a30e261e9424f8c17023e2acc48180271225011e0a184b3096212ac002862f093e2c1456a885b0c7e1e8c38980471832257a023c49f065a305c08f86e507c603d2002c143000a168c0028103117a050c24f88b90c5a011c44385ad0c922e7c80683a709da21f2023c103000a050c45c862d117a16b4324849f173e011c27583a710f9040e0818143000a12ac49b84f9109e16b432488032019040e0a180050b46050c00284ab0c92127c42785ad008e13ac51d8ab3168e047c1d38dcc808f218c67e83a7023e1b92002c62f0c7e1e8c3898047000a19240a187d50b623f8c0818475182d040e0238143000a1f54081862f0c7e1e8c3898fd31139040e023814309621f02023c103000a050c317863f0f461c4c3d2849f142e011c60b8137023e2acc48041038286040c25582fb0c5e18fc3d08e430f4600143248a170fca141c260815916221a24275851f15f1056631782e703f502ee1d5825a800b00140a180bb02b20c2c317863f0f461c4c60b8c51008f18bc31f87a30e26305c66987a10e360b9c3ff8dd3008d0c2e317863f0f461dcc280849f05ce354408f8489074e31146e9889282b302ec002862f028618fc3d1871302b2222c24e864911ca13cc24c8fe2817700140a1830b095612c431780bb12a10c2e18581430956001424f85010c5e18fc3d1871310f62e7c1d38fc309110c2e0a184b309620014317810301762552081c343028502ee1738314800b050c002830b0c5e18fc3d0871b0f461c4c0bf82e71ee6305c3ff80470c92239c23a85af1fc5011e023863f0f463b543248559145a2e7c102908d02060e3c05d8764861718bc31f87a30e26127c0ac8625182e047c759861916550566317863f0f461c4c3b98649093e305c08f886710c100160a180050b4a12c4255862f0c7e1eb436187a10e361e8c38982e71ee6305c0ac830b06ea08f44d745a5828616941a1c4b3095618bc31f87a30e261dcc324849f1606305c08f8866800b050c1a188ad065a177c312816f16560d840028cb28bbf236c25388d88687050c45682fb85ce050c255862f05f60d0a2d2c62502de2cac3f283610ca23fec0224343828612cc2558abe85f72b040fdc63f0f4619242ac8b9f211a0e9c442414382860d0c4c68a2f03f61d9c4f641fb82860d0c45f898d145e190c3d686c30f561b7c3d1871305f607ec49e42fb82860d0c45f82fb0bbe28da17dc62502860d0c4c6833114b237042d2816f05f50d0e0a188d10686050c317863d0f461c4c4358c1686870d0c317863d0f461c4c0a1899f1fa627e2399c137139516962de83391656377c2d2836119650d0e317863d0f461c4c3e58f2b02860cc41a18aeb0ac626da1a1c5bd0c5e18f43d1871306721e8438d816f0e66224444b856306862cf2448c9e513a63f344ed47cb82862b2c0a189ad0c5e18f43d187130ac7082c7b941438ac6050c45a41fb86ea057e091815f05e9050e0a1856303f51d9e3218f790f5907ee50f89830c861eb43618ff513cd050e2b181430c9207ec3b3893283f7190c3d18dd30f95057e121815e8287158c198814303f622dc2ef8a3483f70cc42b181430b7a190c3d183390c921ccc2d78b5503f629420a1c6430f4619244c485ad0d1213c40a18987130a12e444848b78ab216b41058db8912f18bc7b98ea5047a0c1a442c45f18411fee75f87fb0bdd211e12088468e670b8c44288bb198d158e39985630c5e18f43d18713128e306446645638ac61ccc31786490b5e207451445638e66158c317863d0f421c6c3d1871305ce225c45b8fdd200a0c2c1138a14916f1ccc4cd489786620ce42de816f116e225c44882e311770f8408348b78c923d847848fba8e671ccc317863d0f461dcc67685ad0c9228a41059068912f0ce42de88848e67225c2728732912f16b43248ed691233ab46638b2a910b0b8c30c8c208ac718bc31e87a10e36158c4d588dd05ce2b0431781450616089c56445638c5e19242d6900d09ca1ccc354856283ef0e2c0fb487f848e1b6a43ecb47117521ee4ae8c1911e905be3268300822b05447d5811502dd213622c884c823312b408c463581d218d2190c0df064105562f88154874711041d141bb8c2a06ea222c0f908890efe01983be827f019409f430581c60c12042c067010905563298154813b18bc04e422182ba08821d1c3a317210d3614a834c8d6f13ac35b48778f9a21f241ccedb107121c6152887a85f7290c52a82fb14c51cce32187a30e261dcc32485590e663112433c5ad188a219c1d384e5091121ae091894890d321a425184b1118d21a646287c1895629d23dfc5bd05c504ee3df840101ae04ec3e041bb8c4206ec3fe431f81120c7a34bc697156d219e76b900d0c5a18bc51e84b31171218e342900d0db217cc316862f0ad228fa430d0212045217627c896c90b70544800846b1d65215e01984008fdf13e43f747b789f213d43db484f947e)) (q (ReplayFast.packedGroup 6 0x93c23383d1019607140e5870688cf121c2338a17100619ec5aa86e70fda13c444646e7904a403233dc803090e119c50b875b126114fe0e58718898b3da42c54467849e0f443d785b908ce0d641ab84c488cf16e423389130b1a07b430887dd0cf601ba243c1cf07a3121c127839707a221043b687d7121d0f4612784870e660f442fc87350a7e173c41286e71ead14fe3998bfb14be1134373863f11721eac2c886bd0606141c015853f0d2222b239ac99b07a3121c16e83970e5a0f4426188fc8e672fec397845914bd121e243861b923217de5d18970898b2e9c46e4487849e121c262822f142e1d6c46c8fbd142e1d6c80686590bee18ac3608fdd14291316243899b108a239c40489f6890f121c12784c51d8e210424d85bf0a0e2a945518a85152215742a3c4650d6d13164cd89f7144a1f3c3ef4487849e19342e785b911220b8c1c187b08873127c39a411991ca082c0d181190ab220bc6dc4119966e04645794315938a4032186c91911c9093e127830d0b661312186caa9049f0c3412783350b7a0b741e8839701420c543128505060200ac0bb86191f2e011419e904f06c600c42df85ef090e0f941ed8c82862b151c18681cf08723fe43d1861b0c52191c2d983148c371dcc323861b0c7313d47c64439849e0c340e785470c720f4412885bd085e2fec16e88950c1210e40e280da8c732b6c7ac461b95c63e9c4d84547849e0c340e783350a8e18942828639005605dc4e788cb1146276c2598f948a8f093c1cb8395061a16f40e782dd1ff21e84721869b15361d244cd8a91112a12ec25fcb79194e090c623430d897e093c18685b30c350c367fc87ab0d7a3ef4448802b1dfe0c344b3854712c612cc593430d919a2a6c1868a908c373bfc5aa85f8897f22bc12783970e5a0b742de8ff90f4a1e8c19a85b31166189430d82e3005621747cb8733097e374c1fa8928916716cc5aa87951dfd22be12788910c4a186c42e899a912320541b3c8cd128e0d9c53d46398a0a189419a82dd07a20e5c0bb83011df60e5431c485d866a16f416e83d1072e0b8c77d872d0c7318e420347bb9122129c25988f88eff274c08c89b68eef23442558a888e9322cc7ba877e8c37193c2dd861a849f1d243bb824f17462d544c047778e921eec3bb897b10ba247c4bb485d90ba25ec7fc87a30ee6082c6768505066e18940bb89f890bb1ddc48c892a8eef073c4bd85b312321ddc49047bb8e922464457474991d6093c4ef8a1b040e1d2459a8fbb0f751d260e787488f7729842538b108e9323ac42e87bb12da286c4ef8207049e08d45c68749122d23ae323862911d6239c0e789318fd64032472c9bb0232275a457c8af0c8e3fe43d188e512f625cc27a868891cb26cc27a88e4925717e4472491f89e2239248cc5b316a915a65a3856892270cdc40648b18b6622c244ac3370fa91fc67b1849b0f6d185e2d788948427084c271414b8c3a185c0a5413b8fe22acc5a3839b02750686282801f025e0682488cdd9100a1372487c1b70db50c768269037063924362d8825c921729dc09388c8920f0f6c1ef8552920b192453e48fd865e235a404c63f0f461c4c7e98fdd101217ec80648fba0e23f4a397c1c90e5d23de2f7861f11df07440b94147828e04ea476c1bd01b5142e1038cd2861b142c18648eb8c52191c26088e7201923a62db89ea91cf16dc4fb48e58c52191c80688af8b6622ba471c4fb09b922be2db897890f722bc7f342d3872a0b4a3d8c6690dd90b4e169828c8abf157c2e7887b0f61014e0298e66887b10f421d8590813724bc04d897e91bb173c3d385ee8b2b165467646818b7a1a0434182ae8bb72a7c53f84a1151507960f287248bb3176c2ec80da91b3273c83b89be861716f418548cb89e24042367c5af0d9d22ee2dc8be285f70ea417d480b9176202a461ca031416128450948bf94b228dc08c8a54917b3c9c5764071875601c245dc4b3094e231a3a8c7510b9e22e61ab8359116f1e9c52f48afa03a22bc2558a04916b1a444ea89c3094226e2456c9cf077a26c244bc64b13e5224e1ac817491232c14255890a9117192c46442b3810e0acc3cc48718a0221c437447998b9e1e6452342b98886162a11dc23b053e0ae242bc8570c65221e3248ab0810f021c768858c8a2f168428b855f07fd221629481708f331e642c547dd8cfa1f7427148818c56244243ec1730b41093e2d9824e90f71f741ff859101ae2202438c16b101d21ae316862b16151f4e3e98867894612b4541426b8b9e09ac2c5486389ea29e242dc5b30cb1213e2d988cc849f16dc50d406188e601840ab824e901f187c0e947e195e22bbc2e08af48fab194464947cb8b6616dc50047c39fc629723e0c5b7101d1e4632887c28d7f192c54b469d8c962a4234bcedd164512467f484dc83072c7c0c184910a122c6a33dc03520c911ce23986bf1b6119e611f88708c733f14202462391f62414289891e8c37140473e46159c0e056c6de40cf8b42145c04b80ce8bbf0d5c084407b85a241d403d45b1818a03540ea45a58d3a33b2001c03d0076000a2d1c4971c51165e06c8fa88ad3140424484590fca186c30f867889e713e42758942898313e44a3449b8d4e18ec27d851f01820b1c2218401093600cc0ba44b18c760302023c469008e0e6c27044998c5618b4561449389ea) (q (ReplayFast.packedGroup 6 0x36846948d9b08620394245857904b1156e2f185530a0619ac33386e9023208543dc833f03e208640288e3507d9054e0a98168863f119418f408d811a1e722a7c1cb01b5144e7e489dd040e286227bc6591c7a4032042c4f70109142641e852f0aa513ce2d78f6e89a7235c4524003800601f2260c069011e10ac7b8423d852e08f46da4439837210e476b4491801e00121eac3d50b522c4223ec5b30e651186106879e888b0314061835e81c303842c744178da63be424b84311c1e39320f2c28303c90f562d486968753152431988e285df11142a782ee85d70bac74c431d8c760d5418e884086cf13fc2484363811227820dfc613037d0d6643a8484868f38042188e08868b167c2ee4341839e02e219fc8010e850c7e28486b6862b157435b430d8b72193c280862508b212e443688f68613191c7a74307841a082c44c42ed8b3212420dfc61d0c4206fa172c4f500e10ae636d828c8567118431b8602844b16e443e406d8c9e01b20d0c0a10341088e0b988b683eb184c30e81f4843f04f415c42138c1e3c5208cc0351e2d003e090800f049e08145f682dd0b7a244c1ab835911ba046433f88b8823316f416e810911e207c417f400f82420464282824f040a2fb416e83011226072c30c8597001e297c1ed83e509050466090820505ba084c127891304020cf411281190c523fe41b18d170f461e8421a87730e261c6c676877f117e16cc17383071e5a3e0472485710ffe0c24111821f009203fc2ad85c70f1a3d0432e83d5077a2152112c1cf0241084e090820505ba244c19e81cf0396084c2df83630619084e19b85bd05ba297c2e684550df617f2102c215049d07d615983b88377082c496418981662fec0da85b11cf61e9c2ee8a5e830b0724477415f897215a20a3c62f0eaa0062090c019013b08046a94019849e075c00c84c102be04840c2809d0b96051a0c2c0190c8a1d8c0c4900e828f027477f801916222c3432487b3201a1a7c2f9814682bf006426080190c9e048404e894702be18b4806864b08ce048c0c28901031318ec00c81bb06cd061677f891682bf119c09188f482430b9412780190242057c27c809d030a166c1278019000a3f8c325891701a624020c2c845000a29740698fcf1495057e27c8019108a093c002809d162228fc17380d30b72173c57c80d10c9628a478081f5093e047c7598ad082430b9427c809d1dfd034630e8212813b093c00c8657013a057c2d78a6b030a034458681a3105618ec25382250255034600c85af013a057c127865714d6061409081890c5a18fc3d587ad0d7a1b0c0688aa883130064542412192ce25744b4896d0c76173c523858b067a141c0904185953605863ac8a8482bf00642d7809d02be2a9447380a71551057e1768205003218a431f89470f461b5c5428161030a057c68b418580321f3a0b0c6570a0e144c548822902c2213c091818482bf0d141a386290c7e1eac36f87a10eae1e8c38986d70f8e006441b8657109e1c0c0918cdb1e52062417a843302be0c7a176c019049e29aa068ca9b150a129c068409d80320b9451280190f9e027442742e58032251a157ceff0f85083e3238aa8840b006444841878c5a0a3a0bec6a70c7617642c58c790a461e3a090c6570b5618b42538ea51d423a3a053c63b0d4e173c3d78120810b04a417a856708f9006600c80a70c9a18ec0be820502fa02142d98b5508ce06e408f83a705ca1fe4806862d132905f6053808500321fc400c85b30fda2d54053808503720eac2b28905201a1ecc76b869f136e1a440a3c5f50c76126c0a683f51eee393a053c085028e05f427c894d09e6029c4a4414782fa13e427a8940814f051c05340858b6600645aa8085030e13e427587950bf218ec3278929037718940dd42058c4a13cc6dd81bb88d2105c0dd41878b662d540dc83ab132606e41d38467023e0b945aa81870c96265a0c3d00d196e18b454340858b662d54042817d8b662d5477f81b908ce0e9c08f817d05ca423c18a417d8b6606e41d58eff137504863eb82af0b15006648c8019010b13e449240198b6604843f68205041e06e423383a707560ea42b2811f05da05f400c862f1fc618fc32587a10e361ffc042899305ca1a644e34019823e083c4c286990032262a0bec92712460b947f1864b125105b62af83b88243093c4c840858c5e18fc3d686c30f461c4c36b8d8f1e32289c1b886730ce20d0419f870f1e3605b47bd81868033047c102862b1ebe32dc3d187a90f5a192c36b86af0d861b9c39a8121144e0dc404284d30b0601a42198673003205f439d8c7302560eea39ac93505ca24e2373c64b0dcd06e60dc85f30be22fda399c5b714211c0e4669087128d1b9e54782e514f119ee39689e907d9166e255809c890f1bec3a2446799fa17c42fd8d5084b7049c2cd41fd83fa096a023c4fd008d01ae779806a8747090423343198c3a0e8a157c5bd055d085e19a8216854f0a9c18c40a789fa029a156c6510f3501ae156806a88cf10943ae414182fe05021e8c6132095093e12783d1066e119c3b687d7090e07141854487849e0f44233876d1d8e08bc243867b0dce1ccc0e287028e67285c5aa87f48dcf1fe450b8a9b09e23b5c80684b3110119ee19b81c509fe1c0c6048c2e88cf093c1e884670b7a0b745fd842f12260d6438388b888cf) (ReplayFast.packedGroup 6 0x39dc0828ddd09b2380c05580a4829306542b240159df21b4c1dd8015029107760bc81dd1b7a042c0ca90511bfd07760058e07091a0b2c702419583ba38240058e071c0a06546de848d059714e401b88f2832b005c0d9819483bb005c0db8e05032b0b2c0ea4133802e10643cb8d7a801738140bc8037002e0d2c6ff805d07c20f1c69c8e01032a0b2409981dd1c1203f46de8497001639320cace051a72380401b817f032a062c6bd8ddd08161aac05e840f1c061bcc20d80fd1b7a069420b8169109638221a5c179026a0b2e0ca855a850705e409a4281806e002473b8105200e37720bcc2811c0e05e4702834b1bfe2d1c1bb8e01059610641418d7a86ef102472d8e0285070a041a58b471bfe381c0bc8e0508e200dc1bb8e0107ae34e465d86b10d1e0a0c25a4377869637fc1408e0702f238142388037076a10b41f687370d1e12d429c8e09036e065458a434b8502381c0bc8e0508e20ebc1f183c91a7238040abc0a5059600dc20586b10d1e1aac36980ab096a380c29c8e09207e08dc0ab8dbc85db109c29c87bc8597122c2478e09208636f2141c5391d163822140c1791c0a12046ff8419014905e61ed81791c0637fc14084151af50a061ed83e5168e079400b80550f2e05bc386417982f209ee1f28e0683cb00dc29587171c1105e621b83db093e2d1c1ff8fb11cb600cc2418e0102f2123c2458dbd206e38220bcc19f1af638046ff803707d2178469c8e0b081610cc3558ef90f1102960528d7a82cb15b425b4157820a3772088c48f01571cc42054037806e34e4055834a81f7097c13482151bc100de01b83e91c0902de09a81310222120a055c03707ca381201bc03701560e5469c40ab815603ec01b8017016e07542a68e070f2e15a205bc0ab01f600dc0da81b304f636f40eb815702f221bc6d240ab81f600dc0b2827b0e5a34e4055801701f6059413d81d303ca02b405b836b18b2315c01b872d04be39e414182811bf6235c165859684f700dc1ca81b31b7a03ec69c861502ae369412bc4b9026907960b280fb006e07243968d3903ca02ae7eb80ab1b4a007c0ab814f1b79079662c8c57002e00dc07d816503921cb469c80e706d6166c700842500d20a0c73c8de104f60a040f24165806e0e5400b80fb03aa06cc6de81b503ae00dc69c81571b4a02cc7eb40fb8b3638042128069006e005c62b8c5902fe06540c6819b1b4a3774080859f1a72055c0ae803d1b7a381c0d9816503b60bb412b8fab037e03ea176c0170366076c0d481a71c1237f481b882706aa045c176852a84af0dac69c80e70116315c62c825706ee21b46fe8dfb10e60a646fc8be9206a235a12bc059002e1bfc6f0897516b609ec0f2cdfb11ae208c6fc4165806e06546d2859f1a72057470380e7031a37740cc819b0b3638042128069002e315c62c85491c1219b40d481651bfe016437f8b5b1f32165c6fd827b1f6a163c6fc4165806e06546d2859f1a7214dc01e859b1c0205942698c59006e066c62b81990cda167c69c80e7032a36940c68ddd020205fc2cd8e01084a01a412b81e51bf2235c439806b1bf90596073842502c9167e1ca80368b3700dc1ca80370b3602946d2459b9a7205741e98e068ae30f8c6ff441d87c634e201bc55b1bfe0f8c69c834b0ab600da20dc10b0de50d2e703861502ba40fc6d24305a07a36f2126c3951af503862048e04802f15c405f80c7002e031437b8dfb01e634e404480630a0e03e470280dd081e106c20e84191c0637fc1cd8805046e161c6ee824d1c1610a414d80e108161aac36386d10b92171c0d3863081c303cc69c80e11c0e18540ae859b1b49093600b80f91c0a103c70184191bfe0e6c4028587107a135405f80c7018a1bdc6fd80f31a7203841a58df9052a098c12687010dfa3ed4182840b11ae18544d4859b81861be22b3c4191bfd038600b80ed1af603e4702840f1c0610646ff8805017e031c06286f7117608ca00bc0e1002d11ce1e98e0081c3030c06280c701f2381470486db1af614e47038419006f0f7c6ff401781f2381470485671c0203b46bd855f08e603dc6fd808900d203e4702842701ba031c0618419069637fc6fc839b18fa0a542008587002e3e0c382903118d606a46de8db31bb9005e1318295073601a41258b6703be005c6f0803708de166c07081a9035a37740898dbc8b373db41dd84971352160e81f8dbc869710641a5839b1bfd11ce7058583011201a407c8e05084e037414d86350e8e1b442e181ad08e5165e69c88d7181e37822c1c0f71bf515e62078d7a8acf159c2b8c0ed1af515a60ae8da48acf03e470284190acb0f246ff455f881e380a2adc4191af5134e2048e0288e737742cc8dbc888f13c443142ff924e048c44e42c18dea001c3494235867205da0fec17720e619b2043cefb0fae07f43b6884105fe021c19381c103e21b6c1cb41919c5e168c6e740538dd2154c281855b00a6111c09a801909f619ac3338473032202442f18291067e0f5c07682b517be1b6c16081c9066603d426941918aa613ec37485030ab6014c2398e5b046a04d400c819088e7111c09a801907da135c079872d1cca008c1ff8472888f04d400c80c7088e110c33d819189ae11ca029c55309f60644281834f0dd204d42ad80190cd6199c29b85e30522014c1e484d70a2636646c98d9d1b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c81e8599022e0b240ea8ddd1c12132c264888f0972050200ac0010366010c70180091b4a00dc0bf80151a7200f4019903d0112166408b8fab1bba01242a485511c1238140d484c901ce1712024c017009a076a019c0011c02381c2458e090066007c81b40339c02381c2458e09002a00040d98c5718b200cc0248fab0b3206fc026c31d06ce0792024c0151c02381c2458e09006600040d9801703b500ce00081b30012315c62c85030a963eac0a783ed037e00cc1ac83b2802b210c000400b88921a0c5804001801236946de80431c0638042158037000238140058dff082a35ec00a8d390092123c13d404980921e2439b873b1cee1ad4092905c802b00246d280ff0086380c2158037009a1cb419183e702fe377470381a5091e1d9400a86cc801736f40008e051c02002c6bd807707ba34e203bc0431c0600dc1ec81111c0d002e6de80011c0a315c62c876f01e100060048da501fe010c7018e01072201a40478037002e103c2048d7b1bfe01641a78975064605fc6ee81a50016039c0748d391bf60f84138827f1c0e37e46f0848f0002078c3ba400b834a00246d280ff1c02010c701800b0daa3d0478284c102d20a4c2648e09036e1b6c2248e0b05360a846fd82711bf1002e0d280091b4a380401b905d091e381c1f08d39007a01f400586aa80bb14cc29540558e5a2cac393404380860f940218e0508e600dc02a8dff00ee34e465d8fb501ce018c02e8d7b0086005c04c8dbd207a16640d98fab003e3774045808d0352069c7048dfd088204f41ad8232811b109404b80171ee20a4c06d84431c16023414d8df901de37ea04cc4250086022401b80551bfe01dc69c8cbb0d561b4c7da80e700c6005c7268e090a920b0c09e8ddd0526022c0d28f70811300246d280fd01fe0c1203bc24d00bb010c02a805d00060f9c082405d8112010c0048da5006e16646de80ff00ee38240d6805d0caa0a4c04c8e01068e125c5bb80df07d634e204cc3cd0085017602185991b7a01dc70480091b4a03fc02a8dff006e381423984251c9a125c36e873b0f1101561ef80438132015402183cb1bfd010e02e817f00aa0e8421f80a51bba010c70481a9001236940808e07006e1d9436680bd02a5017602e8d7b0132013400b8ee080ab01746bd8099009a005c77080431c12381c7008099001236940528ddd020200dc0bf80550ae102660218e0900ba35ec70383ef18ae316469c809901f603947028dfb079e1e2c70080ad033606642f540ad891600246d2803701e200646ff847702ca0f02021c441001236940528ddd020201746bd8e07006e005c0868dff008602a47cc872702fe008c69c876504420ffc36680ad097a1df2021c0091b4a04346ff8049014a3774080808b00ba35ec01b801704be044c011804d00ae3fc469c8de10b0e018c09e829304a237e40f1824b0e023ed432e8cbb0716010c7024113821a37fc26a8441001236940528ddd020201746bd8e07006e005c62b8c591dc205fc3b286cd017a066c0898fa5077e0e9425e8169034a069c6de8dfd062e0542089c33918ae01b2086c05d1af6005c62b89751bce201411a89e881f734e40738098814b06c400b805d1af60294770801f02e9029602e818d1af5017670380970012369401b810d1a72037c20580a51bba060411080fb000601746ff40a5821a0fbc0528e0909b20c0c001410d87d2000a052cd3901be02667038e030012369469c803d006e02641768e04813300246d28d39007a00dc03e86ab1df20f6c7038dff078220847004043879e3802001ce050ace38142af8003014a381c70280091b4a010c01b80991c1214e421387bd0291026600183990292025c01b840b1cb608dc0864003814a381407180091b4a010c04c8037081e380c04b839b0226379c11b84d5107a377424284bd026634e407d800282670e6c2d341139c0a38042128e07006e382429c87bd08390296702856707c2381407180371a7210646ff840b0d561ad420786951c06025c1e38e01084a114c29b80a51c120b0c41e810d9bba12f407d40a581c610942298037082e36f481e8113014903ee0048da50302040435586ad017a3e3c07d8168820b00246d28ddd030234e406f8dff0832088413d8e0481f700246d28181002e06a40d38e091bfa110437d86f101f5029620c8dff001236946ee8181006e14dc1f18d390dc6097c0d98009002e0f0c0a78ca103aa076c00f8725063a13fc0f2405d897a14ba02ac3c11fee1d92004c05500ba37fc0528459001102960998e0480bb02940ab8e0507ba34e402a80f11af6059c700805d1c0e00dc20586ab0d621b4c347817908e204e4085810d1b7a3774247810482f3029470380090a6e00dc418858282af059c0ab817900ba0eca0bcc0550a29055e02a801702ae0e6c70189e90af1055e2388e0107c634e405281571c0d059e0b383c51c09059e0b38d7b0732103c7788e0282cf005c02a8796814b002412b805598b2315c00480a51af6005c02a82f082930f2c69c40fb9bf20c846fd40a5a00605fc0c58ddd0b06002c69c80370d56102a005c0bd02cd0026141817f001200dc0058d7b07d217b469c8dfb01f61b8a005c283001201545be819f18ae31640ce400982f206546ff805d1bc636f4702800b1c0e077470481951bfe00dc0a48e01091e0f8c69c82810012) (ReplayFast.packedGroup 6 0xc9c002832901ea2f6c3118e1c81bf0234334865f11061b8205bc6690cbe220c09d408d8cd2197c441833503ae12e404680ff01be19a432f8883066a091c0eb866b101e02dc07b8021083d023607f80df0cd2197c4418335048e075c3358551016e008404640ff81be19a432f8883066a091c0eb866b022a15442a5850d03660f74334865f11060cd407f8efb0bda0a1a07fc5ed050e0974010803101fd045606f86690cbe220c19a824703ae19ac08884b907621bac40780f7050e3bec12e8031206e03fe098833301ea03fa088c1d70cd60f8408840df8cd2197c441833503ae03b43cb89e90d3102661038a0680b716cc41540478eee192402380df0b5e21ac8064047824a011c09c864b01be016c3168f5680b704943dd8115008e04e4325850101be127c2d980990b6623e400c895f0402016c09180b705ea0e9c68f412d874e047c08d4099813210e2092c80b0b5a045406f849f19020e9c04c811a822b011c06f88df13fe192c3b485ad201a18ac43b4047822a02e400f82a3008e16bc06f8efe822b1f3c24f8b47074e011c62286a10f52202c00f9044808f127c4ff8ab3168e011c0c5813a81bf04543b4812501be007c1518ff90f463b5431489ff173e104427987cc822b1f3c24f80df168e0e9c559811f0cae312c08a8dcd16250456255810c81bf13ac099814d025a04e45cf863f0f461dcc676804b093e13943d080df1daa04542558859174604f208ac77319da012c76a81150fb604f6174841105f504e657e84ab120504ce57c84ab120104b627588de824b111c24f812515662d1c08f83a70f763734430412589e2049425584eb15ed049627588fe822f2acc4b2411181e6203a086c8cd021a044446841158412226a088c8d30b5a0442086c5b90c9e233408687a30ee6233c08a88a9118e234c09081871106231208acec11135043603c88d51ff2234a04cc11f08cd01e646688d3118e01e408a80370132231c13a87a300f214d44648ab3023e043466e41158c5a007c44588c90c7e2e8c3d188a902de22242768f8c80f3231c31688c510d219043d1874f00f1044e2ab85630416307a05bc0b7091104465aa889a821b082c44d41058b6613c413c4101824e0bfa07fc8d7113503ee7be85b508c103c619c81a0818f184406340ef9baa0892058c0d701610386274881081bf16b40ac40d38a4a1a02063c6090295030627d8910817b0ce418540b181b20da2056c4af1dda0eac72240ab807e07e411e40a58e563a8a047c55d056500962ae802481070d740f54037953e2a74315863f0f461dcc041803714f1020e54f808f1536020c7af8a9c811f2a6c54f808f1b822662047ca9f174627d408f80a5011e048c4a2816f1eb22a82052cab3151e16cc32587ed0872028e100801881071e8c0418cdc806f0a7454d401f803e12c42e7801f182a147c1f8849a803f007c06980050a3e13ec3288aad014606d405580c1014a184c30284db0ffa2084222835f01b20adc0e98037065a063c00082850afa3f847128d7f0832387a055c0a3036a007c39140a5836a007c06980050a3e13ec32880c10c26181426d87fd10422d8c5af8445174e0d7c06c832d03a600dc5958191059a282a051c01f01a6305428f84fb0af6164430985d50bae136c3fe81c710ad01b626b812118a100de0c6887e803f305428f801f03921c240e8908501b5007e06b80c701b2007c28f884109f6073c16380a9086e110c10f85530b22184c1d4837b06fa00c414f86eb07d627f400c88d7013600da00fc51f09f6028c0e780a509b601b406b83fd088605d42c88031003e0c8c1be904f1d760a1a036c4fb0a3e073c60a8335015601b430287090af502ae27d851f0146029442b84da814b184c23788930af5028e28f84fb0ffa137c262860b08da110c3a984008133234c047c8cd011e127c32187a30132006410081550f91026604c80a302de22c418387ec8147246c1ce85570b66028c4534099811e127c7e640958f921e8a047c4b9121216cc5aa88a0811b17b420f408b8bc61642044c3f31ca617ba043c54d0a8a014a040cf8713be081c50d407d92de25ac49f86a9125d01de2898c30809b08042ca4049a0023ffc08a404389420c2201bc4d70fc500ce62a8643067a150c3d54017844e000200ac02d012a007404b821b0b7615d2004c2dd0b7a0cd41aa876d108218ec3eb822f036e021c15c40038a060062000c0151bfe00041e28e050086380c2078d7b069e0e6402c8037000634e40048da5007a039c03e86ad1dbe05fc1918ddd020204b423883b2802b00040218e0308120f3c702400380020f2c6ff80431c060fa407040018012369401b8015002e000400183dd1bfe0f9c70386e508ee2382001cd390012369401e8001002e00540218e031c020e44034808f006e315c62c80ab04b202c46bd873b031a1ad46ee8081191e040407286071bf6080c1cf8de100ae1252000c0031af63814000804901ce00ca024c0431c06005470082590e761ad40018d7b000200246d28037191e00ce1c48d38802f005c0268e04802f00041e180170aa2315c62c8048802f00040d9801703a9005600081b3002e00540ea8033002a00040d98c5718b23eac024c1bf009101360218e03081237fc207834f1af501260048eb31c0e369443484d68067005400081b30086380c0048da5006e)) (q (ReplayFast.packedGroup 6 0x2b7c556863b148a2c3c01589c280fb02c431d802300fa296c051820b131d01f600e864d0c0a2cac31d8023003e2ab40458b2915be000c7bf8711093a01f2058c63b00462ab4045801d003e2ca456f851306fe028e31d8023003a007c8148003148a096c0864023802a0012001c01d003e18ec0018aad15be28e4576802b1371000e001801d0c76005400281210a06181411a87cb003e189c33781410c7e1e9409b40038c760054002801d003e181440f8a3515ba192c6698fe304021f2c001823500310076011801d0c76012453d401d888e0074011863b0092028c31386410f461c4c054883f0402006431d8015000a16e430287d5067227dc10381668147118c31d8015000a189c32087a30e9e1d7c23d80370b72118c31386a5025218ec30885cf09c60fbc26784cd1c72141c51f8b7303da0b9c80d408b8aae157459d4023954e008c04589b91386007404fcaad0aae00e2045caad0b66044a015c3810ca6044a011caad0aae007431d8a390072291200ec63b0bb6012434d40178a122d3200ac08b038a08140458337002a005c05185bb00560d5c0588611042619fc271801d045a1c8421b82d50046027c1b6842e816304ac04580a30b76005c01580b1180e04ca051c017014604ac0458015016e032c1ab80b103962e9c38c8bed090d032e21e8c96816f04ac05180470c4e005c226800f002a00dc27888351d1d005e0518015016e1ce405b808b02560cdc4068385002d00ae095832f01160cdc1c3802b049d02de095808b039602dc0658718816f022c0e580cd0e0e297a051c1cf011705a400c801501162fb43a8408b8116003c05180470331022e05b801880570cd41be838517da005c2ce4015802a06540cd802b011619f40f98018811700540cd8c090116067424f8047168e0f6c45d419d803e00dc763800f032a007c7de80151d8e003c422863d0f561af40cd8c090116141c29d844d117617bc3ad882c83370054283801f088e0814004800f108a1a6c35180368333335451241958396065419b8c2b002a14a4293871901b61f5c4894195866e30ac0458015832a00540e58199187a1c6438e85910c2622142ec419987fa0f441584015832a15540ca8611003200542e781ed07720d5c45c8ba8832b0654420800f0eb6007c0cc86050c4e011c0ce80191f7a08040cd8a28833b13fc1c941999082003c00f857b0b1606642ea8c3d0a7d066600c8fbd033208040cdccd30b5e29620ccc75b1fc628920cac841001e211450b8841001e1d6c00f80470fd628a20c7c61705e9020e63c80830bdd06363a18879030f0084770812483030ad4788834482fb18ec019408f9416023c50e41798fae18ec06d81090eda418a0b2c0a50f461a2477f906e814b411405281790c850296052863f0c5618b43218ff9008e08bc58b40a582fa18fc3138643008e291c19e87af0c5618b43da89c110d6126445d820b02ca02920bec6431ff21de20bcc63b2106011c2e785b90f5e291c0be86f10bcd05a610a801882cf26842fb899a82cb3a5c3d2881882b313dc2f885fb1f4501d603a82a6827f01d409f401180ea0042057c075015d055e03a834882ab01d4365415380ea1b420a8c0751d85053603a82ce829701d4762414988921a0c009414585ba1bec2de833e82832a640548a968257093c05bc009042902a65488ba31aa627cc1008019152605bc7a983ab14ed026e04d826704d231da04dcc2904c630b2046c5290b21022e29385290bd1005e00b863b011a00041c380f7011602dc05980a9042a093c5568513044e026c6bc40b781ee18ec0658613110a1c1c39485e8811718ec515800f1449005e31d838701960b6400b83870a0e022a00bc12b134218ec04680010166005c05b8227025618ec515412b8c7602340598017016e00040a08227006e11d409541418c7602cc00b800f139e232c09540b78c762ab40078141016e274429a89c88283294c29a8a4c816f2ab45978535094e1f7c5064017811a005c55689c11412142c5204017802e003c05b4017948a005c4e140b7816e28fa09ec43b11d901d642480751aa620ea03ac83b04161fca024c13d00ea003c02484a70956236a024c04900f313c401b4049806e16cc090813d00ea003c83b8ee914e6287c03c83310092407a09ec00f14ce01d609e84910c9e04845d1814100ea27c20a0c5b3174600dc2788275094e1eac3d686bd0d86050440b88130a8204ac227845116aa0dc41ba85110ed5050601b84f10b660484007803706620434024814517ce3a4209ec4470b6606e41d58b55132504ee0e2854e81230d441a9402d8122086200ec01d005904e62de82dd067d04ce1978216824b4104148411b8846114a08bc11f0246409408b4115900e005c4144091806a0452016c02d012104562dd856104a60452048c6670432024208ac5a10a6215d205fc0c3018a02fc17081118f4e22ea07fcbc3178a19b204cc20b013103d62238e7081bf0e5439f829081930a44028836c816f005c4df408d84723afc1c3400d866a19a432f888303ae12e404686690cbe220c19a824703ae19ac31280b701be046c75986130c4211ac0648553101e21c40889037017e003407a80d31ca903d6759846b0cd6154c81b8335000a0ca407a889b123a245435488c081930cd40eb866b0cbe152c1ee850d019206cc0da800d05de) (q (ReplayFast.packedGroup 6 0x3fa081cb0f0c4a2b5c100804f1d6e25840948231168a2efc5dc83ad108d03fe02786610bde174430483b70c0a1834332860b038e060c0b882ad02e6060455d40fd961e198c3058b190b4a0fbc26d8afe813f2a142d98f81150d0196071804f0c4a343c5bd8ca919f631c412083a3137e270c4d7857f077900e602786610bde026408c8e35042a097c13280e30b7e18940328d0f16f632a467d8c7104820e8c04f857701fa00e44dc409f8c4a0074316863d0f461dcc3e389bb053a277a032c065035a125c0278cf519362db463080e7084e0a5c12081508133038c02786610bde16fc33286250132027c00d8bdf08ae0a2407f8513003a020433b84971936090c5b640ff9892125c61d409f809e19842f785bf0c4a03f407f809f137103fe02786610bde16fc07e8625003a0e7431e87a90d5e03fc4da89bb0aae19dc24b858081ff013c312801d073a19842f785bf051e03f631289dd13662764435801d0c7a277c3d187a90cee1abc24b8581113617fc3fb409981c6189404c89bf138626bc00e839d07790266027806501c619842f7866500362f7c22b828901ee0f7c04c8b53188631246168c29187630e46a681ad084e163c7b6842c81ef013c25f40e7809e35340748b5c81c7198c24f85530c4a02e2070c01d19a608ac8228ea703cd034e5d181508037034c00d8b530482309200dc2430035034e0278b5d185a08fc62940cb809e199433081ef0195026e027809b172e2e2c1308b92819b03e437d40a9835e10c403e83c080532da45b68b5300522d5a025c0a916d2012c5a940cb8bfa085205bc05f0c4a3442058c3ab137102a6020803f1871028e2048b6881171a6c45e40558c4a22d4599820b0d362c3a027c04f01160e1402a408b81ee1e140e94071807e0f4c1f283df0a9201c465c8cc1196a332424b80e707162f940ab80fd2079013e04580a3066638642f18ccd01622e6c3c58f25015233141e983e519723304073867900020aac0278e9a81630ccc0588cc5015302a408640b187ca0f7c3468cc08153198c332866102b605745f2903f01fd022e31283850115028e31283e307d60fa41ca80a3070a0d0466240a386660b7a04ac32f00a9022e0e783410d7502160c1804907a901f639d815480ef085403b40558cc619943128661026a0152038c3e507be0f4c65c8cc103ee32d2037c5131769015603680fe803b0074223807d004602943d187130e9e01c40458055025202142334055803a0154038807d088e025432481bb00dd025600e807100fa008c05287a3088e3e32045c07100fa008c05287a300aa0074223808b02062562038c07d004602943d18055003a111c038808b00fa011c3f4408b802a01f400e800314f22994023803280fb0054001807d01162994574862b149e0732045c07d00aa007401b8379128d01f602a812080e33d2c4b4406f8ca6056202ac015003a015402480230006173c52388450c7e1eac35e858b03862e2445d844d0a0e111c34d807c80ab000c02a806f0116291c1ae833d0f5e1f5c05287ad0d8600540388a6506de0afc088408b948e0d742dc87af0b9e1f5c17c80db01f2020a038c01d10ce015403780030b9e162c28380a50f561af400e844700e2113403ec53b006d01c600a87d702da01c400185cf0b16291c19e87af0b7202943d1874f003a111c45d8083057e09c4220837303f6104c23c40718006173c2c585070f5e16e405287ab0d7a1e8c00e84470d12192c01b84ad0a76113404182f9015101be00180550b9e162c28380a50f460074223806f0d1217c401b87d30d4501be00e80550006173c2c580a50f561af422387cb0a0e11f4256853c80d71d6c3444055814a1eac35e87a30ebe0074223804700aa0d7455585070a521fe401b853b00de1a2420685af15d60384590405580aa00743eb800300d602f417c881b0a0e00dc3fc80a50f461d7c225806f812a0292035c05506720d0c00e80470fae02943d586bd088e000c77e803700d607ac40d85070a7901ae2de83391576042202ac01d088e02943d187810fb22e8c3ad401d803a000c03580a50f4601543eb800321060ce41a181c680d7420c00f80150046173c52385b90b16145c29284450581015600f805510a220cc3e0868880ab1f5c0019083038e007600c8215003a029c05287a3003e1edc3fc86890057006410080a50f461c4c0c7401d803e000c0118a4721061ebc2e7858b0a4a034c03780c50de9000e0158003003a007c31d866f00aa128c0a08a870c9613a403580710946281c51f85b71fc501ae015800300aa128c03e801d0c0a2b340908a8480ab00ac03e801d0c76181402a8acd02420064100819880ab00ac00e801f0c7601ac045805519aa23a2045c63b003a007c015806b0b660152035c02b0006007431384f51f22007c035869d116228a2035c20d112e3d4202aca6119aa124a015c07d0b7218442e784e3003a007c3028459117600ac41e806b03d900ae03e801d003e19bc0a085b90b9e1844271882107de18ec1dc84c300562ab40018055021a0cbc09384a5000211fc2be85071b5e40040c8405580fa007422c88bb0b72173c30884e3104218ec1dc84c30b0e000c3028055021a0cbc0938e251b4e2f0420c8d7e80ab14dc326866f1c1a38c47198429054a1724363874708a6039c0718d4700aa361a015c01d003e) (ReplayFast.packedGroup 6 0xd8a005c097009e19842f780110072070c0058149030a146a01cc0390022013c33085ef0892087201cc04f0cc217bc018804b0036025c00884490c4a148401c80c50a92071c0e883ed0077025405a8fea8073004400d8521009e19842f78031012e1124014860b02e6030411983ec8037025c008804f0cc217bc22486050096183400d816b0a560fcc06a81c10d720c9c0e3809480370fbc008804f0cc217bc22485bf00961994312801d11761b2408c8f0700360a244ee89e30a261692014c0110052136422081bd009e1984161808908b222ec7d24029806200a401c83ed002215241084039807a00440de86050876116c22c85e10636163444f40298c4a34cc025801b074e00f41228011009e189433083db0bde16fc2248029008200742c44029809e19841ed85ef0b7e00a4025801b00620044283803b1936318461d8297007e1f9c12f80388077013c1ed88bb0b0e00440de803d0cc217bc00380291a9a0154025801b0022016401d839100b900ee01d803f17150176215807f0d561b140b584bd07f50166025801b009e327c6328c3f174a0a5c01f82690fcd00a601e8011037a024c304866116e200a4271817308b62dd4207840916822da402ac059064500a602582450022013c312866100520e9c1ed85ef0b7e11242c4801d008234cc00d404193c60e344ee40298062012c5b88b690082006c0148b7f0bc210245ba4041a06a10545a0403d80ba16fc01e8b710082178405b80a316e901060088507009e19943308b53051200e201ec04100aa024c008845b027a0a4c13b83d908b206f4025804f0cca189433080b70bfa006c01e8f4d01361f9c4bb897312fe12b465340558082199430480110cc215d402e800b0b7e141c02780b70512015401c8c2c80ab00440de803d00ca015201ec03d007600fc5c581931769019614b804f0cca1984144804b0036353400885070c4a01fc3558f0b007203844d040558096006c62d8c4f0532309401f82610fcd0106025801100ba16fc0de804f008201c46a6806500ea015462f40758022141c1208297108e07a412f86b3042a1c3c168836b00723c92032c04f1946019464c4071802206f402e809308b61164383889e808300f4020803b1792064c5d0405d802206f404980310096013c31286610bde0f6c22d813d057a017400e82db06ae2cfc716832b008201dc648800104be211a02ec04f0cc217bc22c889f0021012e312804b08b2111c02786090c0a1994330805d00e2007411d84c3155a00840f783b905121c3404d89ef1406286450e88c305ce0eac324808e80e3012c031c459002210ec10e405d8096116422d8011009e182430286650cc2018c5ef85a101960a24201807101aa070c2c6805c80e305e444f405d80961164008843b0cc6182c79980351eaa0172031c5e1009700c40088507009e199431286610bde09942df82c50ff62f7c1448021006a077c01c8b53188630b461d8bc7185230c40318425052a0c4c1878bd7186a06ac2c78f6d1f6a0ecc0258c391c2210b41c5813e8073189403840318022141c02786650c4a198401c83cf0bde16fc018826517be2d4c14480718a2600740384031806200e470c837b16c100c600881b7009e19841e785ef0c0a183403a8031064d01d601c804f0cca20347164039879e00e2038c7c701010156632840918d100e602783c907a619842f780390c4a38d422b88210232006c02a88b5009e3534025801b00fe1ad434a80550a6e01d4038811b19d101c60278d4d003601fc3558f0b013210246348c4317f20a5c4238eb10156056c038825f1956144a03acbf502b6226a02acceb1a1a102468140398022013c33081c1079e17bc018c3251c69004600886250552004422c8039009e1814312807b006215ec03a808b00fa0f6c45a8055010a027c64c8c95193632b41d5848b0cea2b6204fc06301ca090404f8c6118be316c14c80a8813f013c5ef80cb023a30e461a80a9187502160278ca9189209046388bdf019501f62f0801080eb00442f08d1500f633e4218803119b206bc0278ca7053200e407280630022346403a809f0afa010463680af17be032c07b40318c0a01ec0088459006200e4031804f01a617842c580e31a2a329c67c8d19086a039414d808517fa125c0d6807d0f110216331860b06222d8c26e808481c718940458055075616cc53c80e3094e176a071c625150e3e0456b40d3802200c401c809f08b2013c31283db116a015464c824118723c7462f409f87b633aa03dc3cf002101c6072807a8063004401880110c4a0aa466240398022189401882a916f100c6312845901710046027809f1a9a018c01c80e30cc618143058011194e33142a98d0d1a2a2ff47dc832f0626109c2cc8cd90af631b426e81af0532060c1ea824101a50046027809f1a9a018c01c8625097614dc0188be517c22fe45ff8333084e0dec2298beb0e8e0a6400840318c4a12ec02786610bde0f0c81f903d05ee00c475d82c50036226c0738101039e0ccc79280710001039e0278bb5177e02ac5dc409f809e00e4071862516ba2dd45bd8b4916f2039c21383d316da01a425d859916c214dc5a78fb908a606a45b287470532054a04cc04f194601962048c9e8073038c02786610bde16fc04c820117da085475d811904ca097c71a803900ca027c07e81030b9e)))) (q (q (ReplayFast.packedGroup 6 0xcba04ac0b30b7a0b742c38335012a036406b8f111a9e00c401a81d5066a00c401d88ab024a097204ac33517f60b742de809500e2011409d803b00ba0ad44554095866a063200dc20d05ea04b400d400180022a9a03ac00100e901ce000807281270004829408f80020452045c001022d02260008aac810b0004289408180022b7a03fc001110d01f600086be80ef00043f0406b8002179202dc0010b0901460008864809f00045454049800229c2023c001142500f60008ab48067000459c402b800227ea013c0011455008e0008a7e804300044a5401d8002268200cc0011415005600089c2802300044dc400f80021b3a006c0011561002e2348006800b16ec12885d30a2d0006000800d1552002c00780050c9e012c00080370fd60582007c0011546003c00888fb0091003e00780011449004600089f6801f0034000820f001e02943d289f7103a41aa007c00b0a0a001403b800500160034000820f014a1e8c0248067006e13c434488b10966008a006c00b000a005400e800f001a004431d85050c9e16e42e787d70aaa07fc26a8359007a009a008c00d0c76003c005801d0a0a0014010812f0b72173c3eb855506b2095418c81fe801b007400a800f00161414002800103ea0d6408f800d1e761e8a007c00b02de0072006c0a5100618fa005c00b014a1e8c3898001001a006410082f502462332006c001128d002e0008010800b013c00680050016011c0008b110c5a18f43d1896d1ba62cf2005c00b00022a92005cff90f521abc0068049000200cc00585bd000a0034000876300a20064007820104fa3aec08c805b1eba11a40bd400f9ff21e8c000800f102a00ac2e540518b7a002c028800500320804002805b80021fbc02d8158801f00046e9895c801716bc00280011f7a3bfa002c001000a02943d2800b000e003c09b400b80161944025804f8092011c1028023800227dc3b38a6a800b002c0e78004801700dc0068023001616f403580070672013a035c0a50f46139c000806b00b70004007c5af1549002e00080050026022c0028013088e00043b1800f0f42390c15781a30016016a019ca2515520e3c5514023804608140024023814a1e8c03e8036801b00cc01b801d001a05bc01180a50f4a007c0038a17026d003600e864d00fe006410a800d0f7d01fe01b8033803a01fc0238023014a1e8c00a800102de02040a180010c7600cc4a3408180020054011896902fa2b2a03fc023014a1e8c03ec001142e13c403540498002266a009c0450601000630d80130922012400081208027027403e80a50f4a004a03ec61b003201c619c807080d308a400340678a06193c2dc803108b2057c25c87e50c3e065c5598eb30a1218741f984e2808b01a432d833705ba0a441ca80690cb60cdc16e828920560a44050825f080e041c2028067052e3f14328864f06d60dec191804507f23e947fd8fad1f0a10840a5406985fa041c1b5837b07ee01141c283ef098e01a4328864f04be101c14c8fad1f4a3fec2108163029901ee100824f154e082c0584075890a2acc22f861300ea001a03bc337008101d62bd858d155a141c2df8314806b16f42a280350a9a014c52f40738ae601c62de804e805f09cc137802e80df083407d400180022b32032c001021d018e000823480bb00040fe405980020baa02ac00104d501460008790809f00043ea404b80022caa020c00102ed00fe0008838807b0004429403b80020e7a01cc0011d1100d60008e5880630004336402f800236fa014c4a90611009e06785a102160ccc0634013804e001a008c1471449003e546885e8017000419b82dd0b7a1d243ea800782822a440008a97001e001c002864f0016012459589f317462a5a003ca91000e2a5c05287a30ee631141d385ad0cde191c009816502be41b2003c00713e6004454b40078052002c2828339000d00a654b80a50f46191c54880138c7229da007ca91001e155c54b8015153218a412785b31695003e0098029152e2a4400780a50f46002c127802d040203c44858cdc80532a5c548800f014a1e8c3b9824f040233b4592401b8b66191c739400b821a2a5c00d80190402002c4b18f890149006e0908a9680272a5c00a8a9913e600464bd8a90801704840a38a4a800f00040bb8a948003002c1f48001009e19842f7400180161994330800100a2085410c81f105a5000600583eb000e004c00880010c4a135c38a80b880270044005804f0cca19846238513072a0a42003c00b200619840278665000e0a4403780118002002c079804f0cca198406f82050665001e1ca800a80030004005862507d602e466240018bc2002c1f5800b0cc6187c2a980f30892001c63d801319720044039800080270f5c0054011801603cc0278c91198203a429b842508a61d2c387873f069a30c2005c6050016004400985e10b19004e031800a8023004400584590806116c21d8029009e198c30486050cca1894330860b0386004c3da85df0dea14b4077801d09c23d5401a832b0bfa01da005c6630c1600a400584e10022013c33085ef0892012c0188625036e39ac12485490bae1a0c1f6802f038e1cbc01d400b8022013c33085ef089200a402580310c4a025c00d800b0bae1a0c294801f01b6037436d80b9097634345bc8c6d194e33e466c8bab183a090414b8425034e) (ReplayFast.packedGroup 5 0x3e105801c800b00042d980891836000400e8563004d000e00f800f0006420c00b85b90b9e00140688a470a2e004c01f4017803e001c00683f5001e02042758003005a162c28384cd0ec21b64000871f002e33b2016c01f000e003400785bf07ea00042c987870db233b405d801784160042007c01f000e00043268501001e16fc2eb85d50b9e022400685570fca12e428386830cfa1adc2a3807508be01440328783038e04c2007c5010002007c00384eb0c96003c2dc85bd001a15643f285071c9e117c300846505e60062007c00f001a1ebc1868004801f005c009800e802f007c00383f50b0e005c044863b0c261934171801f08b21f943768c211ff608543fd808507060f2419986ef1bc9005e2c687c50dd9003e00b800f0b19005e31d808908b21f9442686ed0a461fec195808f03d5001600b8005005a12e40014017803e005c0018054802f007c02a85b9003e173c068861109c612e42808016805b007c2dc85cf01a2001430880030772138c2808b4d005e417a002c01f014e1e648418004802b16cc000400f836a003c16b80131de600e2007c00f00260cca007c5bd002606d40188033005a000400780350e8207840ec87d11b760d9407680f30106193445d867f0b7e1a0c0068559007605d411480071e7e08041438efb11ae00dc18f8014807711ac02c4035801e004c016816f20ad003e016801320ae00042de8013036a00c4019802d11760d6c2f7800d00fe003c2ea8035040202f40eb40358ab203d2019c36106be175c2f74031805a06d400980f903b500b6009802d08b206d42de851b0b7a17bc34183eb00a500b60098107009600b422e8792805b16f400981b50a3617bc00f88bb0576175434180870db63e94483873c8027004c0068031005a09440198035066a0104000806b09ca146400e403581ae2fec3a885cf0e320232019cbfb044500b60188013001a0cd416e85bd0e160a2c02b874300e200b2018c031066a16f44788138806303b41cb81cb0dc2004c00685bd05ba0cd402080c30062116c05f85ef01da0e5c75d826d0302017c086814f00c100c607580c8802700c40098a5f07d2116c22a833505ba16f40598145020e033401d828c802700c42de82dd0dda297c22a845b065e161c19a8bfb05ba16f47638091021a004c3a185b1030e0972009c089000215642c3833505ba16f40098071008a00ec003805d1156091401a85c100ee02b401940358002165403d838c806302540da837b0b7a0b742c385bf00020cd45fd80970e0e037c0838031006a062401d88ab072e09140264097866a07440e580ed067e049448640958b0e02cc04a8d3b0012)) (q (ReplayFast.packedGroup 4 0x6600e800300d61464000400d801a0122009c0090972043400c84eb0026022200cc85b0d82006a009c009003e002c0138483074e01bc000400d8112003400980850002155c004801300b6193c2dc874d000a000c0358e71000100360098a17010a000400680030112155c2b587710d3e0064016802480331dec3608009003e002c7668358802b011c2878018801300840018015004600dc004803c8043008c0188003002a00f40178021006a00cc01540358c8e0004031804b001a005c2ac84e917ed00ce3238001041a13d473940318062008a004c009009d00c61d58000805f000c0358005002a01b43428e97001f000400782f4805b170401e4021800216cc272800300d6000434386a101123d6c00e4007801601a40038b4d00423f82013c00b0115001e270800680431474003401f89fa001a00bc651000d00460018066801313bc021400589f20082001c0050112016c00180010bf600ac0498f8a8007001404480030002155c04280791ce10016002817f000605bc039800100fa00240088a78801300140bf807300fa00041728088800b001400b8009000202140448a1716b21dec36082f5021a048c010401780121f5c31d85b90b9e08bc2aa81ff067601042688054801300240024011820a0042004c0090006075a002c001000a) (q (ReplayFast.packedGroup 2 0x1e0048017000d00360018029009d001e00480030c8e0084003800d10f6011c00d80150d150036009800c800f002c00f84b91bb600440c580068027000c3238001002601e2006c0030c8e1964361800d1fea0072010c0090016007c0018647000200142b7802a8007000c01e401b89e2011a00bc0170601) (ReplayFast.packedGroup 1 0x42758018800300042d980090016000c3238007000a1964360800d1bb6047c007400d806e001c002800d0219)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35691 : (runProg 6 (evenMask 217) (s35691,get4 s35691 0) p35691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4171 u84 84) u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z5271 u114 114),Z864,Z864⟩,⟨(R Z1920 u102 102),Z6224,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4706 u115 115),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1118,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1118,Z1118⟩,⟨Z2177,Z6462,Z2177,Z2177⟩,Z3256⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u76 76) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5795 u107 107),Z1359,Z1359⟩,⟨(R u126 Z2386 126),Z6656,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨Z657,(R Z5072 u84 84),Z657,Z657⟩,⟨(R u80 Z1644 80),Z6028,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2634 u52 52),(R Z6995 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4338,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R (R (R Z5422 u29 29) u93 93) u107 107),Z921,Z921⟩,⟨Z1977,Z6284,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7742 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,(R (R Z4761 u76 76) u84 84),Z290,Z290⟩,⟨(R u7 Z1145 7),(R (R Z5571 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,Z3328⟩,⟨⟨(R u26 Z446 26),(R Z4904 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1390,(R Z5824 u114 114),Z1390,Z1390⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,Z3609⟩,⟨⟨Z703,(R (R (R (R Z5113 u29 29) u84 84) u93 93) u124 124),Z703,Z703⟩,⟨(R u65 Z1698 65),Z6070,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2766,Z7092,Z2766,Z2766⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4404 u29 29) u93 93) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R Z5476 u107 107) u115 115),Z976,Z976⟩,⟨(R u71 Z2018 71),Z6380,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4811 u76 76) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1183,(R (R Z5619 u107 107) u114 114),Z1183,Z1183⟩,⟨Z2299,(R Z6550 u28 28),Z2299,Z2299⟩,Z3382⟩,⟨⟨Z499,(R (R Z4969 u29 29) u93 93),Z499,Z499⟩,⟨Z1559,Z5954,Z1559,Z1559⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6843 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3666⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z6128,Z1791,Z1791⟩,⟨Z2836,Z7224,Z2836,Z2836⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R (R Z4603 u107 107) u115 115),Z88,Z88⟩,⟨Z1077,(R Z5502 u115 115),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4859 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),(R Z5768 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2346,Z6602,Z2346,Z2346⟩,Z3441⟩,⟨⟨Z599,(R (R Z5027 u107 107) u124 124),Z599,Z599⟩,⟨(R Z1601 u93 93),(R Z5990 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R (R Z5186 u84 84) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),Z6190,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7491 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4030 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4197 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5280 u107 107) u115 115),Z877,Z877⟩,⟨(R u38 Z1925 38),Z6244,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2951 121),(R Z7594 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4737 u29 29) u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R Z5555 u29 29) u93 93) u107 107),Z1124,Z1124⟩,⟨Z2188,Z6476,Z2188,Z2188⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z405 1),(R (R Z4883 u76 76) u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1364 u28 28),(R Z5801 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6670,Z2402,Z2402⟩,Z3545⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5096 u84 84) u114 114),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨Z2723,Z7017,Z2723,Z2723⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4364 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R Z5427 u29 29) u93 93),Z935,Z935⟩,⟨(R u7 Z1987 7),Z6354,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z7753 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4770 u29 29) u76 76) u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R (R Z5576 u29 29) u93 93) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2249,Z6522,Z2249,Z2249⟩,Z3341⟩,⟨⟨(R u26 Z459 26),(R Z4913 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5833 u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2443,Z6734,Z2443,Z2443⟩,Z3615⟩,⟨⟨(R u7 Z720 7),(R Z5119 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1718 38),Z6084,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2771,(R Z7132 u28 28),Z2771,Z2771⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4415 u29 29) u93 93) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),Z5481,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1199,(R (R Z5638 u114 114) u115 115),Z1199,Z1199⟩,⟨Z2310,(R Z6558 u28 28),Z2310,Z2310⟩,Z3388⟩,⟨⟨Z515,(R (R Z4975 u29 29) u93 93),Z515,Z515⟩,⟨(R Z1574 u29 29),Z5962,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u80 Z2487 80),Z6857,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3691⟩,⟨⟨(R u80 Z794 80),(R (R Z5167 u84 84) u115 115),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6138,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2849 u56 56),(R Z7252 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4619 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5513 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6430,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z4863 u76 76) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5774 u114 114) u115 115),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 Z2354 62),Z6610,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3447⟩,⟨⟨Z621,(R Z5043 u114 114),Z621,Z621⟩,⟨(R Z1605 u93 93),Z5998,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6895,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3757⟩,⟨⟨(R u1 Z827 1),Z5214,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6196 u28 28),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7501,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4066 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4240,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R Z5292 u114 114),Z887,Z887⟩,⟨(R u38 Z1929 38),(R Z6256 u28 28),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R (R Z5560 u29 29) u93 93) u114 114),Z1128,Z1128⟩,⟨Z2200,(R Z6494 u28 28),Z2200,Z2200⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R (R Z5806 u107 107) u114 114),Z1373,Z1373⟩,⟨Z2408,Z6680,Z2408,Z2408⟩,Z3563⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1672 1),Z6052,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,Z7082,Z2738,Z2738⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4390 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5464 u107 107),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z6362 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7798,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4778 u76 76) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5582 u29 29) u93 93) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z6534 u28 28),Z2258,Z2258⟩,Z3355⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4923 u29 29) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5839 u114 114),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2451,(R Z6754 u28 28),Z2451,Z2451⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5150 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1753 100),Z6104,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 Z2781 62),Z7146,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1053,(R Z5488 u114 114),Z1053,Z1053⟩,⟨(R u38 Z2045 38),Z6404,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4822 u29 29) u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R (R Z5755 u107 107) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2323,Z6572,Z2323,Z2323⟩,Z3417⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5012 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1584,Z5968,Z1584,Z1584⟩,⟨(R u80 Z2498 80),Z6878,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3710⟩,⟨⟨(R u80 Z804 80),(R (R Z5173 u84 84) u115 115),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1851 100),Z6160,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u120 Z2854 120),Z7266,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4646,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R (R Z5519 u29 29) u93 93) u124 124),Z1105,Z1105⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,Z3229⟩,⟨⟨(R u71 Z364 71),(R (R Z4868 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5784 u124 124),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6628,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3498⟩,⟨⟨Z629,(R (R (R Z5059 u29 29) u84 84) u93 93),Z629,Z629⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6006,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6900,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1873 38),Z6206,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2938 57),Z7517,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4316 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5301 u114 114) u124 124),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1937 38),Z6272,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2959 121),Z7727,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R (R Z4751 u76 76) u84 84),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5565 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z6502,Z2210,Z2210⟩,Z3323⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5812 u107 107) u124 124),Z1384,Z1384⟩,⟨Z2425,Z6698,Z2425,Z2425⟩,Z3570⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2755,Z7088,Z2755,Z2755⟩,Z3833⟩⟩,⟨⟨⟨Z35,(R (R (R Z4398 u29 29) u93 93) u114 114),Z35,Z35⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5471 u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u71 Z2010 71),Z6370,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4804 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5609,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2279 100),(R Z6542 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3373⟩,⟨⟨(R Z491 u90 90),Z4958,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),(R Z5852 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,(R Z6808 u28 28),Z2459,Z2459⟩,Z3649⟩,⟨⟨(R u71 Z742 71),(R (R Z5155 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z6118,Z1782,Z1782⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7167,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4589 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u93 93),(R Z5495 u114 114),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6412 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z4829 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),(R Z5760 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2336,Z6586,Z2336,Z2336⟩,Z3427⟩,⟨⟨Z550,Z5017,Z550,Z550⟩,⟨Z1589,Z5980,Z1589,Z1589⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3725⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5178 u84 84) u114 114) u115 115),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1855 100),Z6180,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2865,Z7287,Z2865,Z2865⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z158,(R Z4666 u124 124),Z158,Z158⟩,⟨Z1109,(R (R Z5544 u29 29) u93 93),Z1109,Z1109⟩,⟨(R Z2157 u58 58),Z6452,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4872 u76 76) u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1352,(R (R Z5790 u107 107) u114 114),Z1352,Z1352⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6638,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3505⟩,⟨⟨(R Z649 u93 93),(R (R Z5067 u84 84) u114 114),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1637,Z6014,Z1637,Z1637⟩,⟨Z2630,(R Z6949 u28 28),Z2630,Z2630⟩,Z3782⟩,⟨⟨(R u65 Z851 65),(R (R Z5231 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z6214,Z1888,Z1888⟩,⟨(R u57 Z2942 57),(R Z7568 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4176 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z866 26),(R Z5275 u124 124),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1921 u102 102),Z6230,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7591 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4707 u115 115),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1119,(R (R (R Z5552 u29 29) u93 93) u107 107),Z1119,Z1119⟩,⟨Z2183,Z6464,Z2183,Z2183⟩,Z3257⟩,⟨⟨(R u1 Z396 1),(R Z4879 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1360,(R (R Z5796 u107 107) u114 114),Z1360,Z1360⟩,⟨(R u126 Z2390 126),Z6658,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩,⟨⟨Z661,(R (R (R Z5088 u29 29) u84 84) u93 93),Z661,Z661⟩,⟨(R u80 Z1646 80),Z6030,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2635 u52 52),(R Z6996 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4350 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R Z5423 u29 29) u93 93),Z922,Z922⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z7743 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z294,(R (R (R Z4762 u76 76) u84 84) u114 114),Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z6514,Z2245,Z2245⟩,Z3333⟩,⟨⟨(R u26 Z452 26),(R Z4906 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1391,(R Z5827 u114 114),Z1391,Z1391⟩,⟨Z2435,Z6723,Z2435,Z2435⟩,Z3610⟩,⟨⟨Z705,(R (R (R Z5114 u29 29) u84 84) u93 93),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6076,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2767,Z7096,Z2767,Z2767⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4405 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5477 u107 107),Z982,Z982⟩,⟨(R u71 Z2019 71),Z6382,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4813 u29 29) u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R (R Z5620 u107 107) u115 115),Z1193,Z1193⟩,⟨Z2304,(R Z6552 u28 28),Z2304,Z2304⟩,Z3384⟩,⟨⟨Z500,(R (R Z4971 u29 29) u93 93),Z500,Z500⟩,⟨Z1560,Z5956,Z1560,Z1560⟩,⟨Z2481,(R Z6844 u28 28),Z2481,Z2481⟩,Z3668⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6130 u28 28),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2839,Z7245,Z2839,Z2839⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4614 u107 107) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5505,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z338 7),(R Z4860 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z5770,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2347,Z6604,Z2347,Z2347⟩,Z3443⟩,⟨⟨Z606,(R Z5030 u114 114),Z606,Z606⟩,⟨(R Z1602 u93 93),(R Z5992 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6892,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),(R (R Z5188 u84 84) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6192,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7494,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4200 u29 29) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z879 26),(R (R Z5283 u107 107) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1926 38),Z6248,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u121 Z2952 121),(R Z7596 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124),Z1125,Z1125⟩,⟨Z2194,Z6480,Z2194,Z2194⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4885 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5802 u107 107) u114 114) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z6672,Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u80 Z679 80),(R (R Z5097 u84 84) u115 115),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,Z7022,Z2729,Z2729⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4370 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R (R Z5429 u29 29) u93 93) u124 124),Z938,Z938⟩,⟨(R u7 Z1990 7),Z6356,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4774 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5577 u29 29) u93 93) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,Z6524,Z2252,Z2252⟩,Z3351⟩,⟨⟨(R u26 Z460 26),(R Z4914 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5834,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2448 u107 107),Z6735,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3616⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1729 38),Z6086,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2772,(R Z7133 u28 28),Z2772,Z2772⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4418 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5482 u114 114),Z1046,Z1046⟩,⟨Z2024,Z6392,Z2024,Z2024⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R Z5639 u114 114),Z1203,Z1203⟩,⟨Z2313,(R Z6560 u28 28),Z2313,Z2313⟩,Z3390⟩,⟨⟨Z519,(R (R (R Z4977 u29 29) u93 93) u124 124),Z519,Z519⟩,⟨(R Z1577 u29 29),Z5963,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u80 Z2489 80),Z6858,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3694⟩,⟨⟨(R u80 Z798 80),(R Z5168 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1848 100),Z6144,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2850 u56 56),(R Z7253 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4630 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R (R (R Z5515 u29 29) u93 93) u114 114),Z1089,Z1089⟩,⟨(R u121 Z2119 121),Z6432,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z361 71),(R Z4864 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5775 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6614,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3449⟩,⟨⟨(R Z623 u29 29),(R (R Z5045 u114 114) u124 124),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R (R Z2582 u52 52) u58 58),Z6896,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3760⟩,⟨⟨(R u1 Z828 1),(R Z5216 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6198,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u120 Z2920 120),Z7503,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4313 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5296 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1930 38),Z6260,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2956 121),(R Z7651 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4745 u76 76) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R (R Z5561 u29 29) u93 93) u115 115),Z1129,Z1129⟩,⟨Z2204,(R Z6496 u28 28),Z2204,Z2204⟩,Z3320⟩,⟨⟨(R u65 Z424 65),(R (R Z4890 u76 76) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5807 u107 107) u115 115),Z1375,Z1375⟩,⟨Z2413,Z6688,Z2413,Z2413⟩,Z3564⟩,⟨⟨Z683,(R (R (R Z5105 u29 29) u84 84) u93 93),Z683,Z683⟩,⟨(R u1 Z1675 1),Z6054,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2740,Z7084,Z2740,Z2740⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4392 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5465,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6364 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z7802,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4782 u76 76) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5583 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R Z6536 u28 28),Z2261,Z2261⟩,Z3357⟩,⟨⟨(R Z488 u76 76),(R (R Z4952 u29 29) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5841 u114 114) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2452 u107 107),Z6761,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3644⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5151 u84 84) u114 114),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6108,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7147,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4570 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R Z5489 u115 115),Z1056,Z1056⟩,⟨(R (R Z2055 u36 36) u56 56),Z6406,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4824 u29 29) u76 76) u93 93) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1208 u56 56),(R (R Z5756 u107 107) u115 115),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2325,Z6576,Z2325,Z2325⟩,Z3422⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5013,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1585,Z5974,Z1585,Z1585⟩,⟨(R Z2501 u128 128),Z6882,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3713⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5174 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6168,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u120 Z2855 120),Z7267,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z141,Z4648,Z141,Z141⟩,⟨Z1106,(R (R Z5520 u29 29) u93 93),Z1106,Z1106⟩,⟨Z2140,Z6440,Z2140,Z2140⟩,Z3230⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4869 u76 76) u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5785,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2364 62),Z6632,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3500⟩,⟨⟨Z632,(R Z5063 u84 84),Z632,Z632⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6008,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2625,Z6909,Z2625,Z2625⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R (R Z5227 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1876 38),Z6208,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z2939 57),(R Z7524 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5302 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u38 Z1939 38),Z6276,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2960 121),(R Z7737 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1139 7),(R (R (R Z5566 u29 29) u93 93) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6506,Z2212,Z2212⟩,Z3325⟩,⟨⟨(R u65 Z431 65),(R (R Z4897 u76 76) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5816 u107 107) u124 124),Z1386,Z1386⟩,⟨Z2427,Z6700,Z2427,Z2427⟩,Z3572⟩,⟨⟨(R u80 Z693 80),(R (R (R (R Z5109 u29 29) u84 84) u93 93) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1692 65),(R Z6062 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2757,Z7089,Z2757,Z2757⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4399 u29 29) u93 93) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u115 115),(R Z5473 u107 107),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2012 71),Z6374,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z316 7),(R Z4805 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5615 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z6544 u28 28),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3375⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4959,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5858 u114 114) u124 124),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2475 u64 64),(R Z6829 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R Z5156 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),Z6120,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2807 126),(R Z7205 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4590 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u93 93),(R (R Z5497 u114 114) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6414,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z333 71),(R Z4831 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z5761,Z1222,Z1222⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,Z3428⟩,⟨⟨Z555,(R Z5019 u124 124),Z555,Z555⟩,⟨Z1597,Z5984,Z1597,Z1597⟩,⟨(R u57 Z2515 57),Z6888,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3729⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5179 u84 84) u114 114),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6182,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2866,Z7291,Z2866,Z2866⟩,(R Z4017 u76 76)⟩⟩,⟨⟨⟨Z162,Z4670,Z162,Z162⟩,⟨Z1112,(R (R (R Z5545 u29 29) u93 93) u114 114),Z1112,Z1112⟩,⟨(R Z2159 u58 58),(R Z6454 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R (R Z5791 u107 107) u115 115),Z1353,Z1353⟩,⟨(R u126 Z2377 126),Z6642,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3506⟩,⟨⟨(R Z650 u93 93),(R (R Z5068 u84 84) u115 115),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u80 Z1638 80),Z6018,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2631,(R Z6961 u28 28),Z2631,Z2631⟩,Z3783⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5233 u29 29) u93 93) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6216,Z1897,Z1897⟩,⟨(R u57 Z2944 57),(R Z7578 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4182 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z873 26),(R Z5278 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1922 u102 102),Z6232,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2949 121),(R Z7592 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4730 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R (R (R Z5553 u29 29) u93 93) u107 107) u114 114),Z1121,Z1121⟩,⟨Z2185,Z6468,Z2185,Z2185⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z4881 u76 76) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R Z5798 u107 107),Z1361,Z1361⟩,⟨(R u126 Z2393 126),Z6660,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5092 u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),Z6032,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2637 u52 52),(R Z7000 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4354,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R (R (R Z5425 u29 29) u93 93) u114 114),Z924,Z924⟩,⟨(R u7 Z1984 7),Z6350,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7749 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4766 u76 76) u84 84) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z5573 u29 29) u93 93) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,Z6516,Z2246,Z2246⟩,Z3337⟩,⟨⟨(R u26 Z454 26),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1392,(R Z5828 u115 115),Z1392,Z1392⟩,⟨Z2437,Z6725,Z2437,Z2437⟩,Z3611⟩,⟨⟨(R u7 Z716 7),(R Z5117 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6078,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2769,(R Z7097 u28 28),Z2769,Z2769⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4408 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5479 u107 107) u124 124),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6384,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3124⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,(R (R Z5623 u107 107) u124 124),Z1194,Z1194⟩,⟨Z2306,(R Z6554 u28 28),Z2306,Z2306⟩,Z3385⟩,⟨⟨Z503,(R (R Z4972 u29 29) u93 93),Z503,Z503⟩,⟨Z1562,Z5958,Z1562,Z1562⟩,⟨(R u80 Z2484 80),(R Z6845 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3670⟩,⟨⟨(R u80 Z787 80),(R (R Z5164 u84 84) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1845 100),(R Z6132 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2842,(R Z7248 u28 28),Z2842,Z2842⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4616 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z5511 u29 29) u93 93),Z1080,Z1080⟩,⟨(R u57 Z2095 57),Z6426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z340 7),(R Z4861 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5772 u124 124),Z1235,Z1235⟩,⟨Z2348,Z6606,Z2348,Z2348⟩,Z3445⟩,⟨⟨Z612,(R Z5034 u124 124),Z612,Z612⟩,⟨(R Z1603 u93 93),Z5994,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2570,Z6893,Z2570,Z2570⟩,Z3754⟩,⟨⟨(R u1 Z823 1),(R Z5189 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6194 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u120 Z2914 120),Z7495,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4230 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z882 26),(R Z5287 u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1927 38),Z6252,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z2953 121),Z7605,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4742 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1126,Z1126⟩,⟨Z2196,Z6484,Z2196,Z2196⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R (R Z4887 u76 76) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5803 u107 107) u114 114),Z1369,Z1369⟩,⟨Z2406,Z6674,Z2406,Z2406⟩,Z3547⟩,⟨⟨(R u80 Z680 80),(R Z5098 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),Z6047,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,(R Z7043 u28 28),Z2732,Z2732⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4382 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R Z5430 u29 29) u93 93),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6358,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z7763 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4775 u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z6530,Z2254,Z2254⟩,Z3352⟩,⟨⟨Z462,(R Z4917 u84 84),Z462,Z462⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5837 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2449 u107 107),Z6737,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3619⟩,⟨⟨(R u7 Z723 7),(R Z5123 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z6092,Z1732,Z1732⟩,⟨(R u62 Z2777 62),(R Z7134 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4420 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1047 u29 29),(R Z5483 u115 115),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2030,Z6400,Z2030,Z2030⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4820 u29 29) u76 76) u93 93) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z5753 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2316,(R Z6566 u28 28),Z2316,Z2316⟩,Z3412⟩,⟨⟨(R Z540 u76 76),(R (R Z4978 u29 29) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1578,Z5964,Z1578,Z1578⟩,⟨(R u80 Z2493 80),Z6866,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3696⟩,⟨⟨(R u80 Z799 80),(R Z5171 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1849 100),Z6148,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2851,(R Z7254 u28 28),Z2851,Z2851⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4636,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R (R Z5516 u29 29) u93 93) u115 115),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6434,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4866 u76 76) u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u26 Z1296 26),(R (R Z5777 u114 114) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u62 Z2358 62),Z6620,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨(R Z625 u29 29),(R Z5046 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6002,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6897,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3762⟩,⟨⟨(R u1 Z830 1),Z5218,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1866 100),Z6200,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7512 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4314 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5298 u114 114) u115 115),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1931 38),Z6264,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4747 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5562 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2206,Z6498,Z2206,Z2206⟩,Z3321⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1376,Z1376⟩,⟨Z2415,Z6690,Z2415,Z2415⟩,Z3566⟩,⟨⟨(R u80 Z689 80),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1677 1),Z6056,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2741,(R Z7085 u28 28),Z2741,Z2741⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4394 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5467 u114 114),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u7 Z1997 7),Z6366,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z7824,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5586 u29 29) u93 93) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u36 36),(R Z6538 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3359⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4956,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5842 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2453 u107 107),(R Z6796 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3645⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5152 u84 84) u115 115),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u62 Z2790 62),Z7155,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),Z5490,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6408,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5757 u107 107),Z1210,Z1210⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,Z3424⟩,⟨⟨(R Z545 u107 107),Z5014,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,Z5976,Z1586,Z1586⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,Z3715⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5176 u84 84) u124 124),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1853 100),Z6172,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u120 Z2859 120),Z7275,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z153,(R Z4650 u114 114),Z153,Z153⟩,⟨Z1107,(R (R (R Z5542 u29 29) u93 93) u107 107),Z1107,Z1107⟩,⟨Z2149,Z6448,Z2149,Z2149⟩,Z3231⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5788 u124 124),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6634,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3501⟩,⟨⟨(R Z646 u93 93),(R Z5065 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6010,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6911,Z2626,Z2626⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R (R Z5228 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1879 38),Z6210,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2940 57),(R Z7530 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4330,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5308 u124 124),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1940 38),Z6278,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2961 121),(R Z7738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R (R Z4758 u76 76) u84 84),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R (R Z5567 u29 29) u93 93) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z6508,Z2213,Z2213⟩,Z3326⟩,⟨⟨Z436,(R (R Z4899 u76 76) u124 124),Z436,Z436⟩,⟨Z1388,(R Z5817 u114 114),Z1388,Z1388⟩,⟨Z2429,Z6706,Z2429,Z2429⟩,Z3579⟩,⟨⟨Z695,(R (R (R (R Z5110 u29 29) u84 84) u93 93) u115 115),Z695,Z695⟩,⟨(R u65 Z1694 65),(R Z6064 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,Z7090,Z2758,Z2758⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4402 u29 29) u93 93) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5474 u107 107),Z971,Z971⟩,⟨(R u71 Z2013 71),Z6376,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z4807 u76 76) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,(R Z5617 u107 107),Z1177,Z1177⟩,⟨Z2295,(R Z6546 u28 28),Z2295,Z2295⟩,Z3378⟩,⟨⟨Z493,Z4962,Z493,Z493⟩,⟨Z1553,(R Z5859 u114 114),Z1553,Z1553⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6839 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3661⟩,⟨⟨(R u71 Z746 71),(R (R Z5158 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),Z6124,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4598 u107 107) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),(R Z5498 u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u120 Z2076 120),Z6416,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3198 126)⟩,⟨⟨Z334,(R (R Z4832 u76 76) u114 114),Z334,Z334⟩,⟨(R u120 Z1223 120),(R Z5762 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,Z3430⟩,⟨⟨Z561,(R (R Z5023 u107 107) u114 114),Z561,Z561⟩,⟨Z1598,Z5986,Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1857 100),Z6184,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2877 u115 115),(R Z7322 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4686 u114 114) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1113,(R (R Z5547 u29 29) u93 93),Z1113,Z1113⟩,⟨(R Z2161 u58 58),(R Z6456 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3254⟩,⟨⟨Z387,(R (R Z4875 u76 76) u107 107),Z387,Z387⟩,⟨Z1355,(R Z5792 u107 107),Z1355,Z1355⟩,⟨(R u126 Z2380 126),Z6644,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3517⟩,⟨⟨(R Z651 u93 93),(R Z5069 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u80 Z1640 80),Z6020,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2632,(R Z6993 u28 28),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R u65 Z854 65),(R (R Z5234 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,Z6218,Z1911,Z1911⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4184 u84 84) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z875 26),(R (R Z5279 u107 107) u114 114),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1923,Z6240,Z1923,Z1923⟩,⟨(R u121 Z2950 121),(R Z7593 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z194,(R Z4736 u76 76),Z194,Z194⟩,⟨Z1123,(R (R (R (R Z5554 u29 29) u93 93) u107 107) u115 115),Z1123,Z1123⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z404 1),(R Z4882 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1363 u28 28),(R (R Z5800 u107 107) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,Z3525⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5095 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1654 u128 128),Z6036,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2719,Z7009,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4362 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z5426 u29 29) u93 93) u115 115),Z926,Z926⟩,⟨(R u7 Z1986 7),Z6352,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7751 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4767 u76 76) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z6518,Z2248,Z2248⟩,Z3339⟩,⟨⟨(R u26 Z456 26),(R Z4911 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1393,(R Z5831 u115 115),Z1393,Z1393⟩,⟨Z2441,Z6726,Z2441,Z2441⟩,Z3613⟩,⟨⟨(R u7 Z719 7),(R (R Z5118 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨Z2770,(R Z7130 u28 28),Z2770,Z2770⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4414 u29 29) u93 93) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R Z5480 u107 107),Z1027,Z1027⟩,⟨(R u71 Z2022 71),Z6386,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5628,Z1196,Z1196⟩,⟨Z2308,(R Z6556 u28 28),Z2308,Z2308⟩,Z3386⟩,⟨⟨Z514,(R (R (R Z4973 u29 29) u93 93) u114 114),Z514,Z514⟩,⟨Z1563,Z5960,Z1563,Z1563⟩,⟨Z2485,Z6856,Z2485,Z2485⟩,Z3689⟩,⟨⟨(R u80 Z788 80),(R Z5165 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1846 100),Z6136,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2848 u56 56),(R Z7250 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z6428,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4862 u76 76) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5773,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 Z2351 62),Z6608,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3446⟩,⟨⟨(R Z620 u29 29),(R Z5036 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1604,Z5996,Z1604,Z1604⟩,⟨Z2579,Z6894,Z2579,Z2579⟩,Z3756⟩,⟨⟨(R u1 Z825 1),(R (R Z5208 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1862 100),(R Z6195 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7498,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4232 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z884 26),Z5288,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u38 Z1928 38),(R Z6254 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2954 121),Z7615,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5559 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2198,Z6492,Z2198,Z2198⟩,Z3318⟩,⟨⟨(R u65 Z421 65),(R Z4888 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1372,Z1372⟩,⟨Z2407,Z6678,Z2407,Z2407⟩,Z3550⟩,⟨⟨(R u80 Z681 80),(R (R Z5100 u84 84) u124 124),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1668 1),Z6048,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,Z7050,Z2735,Z2735⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4386 u29 29) u93 93) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,Z5439,Z942,Z942⟩,⟨(R u7 Z1993 7),Z6360,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7767 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4777 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5580 u29 29) u93 93) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z6532,Z2255,Z2255⟩,Z3353⟩,⟨⟨Z484,(R (R Z4919 u84 84) u124 124),Z484,Z484⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5838 u114 114) u115 115),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2450 u107 107),(R Z6738 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3620⟩,⟨⟨(R u7 Z725 7),(R (R Z5148 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),Z6100,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7136 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),Z5487,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z2032 38),Z6402,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4821 u29 29) u76 76) u93 93) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R Z5754 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2320,(R Z6568 u28 28),Z2320,Z2320⟩,Z3413⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4985 u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1579 u29 29),Z5966,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u80 Z2495 80),Z6869,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3708⟩,⟨⟨(R u80 Z800 80),(R (R Z5172 u84 84) u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6152,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u120 Z2853 120),(R Z7256 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R (R Z5517 u29 29) u93 93),Z1104,Z1104⟩,⟨(R u121 Z2128 121),Z6436,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩,⟨⟨(R u71 Z363 71),(R Z4867 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5781 u115 115) u124 124),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2360 62),Z6626,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3489⟩,⟨⟨Z626,(R Z5052 u124 124),Z626,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6004,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),Z6898,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5220 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R (R u120 Z2928 120) u128 128),Z7513,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4315 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5299 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u38 Z1936 38),Z6268,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2958 121),(R Z7696 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4749 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5564 u29 29) u93 93) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6500,Z2207,Z2207⟩,Z3322⟩,⟨⟨(R u65 Z428 65),(R (R Z4893 u76 76) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z5810 u107 107) u115 115),Z1379,Z1379⟩,⟨Z2423,Z6692,Z2423,Z2423⟩,Z3568⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1678 1),Z6058,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2744,Z7087,Z2744,Z2744⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4397 u29 29) u93 93) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z5469,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u71 Z2007 71),Z6368,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7827,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4803 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5608 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2266 u36 36),(R Z6540 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3372⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4957 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z5849,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z6803,Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5153 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1779,Z6116,Z1779,Z1779⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7158,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4586,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R (R Z5494 u114 114) u115 115),Z1072,Z1072⟩,⟨(R u120 Z2064 120),(R Z6410 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z331 71),(R Z4828 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R (R Z5759 u107 107) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2334,Z6584,Z2334,Z2334⟩,Z3425⟩,⟨⟨Z548,(R Z5015 u114 114),Z548,Z548⟩,⟨Z1588,Z5978,Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5177 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6178,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u120 Z2860 120),Z7278,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4654 u115 115),Z155,Z155⟩,⟨Z1108,(R (R Z5543 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,(R Z5789 u107 107),Z1341,Z1341⟩,⟨(R u62 Z2367 62),Z6636,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3503⟩,⟨⟨Z647,(R Z5066 u84 84),Z647,Z647⟩,⟨(R u80 Z1635 80),Z6012,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2629,Z6912,Z2629,Z2629⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5229 u29 29) u93 93) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z7549,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4334 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R (R Z5418 u29 29) u93 93),Z919,Z919⟩,⟨(R u38 Z1943 38),Z6280,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u121 Z2962 121),(R Z7741 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R (R Z4760 u76 76) u84 84),Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R (R Z5570 u29 29) u93 93) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6510,Z2242,Z2242⟩,Z3327⟩,⟨⟨Z440,(R (R Z4903 u76 76) u124 124),Z440,Z440⟩,⟨Z1389,(R Z5821 u124 124),Z1389,Z1389⟩,⟨Z2430,Z6708,Z2430,Z2430⟩,Z3608⟩,⟨⟨Z696,(R (R (R Z5111 u29 29) u84 84) u93 93),Z696,Z696⟩,⟨(R u65 Z1695 65),Z6068,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,Z7091,Z2761,Z2761⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4403 u29 29) u93 93) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5475 u107 107) u114 114),Z973,Z973⟩,⟨(R u71 Z2016 71),Z6378,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4809 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5618 u107 107),Z1182,Z1182⟩,⟨Z2297,(R Z6548 u28 28),Z2297,Z2297⟩,Z3380⟩,⟨⟨Z497,(R Z4964 u124 124),Z497,Z497⟩,⟨Z1558,(R (R Z5864 u115 115) u124 124),Z1558,Z1558⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6841 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3663⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),Z6126,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2825,Z7220,Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4602 u107 107) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5499 u115 115),Z1076,Z1076⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z4836 u76 76) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),(R Z5766 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,Z3437⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5025 u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1600 u93 93),Z5988,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩,⟨⟨Z811,(R (R Z5182 u84 84) u114 114),Z811,Z811⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6188,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7392,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4026 u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4702 u115 115) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1114,(R (R (R Z5549 u29 29) u93 93) u124 124),Z1114,Z1114⟩,⟨(R Z2162 u58 58),Z6460,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3255⟩,⟨⟨(R u1 Z389 1),(R Z4876 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5794 u107 107) u124 124),Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6652,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨Z652,(R (R Z5071 u84 84) u124 124),Z652,Z652⟩,⟨Z1643,Z6026,Z1643,Z1643⟩,⟨Z2633,(R Z6994 u28 28),Z2633,Z2633⟩,Z3786⟩,⟨⟨(R u65 Z856 65),(R Z5268 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u102 102),Z6222,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4162 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35691 ok35691)
