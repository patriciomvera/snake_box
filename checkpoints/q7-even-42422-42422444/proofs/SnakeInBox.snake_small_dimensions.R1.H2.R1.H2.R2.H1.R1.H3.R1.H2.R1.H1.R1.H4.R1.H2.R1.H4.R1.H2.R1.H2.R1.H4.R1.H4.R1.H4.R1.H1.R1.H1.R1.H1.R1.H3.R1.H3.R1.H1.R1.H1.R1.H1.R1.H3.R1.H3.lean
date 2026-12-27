import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886877818667092) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 12214681654) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 91268592222216) (lf 13893198019) (lf 13893198019)) (lf 69826438225983)) (node (node (lf 900799099506311300) (lf 126454307012636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 7010456384819777716246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244331)) (node (node (lf 1543675923) (lf 963875879145439272) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 1103463281693196296) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 96768163708966) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 10671595675) (lf 9372062976718496792620) (lf 10671595675) (lf 10671595675)) (node (lf 97926681079912863791333380) (lf 1103490771363348516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 202317723713616) (lf 118760812511306) (lf 202317723713616) (lf 202317723713616)) (lf 1026915282100977708))) (node (node (node (lf 1597575) (lf 774704900767809564) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 8486529194683838267446) (lf 30239724199971) (lf 30239724199971)) (node (lf 990904631520952460) (lf 891787499318853640) (lf 990904631520952460) (lf 990904631520952460)) (lf 3383707)) (node (node (lf 95117487743109) (lf 8486421093999130017820) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 9150548936441364922432) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004270018969750) (lf 111060741341206) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3309887)) (node (node (lf 10182836931262867980292) (lf 117654858416168) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691372719) (lf 1103478675124649996) (lf 106115691372719) (lf 106115691372719)) (node (lf 134155788370084) (lf 855785096081817648) (lf 134155788370084) (lf 134155788370084)) (lf 3375481)) (node (node (lf 990878240020267148) (lf 15435874356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 134701986218032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007267) (lf 139646432870407))) (node (node (node (lf 2483200005) (lf 8412490002516081475612) (lf 2483200005) (lf 2483200005)) (node (lf 1333091880732508196) (lf 116561655005256) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436448841) (lf 792710505600253964) (lf 5436448841) (lf 5436448841)) (lf 3260687)) (node (node (lf 1187975) (lf 819749693805658152) (lf 1187975) (lf 1187975)) (node (lf 1080969475564863632) (lf 1080976068272013388) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384969) (lf 891813892027105312) (lf 14564384969) (lf 14564384969)) (lf 3457357)) (node (node (lf 14429642899) (lf 918828887084269612) (lf 14429642899) (lf 14429642899)) (node (lf 35738356162593) (lf 1103492969312894996) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 13289062470) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9060122635)) (node (node (lf 10671579287) (lf 954873077803057204) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 134703462613062) (lf 127008023109831) (lf 127008023109831)) (lf 8121147479) (lf 13422878792))) (node (node (node (lf 319495) (lf 1144000075715215388) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 14227947604) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 93468420816916) (lf 14430134419) (lf 14430134419)) (lf 3211553)) (node (node (lf 2214731789) (lf 116553870114856) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 1080981565830152278) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 7969741127546529169444) (lf 14832803997) (lf 14832803997)) (lf 3375457)) (node (node (lf 12416360585) (lf 131952938975276) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 134700509823002) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574799) (lf 12751454270) (lf 69826572574799) (lf 69826572574799)) (lf 94567328481320)) (node (node (lf 2617548835) (lf 1144030862041055284) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 666607517010395144) (lf 48933703852041) (lf 48933703852041)) (lf 16577781943) (lf 16643981323)))) (node (node (node (node (lf 155659) (lf 1144030862645379156) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 7822338321638029361206) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 855785093397463048) (lf 44535388921869) (lf 44535388921869)) (lf 17114775790)) (node (node (lf 352267) (lf 139648446742556) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 17046683754) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 738672808569372694) (lf 52232775720983) (lf 52232775720983)) (lf 3244337)) (node (node (lf 12013707411) (lf 918844280247222312) (lf 12013707411) (lf 12013707411)) (node (lf 532533) (lf 1103473177297993736) (lf 532533) (lf 532533)) (node (lf 15369789635) (lf 891803991993270310) (lf 15369789635) (lf 15369789635)) (lf 3285391)) (node (node (lf 18143888236565) (lf 954863182198259764) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 134701181026340) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175186096) (lf 14496284760) (lf 16175186096) (lf 16175186096)) (lf 1144008872681259052))) (node (node (node (lf 1335443) (lf 900805692213231644) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9372026953419035902006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 74773099577352) (lf 5436465223) (lf 5436465223)) (lf 3260681)) (node (node (lf 95118293049477) (lf 954848890023739420) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 954873079279550536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603593) (lf 10067099670) (lf 48934106603593) (lf 48934106603593)) (lf 3227973)) (node (node (lf 10537312389) (lf 1144039658134208552) (lf 10537312389) (lf 10537312389)) (node (lf 140200686117023) (lf 1103500665357533196) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808365639) (lf 108863462883376) (lf 61029808365639) (lf 61029808365639)) (lf 3473785)) (node (node (lf 2214846487) (lf 17046683700) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 134703329247300) (lf 47834058006599) (lf 47834058006599)) (lf 2023635) (lf 864791193073483830))) (node (node (node (lf 10000343173) (lf 819740897712701468) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 136352864600136) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553901283135817486237712) (lf 104463000387596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227925)) (node (node (lf 1302667) (lf 954857684640038952) (lf 1302667) (lf 1302667)) (node (lf 3691405331) (lf 8855401042256591503444) (lf 3691405331) (lf 3691405331)) (node (lf 16711885013) (lf 7969849211738563002400) (lf 16711885013) (lf 16711885013)) (lf 3342673)) (node (node (lf 7896026205551422750854) (lf 1144008871808237612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691323553) (lf 1103469879702585366) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 118759604600920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85765396856839)) (node (node (lf 4362346527) (lf 1144024264971190324) (lf 4362346527) (lf 4362346527)) (node (lf 8486466157489772093574) (lf 1103500669518282826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523800631) (lf 14362402902))) (node (node (node (lf 1368199) (lf 8412535038512355262492) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 125358687682646) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369477) (lf 12349243412) (lf 48933972369477) (lf 48933972369477)) (lf 3359011)) (node (node (lf 3288473609) (lf 1026920777309929512) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9371981942711529554020) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523603999) (lf 7969786163542802956324) (lf 8523603999) (lf 8523603999)) (lf 3490145)) (node (node (lf 14563942537) (lf 8412580083304722071596) (lf 14563942537) (lf 14563942537)) (node (lf 14161600707) (lf 1103475377931894816) (lf 14161600707) (lf 14161600707)) (node (lf 132507192058031) (lf 108864805060676) (lf 132507192058031) (lf 132507192058031)) (lf 112155286634503)) (node (node (lf 6644097059) (lf 1117018059967332404) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125705) (lf 82472499068936) (lf 119310502125705) (lf 119310502125705)) (lf 25233924214) (lf 900825487650652224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018060974129252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9371864823832450269238) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 972878683709308936) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3162371)) (node (node (lf 1400971) (lf 8486367050803601473564) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 7822320312737077985344) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 96767089967126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473717)) (node (node (lf 14161207443) (lf 1026932871938015272) (lf 14161207443) (lf 14161207443)) (node (lf 434205) (lf 1103500665089097736) (lf 434205) (lf 434205)) (node (lf 1876069) (lf 118758396592166) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 2214830101) (lf 1116992771199516724) (lf 2214830101) (lf 2214830101)) (node (lf 125907571875973) (lf 134701315129382) (lf 125907571875973) (lf 125907571875973)) (lf 974947) (lf 109960223064116))) (node (node (node (lf 1089541) (lf 85769020833820) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 117660629778496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 9127575560) (lf 6375989323) (lf 6375989323)) (lf 3195149)) (node (node (lf 7526974222789667537028) (lf 9150611967044938924060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 1144024264971468872) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385289) (lf 12349292570) (lf 5973385289) (lf 5973385289)) (lf 3211591)) (node (node (lf 1237015) (lf 136347495776296) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656622) (lf 1103466581033435156) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13208400238163494748198) (lf 118759067680816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847)) (node (node (lf 4228112411) (lf 963875879145439284) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 134704671424600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1728691) (lf 1035927978913873974))) (node (node (node (lf 11074117765) (lf 918820090991247388) (lf 11074117765) (lf 11074117765)) (node (lf 95668988559498) (lf 126457528238156) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933395) (lf 972854491634925580) (lf 5704933395) (lf 5704933395)) (lf 3227927)) (node (node (lf 1433735) (lf 1080958476085461032) (lf 1433735) (lf 1433735)) (node (lf 3557187605) (lf 8855473099850629562452) (lf 3557187605) (lf 3557187605)) (node (lf 14765670554) (lf 891800693458386976) (lf 14765670554) (lf 14765670554)) (lf 3473749)) (node (node (lf 12416458903) (lf 105564659515436) (lf 12416458903) (lf 12416458903)) (node (lf 106115624272032) (lf 1103489670912180246) (lf 106115624272032) (lf 106115624272032)) (node (lf 1630363545429098538) (lf 107764890763326) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10470121500)) (node (node (lf 10805829789) (lf 1035940071326974004) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964805) (lf 2007120) (lf 48933166964805) (lf 48933166964805)) (lf 17114800375) (lf 15436144742))) (node (node (node (lf 40134926016521) (lf 9150404801462079504412) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119165653132) (lf 136353804124246) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522515988) (lf 7969885233938512265236) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211559)) (node (node (lf 5436219409) (lf 15435874344) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1117019159479009382) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376005665) (lf 891802892481642532) (lf 6376005665) (lf 6376005665)) (lf 3424613)) (node (node (lf 972865490509791368) (lf 8855392013067104190508) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1613893) (lf 1103492970118201376) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 111063962566726) (lf 140203773452463) (lf 140203773452463)) (lf 125353386082344)) (node (node (lf 12013838499) (lf 1144046255204073524) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 87970057289736) (lf 110514207752328) (lf 110514207752328)) (lf 136905708437720) (lf 954873081225707592)))) (node (node (node (node (lf 1335429) (lf 1144040758250029158) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 9371900852629469298742) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 7969876220142187741192) (lf 121509793800333) (lf 121509793800333)) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 7822320292945868685340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8412670166292385923136) (lf 16040452263) (lf 16040452263)) (node (lf 1108004270019068102) (lf 104463671476246) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3408183)) (node (node (lf 1220629) (lf 963886874261880872) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 1103464381473275916) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 108863060230186) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 121506572181645) (lf 13690830900) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172896167502018) (lf 134702523826218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 811059) (lf 125353386082356))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 131954281152576) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 84671790792716) (lf 13893198023) (lf 13893198023)) (lf 3326221)) (node (node (lf 385055) (lf 9371981903129110954012) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 9371909871923351961676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441764553) (lf 90170691190816) (lf 119311441764553) (lf 119311441764553)) (lf 3457353)) (node (node (lf 10256777044239291965446) (lf 819749693805723692) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1144019320927797406) (lf 1103475377126588436) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726941351) (lf 107764488208452) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)) (node (node (lf 6375858207) (lf 1080969471201902644) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 16443228222) (lf 127007083520195) (lf 127007083520195)) (lf 2007253) (lf 1144014369970962486))) (node (node (node (lf 13221798021) (lf 1035913683047710748) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 139651667968076) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 84672327663636) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 1695919) (lf 426024) (lf 1695919) (lf 1695919)) (node (lf 34638307680279) (lf 9150666041026793046100) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810645) (lf 972865486751203360) (lf 1810645) (lf 1810645)) (lf 3424599)) (node (node (lf 14564139159) (lf 117659287601196) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 1103469879971020826) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574827) (lf 104459913527358) (lf 69826572574827) (lf 69826572574827)) (lf 1035913685262712860)) (node (node (lf 106113677893777) (lf 1026937269984591924) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964745) (lf 16443621486) (lf 48933166964745) (lf 48933166964745)) (lf 17114783975) (lf 1138794))) (node (node (node (lf 9740205152082650513412) (lf 112160655638556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 9932767252) (lf 119311307415701) (lf 119311307415701)) (lf 3408169)) (node (node (lf 10805715081) (lf 17046683688) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 1117024657037197418) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193519952724000) (lf 130852890460196) (lf 193519952724000) (lf 193519952724000)) (lf 3359079)) (node (node (lf 972878685320413320) (lf 1035922479409578028) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 55531042054213) (lf 16442982432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144046262788145326) (lf 118760544075846) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 131950724382760)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 828753600028393480) (lf 1663051) (lf 1663051)) (lf 136905573990584) (lf 1117002667811340360))))) (node (node (node (node (node (lf 155653) (lf 1026937272333533268) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 131953610063926) (lf 55528088969251) (lf 55528088969251)) (node (lf 927853687049044106) (lf 828759097586614280) (lf 927853687049044106) (lf 927853687049044106)) (lf 1720444884563640414)) (node (node (lf 1138699) (lf 10469851164) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 693636812295585814) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309867)) (node (node (lf 1812111379) (lf 1026926274868150312) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1103464381204840456) (lf 16711622839) (lf 16711622839)) (node (lf 6913024067) (lf 972878685722574886) (lf 6913024067) (lf 6913024067)) (lf 3441003)) (node (node (lf 10537361555) (lf 12214255668) (lf 10537361555) (lf 10537361555)) (node (lf 125907571876035) (lf 1103492970386636836) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713584) (lf 14496235600) (lf 202317723713584) (lf 202317723713584)) (lf 1035922481624170540))) (node (node (node (lf 1204363) (lf 85765396955164) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 9371981917422762115126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960037978252) (lf 108860778528776) (lf 120960037978252) (lf 120960037978252)) (lf 3178761)) (node (node (lf 95118293082253) (lf 918820093004709916) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446953) (lf 1116998268758081600) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 10066984982) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3350935)) (node (node (lf 10182981046450943836164) (lf 1117010363385823272) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372703) (lf 134702523580428) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099004218327990436) (lf 972878686393663536) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 990879889489035404) (lf 868404) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167501956) (lf 1103500667773452336) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2007251) (lf 139647037456436))) (node (node (node (lf 4630683653) (lf 774704904928591900) (lf 4630683653) (lf 4630683653)) (node (lf 1333088032240467976) (lf 125357748158536) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7583965261) (lf 96766418878476) (lf 7583965261) (lf 7583965261)) (lf 3293455)) (node (node (lf 1302673) (lf 11543085096) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1144026463994724428) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 12349341728) (lf 16711885015) (lf 16711885015)) (lf 3490125)) (node (node (lf 14429708439) (lf 954857684640104492) (lf 14429708439) (lf 14429708439)) (node (lf 4362477601) (lf 134700107169812) (lf 4362477601) (lf 4362477601)) (node (lf 1071983720075411622) (lf 13557497930) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 117656804573195)) (node (node (lf 12819095707) (lf 963880277192015924) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 1103500669249847366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121147447) (lf 13691347020))) (node (node (node (lf 581639) (lf 100066027552796) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 131955623329876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 96766955749396) (lf 1728707) (lf 1728707)) (lf 3244321)) (node (node (lf 3288473613) (lf 125351036878888) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 9150666042126304673878) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 91270471270436) (lf 14832738461) (lf 14832738461)) (lf 3408225)) (node (node (lf 14563844233) (lf 136350985551916) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 1103500666297057306) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 130854635290686) (lf 69826438324327) (lf 69826438324327)) (lf 9060122664)) (node (node (lf 2885984291) (lf 1080981565829988404) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 7969660047360073564168) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16577650871) (lf 16644137080)))) (node (node (node (node (lf 548875) (lf 1035945571099918422) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 7896125297933001785398) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 882806691161735176) (lf 42336231399437) (lf 42336231399437)) (lf 140204243271870)) (node (node (lf 614411) (lf 7379562406379015110684) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 747680007824130070) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 14161191059) (lf 954873077803057192) (lf 14161191059) (lf 14161191059)) (node (lf 532525) (lf 1103478674856214536) (lf 532525) (lf 532525)) (node (lf 15369789603) (lf 108862791794726) (lf 15369789603) (lf 15369789603)) (lf 3375473)) (node (node (lf 18143888236557) (lf 963870381587218484) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 16443015204) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175186096) (lf 130856380121176) (lf 16175186096) (lf 16175186096)) (lf 1105972))) (node (node (node (lf 1597587) (lf 918820090991149084) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 109964048269376) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 9127460872) (lf 6376005711) (lf 6376005711)) (lf 3293449)) (node (node (lf 112710479093893) (lf 8855392004271011168284) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 9150539933640156676168) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 130851950936086) (lf 66526426882133) (lf 66526426882133)) (lf 3293509)) (node (node (lf 14295474325) (lf 126450951569448) (lf 14295474325) (lf 14295474325)) (node (lf 140200551833775) (lf 134699570413580) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 111062486171696) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 4228128799) (lf 900825483422728244) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 134703463465030) (lf 56630151028807) (lf 56630151028807)) (lf 2023603) (lf 900819990092513334))) (node (node (node (lf 11074084997) (lf 10469408796) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 107761535320076) (lf 1728595) (lf 1728595)) (lf 3277077)) (node (node (lf 1433739) (lf 1026915279751708712) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 9150548947436481200212) (lf 12282388643) (lf 12282388643)) (node (lf 16711885001) (lf 855771896439357472) (lf 16711885001) (lf 16711885001)) (lf 3375445)) (node (node (lf 10134659209) (lf 100067101294636) (lf 10134659209) (lf 10134659209)) (node (lf 106115288670369) (lf 1103472078725873686) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801067) (lf 14497022040) (lf 61030076801067) (lf 61030076801067)) (lf 85771235524636)) (node (node (lf 4362346525) (lf 954875276826345524) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 16443326538) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986798679) (lf 14362435670))) (node (node (node (lf 1630343) (lf 8486322014807327686684) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 126458199326806) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 104463537258516) (lf 46734814781461) (lf 46734814781461)) (lf 3227941)) (node (node (lf 5435957257) (lf 13422362664) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 1080989262411546724) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913288357382309134366) (lf 96768029491236) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3514795)) (node (node (lf 14564139169) (lf 918828889097732140) (lf 14564139169) (lf 14564139169)) (node (lf 15235342531) (lf 134702523744288) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735759) (lf 972885277557784644) (lf 140203907735759) (lf 140203907735759)) (lf 112155286634507)) (node (node (lf 87650737709102135901454371) (lf 1144039658134208564) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 119310502109321) (lf 828750301493461000) (lf 119310502109321) (lf 119310502109321)) (lf 206716307161176) (lf 963875882433953856)))) (node (node (node (node (lf 1106053) (lf 1117018061242564708) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 7896161326730020814902) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920055308) (lf 12349145096) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3195139)) (node (node (lf 1663115) (lf 864776897476165660) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 9150485886046581620800) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 101165136855062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506485)) (node (node (lf 12013756563) (lf 112157300195368) (lf 12013756563) (lf 12013756563)) (node (lf 368669) (lf 134699301978120) (lf 368669) (lf 368669)) (node (lf 195719848542276) (lf 11140841510) (lf 195719848542276) (lf 195719848542276)) (lf 3482023)) (node (node (lf 88521223397517) (lf 1144014369366392884) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 1103500667102363686) (lf 125908377247941) (lf 125908377247941)) (lf 974931) (lf 112155286732807))) (node (node (node (lf 872488965) (lf 1144000075715117084) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 125357211287616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1071931485487611912) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 7527046280383705464964) (lf 9371972895929856196636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 9372062992111659581512) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 855768597904474138) (lf 8120901717) (lf 8120901717)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 139646433312808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287656606) (lf 1103469879568367636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407143526599) (lf 104465953439806) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 6375596059) (lf 1026926274868150324) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 16443179102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1108019663920054450) (lf 100064887128118))) (node (node (node (lf 13221601413) (lf 954848888547082268) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 13691076684) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 118756651761676) (lf 5839151123) (lf 5839151123)) (lf 3277079)) (node (node (lf 1695879) (lf 1116987273641295912) (lf 1695879) (lf 1695879)) (node (lf 3557072917) (lf 9371981933915436531796) (lf 3557072917) (lf 3557072917)) (node (lf 14765605018) (lf 108862389141536) (lf 14765605018) (lf 14765605018)) (lf 3490133)) (node (node (lf 14563942551) (lf 109962706092076) (lf 14563942551) (lf 14563942551)) (node (lf 106115624206496) (lf 134700241387542) (lf 106115624206496) (lf 106115624206496)) (node (lf 1630361895557480490) (lf 108864402407486) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900805696441352220)) (node (node (lf 12953329823) (lf 1080976068271767604) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 134704670687320) (lf 40136939708425) (lf 40136939708425)) (lf 16712130791) (lf 15435874315))) (node (node (node (lf 9740061023700435124228) (lf 9371765730346996776988) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634421388) (lf 139652339056726) (lf 96768634421388) (lf 96768634421388)) (node (lf 1531270608053633044) (lf 891794096388620308) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227943)) (node (node (lf 9731940489) (lf 868392) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1144040757645885542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973352481) (lf 11006509092) (lf 5973352481) (lf 5973352481)) (lf 3457381)) (node (node (lf 972878685320429716) (lf 9371900847131911159852) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 55531042021443) (lf 134700912476192) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144046262788341966) (lf 972886377069412422) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 126452897726504)) (node (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 972888033719779464) (lf 828752500516749320) (lf 972888033719779464) (lf 972888033719779464)) (lf 136905708437688) (lf 963880280480464968)))) (node (node (node (node (lf 1597573) (lf 136348770959466) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 8486466144289054965814) (lf 125355869642884) (lf 125355869642884)) (node (lf 120960038027460) (lf 107761266884616) (lf 120960038027460) (lf 120960038027460)) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 9150485866255372320796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 8486457142587358347328) (lf 16040583343) (lf 16040583343)) (node (lf 972895731106496662) (lf 107762206408726) (lf 972895731106496662) (lf 972895731106496662)) (lf 3424567)) (node (node (lf 46732801122323) (lf 1026937269984591912) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216672799) (lf 1103469879031496716) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848296484) (lf 111062083518506) (lf 195719848296484) (lf 195719848296484)) (lf 3424627)) (node (node (lf 720662262378037388) (lf 14227767348) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7822338331541218279556) (lf 1103500667370799146) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 679987) (lf 126452897726516))) (node (node (node (lf 1409392645) (lf 7084324429206577840156) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 87970325725196) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 647215) (lf 1080949679992946716) (lf 647215) (lf 647215)) (node (lf 1080969475564880044) (lf 1035940071595622476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903762043093) (lf 747685505382268960) (lf 136903762043093) (lf 136903762043093)) (lf 3195211)) (node (node (lf 84023517546408279781031942) (lf 11543150636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 134702523645972) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 13154844740) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 10805829787) (lf 1116998268757737524) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 134703328395332) (lf 118211393167559) (lf 118211393167559)) (lf 2023543) (lf 12886007872))) (node (node (node (lf 1105927) (lf 85769020932124) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 117661971955796) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 87970862596116) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 105557411659816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 9372026969911710318676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810637) (lf 118757993938976) (lf 1810637) (lf 1810637)) (lf 3490135)) (node (node (lf 10805747849) (lf 125355869110316) (lf 10805747849) (lf 10805747849)) (node (lf 5033730115) (lf 1103472078994309146) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 12751339582) (lf 62129856929871) (lf 62129856929871)) (lf 85769020735499)) (node (node (lf 12953329809) (lf 1035944469373550644) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852101) (lf 630578719991365640) (lf 48933703852101) (lf 48933703852101)) (lf 17114783959) (lf 16107044871))) (node (node (node (lf 9740205152083120300038) (lf 116558702215196) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228259887) (lf 139653278580836) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 972858889681436692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457321)) (node (node (lf 11879456905) (lf 900825483422728232) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1144050653250650218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 93469628776486) (lf 1859683) (lf 1859683)) (lf 3408231)) (node (node (lf 10404098780955983101962) (lf 8855473077860397006892) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042086981) (lf 134702523777060) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144045712428351662) (lf 13288325190) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 136348502523944)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 747672310303211528) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007261) (lf 1144024265575612488))))) (node (node (node (node (node (lf 286725) (lf 1035944471588290644) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 7969786148149640167432) (lf 1679437) (lf 1679437)) (lf 1720444884563640382)) (node (node (lf 106507) (lf 131951865233436) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 16107044970) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 84672461881366) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 1812127763) (lf 105560230330408) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 1103469878763061256) (lf 16711688377) (lf 16711688377)) (node (lf 6913024035) (lf 101166210596902) (lf 6913024035) (lf 6913024035)) (lf 3457387)) (node (node (lf 711654513434574986) (lf 864791188308672564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 134701180911652) (lf 125907840311491) (lf 125907840311491)) (node (lf 202317723467824) (lf 770128) (lf 202317723467824) (lf 202317723467824)) (lf 94567328989228))) (node (node (node (lf 1335435) (lf 10469310492) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1144014369366818870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 909801896888844296) (lf 1695823) (lf 1695823)) (lf 3211529)) (node (node (lf 112710479126669) (lf 8412670146501176623132) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695639569) (lf 9150666030031676768320) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 972859989193064470) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 10537312403) (lf 125351439925288) (lf 10537312403) (lf 10537312403)) (node (lf 140200686117047) (lf 1103489670241091596) (lf 140200686117047) (lf 140200686117047)) (node (lf 134155788124324) (lf 12349472816) (lf 134155788124324) (lf 134155788124324)) (lf 3424633)) (node (node (lf 1302559) (lf 16107044916) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 16443113520) (lf 1630279) (lf 1630279)) (lf 2007219) (lf 12214255627))) (node (node (node (lf 4630814725) (lf 9150359765465805717532) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732491784) (lf 13422641224) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7583965257) (lf 882806691430170636) (lf 7583965257) (lf 7583965257)) (lf 3326223)) (node (node (lf 1433745) (lf 864785690750451752) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 9372026965513663807564) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026697) (lf 1071957877122252832) (lf 136903762026697) (lf 136903762026697)) (lf 3178833)) (node (node (lf 14429905047) (lf 94565113954348) (lf 14429905047) (lf 14429905047)) (node (lf 106115691389105) (lf 1103500665894404116) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 118759604551760) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136348502523915)) (node (node (lf 12819095703) (lf 1080973869248479284) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 16443293766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523800679) (lf 14228185172))) (node (node (node (lf 1122439) (lf 7527091322972686172188) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 891813891221798932) (lf 1728659) (lf 1728659)) (lf 3277089)) (node (node (lf 5435957261) (lf 136347495333928) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1035953265735155812) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604055) (lf 93469494558756) (lf 8523604055) (lf 8523604055)) (lf 3440993)) (node (node (lf 14564139157) (lf 139649520484396) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 1103472079396962336) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735783) (lf 891820483728162884) (lf 140203907735783) (lf 140203907735783)) (lf 1105960)) (node (node (lf 2886000675) (lf 1117010363385823284) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 81372987424776) (lf 119310502125765) (lf 119310502125765)) (lf 2039929) (lf 17046757502)))) (node (node (node (node (lf 286739) (lf 1117010364392734806) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8855355989767643299894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 891813890416492552) (lf 44535388872717) (lf 44535388872717)) (lf 17114775742)) (node (node (lf 1155211) (lf 7527136358968959959068) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 91269531746326) (lf 47834326425623) (lf 47834326425623)) (lf 3375413)) (node (node (lf 10403111059) (lf 1026930672914726952) (lf 10403111059) (lf 10403111059)) (node (lf 532509) (lf 134702523547656) (lf 532509) (lf 532509)) (node (lf 15504007363) (lf 11140726822) (lf 15504007363) (lf 15504007363)) (lf 3408241)) (node (node (lf 15944730714125) (lf 1026920777309929524) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 134702523793446) (lf 125908377215173) (lf 125908377215173)) (lf 16175186096) (lf 425995))) (node (node (node (lf 1597603) (lf 954848888546983964) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 112163071557696) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 972852292611670024) (lf 7449747535) (lf 7449747535)) (lf 3326217)) (node (node (lf 112711552966797) (lf 8412679153700431380508) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 9371900862525073948744) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401673) (lf 87971265249306) (lf 5973401673) (lf 5973401673)) (lf 3342661)) (node (node (lf 14295408773) (lf 1080990361923141672) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833759) (lf 16442818572) (lf 140200551833759) (lf 140200551833759)) (node (lf 13208400242012121219142) (lf 11811815472) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321)) (node (node (lf 6375612447) (lf 918839882200645684) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 134703731900490) (lf 56630687899719) (lf 56630687899719)) (lf 1859795) (lf 954863185621057590))) (node (node (node (lf 13221568645) (lf 864776894657495068) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 116561923440716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 108861046964236) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 1695883) (lf 1035922479140667432) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 9150611997831264501844) (lf 12282388627) (lf 12282388627)) (node (lf 1117012018962530504) (lf 104464342564896) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3391829)) (node (node (lf 12416376981) (lf 8412535047308448284716) (lf 12416376981) (lf 12416376981)) (node (lf 869299194036617376) (lf 1103473178237517846) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076604459) (lf 1507422) (lf 61030076604459) (lf 61030076604459)) (lf 10470088732)) (node (node (lf 4362346513) (lf 963882476215304244) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 134704670638160) (lf 1646665) (lf 1646665)) (lf 7986798647) (lf 15301640203))) (node (node (node (lf 1122313) (lf 819740901202378780) (lf 1122313) (lf 1122313)) (node (lf 96768634470564) (lf 14362165334) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972254741) (lf 107762072190996) (lf 48933972254741) (lf 48933972254741)) (lf 3309861)) (node (node (lf 3288604689) (lf 13690830888) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 1144039658134257764) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376071249) (lf 855785095276511268) (lf 6376071249) (lf 6376071249)) (lf 3375461)) (node (node (lf 14564139145) (lf 9371864818334892130348) (lf 14564139145) (lf 14564139145)) (node (lf 14161633475) (lf 1103486373048336416) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735727) (lf 13153992772) (lf 140203907735727) (lf 140203907735727)) (lf 116557292929064)) (node (node (lf 11208532131) (lf 1080990361923141684) (lf 11208532131) (lf 11208532131)) (node (lf 118760746303684) (lf 7305631303900850290696) (lf 118760746303684) (lf 118760746303684)) (lf 25233924184) (lf 1035933476472012864)))) (node (node (node (node (lf 1138821) (lf 126453166194790) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 8412670160794827784246) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 7305793433487435923464) (lf 121509793849541) (lf 121509793849541)) (lf 3227907)) (node (node (lf 1155085) (lf 9150449837458353291292) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7896125303430559924288) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 12349259798) (lf 119311441748167) (lf 119311441748167)) (lf 3522869)) (node (node (lf 14161240211) (lf 1080976068271767592) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 16442785800) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 96768432144426) (lf 195719848542244) (lf 195719848542244)) (lf 3506545)) (node (node (lf 86322065875085) (lf 12885426228) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 134701315244070) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 116557292929076))) (node (node (node (lf 1409359877) (lf 774704901304713244) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 126456722931776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 81373255860236) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 253969) (lf 1035913683316555804) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 954875278302806092) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 108861986488346) (lf 66526426865737) (lf 66526426865737)) (lf 3260743)) (node (node (lf 10256777031044682629126) (lf 1117024657037197352) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019871287591070) (lf 1103472078591655956) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526567) (lf 12752191550) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)) (node (node (lf 4228112407) (lf 1035933474257109044) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 2007224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2040053) (lf 1080963975456096310))) (node (node (node (lf 11074183301) (lf 963856087936040988) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 131955086458956) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 675621314274443284) (lf 14430150867) (lf 14430150867)) (lf 3293463)) (node (node (lf 1433759) (lf 1144008871808172072) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 1080980466318524500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120960373571738) (lf 111061412429856) (lf 120960373571738) (lf 120960373571738)) (lf 3539285)) (node (node (lf 12416376969) (lf 112161729380396) (lf 12416376969) (lf 12416376969)) (node (lf 106115221553312) (lf 1103500666028621846) (lf 106115221553312) (lf 106115221553312)) (node (lf 1957999) (lf 111063425695806) (lf 1957999) (lf 1957999)) (lf 954848891969896476)) (node (node (lf 10805813393) (lf 1144026463994478644) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852103) (lf 16443441240) (lf 48933703852103) (lf 48933703852103)) (lf 16712130775) (lf 868359))) (node (node (node (lf 9740205138888510980100) (lf 105563585773596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 15301689444) (lf 1433647) (lf 1433647)) (node (lf 1531272257522401300) (lf 108861583835156) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260711)) (node (node (lf 10805715085) (lf 16107044904) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 9150666050922397696102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520355442768) (lf 972867685774458916) (lf 193520355442768) (lf 193520355442768)) (lf 3506533)) (node (node (lf 972878684649324680) (lf 9150611975841031946284) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 46734412161093) (lf 1103500666699710496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144046262788341934) (lf 13288210502) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 126453166161960)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (node (lf 118760746303624) (lf 7969732104954111623176) (lf 118760746303624) (lf 118760746303624)) (lf 1121531563521802424) (lf 1026930675263766600)))) (node (node (node (node (lf 1204359) (lf 139646433312775) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9150548930943806783542) (lf 1368103) (lf 1368103)) (node (lf 112713499443340) (lf 891787498379329544) (lf 112713499443340) (lf 112713499443340)) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 7896125283639350624284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9150539929242110165056) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 891795195900248086) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244351)) (node (node (lf 46732801187861) (lf 116555346772008) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893667069982) (lf 1103472078054785036) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 125909316706469) (lf 11409162282) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 990879889489084564) (lf 14362001460) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412634141899923931268) (lf 16443064362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1666396739890462770) (lf 136348502523956))) (node (node (node (lf 2483134469) (lf 7379472334386467536924) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 139650862661696) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 90169349013516) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 1144000075715657756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 8855473095452583051340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 91270202834976) (lf 14564384981) (lf 14564384981)) (lf 3244363)) (node (node (lf 10671546515) (lf 864785690750517292) (lf 10671546515) (lf 10671546515)) (node (lf 4362592305) (lf 1103486372243030036) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 108863999836230) (lf 135805189808295) (lf 135805189808295)) (lf 3473791)) (node (node (lf 10805829783) (lf 1144019866924613684) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 1103500669115629636) (lf 127007486189767) (lf 127007486189767)) (lf 8523817079) (lf 12885426187))) (node (node (node (lf 73735) (lf 1080949679992504348) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761491) (lf 747678908312502292) (lf 1761491) (lf 1761491)) (lf 3244315)) (node (node (lf 1187857) (lf 109955995041832) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 9372062998708729348180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810589) (lf 10738188320) (lf 1810589) (lf 1810589)) (lf 3318163)) (node (node (lf 12416458901) (lf 126455380754476) (lf 12416458901) (lf 12416458901)) (node (lf 5033746499) (lf 1103473178505953306) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929839) (lf 972881979425620030) (lf 62129856929839) (lf 62129856929839)) (lf 1116978478555529244)) (node (node (lf 864779649745649808) (lf 1080980466318344244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120437257) (lf 828743704423596040) (lf 44535120437257) (lf 44535120437257)) (lf 17114783927) (lf 16643981319))) (node (node (node (lf 13490004101) (lf 117658213859356) (lf 13490004101) (lf 13490004101)) (node (lf 7449485359) (lf 15435907174) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 118757188632596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522857)) (node (node (lf 11879587985) (lf 918839882200645672) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 9372063014101892137072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 1270031589472165898) (lf 9371981911925203976236) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 55531042021381) (lf 1103486373316771876) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974385) (lf 130855172161606) (lf 1974385) (lf 1974385)) (lf 94567060111404)) (node (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 7969741112153366380552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1999068) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286727) (lf 1117009264881107028) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 7896071254737473241142) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 96766150443016) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884563509310)) (node (node (lf 221195) (lf 136349911810076) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 16643981418) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 87970996813846) (lf 52232775721031) (lf 52232775721031)) (lf 3211569)) (node (node (lf 10403094675) (lf 1080969471201902632) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1103472077786349576) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 12349390886) (lf 15504023779) (lf 15504023779)) (lf 3506539)) (node (node (lf 1286173) (lf 918834384642424884) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 1103500666968145956) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974510) (lf 15972810832) (lf 1974510) (lf 1974510)) (lf 1116987274916986924))) (node (node (node (lf 1597579) (lf 864776894657396764) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 9150666024534118629430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 972852292208951304) (lf 5436465227) (lf 5436465227)) (lf 3227913)) (node (node (lf 112711552868493) (lf 8486457122796149047324) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 7896161336625625464904) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401685) (lf 118757322850326) (lf 5973401685) (lf 5973401685)) (lf 3195205)) (node (node (lf 14295408787) (lf 1117018059967332392) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117039) (lf 134699570298892) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 104465416306736) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 2214846491) (lf 16643981364) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 134702926594110) (lf 47833655337027) (lf 47833655337027)) (lf 2023651) (lf 12214951990))) (node (node (node (lf 9463472261) (lf 9371720694350722990108) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 12349177868) (lf 7583965201) (lf 7583965201)) (lf 3178773)) (node (node (lf 1695889) (lf 900814488306286632) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 8412679184486756958292) (lf 3691405347) (lf 3691405347)) (node (lf 14564368585) (lf 855771895499833376) (lf 14564368585) (lf 14564368585)) (lf 3211601)) (node (node (lf 118209782145171) (lf 1116987273641361452) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389089) (lf 16442884116) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 1507408) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85764591550475)) (node (node (lf 1318945) (lf 1117002666804314164) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 134703731048522) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523800663) (lf 14228217940))) (node (node (node (lf 1237127) (lf 7822239228152575868956) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 139652204838996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 101165002522644) (lf 1744981) (lf 1744981)) (lf 3293473)) (node (node (lf 2214731785) (lf 139646432870440) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 8855473108646722584676) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604047) (lf 828759099465662500) (lf 8523604047) (lf 8523604047)) (lf 3473761)) (node (node (lf 12416458889) (lf 7822284272944942678060) (lf 12416458889) (lf 12416458889)) (node (lf 13624729795) (lf 1103473178908606496) (lf 13624729795) (lf 13624729795)) (node (lf 132507192058063) (lf 7969885260326791331908) (lf 132507192058063) (lf 132507192058063)) (lf 109960223064104)) (node (node (lf 3422871587) (lf 1144031961552699444) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 675614717204676616) (lf 110514274869385) (lf 110514274869385)) (lf 206716307161176) (lf 17046683659)))) (node (node (node (node (lf 548883) (lf 1144031962157006934) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 9150503894947532996662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1495239061920104516) (lf 101164197216264) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 17114710206)) (node (node (lf 1269899) (lf 8412580074508629049372) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 93468555034646) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 12013723795) (lf 954875276826345512) (lf 12013723795) (lf 12013723795)) (node (lf 434221) (lf 134699301863432) (lf 434221) (lf 434221)) (node (lf 15504007331) (lf 972868785286086694) (lf 15504007331) (lf 15504007331)) (lf 3441009)) (node (node (lf 18143888187405) (lf 1035927976698888244) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 1103489671985922086) (lf 117111478853765) (lf 117111478853765)) (lf 1974448) (lf 1138740))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658653724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 116561118134336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 118756383326216) (lf 5302214727) (lf 5302214727)) (lf 3178765)) (node (node (lf 6346382602072256233604) (lf 8855401011470265925660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 9150548940839411433544) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901719) (lf 93468823470106) (lf 8120901719) (lf 8120901719)) (lf 3162439)) (node (node (lf 954848892909928580) (lf 131948912394280) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144030826654) (lf 1103464382010146836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219110) (lf 972874282844225584) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 2080595991) (lf 954868679756480564) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 16443179088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859763) (lf 963870384875814966))) (node (node (node (lf 10000375941) (lf 900805692213329948) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 125358016593996) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933443) (lf 9395896332) (lf 5704933443) (lf 5704933443)) (lf 3211543)) (node (node (lf 1302663) (lf 94565113888808) (lf 1302663) (lf 1302663)) (node (lf 100067571941522) (lf 1035944469642133588) (lf 100067571941522) (lf 100067571941522)) (node (lf 14765670602) (lf 107762877497376) (lf 14765670602) (lf 14765670602)) (lf 3424597)) (node (node (lf 10805764233) (lf 9371765739143089799212) (lf 10805764233) (lf 10805764233)) (node (lf 106115624272048) (lf 134702523662358) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545429098570) (lf 15973417070) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 10469212171)) (node (node (lf 10625612834976808796176) (lf 1026932871938015284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 16442441808) (lf 44535120453701) (lf 44535120453701)) (lf 7986667575) (lf 15435874311))) (node (node (node (lf 40134925950981) (lf 8855256896282189807644) (lf 40134925950981) (lf 40134925950981)) (node (lf 96768634470540) (lf 131955757547606) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531272257522516036) (lf 891794095449096212) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162407)) (node (node (lf 5436088337) (lf 14227767336) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 9372026978707803340900) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376071201) (lf 12349374500) (lf 6376071201) (lf 6376071201)) (lf 3391845)) (node (node (lf 828750302433935496) (lf 8486457131592242069548) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235375299) (lf 1103489671583268896) (lf 15235375299) (lf 15235375299)) (node (lf 140203773452495) (lf 118760409858116) (lf 140203773452495) (lf 140203773452495)) (lf 117656804573224)) (node (node (lf 11476967587) (lf 1144040757645852724) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 720650712538939400) (lf 972888033719779464) (lf 972888033719779464)) (lf 136905775325369) (lf 1144019867529101376)))) (node (node (node (node (lf 1204357) (lf 1080990363735162982) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 9150539923744552026166) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (lf 3260675)) (node (node (lf 42334217805837) (lf 9371810766343270563868) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 7896161332227578953792) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415303) (lf 855766398881218582) (lf 135804250415303) (lf 135804250415303)) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 1117004865827602472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211759) (lf 1103463281961631756) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 12349423658) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 121506840682637) (lf 13422362676) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182341) (lf 16443031590) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 117656804573236))) (node (node (node (lf 2483101701) (lf 6715389547731715719196) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 12885770304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 82472767504396) (lf 7449862223) (lf 7449862223)) (lf 3293453)) (node (node (lf 385041) (lf 8855473069064303984668) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 9371900864724097204300) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901705) (lf 118757591285786) (lf 8120901705) (lf 8120901705)) (lf 3342663)) (node (node (lf 10256777044238822162438) (lf 1144046255204073512) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9371810785588483047582) (lf 1103473178103300116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 127008828350631) (lf 891820490707484740) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 6375596055) (lf 105560230330420) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 1103500668712976446) (lf 118210990497987) (lf 118210990497987)) (lf 2007269) (lf 1144014369366392839))) (node (node (node (lf 13221666949) (lf 1026906483658752028) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 136353133035596) (lf 3288703019) (lf 3288703019)) (node (lf 1745107) (lf 82473304375316) (lf 1745107) (lf 1745107)) (lf 3326231)) (node (node (lf 1695903) (lf 100059182432296) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1144030862041235540) (lf 1499191) (lf 1499191)) (node (lf 14094516378) (lf 10738073632) (lf 14094516378) (lf 14094516378)) (lf 3359063)) (node (node (lf 14563860617) (lf 116559775957036) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 16442900502) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 972881979022901310) (lf 62129856929895) (lf 62129856929895)) (lf 963856091224653852)) (node (node (lf 12953329821) (lf 963886874261880884) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 2007134) (lf 44535120453641) (lf 44535120453641)) (lf 16712130743) (lf 868363))) (node (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 131956697071716) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 972858889278717972) (lf 121510599237829) (lf 121510599237829)) (lf 3309863)) (node (node (lf 11879456909) (lf 16643981352) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 9372063008604333998182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520355442720) (lf 11006623780) (lf 193520355442720) (lf 193520355442720)) (lf 3539301)) (node (node (lf 972878685320429704) (lf 9371972904725949218860) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 55530505183301) (lf 134700912590880) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080995317645164718) (lf 972886377472131142) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9329000488)) (node (node (lf 12013854883) (lf 112162400469046) (lf 12013854883) (lf 12013854883)) (node (lf 118760746287240) (lf 90169080578056) (lf 118760746287240) (lf 118760746287240)) (lf 1121531563521802424) (lf 1035937874518523976)))) (node (node (node (node (lf 1335431) (lf 1144050653854679160) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 9371909859828724056118) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960038027404) (lf 7969885227341442498568) (lf 120960038027404) (lf 120960038027404)) (lf 3514795)) (node (node (lf 81000834017453136398098442) (lf 8412634117704157593628) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62125695688745) (lf 8412679173491640680512) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 108861718052886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277119)) (node (node (lf 46732801122309) (lf 1117009263874179112) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732696719620923834398) (lf 1103473177566429196) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 134155788370116) (lf 118758665027626) (lf 134155788370116) (lf 134155788370116)) (lf 3252619)) (node (node (lf 990879889489084556) (lf 15301640244) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 1103489672657010736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023669) (lf 136348770959412))) (node (node (node (lf 4630618117) (lf 7822194192156302082076) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 112163608428616) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434569) (lf 93467883945996) (lf 62127843434569) (lf 62127843434569)) (lf 3244303)) (node (node (lf 1187979) (lf 94561490010152) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880016) (lf 9371981929517390020684) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136903762043081) (lf 96767761055776) (lf 136903762043081) (lf 136903762043081)) (lf 3391821)) (node (node (lf 12282159251) (lf 900814488306352172) (lf 12282159251) (lf 12282159251)) (node (lf 4362592289) (lf 1103489670777962516) (lf 4362592289) (lf 4362592289)) (node (lf 1108016365720846534) (lf 108863999950918) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506559)) (node (node (lf 12819112095) (lf 918844280247222324) (lf 12819112095) (lf 12819112095)) (node (lf 127008023060679) (lf 16443277380) (lf 127008023060679) (lf 127008023060679)) (lf 8121147495) (lf 12886040640))) (node (node (node (lf 188423) (lf 1116978477548339228) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (node (lf 14430134467) (lf 91269397528596) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 1140957193) (lf 112155286732840) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 9371981935014948159574) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 828753601907441700) (lf 14832804045) (lf 14832804045)) (lf 3342687)) (node (node (lf 14563942549) (lf 11543593004) (lf 14563942549) (lf 14563942549)) (node (lf 13356277955) (lf 134702523695130) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574823) (lf 118760007204926) (lf 69826572574823) (lf 69826572574823)) (lf 1144000076319801372)) (node (node (lf 1335331) (lf 1117009263874179124) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 7305577260705321746440) (lf 48933166948361) (lf 48933166948361)) (lf 16577781975) (lf 16644104312))) (node (node (node (lf 13490069641) (lf 125354795368476) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 131956831289446) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 130851816718356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195179)) (node (node (lf 1204243) (lf 954868679756480552) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1103458883646619656) (lf 12953526455) (lf 12953526455)) (node (lf 7181475939) (lf 7969786164642314584102) (lf 7181475939) (lf 7181475939)) (lf 3457383)) (node (node (lf 87421711769747) (lf 9372026947921477763116) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926090784102505085681668) (lf 1103489671851704356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856716849) (lf 13556645962) (lf 62129856716849) (lf 62129856716849)) (lf 11543863340)) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 747672311242735624) (lf 13893214411) (lf 13893214411)) (lf 2089087) (lf 963886877550231636))))))
set_option maxRecDepth 524288 in
private def p21234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88e0308222813b021404e424b8112092a0bdc08702f50ec603183b08133021404c43af80c60eba1dac06307690ece03183b282fb021c0be422780c2089a114c0610451089603082248277017c09d413580be04d209bc05f026d04e602f81388267017c09943fb81160fea04dc0850135027e042809e8df3110c20743fd81160ff22f8c5b50be11bc6393871a8dd71c9c37e46d98e4e1b6234dc7270d351afe39386f08d4b1ccc35f46158e3e1852335c71f0cd5192638f86488c771cbc31d46118e5e184234ac6a50d2919f6352867c8dd31bac37446db8dd61b6a369c6eb0da51b0e37586c28de71c4c38246df8e261bfa360c7130d811ae638986b88dbb1c4c37946178e6e185a0f5c73703d51b2639b86f88d471a8c36f46ad8d461b22353c6a30d5919b636e866c8ccb1c2433246138e62184a334c7310d4d167638e859c8c2f1c5c2ce41eb8cd207aa008c6170021185630a80108c27184c00846118c220042343c0e700ba1a1a6f4c0611bd139460828df980be37e270cc0691c3136d60488db48bef16d42fb40b3811a02ca290c5b70a4108be034822e8807024c201423780d208da119c069046508c60348230846b01a411a425181220942126c0910499093e048824e88fb16e423e43c580d60f120a4c067029102c604680b0815f023405745258b6e1492291c5b70a45120e2dc848288ff16e423f447b8b7211ea240c5b90901020603280808be716d42f945f58b6a17d20c2c08f03090f1e03583c6879301ac1e443c380d60f0a711c0911c45393e2e98dbe9b470d9c6d14e4d809612826c6c0691b1938be33181ce8d0f38bc03945f1897e17542f8467f8d0e19fa1e5c06b07951a8636e86a09c97156419946598c5e1cbc32c4e49820204ca723c2091b3539160f682189c870efc24f464180ca012c04040bd8c8202f253eca7d0139192e384864a9c83075c1aa4e3f81b603dc07e81a28d5f1abc3114de984fe37a271ec6b10d771cc435d493781220a2406d492f856a036a345c0bd0d1604d2496c92d125e158c49b4e3b80d20a2c06d4e39818e0afa6f8c03301391c66213805d06ba0f5c1d846c58d8a1122322c645017919de02e81348c7718ec05e46558e661c642ce400d80ba08ec01b80728007039c11e827900ba000c36e8677044600340028df080070174315865500051a7e384869e8cbb194432e46838dba1a0a71bc28f0af538c60f78e308d531c7c35446b78d461ada53eca7d0179099e028826703de085231ec63d017938d614785869c37024470d4e3381ee0ae2718c09104c6093a717ce03039d37b60f68dec9c5b017406f809900ea38ae31386329bc701a46f1424981120922714ca370612268a33dc67b1c1d389e70b87289c4b159c2c3467b8e521c4c33d82409c470a241284e21861228da70fc6c90d4618e231bc6830dba18da70ec0f704d20ae2700c08d01ee09a47004e1b83ea0a441284e19851608ba70bc7130cf53856187895e9c27268c708c3111105378e1458de29c1f16f42f44e0d89ee36c42f547258e4e1c92321c64301791b3639986cc9c17171c27286069c13070c19c47358e6e1cd46ea4e0783da0852702c303066119ce38f86729c07198c313c71f0c4d18c639886309bd716746f586ec9c0301440574dff8ce237f6398867e94fb18ec397862e9173156445c497d8ab229f24bdc97d0ab225ea31fc63f01791ace38f86b2800701cc001813285530aa405e46878e621a1a6fdc68b0179186630c80bc8ca31c7c328468b8ca21c7c31f46198c321902154c6430552186e30d868a8c9b1cbc3264ded852e01a4172822e8ca71abc32f46198c32194c099466f9bda19ba6fcc1af026537de14b82f89beb1cbc337465b8e62196a357c72f0d5d379e07681cf017a379c32f4df381860ae233ac6530e1219d26f8c13300e637be3268ded8e5e188a6f5c7370e2d1c0630d867684371ccc3804217842e006410d4de983ca088a342c2a7017a1a146f3c72f0c75379603482971bc707b41174de180d20a5c0f682308e231cf42c1861d8c3a1c426efc5bd0c4218126cbc01b005a0852199c5bd1b2d0cc619980d5066137762f182ff028a0b2c17b4db3896e11146d943898b720e2426f847a9bb707dc0fc85b29b73138c6dc461f88e21b4c2f5861f0e55188631087349bb3051417c4dd78b7e179a6eac5bd0c0d374e391868f8e661a3a310c6210e4217aa6e8c5cb075a12426e7c5d70b6a0c042fa4dcd8b7a17aa6e5c1f3005d1a5e39b86969b9316e422a84bd09c204ac23e4dc78baa130c6df4dc5858a087c16e471b8e361672367c7270d9d370e2e8860a9b8303f415c4dbf8b6a17c236bc7370dad36f61a98dbb856e0abc06d4db983b202940cf4db78b4236726dac291049936ce2f384f51b631c9439386e48a3f16dc28f4daf895236b6226846e9b570f546114da980d60f142ef83c29b4f1ad46d2c7090ca5034e06680d3005d07ce0f881f30b65368e0358439078531ee2d385ad0939315663d8c55091631ca2fbc5d30bed17e62da85f89b4303540ee44a180ca03ec040449b894216a424d4d9f8b46367627185fc9b3717a428a8d998e461bbe39986ee9b2f17a43028d958e42364e39b87349b2316b42d485450a7e0a641174ac9895e12cc5644d8f896e17b222dc5c30bd5116622c845b005d36360fa8291046d) (ReplayFast.packedGroup 6 0x9410a4f13811a005404880250bfa3c4673b82709e030c147804f0f84de032c05f82be9e1b09c4785c015004a0862784c093011e3c1e22e84d69e0b00cc03a8e2b0dfd3c0e0eb83508f7f1efc184878e9e0317542fa4eff819602fc15e4efd8baa130c2fa4efb86221e3a77cc29103ea08c277bcdef026538f614583fc921f014c059490b9236243c1bb890a83f707ec0fe85b28c87022413b864287fb07b411843b5885e0d741da8e3d07f93bd607e834b057130a627784f318513bce2e286049de303f40df80da9ddf10f41e4432f837e0a341a4832e8e6b1cd43904eed89fe366a775c51b1dcb36642f44ee18b063b4e30e87289cff10f4304453388520f5c73f83b286d70dac304853307893b46019840901353b3e71580989bf70a5c117468b80be1a2a32ec1af02f6197409a495980b200ba39ec5e10b65029e15880a704dd19fe13b82a70cfe09220e0c1c1021a052235fc4390d7d0b060d48dfb02710aee16080c505751c2e27180ad034507164ac85d70ba23b943858311061e07144448ecf12c91c2e2e881c513510e261468338838b3b9418289590bae17441c48311061e1c2c41c81d706a20d5414683390186070c0e2819d033605bc271804701651c2e1c483111dca0c142e989591da2175c2ea85d11d9e21f4272870b06aa0d3c0e383151da63b82385c8630556209411a821f1a090e2677283050ba6256476885d70baa17442dd85a9133a139477384dd10960c4c49d8389069e0acc77589a50e16157c76d438990960c4c49d84e5062a382c39e873f0c3a1ba47758355038e074c0ed84f71da60ce425284ad13360a4c4cb847f071209bc1c780b09dd70a7415989a50abe160a773c59f0bf93b962cf8ee5061a0c24765884a9dcb265418888750b3e3b2a76fced709ca1b2c76dcd930c0525662e88959147a04642eb85d51db626744c1899506320c34425812b0d9e266a76dc9590b3e0c4418488751d9713742fe4a3d947a0c244d449599d9604642eb85d50ba2174c2dd83051dca075c095835106aa0c5414e828d0672035c2fc84cb07923b7c1598ee712b23b6c774c9a9061e25924acc959061e2672773c99b061e255a76fcedf14e62a345258445075a35d276fcedf14de3b6c5314ee5860a04642ea85d11dca0c4443e88891db63b86770887a9dcb0c1408c85d50ba226a44ce8ee31db6266a771c3051dc313242fc4edf8abe1c443024edd90f60c345174edb8d9e129c2728ed7062a1b341a886e3038e13da76cc4fd0a293b5e22684a708e13b5629786c90dd93b4e25384e51c1613dc766c6e90e7d1b3e22684a71c1611c4367873a9d97174c4d083110612220451a83051d96174c2ea8a6b0ba22a0c08c85bb03ae04ac1a88a5f062a113423886cb1b263b343034ecb8ba63b2a768c5d70ba22684188830f061222044ae8a351d9f075c182835106aa0a341588339038607140cd817302de02a426580809d9b175453585d109ca2a0a765cecb150212cc2578a5f14d637247644ecb894a175453584a714be3b2c0958ec89d9716a423e84e11d932684763c31111013b162eb85f29d8711742684ec1820e061275fc5590c093af622b83888e07115c23d46bf86ce0f121d1c5130d7e1c0a1ccc39900360e8a75dc4d908ae11f275cc6cd0dde144c2cb846e9d6f1134366846e9d6b115c2404eb3828a178c2514eb18bc60bda757c38d1d5b115423f43638b5a148428f805906c60e6a755c45508f93aa61c985229d4f178c0a282f69d4b1b3427286e309e93a8e2f18145097a1272750c50b005d1b1e1c086690d8d3a7e39185ea9d3b16dc2fe4e9b8a1614240174e99896611bc1b884229d2f115c267492f855a24ba74ac56d01b53a4e095847c9d230acc1a94e8f8566163a746c16503393a2e159858a849b07bc1264e85811602147424e89811602247414e878e4a1c0a742c44308213a0e27f85529c130a4c7044e81802e08526dcc4e31b72036c046819e9cab0d7c1f283c29967073c72a8098992f014c0584c8380aa0862640cc81035e325a640cc83190206dc6594c83836a06c40dc8c82992f06cc0d88c96988303ac06f80e9188139fe35780769cfb00ec02f80e11cf21c1473dc64d0c5d39e60c780989cef16dc10c4e75808e02c2739c45d099d39c60e0810d030939be0da82db026518de13f81e50c6d39b6072803f081a0272735c03700ed39a626f85b90bf9068604681a09ccf13842fe436986d60da42d94e658ad61822731c28d01fa0d2415c4e6183c2003433782229cbf176c3064e5d881a1122332c665039d396e14782b89cb30a0c31f4e57897211541c44e558c621982729c0991c93048432486328e3b097438e4e2d881a026a6f8c03300e536de01682189b5707cc10c46758cea08a2008cda5002129f61af839a8e6f00b41ce47338b6a17f2362c63b0d89192e32580108e630d7c1e5472f887a0d7c1e24727871636dc28f41a7820a069c31986350ca2199409981cf05ae0cec197471781321c5c319471f86be0e7a38ec03d03c618de04c86370495065e0cb85fc86cb0d941b185b28e37176c30447178c4e01ca17dc6e909e90bce17985ab05f51c4e0428a7c8e13021471647058352392233bc1a90ced000e0d480028dff02146f846fd87c236aa03bc05d00ed01ce02e807280f3017403c407580ba01d203dc05d00f5)) (q (ReplayFast.packedGroup 6 0xf5c5f24beb97d6319e0358c7498cb07841114beb88f2151e0b28bde88f32f7c2a3847918d1151e1e685471a6d2f766e785fc8a8f2f7c2a3806b17ba319c6328d3d02be13c46604bdd80ca303c5ee815f09e22faa633c3cd0042004c5ef84770736138c00e83d7025e319a614c5c10bd52f7e0358c8d17be05747308c2897c301ac3d44bdf80d62f7c5f08c7107c231ba5f0c3d907ae31da5efc06b00ca2f845ef4c8d80d632346e84e6180ca342c73083d51855342e1ec8d0a98531ea4035806517da30a460f4e6180ca30ba6f5c23b1cc137460358065181a30441ea8c0e9b9f008400985b90b6e0e7a69bc02100263a741cf41e983d201940b28c129a170f5c6c147a99aea0f846bc41e980d631d43d483d718f1079e0f481e70c2d2f8e30b872097c32f8c1ea8be08a8f01943b785471a162f82004c6b50d66369431f80090269342e0e48d0b1a6d34e63488e17048534de2a380651826151c3b7806502ca309a699c5070a4130062d685a7093d1d8e3b18c009a1712dc258880702561d763ce83110eb9151e3b78547180f01ac6ba454787b2301c2a381650ede360a2a3c76f18f1150e2a385a70a85339e26f8eaa991b352c1ec8d4098bf34ec1e98d40985b0f4c69c4c078ede351a602c48509992fa62de860297cf01940358c20903302b4211480b86ba0fea3f8c12f02dd1fb626c85fc8fd31dc460647ab80ca304a3d4c06517c91e6e033806517d10c5e0328bf0839307243b783168f0317442f943178f020c5c2658f468f030c146a6477d880a0e82334c03900ea0e0433486248ee713f4289477187ae0f7469b43018bae0c042f9476f80d601946bd83d718610c5e6c4806b00d2019c3b78dcf1e020c1468285f51a7e324c2e9848b062d1dbe035806507ea072403580650dfa3d1a303c2c50c0d1d6618487a88ea708e411d8c048c0f13f476c85cd1bd5173e035806708aa127a0e4c1c91b12173c0338ca88b9f173c24586068e7f17446df460780d635ea2f7c06b00ce01946168be7091630822e7c5cf060a019c0e4806b09361fac18487968b9f0724033806b093601a46a48d3f1926341424585f50ba6175c18bc80b0f5e087c3b741c9862e12940358069099613242618607060a17bc181816502d61dc40e487531e96151c2e78555101e172439f45cf8b9e01ac03485470aaa1cfc3f783090f451d4e03580690f5e1ee43d885c70a8e13d42aa8edb0dc1072629381c9043e1eb46e887ae8c0f130c26484cb094a3b1479386070f561ec2303c3171e4e3b1406784c30996129406887730c0e0cdc69987530eb217341d6877c8eb31fec18c87e88ea71fb418c88188c0f0c5c26187730992132c25285f30b76174c303877d0ea60eb440284f50dc60d4436681d71dae1d6408e879a8ea7132426584a50fe213d437183510d9a075c76b8753023a1e423bec069101e202c27a86e11b26180c2958d128c0f0c543be8781075a181c40747818c0e20623bec6070ff51dce0358d3e8c0f16ec17d86068e7f180c17dc2fb0e7d1d8e11c8c068e871d8c3be820504121e021d5c23d0476339a18bc5d10be6130c26484cb0ba21294034830506061dcc68641c980d201940e487f7100a202c3d8844d0b9e13d437186e50d9a1b64237849107a630020e4c06b00d2019c7a787f30e861ebc3f587970b9a0b1465e8c8d1a16317c27a81cd039204041d586e50d161a6c18b82dc9e9f3d3c3f88dd19ba213d27a7c06b00d20eb46854dd1889a1b9436c8dd11e8f1fa418487908ee71dc43b98f4b043e1eae3d587af1e8e1eb23b9c0650026007c3b9821919e63d3611d8c2a9e971fb4184879a8ee701ac0348f488ee301ac034876f0ece1db422684f50dc61b9436686d91b5e37441bc87730ee23d2628385449e8f11346e884f50dae1b82716c06900ce0c941794659803208ba081c0e503660634716865902051af626e81a28d530d641e883ae86ff109c20383fb06fe1aa435e417b887a0f12081c103031a05ea7a2c5dd0c153d0e6ed822e827706bc082813a9e830dbc2d9422984fe08a279fc4db07fe39ca79ec0f301013cee18489a48f3310ec1b784028ec71d8c3b882050f311d8e10582070ec53ce62b28f378bb2182279ac59905a93cce1bc8f3189fe144a797c5dd064a1832796c45d099e1afc2514dd386ee144a2cac5950dba14542c885990bd2374c16a45958d221ca416a85950bd13cae283851e902f1b0c37a48158bc612621d1c55909fe0e8c2a747b58aae14042a747b3815a09ba3bcc383072200ba3bbc29d0b051dd60658025045e1dfc396819b0eea1ed43bc8f23102d1dd63bf872d03361ecc3ba80cd01961ddc2bb85571a9d1ece3bf872d03360334065809301221ecc68b8d430aee20542a68d4e8f67032c3bf872d033603342bb80cb004a08bc7918d4f0aae1eca791c21f1a0d1dfe791877e9e531b5c24944d38126023c26e84d29e4f174c2f94f258bb612722cec59d1e331b4c2374efb898212723d3c08d002a0244012821904e11e3e046809104dd1cb60468091056609ba0cdc3050fc61e9c791877f03363bec3a8419b9e3208040cd81190f1e0b1416a86950e5a3c820cdc08d0122023c0cd834b04dd3c8e187878e9e43170c2f44f1f840e3c7627f85149e37024c04784d289ab024c04784d908ae135278cc08d012209c278bc0151e2b) (q (ReplayFast.packedGroup 6 0x215a7e1c5e3028a12727e0c5e3028a3bea7dfc5df077e1262426c5d10c1120ee187883a906b20d4185884c9e8316fc2f44845861e21121b6c36d1e813ef628085630a9d3eee1868fba907f0c3c41f4945862625127ddc31312793ee602880b09f6f15542c34fb58da611d27d9c30911213ec6428830d13593ebe1b784029f5b082476c4fab85fe0d3a2c4c5550b11209e10488269f530dec6d64fa78bbe14fa7d2c3670872100a14dc29b0b153e8e3c6874f86221d3a7d0c43b0b0d3e7e2ed85b29377265c1888876912b22544dd4a2b932e0c245154f9d888a13e23fcc0850ff13a662598e990bd93e6e0eb83529f330b1416a4f97871620627cac45f005d3e4e1848a989f23051464646058b920c643024f8f83a2036a74cc4e30e461b3474c43a98a0216fc1d44f878da61bd21b7c36f1f0d07f60fe81ef0a412fb62df8bed0f693e3642c830d13691c96392873a9f170e2c7954f8986e23caa7c3c3610a3d3e162cd8470912b0c4418488949377217c18689ba9eef1c8c2f648619eee21827c1c507136d3e0638685809eff11142c04f7d8b8a157c3014f7b862222ca7bcc4ff1a152b3e5678ad4936f174c29f4893912626da567c55f159d3dde1888309112d3dd626583ec95a315642b18ad093db15642b189ec954f12bc25b8aa69ee711bc24883cf09e93dc623085b29edf3ae43914f6d8622223a7b5c4cb1b7d1b1607886c49ed313fc7234f67803608623d5c3bf0f553d9625984748b2b08242ca4f63856209ca7b0c99b061228ba7afc4f91b6217b27aec55715a51cd639a85ea9eb7139427b4daf86f236ba6efc4db0bf926f61c58522937315646ef485d90ba0c344dc486190c20c344de4f59872a084c2914f5787160fc2392c7251c1d3bce2af8ef29eab06ec06d42c180be0b023c8c0850f21226e25884b311353d4e2de8d9a9dab21d476a4f5182e60fac0b74f4f93660c3442b49b790b60c344db4f4b810205ba7a3c0c5018609440148184955f12c425984a7155d3cf60dd81dc9e032de45eb84f117a13bc64cd8edf862221ea743ce8709da13cc5bb47558eaa0c443ca487586120c4443a489386120c444494edb8b7a170c4c94ed59d5626524f2c4b3094e2792755c30d10953a1e5ba8bd389e22f4a73cc307176139d625884b3138d0dae24b836a862f03b418b437f86b60dfa730c5c71dbd14ce075853297f703f45fd409d807a0272703c28d1de11976082865c9bdf00ec73c424985020922384c0330e1130960fb8c2497cf00ec5f3481989c62062382c05f0e091bfe06f86fe9ba3011c79e4dcf81b2100a6dac44309e934de0f6822e9a17082428a4cc1897211ea659c3251e893236260849a98ef0a2c11a4c6f8dde19e262fc029002e0862612c2e304652fee1a581dc97df07b41194bed9d0e17aa5f1c5851da617b25eec5b105f124266f780749083012c703482f88760a542bb422983ca08a23d5c5db08ba12623d4c055025d1e6e6a18d4f0a9a345a3b7c3110626251a38bc5cb0b82171c57b46fd87ae317a341c5e10a0e14fa33bc0fb057d191e3238c2b0dfa30ba323cd0b0f5118be1bd8379121115d601985748c4303cc73a46158a1e00ba091c5bd024518460fa8db48aeb037c38b45738ae615d441a8209108115d6102820710ad15ce410882f0416208a2a3c57301b215d223cc55f0c0a1cec34d86eb05ba1664297447789fa3b642af8ed488330a2c1184415896612bc3ff43a997c617a21d3c4e303450c5e0c78c6e810b02143cd8479010a019c1eb8ca28443168c2cf84a283d31b3437184f8824718843014085810a1eac317816b0cee0c5a042c1e908f218bc3d586770a8e0ea43b7816b02020f34034806500b600840098415010a00ec6128bfb17de10bc1ae81a9031e03841d384050736119c264812317da191c326861104421c121d3c03b010a04040d480e1074e2f9a20ac3cd00ca2f6c20c8bdc8753004c1e6854700420ea43d5839b08ee1a0a1d4c547082a1a0a1d3c6330c6219441d4813501760e9c30a4683879a2f742a3463d894613321d4c64f075218f2321c2490d06190a5f6c1010d1618ec242864717d90ea61d481348a8f19dc2a34c718076301e0c78c0581c232ca5f6cc05024519de23c8677079a0f4c1eb8bed0bf9301623384cc8cef11e431787ab07ae05ac66b847907ae1eac0f48101079a31c423b8419180e2f8433b81c91809301e01080130736101401a8c070c9d31c623c83d7189f0f4c6b64c078c622f9c6274bed9b9e2eea3d5ce6108f118be60387aa8c2b00ec042810103522f9c07086330c5e194430a863b044204ca20cc021002610645f64c0788f20f5c6a34be1836e123c09a447980d635046038be108f1301e0b58c0698df098404c4c5f9ad20f746ba4c07980e317a633c30d054d317e0358cd2980f1dbc6034bed88ee0e6a5efc631013111e6032806b03d2303423c8bdf17da30743b7c4f10edd2f9e0c780e101352f7e035806517be05ac60f4be58bc60bf25efc4b10232129403580671d76126c3ff41038086040a23cc06500d630342568c1f02d62fb460e84f117cd07a65ef847903d1151e03580651846306c1e78c2a80070b6c001447997ca11e42a38c6688f311e40358c5e813b098404e4beb8e5217b25f2c3d308f22f7c0358c5f02ca31b223cc47917be059463c8beb00ca) (ReplayFast.packedGroup 6 0x42ee2aa8122a17314ac0914f298e6a0b6c7948c289927019c16d8c929c07039c0e78e0300e942de8508bfea16b0dc41f747f3810a1fcc27287faa163131c85850b3903e13944064e0d89663832858c06b00ca0fd2857c5db00d6019c7edc45d0945173e25c85ce8eef18743bb4eb7a02e0804123826c8aa33adc391452f8abe16fc3da85010aa23f6c7ee84310a5e0794856c0f10c8542ae3138074a1530e3479550a7890a10542538806a14b14ec82644778b8a11da18bc03b062d410e05690429d570c24755409d81c602726f7c0e11bdd060e26e81828e071364381461980be1862004c05f0011428e0d49068a1430f7401c807480e701cc0028224a13f012c6e5509d89820fd284dc2b10556036a84cc6ef0a3515c62ec85710c153b4e76985e89d2b15ac74a509787fe133a84ac60d21270ca419380da9c6f38dc2c35091828a13040ba4aa9896612dc554508f84e609c415582509ec7028c7b1508d828e0be2827c335209d03ce07980b2a11714241c3851ea11316bc2d382f68a7314e42d950878bc21512842c4e11d39420e28582110a4107f60fe8250a10302143e0507f899a12b46a5507d8a16148281ec31913053ff62f18ffc8e2f1c5c81e507b842a07b456e507999de311c12e8d169ee3177c7b8506b812641aa83bc0bf01960ae283ac307207f13346a54183830640fa837c0d920dd41ce5498814a0e30c541994df381aa37ca837c0c70571093e0f7824ea00f16bc0f890069d0300a4740506d80b2147a835c361005d41662599058a0d3040409a5067856609ca832c0e7039d418e159826d06a6348e14982509a07418c1834c119822348c11e8d02a0c7056417e5061828a2b74758905f852e08c282ec2fd060d416e2db8eca82ff05fc0ce81bd022d411623284dd20821344201818301a5337e0c084d097f3178419a85b29477411451d4bf389ca29c21d5cbf917e60eac66f5059896e290282bc2f9022216ca828d0510b1541562718e9ca09f178c7b843358596413a068c06901a20cd2829c307027e05c2828c0c5018e15ea601c45d20812fe65fc8c02a09f0b34017504d853208c2825c59308dd33162788cc49d67110427c4bf9847e08e45fc41d1830207440ce47bb8f160c243dd4dd9860e352a67ecc131a4a08f46834ab38bc6118416685b295230c245484aad956612cc5564add8bc6376254ec14505e52a4e75984cc95232a4454984b115392a462598a9095672acc2588adc980733f41d58c02a0930b3c1b2504794760c244d35045863228127c7c109021616ca0eac1d51f1d410e2718420a037175c80d504189ba133a3f7c3090fdd0cd603380cf066a0bca81fc46509a140f62df8ade954f17a47078aa6a077087c4c1503993620c644c547258e4a2fa281bc309152d40d64d5903389fe374a818c24707f2154a817c35f078d40b627f854e866f0a3419b502b8ab23b846e650298e7618127c0c6ef1f01275618789d4958f12bc56346158bbe16cc286c50d0c29409e2e18fcea04b1c947f14fcf89fe3f3a39ac5bd0e692fae5f585148d0b09ec07886849e533ca4390502386e23f7a810c30f13c1407e16285c90de12fae36e8beaa03b096c80b4949929217b2321c2770c8536662f389499b323c72055c0ab074d239e4bb830f13d5235646a830f11cd235646a8948a0370c0c2f950198b8e17244c5501789fe15424f6c9ed202b155c4f7501398de0912808c5010b9a155c807c21f0a5d40360a681510339402e1dd849a897712ec39f500986d20f2a803c51f200b016410a500389961cfa5f1c44517c5400622f8f9e9fff157c5574ed39da616127fec45f0b653fee2ac8fdc9ff30c143c04ff789963f827fac557157d3fa63bc851e9d1b05ac7464dd79fb63b4c6eb464b8e521b7c29742c98a0e3fa2163c2c9058e192c0904ff38ad6161a7f8cfa71fdf0a641174fed980a104a7f5c2ff1d4d3fa61df8fa685bf0b1416f4fe7807606b46024be5828a2f927f2c4431ceb15642c04d5d803200b41cd473d8b6e141c39e4aad896e2ab2557c2a11fb911e62e48478954f16fc4f749c7954e271c25889de954f39d425b89c0952312dc54844ad955e2a9c2564acb9b06336c555c4f11b1112b656584ad1555288e2de85c30b7e288a6acc4c90e7d270e25789c29aaf14042ab8550917f236c18588be85130a2407b82bc999711547cf4cc7998e35642798cca998f13bc2768cc6999333246ab84f11ab9068604781a0940f170c2e08a069fc715645f44fe1860a17e27efc4e10256131c2414fd582563f527eecee11c1d3f6e2af8580944b15142a0843d07850e4e1c9851e928b132c2fb485b8b7a170c51248439086251442d4fd98632382a7ebc20b0412234a42fc44109e91dbe3b7885e908b0c4442248e7840e239a7ddcd990bcd3c662ef85b28903136422b805900aa120241dcee51e611bd67988f190de920d641d8834918b082c10488c4906b3eec41a483b86120c4441d4843861e0c444214fd583ae068a7e9c059073d3f461bd8eb89f9f081c6cd453f8b3e168429f485392860c4c4294fb59f6a1bd246ac20911a9386600c8e1890930c4c4244fcd89ca180a7e5c6c90e413f2627e85bf1b353f1e16285cd0c2d3dce2df898e9d43149429083951d4138d671a858e9c6f38dc2c746db8dd21b6c36985c7089a13947b94fc58612)))) (q (q (ReplayFast.packedGroup 6 0x6f424f83bb193927965ff8347069616e44f2903713ca2ffc1a3834b18a927962da85b913ca275a4e3c3bb093d226e07580e917410d1e5ff8167192631cc2da8b1516ae2e9401a810101d20d1a44ccc9317fe16e42da89c71522226c1888898952316e42da89c703ae2a4264ec5fb17f603f40d08c9c868f01d4311864d17ee04dc5dc82d7068e0c1a64ec59f0b4a16d4703834b1c764172649cbff176a059c58a83e117a1322e71d8540959b040409b422783c208ec11348b3959a082448f4833916608244194c89860e2ed2639cbff02a22ed262ec0591b6e0e7a62ac5b509660c2455048178826205c28d4c5184d2085a44dc5b50b72271c08e889a984b2efc02c89e898430784112c27904492ffe2528e8716e613bc2798bce92e3105c1d048b18b6e16d44b888b097ef06d48344aaf882a203224cc5871c6a25ac2cf85a301b610f424c49e98b6e16e438f41bd8b3e168c0de849c92e316dc2dc84b3114925ae2cf85a300ce01ac24f494d8b0e10f41fa49098bf638fa3ffc5b90ffe1d5c08e879691cb178417e48d38b9a403a16dcd07192a0b6c69a46a98aae1aa43da481f853a19d2409c5b91ccd20467c7802e901f3ae474f473780321cda404d04f005d1d8e404876317ed2026404823d047633aa404cce3047e34020d9c1af036632a2403c8c9054625c2402c45510291fb62dc87ec81e7011c0794803881609744b547fb9276082446147f988aa3a8a3fbcf33096a3eea3fac45519811fce2fd819c810f02240438cae8fdf07b41788dfa8fd7122c85147e581be01da3e8c1ab01de19123dcc60d0a8d0a5614a82508f6333bc69282391a0d1e8e0c7818d19591e7e49388e50416234a3cec205040e27a23cac795131a08144a647958412081c49c479190261e1c105879e8f1700dc03a419b85fe066a3bdc1a91c051db61ae842f07611d9e01980748ec30fe4267465b8cb619823afc02d005641223acc04b0a3e0862148ccc7199107d60fa8291045d1d0607d828b057d1c4621c83670795180e2af8ef305461c4221bc437085a13d22b0c05f00c20b82008c2e1026a017c00844e78ac2139c3014733853208d2379c14502ed1b86213844885bb08ac10a413585ba0b840da81348d9f137439946a9880e1602342c42b03721a12297c1d306460d32296c5590b7a140470783330e4a2abc39187290372086c36f861d0a5a018c297467589fe1b743798eb70a29194e2ac907106a60a747ee454980b241aa295c6ef0d9a146c169847289ef06ec0c24491812202341358760891b30941e59009005a0bac11942f3836e122483441e788661aa20e4c42f06ba0eba068c2ff1c59033e1a4860c80b703a403b40038006033c3e480d10f46129461487211b26382c2728123050e1e443a0872b0dd21b5c39186cd0b8201a4032805b098e1e542268ed71b5a383427a84930922114c0d480ef085218fc30c86271e5242da068c1e71866000c06787c901a20bcc24684a518521c846c980850bca01ac03484e51c16048c18a855503920cec68185af0a921f42179c1e70006033c3e480d1094a05940b584f709ca42ec17944f781a212363dc82ff0fdd0bce042806900ce0194272812305e6322c65d8bff050a3172179c06b00ce14ac6108cd1193a31cc142c0e70e0a00d448441e79866000c06787c9094a30a43908d93010a17040358067058a1f942728e0b1fb2048c2aa81c903ce0b6c2958c9c83cf01ac03480671a12322c294848d0c2d072627285c1094a01ac034865303921d9c3fb85490a0e13ec72387f4839301ac03484c70eda20142a4850709f6391c40140d1894a30a43908d930e461b3404280d103ce07243fd84c70ebd079e25287e518521c846c9806b00d2019c2728e0b024634fc68283150aaa42e417985430f610346068875918521c846c987ef039301a42728c931c15033e06781c90fbd033e00190b309961fca001c00300d601a403380cf09ee16f43708dcd0e42364c36784e51c1635dc6878ca518aa1e2c142848d217204040da813303ce19d2367c0030f2e019c03286ce8e8b10d41d98101036a1ad46d281348dc313dc001806700ca12bc3cb86cf82e217be18483110fd6075c3ab44f7819e13dc2f784e503921fe43ce84a7100e01ac03380650026007c1f7838d10221dec10c820919e2122c64445ef986617ba27bc0cf000630cc27b85ef9b7e203227bc06b00d2019c032805b09ca07242f78d771a1e329462a8745006a04040b881c709ee3aec40344f7891a171c27284f70dc61b843668d9303ce36b47058359002239ba067c0031866033c6df881e819f02143fd880f00d601942578c290e461b3475d8dd51011000e3f2811900d2019c00e8013003e033c09781870f9213942f781c9214e343c6528d4902ba021466c80e70d9e1e2c14280031bd634bc67a821504a609a43848c508d9f139439a86cf100d324e6498d04819f115c26c84d1019e00745f48184a16b06142684e93894a2fa420a4dd5a16a36b2229c10108a6124a5f4c4e11d251e2e03480671a1e0b6c6524653889a1c8c390872b0d9a364c36b86e90db63b5c6d68dd517d2124427a84f7023a0d640d5843501de073c32983b08e9b1d343c54c338f16167c765874d86221d32610c06b00ca30842958c328ebf019c03288091dae046408e816f03ae1d7a85ec44d0921) (q (ReplayFast.packedGroup 6 0x5745948b1915262c6a15ac4a301d63404086803700ea1894318802304a63c143848e6d080a10243be82b3056a34041298709030e128c075810d006e01d431286311cda3c14311864d004616d42dc830705ae24dc31e812f02ca05340ae805716de2ef45a88a93916625c60d481388c7b34041298709030e128c0758f0508121014086803700ea18943188e6d004617ec2d18b3f0c7a2d0249bc187080a17ec2d1818f031a24dc5b8863d16dd24de0b58f3d1baa2d8a3bec1870bf6168c5d48bad0c7b0d8431e44a39a02008c2dc8253094624dc097801b00ae2cb406f8f05080a17ec2d1863d0ef924de0c38709164d128e5a18d01056a0acc1298b270e12061c0c7818d16e63cf45b0410d9a0204342518b2c8dc301641d044258876100a086c6e1094604341318d2f04a6109449b840d177d24de0758f04884b03ac2db85b900b21092370c4a3021a098c69785b70b72094c3708d3900b20f341d08405164e239606f8f048dc334042518b2704a6037c78284a3164e1014251810d04c634bc01182530dc21df65e3840b17751b862fd85a30c7a061c384463d8806035c85a410d970a128c58e8d0101be0acc1298709030e3c14202810d0b6e16e415a8409081a2e0c5bf83610742015c59a818d1e7a2d6a251c269171510ae027812e827b014c2db85b90855043615682b3021a039c06f8b651c3a2c6a086cd01021a16dc2dc82ad0566094c09e8b85177638741318059164e34bc212c77d1e0904f608680230b72094c09e84a3084a2dbc5928709030e063c3d48b3e884b098c69785b70b72094c02c83a1080a10947828b1a884b16dc02c85b904c634bc1d0840504a63c1421244a38b722d945bf8b1d0e12061c0c78b350893015c097442b86c225c209ec26908562d92086c2ad0566094c09e810d04d22e14215c4f11711043612982b3055a04f40868b27084b13c459541bb880e1b82086c02304a6340401c81bb021a2e120ddc0390b7201d43848625030e063c31887a91cda2d0a09ec03916ca2dcc70e83dd163604360868e6c822f16dc15a892f126e0234786410da15618ca011c023020e17ec2d184d08047239403685b718be03fc2d285b50b460acc01181a5027a045c0dd816f060e0b5c0868b3516962d9401a813301ce06266d2862902ff340403a410d91ca00dc01480230b4a168c09e81170386167c15985b511ca01b40dd816f060e0bf416b81a51b6e03fc2dc8e2d02fe2a4c1e6810d00ea3bdc5a9417fa14a161a086c0230b4a168c09e811711ca06ec2fd817f056a15f41e6842a804736dc47285b718be00a41568023027e054c0ac810d045e2dac3f98b5f16f62cec5c6818904760b4c411402381fe16dc62f88e51b6e0074011892f1c5a00ac00b857d0c7a2e1459a8b4b006a10941e68e3f00ea2e04311864d17c22e22212c4250b6e167c2da85b90b460e7c5bf83dd214218b43568449080e2e0c2668439094518f62d188e51b6e0074011892f1c5a167c2da85b917822f3c2c3843d0c792f3e4728037084a01b401580170b6e16e42be83cd1c7e01d431686ad0892101462a4bc191ca03fc6db801d004624bc7168b531c76188c3268e3f17822f845e74e3f887a161a71dc8e51a021e2a716c0eb01ce2dcc0b58bae9b6f36dc5ea40b585ae02e405a81b51bd62edc1728b929c3f16d473c4db78b3e168c2528db7028212726dbc8e5056a0acc129806d0b6a16e425683cd1b6e16dc62f85a50b46387c08b815116f6375459d4e1f9e7a061c0c98709162e2c746eac8b3037936de25285b718be16d46db88b320a62dea4efcdb711662d2c2458b80916716d42dc88b3094e12bc4ef48b38b6e16d42dc84a7095e22ca6dbc1bd168613cc59948e5856a005c58a80810566007401182ad0b0e36dc2b380db027a069429383cd01fe2f446448b5705ae04cc32b86b711ca14ec5e2842907660ec4245835917aa0fac5df48e58b3e16942d188e505f2070c0b081169b6f0acc1568b150052167c2d28231191204fc17c8b5702c205b45eb8b4717aa35de24481bc8287050c77d4d3f8b6a0c1c586442b8b6e317c21580371a7d10ae07580750c5a1ab45eb842b0056005c2db85b909e2112420280b107422c6c2068b6e9a93387c2244b718812063c5b84d3f806a2cd269cc5b70b7209c46978fd2991316d46444d2f805a006c7884d0f9cf604e2680cbd11a020f6c1ee8bd5162a34260b68bb49a030f346808dd10ffe34165df8d0380a627a2680c3cd0bf616dc2dc82ad177e0e64680841f04e20d841cf801904a134062fd85b70b720e6402c841f06c20e7a007c68b0012003c1d74cf599de341c11d8c1299e3401c10b49038226061246dc8db118a240a671c30d10ed33661eb83cf1835334607d8cc9809a0202663c0cb017e023404882bf04dd200625984af1001330622184f8997711342558470995f0e343fa4cad812602341c5841c994b3e246d64c9d85021862649c5d31ed51f4635b87d098ab0e841f84c519a720b52612c02d00560b3a5ffcfbb1e610e8e211841f06e20fe41d14a9184e203dc05849e58b6e31424b5c37b1e611ffe58a87ff17a1226671586fe901b0f5c1ee8c2517891ffe1eb8bc4868f00940488015011a3c443bf41bd868e06f45da4347894a16d42d1896b0ffe3a4c40641bd913231cc5ff84a50232167c2d1834713ca) (ReplayFast.packedGroup 6 0x44c27b4b238bbe127a39ac1ad03561cd2087c10f059d2c6e1c5851e963315647c08f30962f137c23d4b138a0e3c62005c2f705f20a5c0054b0989fa19ba2c9c1451b2e164c19a907a96031c3c37588d28d2b1a5416a4a97874a127a549c3031df928ee2578d9893ff18e42a049df895e30a24dfcdc7060d187e22685c10c3d26060d48686859716bc16682cb1fd125668498e5e922317642b7860892170e2c292462f8c5e242c488495186d20f0a49bc029005a3574750839e921b26fc1bd89c09217242c3178375121918be317890a9167136c21148b18ab2405a3f9c5d90c19077605f80c903b902c60858f94809f013c058478b8982390a3bec4430b011b16377868f1e6a1452356c6ad197233dc2788cf28d5b1ab4362823b197a13c468946c597e213c461846ad9e9a34322ebc4cb0bae17d2340c5e91c4e090a337c37b0a2519b66378f1c8b270154025817488e3164c2384261877e3d2212ac261188630f412a8c3e8cbb16a42d882f68cb306241ee8c1e849301a4124464d89563ea231ec83b06e2206231cc5af0b4e0bd231bc0f700a202cc6ce8e0084c3098468a825d19d50986130825919c9105e0f68e3d042e40147954357882e243a156c0c5045d09260f682ac844f12bc2598a96844700e41ee8248841b07d46f1827083c308ec0f0803704920834336862a801f089c01b83568017376c1184009885206a41ea848b0012002c007400987aa06a42458008800b08f41d780050445184e20184db09a114e629a85388b1717841158540894710b4143863e875f08f402d400980120eba244c48f076511f60da82e688570bc41a843b186ba0ec21acc57f0d890d5e337807685fb019407d80da85cf0224140863e856b088c337807a855b0d944ac4263818e0202124c0eb00ed07fe32c808083c7386404041bf8146068a0dec47d17d23b020cace950b1506260c48c1907ae35aa0c4c3cf07a6309a0bfc075061626520aeca33063227f208bca35063227fa086ca3b151d02d64c084b312e501f619a8eb080f3137466f407586120c3c4a8404781ca10242138d490131008e03a8023008e2c1403c815d02d605445808b11160606f42448b1280f301d45868047808e008c03c816702da05545998b75169206f42448b7680f3008c5b5807902d22ec203cc0471676008c5b581bd029e2d3c2448bb2808f008c0b0815b16d5008e03a85b50566008c16b83071a7e01e40b180471c3d01e615985b500460b5c1838b3b04a601e459180751a7e15f45d7807d169e055c6398e1e80fb37bc31c86ad0c66194407085b5060e16e485184f3090a387c26683e907d60f345d58ba90852397203cc2b30b6a008c16b8307167601d469f826916f637546848e1e804701d40118b0f09e22c4a011cd09176a01d403c816100460acc2da830705d202d45a281c70b3e168c24e807c816b008c0e380b517a62f3205ac161056616d418382e9037a121403ec5b50b7212b403e80e713be161c21e80b481cf16dc72240b5a14a14ec01683ca804701d40118b09016a2e4c5c6816102aa2cdc5a681bd09122e5205ac16d1719008e03a8023016a039c0ac8b0c81cf01d403c40b58046052c0aa8b3b00460acc0a5815702aa01d41568bb1038e17ec14e82531baa2dec70e826303462c8c5cc80e1031e37bc01d8637116218cc3398de920263c72054c1a9091604e203ccb1109e62c3a011c075162a008c03c816102da094c05a84f3015102d65948b551cfa2d12054cb27168639f45a9407980ea167c2d282b304a60be469f8b23169e39f459d81631762011e2798bae8047071c2cf85a5056601e405485a50b4209a413281ff0b3e16d4159830705fa161c03a806b004610f408b81c3162a01ac04685fb008e37440b083e7005e1fcc1b3841b0c4101e61328075056602d458a8b9d16ae2f445e28161011209fc0d480ef085201e45a340b58b3e1694054c2f9191101e6080861880eb01e40738bb5056616d418380b505ce0b9416b807504ca04340118d010f16188c3268df5015208ec6f48b9c815316e45a687051ca22cdc5ae8195085501e65da82b30b6a0c1c05a82e501520b5c03a8265021a00dc5b48b67047637a46fa862300f102d60548b79176a02d40ac8b57176a02d40b28b4701ce043415985b5176a0c1c16b803703121c1205ac07504ca2e7403a806d0b6a0acc5da80a9021a099418381bf056a05c42dc80230856065416b825303c602d4073817e816b2db45a480b516b105fe0bf8bb8816b02d4728417f821a078c01b825304921a04313817e856b0b5c0a682e916662ce459e8b3701ce0a046f541bf81520acc2da8bb5060e0b5c03a8265021a01b408c817105d237545ba8b9b1726039c13f8dea8327022464e40a9976a16d4159815102d6057418382d700ea0994086825301522d1459c8b2f1166078c0df81870326197459841bf97f606940df8139167a02d63278dfd049102a65da85b5056605440b5830705ae01d4132810d006e01741298dd517362d5404481e3020202d4099864f1bfa184c0548bfb037e09245db40a986ae16dc2dc80a9015a0e845de835906b62f0c7d28bc880f3340403c4075821a00dc1598d01094603ac03a86230c9a0ad459185b5060e18f416b8b170efa05ac0ac8b1b0e0a2c623bec63d162e3754594463d8b6a0c1c16b8165029a))) (q (ReplayFast.packedGroup 6 0x3b4083848b07661acc0858c6118c60324635410b97ee33340b38d34820f336c0b38d4a81db10a432b86510d6e03b424583b2820b31e46c18d5b1b0e122c3a240b780120fac1f383cd0096039c0f6806505ae02dc63c8d831aea122c56682190cae0e0c1c586b7039235fc049906b16a614e43418dcf046102de16b83eb07ce0f340f6804b00ca02dc20c8ef90462417c82680cb01b208641c1838b0ef2100c07f81051afa34a468c8d53085a03c40da8192820b041409b8133091606d46af41058852017c32b86510d6e03b424581c91a3634ac0648d5481db017c6988d1f1abe0326078847c816f0fac1e68527016e10a406486570d6e12241d9848b1b1103263d4853505ae00241f5804b01ce07b40328e5104320324566848b015232da064c0a918b102de1f583e7016d02ee0498b53176102de6bc84ed1af502a61c1808f0ef204545fc40879c360f341f383eb015202dc16b81c7026200240f6804b01760ff429387a9010e08640b982ff07060e2c6f686770ace100c06484f318f9032607781a902021c146d380c8810f0f341f383eb015202dc05d83fd0a4e0b5c07781a9038e04c4004804b00ca05cc6f6827b02021c1432b86b7010e03260648d191aa635c42138192819310a408240bb879a0f9c1f580a9016e0b5c07781a9038e04c4004804b00ca0a5c145827b010e13cc0808d811af2347c6af842f032502de07781a900be07b40fa8de3045e37945f780c504ea0a64293894509e635e468f8d5f1b1610a404483410afe128c15486b304a60964082835718a502a60d4800907d60f9c0f68c791b0635d4080848b015207d46f1822f1a3a34b413a8299011203b434584351b0d02a61e683e71aea0fac6c1848b001231e43f586570d6e07246bf81c70262012c032808783da41ac16680e7043205cc28e82eb08ca16ca004c00902c2351a004c00916a224040ad83eb07ce021c2798d78810f03fc0d480ef020e0b3402581ed0852042c77c80870cb1002603281ed0a9224040ad82d716a20fac1f383cd00962b8c04780cb07fa149c0048d751afe10bc0544009816e020c04781611202056c16b8b5107d60f9c07780091a8102de06583fd0a4e03240468091011e24040ad82d716a20fac1f383cd017602a46ba80b704a62102054c1050d6a36940548e51196d04161d983b10916360205bc0b71a3231346b88cb5050210240c58d53034e027a004c1a90852002430c8105196d25165508d288217042c39e82189203052c0b08c9482b72d440ad83eb07ce07b4100821d00da01946f1822f1bca2fbc0a58d9104ea05841a689450f162e6c6a08a07154224042458d4a954334b40048d30940f356c0048d5e92030d044808aa1140e1a025a8c15b02c2330a571c77904311ea63d48ae284f731ac63e8c7918ea318c13d800895c7012c72247a98d060f9c79544498f52112429144718d9a11c256cc05104312b267d8830916a109fe5648ae3094e2b62125c1e504fe092a5d9c0770fca00d461a4bb180d200bc118822f08ca1cf229cd04d08ca14e228bc4fd0412145a2a7c4070a9d2eb622d8d950c09200e6a18c471a2e34ec677879b10052e6e65384f319452e660d681b7190d2b2e5cc8cd709da2b2a156c2ad01012046032804910212e662778aca972b362466e84f31b0920e6188830f10712e3602683a09713117424e4af193ce12ac4f04359885a0d6227bcaf109ed2db65b690830ef12e0e27e8dd29703131c75e412f88861612084c4c1028a05cc097802908c204243c5906096ef03e43204b719e8a41345f24b6f8a02234a5b6cb6d0a3d2d7e009801d00ca2d7a097c14502e61bcc024812e96db3a6c109852496d3420c7f4407d81960cd403e4b679306218c08e89f896c326a4444811d14cd2d7e097817480fb178c6fb807c96bb037c6f847138812109c3894b5b857e09aa005c5af00152d662598a4c96a716bc1668fe896a30c444464b4f88ba3b0c2ed8e7109392d3618888ba8387117476185db0c1a3e7c0e1890296933cb47388ec282bb057453d4885934a0c4444245ab8b5e16ac2d881fb1c360a542a04b45933a0c4443e4a1f8b8616f450f46db89521b6a3c5c5df0f1512262198488801303bc0044b438b8e3f3259bc1a920c9202e0148b36900b10bc405438f898e0e3a2ebc3030bad0a26132828883c703ec0f1417f84a605fa3b3c0df0ecd1f9601987e4890f12f440241e7890e079a297c2ff0a5d2d0625c8eae8e2f179438b4b3f89b23a5a59ec5db1cc92cee032909e96730b3482b4b37802e411238bc5bd0e2d074626e81d09667368c20f4b3180aa372a32cc23304620b5c13a86188c6f09a431b43d98b522f720c4c65903120f641ea83d1182d196632c8b3107be0f6c60e4b319aca0f8460a46598cb2359a3f4c7e91a792cbe14b8234824313f42558120901f0dec259880e96570d0c7af4b299ede17b2592c59f0c112bf630485550ef92bee15b858e8feb07bc14a464989c21fd2289c325069d114e2e98f831e9234cc14c8d368243144c6d64043889a170425985eb1c1a1c8c390872b0d9a1b5c3748cbb1b5a124c22984f5008606a409080ef0c9238ba398c3f70e620fd21c7c12d071e11fa57bcee10bd12bd627e88d28a273e1c28946598cb235ca578caf115ea158c57c4af18ab2157c57844f795ee2bf42ab8afa8227) (q (ReplayFast.packedGroup 6 0x4643ef85ed04d21c8c3d686cd04c509a622d87230d9a1f14131ced70f9103463dd80d103910966009801f1cee17f211bd0a71b5908be26c8eb4842b01a40328cb917e208ec65e41ff897e1cfa0fccdf50c460eba0fbc5551759078e0568272839301ac0338c8d000506de0338065098205da0d9c4fd0c9506be2ab8580834f08fc5fe41938b82170c3d7418d88820ddc209418b831630ac6278d7483171bf466c8c22830b061451f8443148d0616220844514a9056e4a5813f8626218a09bc55b087e1602099c4e10905044e2a785808207142c0f6852081df0cb472f408b8966250a043c4090dfd00fe01f853b0b0d020e0478f54807f03bc0458dd1020608b409980fb0e820af4040833b04a6005400b80490106055c0b4811301ae1af40c2803f010d044e0b4806521360c8c1a8408384a603bc03280830786426c0a281d302e5020e29e853b011610e41e08083085605ca041c301029e0d240eb82f70cba044c23f8c81010e12b402f80828267011c045853b01de374409982730c2104ce13588b31f4a200a083cc47031e330a041c0831b05040e07781e302060d3c07781e3052e08bc00c808101f20d52081c1e30206374402381f5011603bc1e1825504d6041c156822f0062012414b8d25188e31a469a813302ae05a464a8cc31a9a06dc1a08c06826731a469d8ead1a9611b44038966820f040c1e18c890a7a11746ed410381b2031c0ff40ef82da059c5658b948117011c02683e706be022c04080c702c205b41e280ef0785022e1f3804d13d20d7c02380650116040c6c6902f078a1afc39780cd01b2035c11b81f703f224dc22a8f9f0672353469a8d4f0f361804544410387ce022c0f1804d008e0194131835f017614f429d89e90786115425e80ef024e376c017906b0122023413582550f361e12077c0bb19ce34cc1ce40bb9a660e7a045c04d07ce02041af83e7009a27a403280bf018e0cd41e283c3045614dc083404780ca012c0f680e70012020415680bf018a031c1fe80470a6e022c1af8335020e0f0a054cd6f1af20f3c6c1404781de019402581ed01ce00241568081017e03141fe80470a6a1784054821504a602ec16b8b771ba205840b68ca719b6314c73e8c7c81df07b4004804b010203141fe804700ca039c15680bf0bc214d405480ef16ee330c025821504a60b5c6e88c951cfa311a077c0ef02c631a2077cd4b0177019402581ed01ce00241568081017e129406283fd0bc2011c29a8b77011602a409b821901760d942d9881108b205cc18184ac8177129417183350bee422c25640a985de02ea023c1ed009600241568081018a011c1fe403f996234ec6618c47035e00fc0c58c04801303bc098800903da02a45f7905f026605b408141378bc6127c60085b1020d04ce09981ed01de04c40048c7b0eb104ce0f680a917de012c11880d920be03bc098800901ce040c24683ec8217170450f408398a6362c6af8c7d1b0203941438082820f3ff440440ef801207b4077808b03da012c0328bef046204fc10c80cb1d361d62077c00903da02a45f7905f01de058408140ef81522fbc2eb81ed209a417c20c80ef0012080410e806d0206059c17f816d0eb216b423f8cab020e321c64c83411921041e64d8c57020e2a6c2368ca6820f042c0838aa50aae2a8a085c9070aae2412083c5bf0d0104162ab8932820742243ac40ef801207b404581ed01db1064826858c8193170451d40bb8b6602de2328463005d02a600481ed0117012c10c85070eb1021e64d8ca3186e321462b81031951020e01d8712808f07b434182188013021c0048ca302aa351a004c04b03da086470d81ed01924134293804701760f341f38009010e02dc214808b011e02340418c57194232446478c85186e0ec4078803b04b206345ef86b0810707b48268527029e1fbc0aa8d17015232fc6958d2701de0a0404140a981e209dc6a18083811a020c047842900c60ec435886b30d7618fc4028409189206c461c408b8706032414c8d3703da413429a804701760f9c04380b70096039c0328779011604445fc408ba09a14d4293842900c60f346508c91191e02a404583b101e209dc64286b3036618fa064c0470176021c1f5804b01ce07b4032858d01921ea477c8231019608642eb851d071a1de4559813f194e32846488cab191e15342bf8af915c212ac56a40c9808e02ec1e683e7010e02dc0f68bef01920fac2fb83e70b1a012c10c851d071a3e9c6928d4f1a9615fc13f40c997de149c0f6822f04ea3794214806302ce05546438ca11932022c3e883b0817707b402580bb01da08bc06c821906c20322076c36103da012c3d4823101b20864064c38b080502ee1b0804b00ca07b4835809301ce0a6469b83350a71011e0f6804b00ca378c1458219070602ec02583eb010e03b40828de3001207b410c838d07160e0c20b82531c7a1ea429a85d704d20a2c1f380e700ca011c2be867701920d2c1a4814f0cba30dc6508bf91646102440087fc808f0f340328107029e315c61b8ca1015200ec642818d008d041e1e68c5b18763354054803b0f46011a082ccdb029e329a076c3eb09e62aaa064cde3051619dc17f8f510fde0d4205bcc9f02aa3502043c00907d60f9c1e681ed010e02dc0fa8de3045e37945f782990192334c0b38d408193149c02f81050852) (ReplayFast.packedGroup 6 0x21041d4484b9e560b141d48a349043170c4098821044e1afc2f387230436202c0568a99153e113474c48219026089c3dd85c30bce1c8c36686ef1e3a20841698a2f0bce1c8c366817719762a52099c371023204ca420c2c5132920fe1868822907b21d44ca41e1982607846a34837933605dc4cc48278622209a324cf3106e213fc2e188370c9220f472389ad101e26ba41ec8ff02ee23f241bc4ff106e391c81a89ac906f23f481988fa9053231446d8207127920864d889ad0c9a26ba342c6850b01207e53a817714a520462ab877c901b40cc56447ef9eda26ca3e2c7c506121fbc4e0480b9b3213fc5ff880984020dc43f5436b90060daa244c28b0911201e25980668b5716942d54353804a0d4a402c3cd1019162e287858a9007176c73f48018056202a1c2c50907091fc61398e2304e10d6613e835886a700641a9400584f20012007c23b001d06f622b81bc8fdf13fc7988f1d20661fdc1b8820113961fae042903120851f7e77689a28fa334ec6a083cf1a8d1f2670784790e511f167c989d88f833cec51c47bb8a7a28ca3d7c55916851eb61308fef05911ade35b884a8f5312cc47047a3896612bc50947979b5a22ba3bcc311107d04fe188813f106d1dde188887e8ecb13047df47618ab22ba23afcf8d06223eca3aec3bf2106141c7f882608907120c7e2888e8eaf0c2451a47558b8616fc510474d8282323208bc11715051d162598ac68e87170c7b946818b7e1a023a0c30f133d0c4e4ae831311011c4e2598ad28e230c4418788208e0b12cc4ed40af80a202ba37fc31312c91bf64a5830f130516362598a188a8716346f185428c7f18fc4cf46bf80ea05fc49d46b7862624ea2efc4c70e0509862ef82608d0317042e18a1a8a9f153c13646598c0e268207ac0f504dd180630089a48727141c1c946578ebe0e6a325c313061e212a31fc30f12b5057e0af816506a10e161c2851e809f03dc02744ed9df213b217ac5dd05fe0bd230cc1d5034518562838f4906be2892308c5af0a162dc22b6c311116d0d8e1b19072870f0cac2b68f4484b33cac1c382588c0f0c3c4ae4601861e25822fac7611f7917be2f587230d9a1a3c7c282d484932f9455982488baf0e342924569818a325a276c56904610e5e25984ec8013002429142598a0e0e5c12c45cf857a147a2d9c38d1fbd16c613f83f08b2713044e34569851609b22b3c4af14b5156e2f08569045a15020bacf8f02e902be0578e0120a110767ab80510e2210722a7cfb904dd0bde2d785a705f20bdc081905e8a931774196860c8a7b0c244cf453984ee163a03cc45d00f114de46c830f118514d66018e711e0d143602981a284b316e412c82ea801300241f844f386e236b2276c4af123112fe03a88be894709b456c826e891b008c6f9404389ca010a00ec2ff0039122e1df8f9089131784146828f13fd08ae115908689070c3418889b286470c8c06d412389ca12bc091433588be0cd223eca4908b311f45218a4509fe16f422c447d80ca292a215c201085511e62ac806a88cb20a418888dc88b3007c4cb406580ca26ea21fc7b90c1510ae1b88eea884f03146d044178efe0a6220ac1a90072380a032c81300c90f063af839c876703dc15f43b1984a2542177cb3d05dd020e0418311062624fa041c84f061e20f2001c003010502de00180b686ff000c598436580062db203ec00300f90d860018b6886af000c2c942cb80060b2a1a9c003126d02c600180b08683000c286433580061852181c0031b790bbe0018958832b000c0ca42eb80062fe215ec0031d350ab600189088553000c84a42998006424a14ac0031d29075600181d48527000c835428180060cd213fc0030ef109ee0018e0684ef000c4974269800636e2131c0031b75036e00180da805f000c01742598006116211bcce311160c444d542158bb62d22090c37b024101a61bf858080cb01a403241c9841223aa0c9c5970cdd01965248a43145601940c98f2f13e906de394877706a5064e52085c3132e17a4187872312a61bbc1888877015a3a642cb8d0b11d501965158a41147e3cbc03241779fa23a7a068c2090c0d03060f187b303de02e612882950526182a059c953061e265a042c0ad04e101ae30e881f0b0501a67fc8a2a80cf3f447bb4065948629244fa85c3101d00d625e8eba803f391c475401d864a3c0a006c0df1bd6003405c8ef680071eec0018305000630cc04285f509961f02009c0371301000e3b29081003a13640e490af006a000c3dd82ff09ba1d740c985eb0e461b34059801306e208dc3aa401380d601941f840039866000c2e787bb00ce13040db81d716bd000e00e87df0f76000c619806900ca007c06084c70026033c67e401389ba004a060c7bb00d2019c0328177019e304200fc06700ca129425781770bde1e5a00ed0b1003d004e0338065003a004c3f840b38eae0c443cb4035a14e2aba00fc74d0f76075c00f4021843e11e200fc7df00d6019484e80d1082a007c0b281a3006a00843dd81a304b203040348065002602cc10a83450ec5085612c890b0bfa1d0c5be40358f76068c12c8187079a0cec03280211d3a17f410a874303562cd458380351c05008603580650042004c05685fd0b6e315200fc5fd00d20194009801f1cee2c445c9823b170d0346068806700ca06dc0bb816f094a))))) (q (q (q (ReplayFast.packedGroup 6 0x212c4c4475b8eb61d1c18889a3130e12cc2f687290c3a1c8c10d88210d5234cc4c7475b8e8e21b443284b3088617b4394861d035e34cc43547478b8621343a383110fda17a439486df115234cc3f44747909a170c2f483110e521b7c3a3882b1146404469988a08e8f21342e185e906220b1439086970ac21cac37487290c3a3b5419d875b0e8e21223adc84d0b8617a418882c50e421a5c2b0872b0dd21ca430e86df1daa0cec3ad90111a661f4a3adc75b10911f4e3e9884890431cac37487230d9a12cc4108f64909b268c46c87711a662682425c31110cd212625981cc90830c444314831862220c241fc849127120e641c86b68ef31de44294083896e020a2b4c89916b90946847856904a120f63b8894e8dff1bfc444482d83160fc403244918122023424848238122023405f80cb16b5124612a87630921207e1cc80a900c9092e6f48dff0495203625e8eac901729942538a7090131c3457e47f788862ad23f7c8ef101e23b20fdc1fb017115c619385708fd320b4453901110cd1f1652a8a77100e298a3d5ce551e91048648e8925122624ac09089208ee7207c53047719e423f2c808476191ea23cc478881111d91d7e1cb8923094e247a150c2a115ed0fce22e8f9e83130fcc0c480648acf0dd41bc889e87b712cc2b3436993ee0c6451640d386d2034c80443d587aa2b4456743d595b63d7456b40a981520f6c6b683d51ad10f6e1ed83d11ae91d4e22188168e972a44136474994ce28bc18c89f88c27135c7d086128e07155c3b0425784ae33ea332ca230bd118d6332863488fb0e6423e467385163d0a323c64714fa0f7a19acf71066a00ba1efc6730e060f7c1ed8c2a8e07306c1f08d6c8d1300ac1cf46739ade360c1ee8c2e88fb062c23e41a7834e1d4c5fa823d19d1069e67f81a719c1015e02b839e8c4f14ec777407381d209e415386890c4e19cc03946499a8e304c1ee8d3a89bf1fa426f8c2d181d18f62ac855715bd1616777884c8a871b24365453d8aae22e226fc771079e302a23fc28f0aed11ee7da877288d32c043be445b80ca27221b9c4b71d6636c46c7409981320dcc4f9443793f227f440389f686e70c244c14365811a3c3a13ec165029a09de22e8f24846f131c1c685230b5a11fa113c59708e5026604c8e288327064c29541cd88861df46608db50b0a10dc13e81ad1bcd02660e6809920b63aaa04cc6bf0132073475585c30c7a1eea0f0c4db169d073635f883d0132138c74e809903c2089c0e685c30fde28e42f4883b0e520dc423c806b10c2155c3af82771dba1fdc11b84c10f5509de25e8455162d07360f080990b8609dc0e642c789fe20ec4048f1c84ef170c2f48723043621043dd84ff1076202c2348654839b37240e68a98844f1afc113905b1079089e13b81e10132089c0f085c30bca1fbc76e84b30fee0b1c11b427783c2026411384bd08aa395c26f847b06e2170c3f78237096e2ffa113c0790f4e3cfc13b81e30402170c2f487230dde3c743dd41f78a02158c4694099813207dc41a409983ee02640f08227061a0c243a584b70966338c76e837310ae2d04093836486e7144429e422783ee02640f084b7096608dc76e82270c921fba113c1f7013212cc76e84a50b8620ec1b8870283ef02640f08dc903ee0c24259899a83ef02640f084b3044d07364d78f6911fd026635f837303ee116c39586e90e461b3435281e104a61794186830915920b1c183823708823acc0e68d4b097a3b741ba8f65082611bc01d809908a2392229ec4bd0b861c0c1b8830910763d3a1b9d05b03ee0c240f08dc90bca0c1c3a485430a7a0dcc4e7453d8b8605dc29e47498bca0c1c6e4845b0e46086c37785c30f8a150e2608d4a83ef1afc2e185e70e561ba439186cd0d4a07dc12981e11592150c11b880d1dba0dd43a48474901b2b2411b8441097a17941838d448e93217c2208eb3082606447f345438a860782324c4d9195d16ce0198c0483ef416c0fb45438bca0b1e2608dd8844f372451741f783c2170c0fb82270fde3b740bb8ac8844f1eec2e185e70e461bbc32441f783c237242e185e709061c8c5ff86ef06e2177c40641e19102078416382270c2e12dc4e185b310950786163822703c207dc2a188810b8617a439486df10ba0c3443f8445109e3e2c42c90111045150e0fb87ed058e1afc2f283071f2e40fa0fbc1e10fda0b1c2e182270bd21c8c366830903ee150c6d683711e5626942e185e90e521b7c42a89d12022237a2a1c9cd10aa278a0fbc9cb10aa27720f0c7ed0bca1afc83a82c711021d2411385e504a6420c1838d4b03c220fc7958f3907ca21840fb8542907f17941838233107e3c8c3af41e1879a14446998cef0a4a08cc1f581e11a0d2156221887e906f137c74e4749a0b60b1e1138877058e0c2430bc4b3095e275a1b9c5c308b21fdc4cd42c790ee089c1b988811e9e170c2f48723043613fc5ff8d991d1201142e185e90e461b34390830d1dba1d24163885486e720dc3dd42c7889a0dcc65d82c70c2d20de43b85c3044e17a439183091b3208045ff8371043613fc35f87eb106d2206184822690ff2cac7694877844e204c755484b861a12bc42a4227844e20f2406c237101a120a410c19119810ea61698f1c844f20844098227145e28c42e185e70e461b346d6844d06e23cac425844d136a) (ReplayFast.packedGroup 6 0x2dba31cc5651b92194c29b87430c71103e2078653861e25544038956881f268c20786fd204e14da31ec0451e7201141f1863d019214da31ec5370e361a0431cc9a31f9e24ea270c0451e5e1382309c61d14ee1df452744e1831a18e442084e10c7208242e186128c73260c02284e11346002c2e185e910761c8c31c83710dde26644cd90330bbe019231cc8071331184e2f487230dde181e78e8e1289c3002c0dcc777133d063646c811386222092079cfc912f103261048fc90c0d0116022800b01e606340898a7b11f2082454480c91b9229ca089c0f30372044a233c80715ad06e652c880714cd0636079804502f30c44444411381e6002c53d40f3808a03cc129833b0016383c39186ef022605e4270818d0372383c394861d0e461bbc2c48fe511e6082428d86c506e20464117418d9c1e1c8c37788f5031a162423344e194ee293c70787290c3a13820c6ca551c1e1cac37487290d721c8c35286ef031a23d452382092046146a2c4ce0f0e4616f40c987ef1ed22982236cb11174608fc5c34179822616240794113808a044c3f681788227044c02241b98372119e10482039e3a294a0dcce0f0e42364c394861d0b7a2454489876b0ed23afc7fd90250ab21a120c9c6ef032505e60bc831110f105e670787230dde0c4476f88251a160dec236411380161dda034c5c3143101164d4817901e6094c70787230e521bbc10d861d0c2618f44d18f311e3a01140dc84670226274c2ac8f7f00d240b2089ce0f0e461bbc7988371043613fc394861d2066044c7ef89c48373383c39186ef1e3a1c846c987290c3a086c2de863911be1e4c4e9820309ce409445885591d7e3fec0dc90ad0b0118f607981790c2616261598f9b062a162419946139c1e1c846c987290c3a1c8c10d86ef0b7a094c4d18f1d0ca6184c46f879313a6080c81288b11ff6139c31e46138dde268c79884ff0c25194e70786438bae1ca231ec4e9054a190a31ccfe50c71175e15985d68c73201c4ee461384362214089c5590225175e2c486748a573f944d1450d85fe2ed2270cfe514e905e6005899e81e703cc774417786f6412c0bb40f387c603cc28684e1061e255441c830f1c1e1cac37487290d721c8c35286ef0a5606340bc88c68a5720e41878e0f0e461bbc104851b06ee05e44a944e18a1a03cc70787230dde0f8c270852b0a26237a295c8391c1e1cac37487290d721c8c35286ef0a5606340bc88dc8a57383c39186ef0a273c7c4d144e19c1e1cac37487290d721c8c35286ef1282063449f883902f3131c0bc418d97060632207c941100e250a1f1c00b12b6002c3a040f38a6e03cc77443b5861e26a2079c00b0c7e16f4079830f1f9e268a079c9550016144c31f8e0f0e461a940798838831b12dc42f844106ee40cc272840f076a0f8a079c4e11b9204ac3a381d7012a03cc0ce81c102e2131c0c684588a27002c28688e70a26408440389d48a2725b440389728a1b002c31f850d061e266418785bd101e266a286c5bd12ae203c4aa419386f6064a236c5970a550fbe2f4830f1db50db61bd851a869312dc42f4207840e022e04584b30f520c3c46442078a363b6438287131c1e1c8c18786c508da25ba045c2070412022a14bc235052e0d3a189cb8b172e08ec58a42f7984a0db20c5c18b02da1f42128cbb50bf908de35b85e883fb268c104892a837b416c76a413f89aa115c175400ba0b6002a084c1290a19034e55b8dad1571002e0058ed481070bfc720400ba0b634cc0418109027e0bfc3fc84c7071a16dc11b8523025a049c2d785a70a16002c069814b07dd042609f81fd064a020c1288349068a042438b829d05ee06f42f387290c3a221470985830ca604bc7fa42f78a420bdc2d685091ce2184a005c5ad0015094609f82ff1072144c13641fd8106175c699813f03fa09441ed82ff153a377420c41fd827e3cbc699813f01060bfc0fe8251053a0c4c38b85e70e5218747098885025e160c8158ff48a5f157c45e431385fe2a740a28ddd1fd6422411882cd0a46032c13f42519f5604fa0fec52120fa03b431c41bd8e2e221457b8e1307aa12ac31e4083a0b606f40fe8082837b0c4c252813f0eb60944270852f0256075c0de819c82f30bfc09581d70e8e03cc0bc425184a2020e04183128eb74164189474789c23f52189d05b06251c4670a89a288933e3c2244313862620e40fec2b10556149464b81fd04e11bfe0bc816f028a1332189cd330625144e70d85212106348c31c43138626204c37f431384a21c4409f85130b1e0c4a35bc7290c3a1adc30046ff8e2217943a3903e84a309b4292908304a10c4e44286ff062602cc2228dd685ef0bdc2904747827e1c4483e90610b5e14820b9c14502e51c4617f813e8d6f1adc187860712be20444aa46b79346266440889a08757176457e413fa0b604fa0d3c9a3154e1ca477489a10dbe07da09fc7471daa069c3f687790e8e3b5409f81a7a0ce2bec64b8524827f069c1d5813e834f12cc1d5874711ae41f476a883f20ce18841598d330466069a1d5c3ab1daa1d1c57d8525192e419c35b43ab8e8e3b541d5852115f614947f985a7192e419c20b860c87571d1c76a84b30e21069e1d581a702d6418a388c5c30bce0c4439486df1a662bec2928c9720ce0c3c42187110c0e07dc4234747910a1d1c3f6875b0fa7)) (q (ReplayFast.packedGroup 6 0x24478a83650eb2066c2d78add0ee90e9e02580290b9d08de2df8236805300a41f3874c8747157c2ac892a805313040a08461093a00a42d38758872f03141478c8a86cf0d9c21c8da31b522e221cac2f31b4e079a1c9c10117c10dfe2028398813f3c2c04f436f9c5639b21aac6230ecd0d0e5a385fc815b02b41d141e383c61fd43d942278a321b4c113433d9f163eba19cc871023a285a199ce5b0b1d0bee27282fb168506ce2df81b31e8102260448e58865f10246234327842e2e2c18ac79f062a1e747eb8946862b249c3ce897485bb21143b740bb8bc2141c1c283930a3e0e5451282dd01750c0e35f82cd8426084401741bd837a07c62db8ecb1d1e20e2087c1f1021d0a6e1b784030876183a0ddc40703760d6c363423984f208e463240b5816a236c4d9820512d1014e02c80530fe10a4e0bd858684fb09f41a1833d199909f665f833f1a4d09a61bd8b1884a30ec41e1420789fa14c206acdc919ce325a061c0d501860afa0e8c0d91c71005e00b8688838303f415f41b7965e1ccc6e141ab80ba018c606417781221e6c40d407d87220e0c03e827e828f069c3f8407d828e05dc03e8230834f142c108852281eb03d42a741778bc605da0d2c5b71f160e2c4858b1b070a3a042d685a7057a2cec20e419f89ca13d47668f7c833b157c57641818526107a0bec9a30412268c10588ce82ef0b34846415f86f2272a0a6c9a70622221a099c9a7061e258a079c44d0b961672060c14519660c946ee8a9d0cba429440a40b58a2220a2055c0ef167a14e2052c0d501ae15ea02bc39f00ae02aa045c757134101060098098806705ac0b2870a802701ac409806b0266022c00984e31dce3c4c06082b1019e00cc79f8299029900ce27185fd0a221c2c08c80f300662ed41a280b4802701ac0eb808b00d604cc0be835502ee004c79f8417014a09f41d3401380d604cc0458177064e0ca4288821702fa17941aa84e30bfa057c19d818707b607042f687230dde01041aa8165002501065ea816d099a0f340c083710a362de45ab8b47162a01043bd4181879a10520afc35509c6061c0ce82691d1a403408c801301e6200c110401386aa058419d815f002505f60bb806b0266138c128417780d604cc04584e3029b3b9c306408b80d6075c045409f88f20dfa045c06b0266022c05684e3033e027c70482510f6503ce1cb85950c2d027e0358133011602b412984050676061c01984a507b603cc6618c471a6a06ac0708635013d03ce271870b029a367c773849c816b1ecc0f181ef190500ce056870b04a60cec0c380b51a96330c69a8c4702c606ac6028033182502d60b0816519b6357c6298c2f035616ca045c17701e61c44300808b062a392c774408b81e6180438885e502fa022c3918e0f07de02d2045c6ef01163c720bec4ff0bda2fac0db855911a903ce07983150b0e15541998ee882bf0d540b2846c81e703cc0358351034a0cec0c38ecb00f207440c083db029a05840af8b6316aa2dd4588817d0cb62cda079c0f30efe069c1c4829b0671069e712830281e7081c51185e70e461bbc07981a70a6d03ce78e89a3061e03ca0d3c5110f2a08240d3401396aa2c445c3801316e909461a28250840f288c772820682ef075c035413380d6204c022820102662d6428884370b86366c77584ff06f62982099c045040225245298133081e17b4391804504021bbc76c87290c3a1b340bb84670756297a099c045040201ac22c84a508fa0cbc099806b1b36372408541338b2217a439186c502664262197c47d08b22d640228201065e13fc2c4843c865f3d4c197447d808a080476d87de88b3011410085ed0e461bbc78e851b08fa294c1b8806b0a220ddc7ef845888fb011410085110bda1c8c5f585910dde3c743b94479805a3d9a239cf1d1345119e28887c488c71cac37487290c3a1c8c3528e85039910565bc8bbf162a10545ab443d88ce2b0a207ce8f0a220f2e10b804480d701ac76a43a1862220ca0bcc179135101ae709806b07420c442e184ff1c8e2092035c8391c260f2c1d085c30bd226a439485d7110a01ac2aa85571e6e26821f1c31110e50f2e70988391c1e1ca423c88851c1e384c3218838874321044c1432f9b362fac2e1858c85eb0dec2394295808a3b52135c5b9199506860d0861883130c9417a40c993ca18da022c04509c200741f180c9065e0d146a68121998613c46a340c987c60114090829509c21e3c064856f03110326005804509c217941f1812101920c9c26e8577087610f48208b3f08c6075c1aa826b08fa0fc408483a082430f8c2708121068a2ed47654121808a3cdc09041899ec60a62090c04509c203241f1871b165e1a040908457031217a4394861d0ec106263d8876302da2fa2090c0450e360f8c59780c90016138414a878f09ba062414c86090b52133c1fc8fa508020f2c47a839702422fb447843cb8f621d8c135c16d171a0fb440f4189818e076405181bf06aa09ac691816502c204a401683cb074206221f1c0450fe6002c27080c91f36103c2aa829d0f72204c2dd83e28c7315dc3dc843b0b524102207c60f00890f8e57b87c4852b002c2708813081e18fa064c04509c2007402284e101920acc3968f631f360ca414a8e8a81930114270863d0aaa15941f186390d021bf429b85e901921ca44d189a10dbe) (q (ReplayFast.packedGroup 6 0x4866a681690241052e2778cc2825b1acc32881e71a96055c1c98c94800717440968003027605347cd82ab06c904ee77384d907b617742cf8ddf1dce13742dd8003027613642ec81418bd61c8c394861d043605044d18ef1168a01f44cc86a9134105062f587290c3a1d844208e110ee23b1a09dc5dd002629dc82d8884825b167c09340038b3e000c74881278bfa137441c40038bba000c2ec87750696076c0e981948007167c2d48351069e03f4093812d055e17f426d829b0c1e135c2b58002825b049c2ec85dd052e341c1a8834f1d3a0a740e385d10bba16ec26d84d909ba04b409d87a30bd61c8c39486cd0c3a22145b3812f14163b5c504413b943a283c51382f9142e110c76b84a703d104b614e84dd0bb204b410f8ec70bb217741fe412d89ba136426d85d111ea1d7c0a685ed0e521874089812f11bd049e2ec85dd052e0d442cf81270bfa1fb426d85d120fe0b6c0a9814f1a960fbc67a875e824f17742e88a05002627f207ac9bd001503063c68309018103562d782cb0275030606080f501aa170c3d240d5818203542f440f581ea3cbc3de40f58182035470787e681df0f0c2f640d581de1c8c06a87cc81df416c7d140d584363a243eb40c18fc21e342da8ecb0e9d02c61848a2c815702ac1878e0f0e461bbc28988d881570ed40bf8013061e32cc2aa89a309fe02ac2f68beb0e46086c80e40ab894a0f0c050c2ff0181027e190832280d71fe46e4806a809f12ec04f87f91b92013c04c409f9b920532027c5db01561fe422a85b91cd207ec027827104de07cc050812d024e027c16780b105ce1dd2050ce4d0b72176c25e880d00b20f0428e826b021e033c0b8404f897a39a405082b1009e035440640a19cd2188404684bd0bb61fe422a85b901ea153c13680a103e6128c0588141024e05c2058c5b9005e0b3c15e900080d7225403584828157177c6e484b91cae02ac14a80b11fc20532058cdc91da902ae1c68455071e16e46d585d51b921fe41c6814d008206e203fc28516ad012e29a8fda804f009c0778b3d0156163c13186be804f009c181872d064a3c5c29085af1fd5009e549804b004e161c2b2817b090e0d8a025c07f064a012a03fc07f00971efc025407f809603340658cb30fe615dc3968f170295012e0ff852500960c940ff807f034e1afa03fc0b100960c94196832b028a130480580db00fe05c40ea8ed4816301540588fc08097012c283861080970924025805507060bfc848438384261afa181d0551da9092612483b708be0a062608814849316dc5598281005e07b45f241ff8bba16dc1c1839105020c0c0ff851d049107fe0ff838b082a107220fc39107060a042db83bf0a0e08ac19a441587220e0c1408feb060716dc20a8ab307060c940ff8303071610760059046882b14740a5440f83da2b62204c66f0b2e0bd21fed03b1341089e104837b05aa1a4434986dd044d04c616285cd0d2e1b247e382e10a62112c0988a9687df11e437083f687d7087c23b43d9931a0474434427b84f618321e1c3db094a0f0c22b8be8878712bc5a241a5861228c2078ccad0349038e62080f101c62f6a1c2c38508f10a8e151812e85bf170c16f40e581ca3b42115c50f0455062e26d90968153062c05443bb8956187a1d8c3cd0c8d04fe2dc813e80e708f403943ab8612209a1cec2ff1a9508e6240839c83f300dc0fc823884af095c33d43a787063caa09dc6150a3d0416496813b020905ce260817287470c140e285f2852f31dc14b438993da160a06fc0df1d9e2eca1b2c7f30c72183a1abcea900150ce60fa8de504d90cce8368520814b02942c342f986722642178c0cb019a15ea173c5b716250b763ca88d71182082c474420591aa24a44bb820513d5098618a8b7a8397072c05a40ad89c602b212aca11088628a211bc83b134506ae02c839d098a1b8209dc3a3125901f62a889de80530514014807d0bc60b2c17c407d8126350c0468c47195a351c20487c28053052c0148485079a07b403e8527077e1eb416b81ab046e023c048808d0126311c6098d171a86350465880df0eda10bc35a86b31b4a04ec64a82f11a6a06c60d882e6846f16dc03e8507029607b43d6802915660efc2d8407d82962fbc1fe80cb03da01f428f814b17de37842d78ea68297052c0148d33046e38dc1dd909c846f14842d68fc1046e00a40a58d330a42142c0768cf5137e2bec3ba82ee846f242c00585f111ed066e1758f428297242c00585f1026617c4485800b029600a484185250a420dc41c8827f0a0e2a04276819b046e20043a54237812a091c1328763126224d448b8d570e0e1b0c22184128337420c3f8414b81220234138808d01223bfc12a8786805300a4292852107ce0e441f58c010296050415e414b805214941f5852107ce3004485800b0be2024404682710f0e055483c40299e12066c0a58029008e098402582bd06c2147c1f383eb046e2bec2c782dd06660bbc05283890936053c1a8433382aa126a16ec2ff06ad08de0a5823701f6163a11bc14b0052012c15e83610666066e2c3814b808e098402584c1074e0f9c0a580911e2a0d940cd8775102a05141ec414b874e0e0c1c58029008e09842f882cd098201fc1f3814b046e19620a5c90f0756052c35e82dc8757053c24d414b8296126a1d3c04704c20e9c0258047004a) (ReplayFast.packedGroup 6 0xa3456e82ff1c6616dc10b814505ae168c7e18165172e2c545a38b8b165a2d5c080800c804b008c0128065051608c400c802d098216dc2dc801f073e2efc58a829307a62f12012c28b0b3e168c20c80fb003200940408235057205146ee8593013d0196145802300ca08d2059cb4b050a2cd2032c0bb0b4a1bcc7318ea6803f26ec3678065003e26ea032ca49018e010405087230dde1444032845b1562072478e401f803e031c524804101421c8c3778a451e6216f410d80b3058e204c090401f818e292452284ff0b7a007a063ca45137629240598a4320aa28ac0018e8f148e292c70787290c3a061473a4009814e02fc0044067818e416c05c80031ec212cc03340f98f7603d67b088070161019e7b087bb00ce2ca41b88819016302c44cc40eb82da0122063c0031da902e600186be814f000c04c40a39efe26ea039cebb098e08e4117404b8532182a001c0031e5e004c025859f1d9606e2025c0730096029c79780130006183430485550372137405c84d3014502e62aa8911087639cc2b587550786179c30987288147137400980030532076405181bf023227f452785c3058a17a439187290d1e187416a877d0402419c53b40a789b617f478d85a30b3e062c268860d0c120a6415880a703c63d1a039cf2f0026000c4cf404b80063cbc00ac0130c7d000e0018e8f0029000e03980ed0016000c02580b90bb224442b88f2b1a6e1eaa05cce9d009602e2039c04b064a007402188391d1e01ca025c0030b6e3cbc260871b1cbe0ca402580c709b6415410a85070385012e2ed8c031e0e012c481836b07e5031e2ed85b705ee1092001c5b700063cbc38d82770a6a031c0058799021e0fca063d05503c102e62db83c31d9603ac26d8073064a1a040a0888480e704ec21f400381d60f6c07890830b6e377c005800304260e7476580eb017237ec6888073068a352a039c253067634c4137854f0c42031c61783b1047a01cc23285270e6102e609d860c800702e4691800281e316dc09340ed8b6e377a075c4d91d39014e0758ee300a63fdc1828015020d03ae02986be8183416c05f40538d9e02fa017c50921060b3401780530a4902fe7478ed4808f0284332402787c6264a00ac6bf1fe62bec20b80150006183200ac77f15f60bba004c00906021afa004c54900121afc7f98387002a2bec06d40158182005405f8f170102011c29040098266030401380f1001633c400440c182063ce407640478b5e06240a54043a0b60304023804301421c8c366872b10ea3bc44dd8b4519761b6c7978b608183416c41c850706ae13541088258808f011c00280bb85fe1afa023c0a10e46141c36690a90a3e0dc41e180470f9636b43e340478786141c28f8371074e0354854804701421c8c00285b70d9a0bac22582ff08de28ba023c3090087141c021908b066604fa021c04700863e2c2f284cd095a0e72023c5e500863e2c26684ad1a96010c7c585e5099a141c2f08521066602ec1c290550422289406082e9008e0b8c0b8873d03ba02da021c0431e7203aa077c99911b20a8c4ca40eb934a010c2f0899901f20282072c7af1fca2732021c0a10c2e1c8c36680e5008606f44d240438e561ba43908d930e52187439186cd008614ac4e640439c163d6c2728db5067e272c02181911dad03964f38af1194a2782050c0ef0ff217b405084b31ec103561098f590015032620f8f2a814317b425285e90b7e383c2f280a1155a122c38940c18b6e112205ec0c10399025e060835880230304008408f81820b02031c0c10c8900e606080bc801f030431d400983121afa002cd330a0e001484380471a8208ac004803907e100167c58fa51a86351c1e68511000a0f941f48d3b18260d6c20380eb0cd1001600280091f163e946a18d470bc2141c2db853b167217dc0078361011a0cbc3fe400f9e56149c1f38c13079a002429d8d0705ae351c075800f19de0e346a585f7077e0ef428380630ab61d7c1268cfd1a2e03241148c471bea0d52031cd4b0bee018c67e875e80c7178415d8eff091203540c485788013001428385e10a821a0c2c5822d07723e2c7d28f2b07ca0f9c28385410b6e17dc1fb839102ee066c13f811102e9001600282c9029d0016002850701ea08ac8438d41001200e60238c131a8e00e46a1843b067900e6075842900c60f34293876d06ba1ac435a86b30d7618c46d28039059616ac176808f1a2e34d40d88cb080731cf401c827f011a311c1fd8087012e039201cc2d701fe044408a8c951bf232c2002c029029e15547c583bd077214ec6838d4707860f3428882d71a960f941f48d3b1826100c01c80eb1a8606ec1ad84070bda0e0439486ab0d4e1874380862d000a160a0a7c5070d060f0c6a583e50a3d052e83b8490825b0dec10482270b32166c28c8f8705e90486486837702bd041e79385f31d1e16a42d385210a3e0ccc6cb839b09b6133c1ff8e3681f31ca430e8afc809301246a380f9198613c46a640498182374462380810c8233240248cef1a7631a46a681211a8210cc09686330cc6052c6a5815702d232545cc8cc3020e040424780e1062e37bc0e7868b1a4a094c19d82750571052e1ca84ef192a053c66141219a9a02040248cc91ba2048469d8c691a96311c0a5814f192a0bcc32786bb06ce350c205835b08620fea0a5c14b1a95)))) (q (q (ReplayFast.packedGroup 6 0x85c025401b962a006c01f80570b6e085c29385b90a7e15545e88bc501222e2c033823f006e081409185328037015c2db853b162a2f445ec805d0afe23d411f8bb517162014026840f1bda006c5df8b2d1772016c5ab403f962a00fc5e2405b881a06d404b403f80ae149c0068bd10ffe007c1f8804d04e62e2c09e8037007e2f2c357871880af00345d2404d80b2039a01fc23f00b5008e5c5800d174a16dc2da8273165a1afc18a83cb080a027200dc00d0b6e07b417481f5002f128c10b400d8046003401f801b0c4e013400b401b809a008c00685a10b3e015c5128b150036128202bc03f009a008c0068eef002f2f1458a8dd11c9a005a01fc04d0046007c006803f162a03ec6688081177e006c1e38bc507a234245ea403f809a008c2d0859f0a8214fc58a80fb0102006c01f404d801a008c02b8da30bf601940268b3280cb0034011806d003e16dc2da85b9073213341ef4057978a008c00f83d717a10136681841a80972e7412d8b8a802f007c2fd85b70b722f4458a83cf177e0e6400b8353009a0602011c347004500f6336824080470f3403c8065004603ec07e80f707ea023c64482d7007a094c025403d8b6e16d410b8315007a2c1c5b2816502b202ca025c5fb162a2de45968bb50e1205940c783428047015c03280790b3e024401182ab00fa012c29f82a90af101f603280910556143403c85fb0b4601f411a853f0876133a03ec0650122008c03c85a10b3e151404680cf1e01015e03280570b42167c2da809100460afc0e8828d051e0e5c305808480cb0f3400685fb00fa0b5c5da806502da05ac0b28159162a2de403f834280fb01e4006807d06e20fc468483ec80fb026c2dc85b700821d1403e8a68813716e42db804114b901e6006807907862ed45ea816b1e0101e62da8079004604ca03cc0790b3e0ef473f808c80f301e404780910556026c2bc8bd90b6a02965478a8b0ab22a1a04dc59f0551012e2cf847f00960232047c2b1012101e62da904680cb0f0c5ea403d8b6e16d410b8260801b00345da834b1e010036047803d00f2008c0e88cc700ae00342d1828d05fa0ecc106876500c9023e00687f3007a16d41838ba70132043203cc0570b6a0c1c2db85b9042e2dec18a80b505ba019c19b820506322e9a01ec03d00af1234061403d8b4a00f4146828b17c900f616b800d090a16dc2d18079004641bc71982171b820ae483b82fd01ba05143c5801f00ae2bfc5838b0516062c3c01e81cb03521104687809a80af01e40118dc120ee41bc17e85a3001a05143c58057003e38cc16b85fb011e2dcc1f08b7502ca068441a408f8b4600343c5801f0b6e085c71984850b72023c5c28b1d16960f841ee8971170e2dfc3278165073218c459a8093880a2f9a047c5a3001a1e2c00f907720de16dc2cf85b50b720c540e584b70ae60ab40948165179a127c1ee871f1779015e00f85b7042e16e45b58baf161a2dec1ee83d703962ea45d5857307320d7c02b407983820b5c0068485057e0ecc33b80dd012601e400f8b7917a21ffc5da853b05ca0ba45ec8bb916ae10b4143808e80f3168c03c40938b46019403cc3bf050101962db86bf04a616e400f8bd1165a2c541ee8805177e0c4c1bf8568801b019403c8bb5068a00342cf860d011902462db85b5064d01960068065090a167c0e88c8905ae05145ab809104f62de40d481391b4a18a4592828f0cee0ecc0128b15165a0f343b34091801a01e4046c5b50a8e021627b8bd880f316e4033800d0b6e151c5ec83d500f238c45c58085011a010405087230dde086c584809113460824082409189fa091c2fd85630aae154c79889f1158a0fe41b8820b084209944bf408d811a158c2ab8aee810b16e4033854717b216dc04280a515c902167188b8b048e16e4033854717b20f5414e85fb0082028439186ef043607f4798896b1d060dc404983f90512108203cc00d0b72019c2a38bd907aa019414e85b7173a01e404889a315ca2bcc18785bd1c1e25e4391819306222aec45a808508562062048c5b900ce16dc04880a58e062b9a048c5b900ce0f5402080a10e461ca4377861d12d6024c052809107122692052c54b0082028439186ef0a2a0804798837104361fac4bd830f1341024e55f8ffb157902462b683110a7901e62dc80670b6e01e42b1855715de27c402080a10e461bbc7d688f480f316fc5ce85b900ce16dc4d1808d008213f405087230dde064c18880790126024479f8ac10abe2b0a049c04113460c3c16b8b9d05162e5c723824a8123036c04880f7165901e62dc806713460c4403c852f1175024614180db01ba1c7476c408d833a2baa032c0910126032c0668b9d179615dc5ec854d0fb100362db85b900460034048808d1e1602ec5c58b9d165a019c12e82f10f0a1e243c1856317b100360068065014a031c71a82fc818f38fc11040a5801a055c032800d01f61262032c00d01f6008c6f982ef014900965e88b15018e007a006c025004616dc2da85b9001a019419d82af056e0d1c177821701fe007c58a8313171600dc18a820500262ed448d88e31dea12d45bc83110e6a1a1a07fc06509820d1c2cf85a3129a050c13140c78ffe1cbc1ee8bbe8177008c2db85b51e161e445c54065801a009401185b70b6a085c1838d3f1a0e2dec11d84be801b008c2d2802517ca) (q (ReplayFast.packedGroup 6 0x2942014c0470e5218744d289a30052009c4e8403f8e5218743be84630abe2072013c52d0ee209540d740138a5a1dc40134005802614b441e4001800600140bc80410006001c01c833b05ae0284394861d0e42364c021800500020c4405087211b261ca430e88851c261ebc29685590ea22d1476380c9014500064d289a31de205e432584b30b7a139c2968fe31cea15644dc8fe51ff62684274844701460a7c0008f8b10a1001601c82ff000900a63be8fe52029001600283c3000e12dc014801e800b060c01c80030086001c020803f000a013c0c28d46809f4154003403f807e046402786011dd219642968fff12bd013e26e8f1b01421c8c10d90550016084410982cd016e013c5428a8d0bea29fa027c0a10a8e137439586e90e5218740278a59198204bc0e3829d099e06fc1a68401013d013e6a7855f12f901165318a6707aa16043be87f70a5a294201fc54701421ca430e905503ae00fc5318a6707aa16046628724807f002c10080a10e521874391821b0d9a3d9401f89a51346268429686a914b1010e00381f10073001c82d8039017e1afa01cc003000e1f0476a905501320284394861d0072268c51e8fe5016100e682a809901421ca430e8309145a28f47f28e208027155c150400989b23a74003c03b002606e2000ce0f0e52385c0098311063a1a7434f866b0072018402e8001000e083c1214003814e0284394861d00ce000c0228009106e010c18480ef0f8100260228067210a0022021c0670172013c00180a7008a010c41b87c1014e0284394861d000628dc51a88111459011600180130f75010646c803b0225005e00b80148027010405087230dde01dc00980450529004e4098012808b08043034013808201dc28880a10e461bbc3668013008a01ec204864d06da0b4c035899c80f7011403b80b0808b004c05087230d9a1bbc022840906f619bc1b6859105a608da022c077008a01dc05087230dde08041014013802601dc526401381421ca430e801314c6019c5338fe514c1004e03b80f500ee011403d80130566020c778407b840201dc050872321320dec377820280ef01fc00f807700820284391807d010a02045368dc900f629841bc909881030204441808580ee0c4402080a10e46086c27f80130dde3c741008f3106e21fac03f801f1e6601f443d87f910f901f602080a10e461b3403f801f1b5e01dc377808502320ea4530807b00fa08ba042c04101421c8c366807f003e36bc2e0807704361bbc00986c500f60b1c3f68ede81030c4403b407f810201fc04080870096010405087230dde021203fc07f010f012c02080a10e52004c2eb8e1281030104025807701421c8c3778081010e3de4709408780962e0403380770082028439186ef002614444188f1d0f920e82042cf1d1125020602580770082028439186ef11ea082478e8b4c80ff012c1d5807680fb0dc484c407b841223ca03bc04101421ca400989a300ee175c03b89a3002626943e48003135101de02080a10e461bbc23982010436268c00984ff1e620dc43f58ed4802701dc05586bf0026028439186ef0ff63c7203cc03b107101de35f801305fe05f4288821719dd01ce16b874906f601b616b836914b101ae2f2806b01f101a61ba801e80cb12a400f400d801a195a02dc00d04a10166006867280af003419a4055801a065a01fc4710bdd00de00685fc806b019c70780690bd100960c88f9c802b005407880c1002b01043dd8015007e007c01b804d096e000c0098f7b0026094c19d83111b9a1cac37487230d4a1a3c14a820110d2227c7cc844106923acc08c84e909ca22b401a88a50ace047c012404d801a377a01bc04b008a00dc23c812b00e500de025800d0732075c02285e5003e00dc1ef8649015213340b28497092a07cc10c80510d79012e0068d9c807f004c4cf403b801a3b2a01bcdd1003e0264024815502c2059c0b684b70676314c6538c7d19b600ec0c780e1035230140e782530cc20f2c31880928063137c00f4025980e104a011c379003d005e4858f8b071602bc459400d801a2ed40b0816d02aa17ec1a18bd516ae35dc5eb400d802e00342c7401b87b2285200bc00d174a00c4012801b002e008c58a8bd1001a226c402800d0b6e085c25181df0a4e01ec3118df5044a2e5a018c01700ae2c5411e8b96804b00342db8025042e07bc13382531cee01640188ba116162c8401b8b9e806300c401281ef1cee01642db821704a6099c00b8b15047a2e4458f8b8f006f10341ee88e48063009413381ef1cee016402a80310b6e085c1298017001a00dc0718b150bf6108c2db85b9007e2e445938bbb04f218bc1e6807701be18ac30d8c66807f2efc11186250c6239b45964037801a2e845858b21173e0dbc1114025801a2e94011cb15002e2e5c00d801706262e2c01b8527184219c46fa86310c460ebc1e687ff17a2008c1118d048037005c0068b15174a2f445cb889b04f208f447a857f17b200941e6801b105e2f2c01f8b8b03f239ac16b862b1912186c19d825f054d00fe2db821704ce094c59687e51c56021a00dc00d174a08f413c889b173a00fc0f2801b05ae0ad200dc00d174a322419d867e802f00342db85b5043a006c77c8b15174a2f4401f8017171609b411f831511a22334465857f0365005e00685b703da005a01fc5b704a6) (ReplayFast.packedGroup 6 0x45a03ac02500e902a60128a3c814f3dac00040a5804a21d2051c73f000102860e28000813f393c000409d8baa000204dc5d3000102662e88000812f00944484095804a28b2049c025112d02460128a30811f0094446408d804a26d2043c025146d02160128984810700944f94081804a265203fc025146501f60128a3880f7324c000407789960002034d0030001018e01281a480bf132400040579b8e0002024c0010092175402f845d09861272024c0250002012401380572032018c4c28a3109ca0bec22684f50aaa1b9436c90bd09260e9416c86f109f614a44db89b480c7000480c8049004e015c18c898b09ca0bec22684f50aaa1b8c37286cd0db211bc85e83a500c6019c011898f1f062632031c00106e23dd202bc025094e015c81c40498092356a02fcd4702a201246a3804302b20a4202bc04500c5012600080250bfe38146a34047804a0cc2022c5f10001010e012903d132900fe80d800080733bf4000403589860002014c0251da9009e7b080258746000200fc067217900763c08000802f008c23d40158b8a171c5354013878a00c2005c00b1836007c611400f9aea01f4615400b80ee01ec6b4400980fe3502003cf27000100166048ced047e3482001c5f90003021401280350002012c0094001800a000c08c803f0072015c00b800b0052009c02281d70e16005400e8db5033e1b8c02186cd1b5a3ea41b88f2b0001001600280030232015c01f80390016075c3858015003a001c000808106f6205c04a86bc800f015c01c803f0006046400581d70e16007400a811f0236001c00b8009000a0b44023800f0b92121402b804900be010c2af821f0efa11a438785030a0a1a6c0084049807e075c0c380570676018c03484dd0346025420986c10d861b9c38a80bc808f00fc17f817300921bfa001c00500ae15f400580170006009c0238e60800700e402b80170016021c0418001025a005405680028107002402b9055002a020c021855f0efa1c3426e845d0436133c1fc87b50005020e02f806300d211d404186d505861a52043c03900ae00fc00380170012002c0c3833b0402020482a8015003a021c021805f00c601a423a86d10d9a187437180bc810f157c3be870d09ba117435284cf07f2104437c809506e2051a00ec4430029004e01f801500a6004c0018035010e010c280855700a6004c00e800f08d20012043c5d90006005401a80530026009482d8001000a3de43778808810b204c01a407f80fe304a041c45d05cd02060008209004901fe03d8d46803f0f3c00f407d87a6007a03dc3d7003d01de1ee801e80df01bc00f407180e2007a035c445003d019e1d6801e80c712c400f40618b9a371202bc0570025017e064875c80a7015c2e88f6b00ae356402b85d10be636fc029804d07323ce46e3858502da20b202bc03f1d1e00e2027c441003d00060008a78808f0004052404580022fca021c001150100fe000904680730004099403580020532014c0011015009e0008a70804b00044d3401780022a3a00ac00114ad004e0008a8a801f0004502400b80022992004c0010fc5001e00087dc800b000447b4003950e00060048013062201040018007007200040028079001634cc0078e0f0e521c8430e8d93002a15647f287af1efe007c3ae8f8b074e009444e40158082000c00380390002001403c8013001e383c39186cd062234cc74780150eba3e2c1d38f2b07860dc400b802589ba200478d82cc802f1e5c45540158082000c00380390002001403c8013001e0c4469982110402141c06a8e8f002a41544424015803e0cec52a8e0f0e561ba439186a50d1e094c2208373069206b4272801510de22ac7cc811f06ea3fb200ac4d3100229bc1678056801f002c747833b151a0c4469982110a0e0354007875d1f163cac1e1810b06e217b439187290e421cac35286cd0c3a1a5c37480d3025e1be414e83f9002a1e3c05b904110e5005618882c50ac202f2007c5e5003e2ab42228be31b1e0a9414f87290e421cac30e86970dd204dc27a84f9035a073c333865f0d42003c18f805f05be1eda009c0410006001c01c8001000a01e40058e8f0676269400984b30bda1c8c39487210e561b3430e8d930dd200543d089930b86005c00f8db3088a3dfc5f1813709f2157415281ad00c6003c351865f039e00941dd84ea802f1d7479584f313cd00562ac8f7f003e1d747c580e48027001c03c80391d1e26940018001000a002c699821113c200d42ac8729024618744eb8f7f0f5a007a005c00b1d1e216c2f4872b0dd21ca430e89a306760c447098a850faa4154033400b87861d745544005800a002c00390551d9100160058003000200e40038041000a3a3c82a88850026384a002c015008e1ca436f80050052257a002c005150a3ffc5444005808e1ca436f8a23000a013c5014015802a1c9c00b400b8006000401c833b000e0104005820117de009c747824f008e1c8c394821b0dbe196401f8043061e26a42b18fbd03ee048c1fc89fb1806056a021ca011512087c12b403f92be011c39486df005325940fb894a804f011c39586e90e521874014804509660c4401f80270f9e010a01fca030fb60182013c7290c3a009c01f8a5280c3011c39586e90e52187436f804300c22a14033c0bd14a50186013804f83ee2a32021ca7f017a))) (q (ReplayFast.packedGroup 5 0x2dc007801f0062000c01f8047004202bc23c830901060c6c013830f000e003401286e100e604b40168c71199d0036018830900ea003c00680b680431fb4184803f010601040138075014a008405d8007005e11e40198001052100ce3f6807f0dc202541bd8d50805f41540174031816e003c01f80030082010c0198031011500ce3018021010900c600387ed007e000c0218047001e33346b084f1009100be3f68213007e3cac059835f00f60e6a00fc0b700f2007c0078029005e02b4064402f8fda007c013800f016203242218268805b010c1048752803f007c03c402b817203b4058401f80520304007803f000602e40238d330a42151c064802f0ab204946b18cf918fe0b4c0214005800a015c048400f800602a2006c02901da021c056807e800701a4014804b0fda028c0078013007e026400f800300521374084800c803f015c01f8099017a244402d401d8612020a00dc0a1014d005600a8563134500660118026802b0c2400a4017804613f403280f2802b157c2aa858700f900060198000802705b4000400f82d60002005c165000100260ac8000800f00040b5809e80070fc40014005894e0012001c00b001d00060618003006a00040018077000e004c004800102ae000a009c3c7079200ac06b8148800b3a946d64001800e000c03b8017002a006c00280010a6e06f40c38253102600dc1cc862f1816004c0cc85751889004e60581870aea05bc02a8c448003005c00d8005037a004c23c8003037a000400180190061004e00b801b000a06f40098cf4803300d41e34013846a08cc06c802d0e6e004a002cd470032341c0638b2f18ee2fbc06588f5017e001200dc04b0029005e001801500ee058c0b480168033013c06588f5157a087c50640179ba21af200ac00300be00540de88851a8e03340354015800e033401c8019031a005c00e8ef1002a018c2268ec901a206e200ac003094a006c00a899f004611d43658d930dae267400184a51fb2139400f808c803727bc4f389eb043e17340338ed70a86081a00bc003094a1f4c420898f002e263200cc0cd000e046400c818d1a0e000c04b87d30036008c0758d3b18ba33d204bc21f13420c2404b4019846a08cc06280b500323d2a066c0770005032e0358d46817f013c0124043808626a204bc027023a025a012c025017e2842007c00f1ad901b602988f8804b00940364073804a01ca064c0251c5102c601280b081170094045400183560002063c1b70001030e76280008183009441140bf804a0da205ec585000102ee0128756817300943dd40b7804a1f0205ac025084d02ce2298000815f00940ae40ab804a) (q (ReplayFast.packedGroup 4 0xc00083110fda009c011803b000a024a003c03b001e06e43f680270002001c01f801c800f000400580770012001c27e80d1043e113400685170dda0c24048809d02610036068844d089e114410f82090b9a0b1427e837d08d63e6462886c50d1a017433c86990df60904030813505c2004457a820701d219440da81eb086a0222004c00b09fa00040228009089a018a004c045002a1734162865500121ce45a1809080170004005805700c5002e00082c5002d002600a901f2051001e036800c80030104007899f001a014c4d4803f0fda3edc040801b0002260c30287390e761bbc3758af513b6008c79889a28003026c05380790002080404f8013007e001c040800904fa0ce43b14009807e027c00980010402001c35687ed013e12944d1809b00b2112c00c86f513350006000829d0b1d00063f689a30a2201e43d38f1d0dee19f4040830d013e002c0048035003e026c01e8245043a01bc038802118be11e462e8a25068201440008121193631b462581011ca5000600080288043027c00980070d59007e1858080801f06f4006c031001e02dc00f803f0006011c18480a500ea01040418021001a1444017802b17de02ac221821f1a190036007801f016e00c4001803f008e0804010830901060104057800d07d602aa006c7ed0082) (ReplayFast.packedGroup 1 0xf00020c24026803b000601ec0038ec880070004001804f062200ec04740038172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21234 : (runProg 6 (evenMask 217) (s21234,get4 s21234 0) p21234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h48 h52 h64 h76 h84 h90 h93 h104 h109 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4556,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R (R Z5427 u29 29) u93 93) u117 117),Z864,Z864⟩,⟨(R u109 Z1908 109),(R (R Z6816 u52 52) u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3231⟩,⟨⟨(R Z190 u84 84),(R (R Z4974 u29 29) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5579 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z7179,Z2187,Z2187⟩,Z3521⟩,⟨⟨(R u1 Z389 1),(R Z5118 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z5958,Z1427,Z1427⟩,⟨(R u57 Z2518 57),(R (R Z7586 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨(R u109 Z629 109),Z5312,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1735,Z6374,Z1735,Z1735⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7838 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4904 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z5494,Z928,Z928⟩,⟨(R Z1975 u118 118),(R Z6866 u111 111),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3341⟩,⟨⟨Z285,Z5007,Z285,Z285⟩,⟨Z1195,Z5623,Z1195,Z1195⟩,⟨(R Z2240 u111 111),(R (R Z7281 u52 52) u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3611⟩,⟨⟨(R Z461 u12 12),(R (R Z5161 u84 84) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1584,Z6058,Z1584,Z1584⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7688 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3858⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,(R Z6514 u104 104),Z1763,Z1763⟩,(R u121 Z2951 121),(R Z4309 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4931,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5522 u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u48 Z2041 48),(R Z6987 u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3386⟩,⟨⟨(R u71 Z319 71),(R Z5058 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1234 u84 84),(R Z5747 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2277 76),(R Z7446 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3675⟩,⟨⟨(R u76 Z523 76),(R Z5197 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1614,Z6146,Z1614,Z1614⟩,⟨(R Z2661 u116 116),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3911 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5353 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,(R Z6634 u104 104),Z1808,Z1808⟩,(R u57 Z3021 57),(R (R Z4374 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4951 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R (R Z7116 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3470⟩,⟨⟨(R u7 Z336 7),(R (R Z5078 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R Z5811 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),Z7497,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3758⟩,⟨⟨(R u76 Z586 76),(R (R Z5232 u29 29) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R Z6274 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2833,(R (R (R Z7794 u52 52) u111 111) u116 116),Z2833,Z2833⟩,(R Z4124 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5381 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z6743 u104 104),Z1836,Z1836⟩,(R u121 Z3059 121),(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4586,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z5454,Z879,Z879⟩,⟨Z1928,(R Z6839 u28 28),Z1928,Z1928⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4978 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z7212 u111 111),Z2196,Z2196⟩,Z3547⟩,⟨⟨(R u65 Z421 65),(R Z5127 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5978,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2541 121),(R Z7615 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩,⟨⟨Z653,(R Z5317 u90 90),Z653,Z653⟩,⟨Z1749,(R Z6390 u111 111),Z1749,Z1749⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z7849 u52 52) u111 111) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4909 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5507,Z943,Z943⟩,⟨(R u7 Z1984 7),(R (R Z6875 u104 104) u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3355⟩,⟨⟨Z290,(R Z5017 u117 117),Z290,Z290⟩,⟨Z1206,(R Z5668 u117 117),Z1206,Z1206⟩,⟨Z2244,(R (R (R Z7290 u52 52) u111 111) u116 116),Z2244,Z2244⟩,Z3635⟩,⟨⟨(R u76 Z477 76),(R Z5182 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1589,Z6086,Z1589,Z1589⟩,⟨Z2625,(R (R Z7716 u52 52) u116 116),Z2625,Z2625⟩,Z3862⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,(R Z6538 u28 28),Z1770,Z1770⟩,(R u121 Z2956 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4937 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u29 29),(R (R Z5530 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2053,(R (R Z7007 u52 52) u116 116),Z2053,Z2053⟩,Z3415⟩,⟨⟨(R u71 Z324 71),(R Z5063 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1251 57),Z5758,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2284 76),Z7457,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3696⟩,⟨⟨Z545,(R Z5207 u90 90),Z545,Z545⟩,⟨Z1640,Z6174,Z1640,Z1640⟩,⟨Z2665,(R (R Z7763 u28 28) u111 111),Z2665,Z2665⟩,(R Z4057 u90 90)⟩,⟨⟨(R u48 Z768 48),(R Z5362 u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1816,Z6658,Z1816,Z1816⟩,(R u57 Z3031 57),(R (R Z4386 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5553 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2138,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2138,Z2138⟩,Z3477⟩,⟨⟨(R u7 Z340 7),(R Z5096 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5856,Z1375,Z1375⟩,⟨(R u48 Z2411 48),Z7518,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3762⟩,⟨⟨(R u76 Z590 76),Z5241,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1700 65),Z6302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2858,(R (R Z7801 u52 52) u116 116),Z2858,Z2858⟩,(R Z4145 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5406 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1853,(R (R Z6762 u52 52) u116 116),Z1853,Z1853⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5463,Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6844 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5588,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R (R Z7246 u52 52) u116 116),Z2210,Z2210⟩,Z3568⟩,⟨⟨(R u65 Z428 65),(R Z5142 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6014,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2560,(R (R Z7628 u52 52) u116 116),Z2560,Z2560⟩,Z3829⟩,⟨⟨(R u30 Z664 30),(R Z5325 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1754,(R Z6430 u104 104),Z1754,Z1754⟩,(R u57 Z2939 57),(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4917 u84 84) u117 117),Z35,Z35⟩,⟨(R Z966 u84 84),(R (R Z5512 u29 29) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R (R (R Z6881 u52 52) u111 111) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3373⟩,⟨⟨Z295,Z5045,Z295,Z295⟩,⟨Z1222,(R Z5704 u117 117),Z1222,Z1222⟩,⟨(R u48 Z2253 48),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3644⟩,⟨⟨Z493,(R (R Z5188 u84 84) u117 117),Z493,Z493⟩,⟨(R Z1601 u93 93),Z6106,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2637 u52 52),(R (R Z7728 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩,⟨⟨(R u7 Z719 7),(R Z5343 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z6554 u28 28),Z1788,Z1788⟩,(R u121 Z2963 121),Z4350⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4941 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5537 u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R Z7031 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3425⟩,⟨⟨(R u71 Z328 71),(R Z5070 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1294 30),Z5780,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7471 u111 111),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3712⟩,⟨⟨(R u76 Z578 76),(R (R Z5222 u29 29) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6202,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7774 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R u76 Z785 76),(R Z5368 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1820,(R (R (R Z6682 u52 52) u104 104) u116 116),Z1820,Z1820⟩,(R u121 Z3045 121),(R (R Z4402 u29 29) u93 93)⟩⟩,⟨⟨⟨Z160,Z4964,Z160,Z160⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5557 u29 29) u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7154,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5864 u117 117),Z1384,Z1384⟩,⟨(R u48 Z2463 48),(R Z7549 u111 111),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3778⟩,⟨⟨(R u76 Z594 76),Z5274,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨Z2869,(R (R Z7821 u52 52) u116 116),Z2869,Z2869⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5416 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6791 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z3118 u116 116) u128 128),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5472,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,Z6859,Z1968,Z1968⟩,Z3324⟩,⟨⟨Z268,Z4992,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5611,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u111 111),(R (R Z7263 u52 52) u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3574⟩,⟨⟨Z440,(R Z5148 u84 84),Z440,Z440⟩,⟨Z1560,Z6034,Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7671 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z696,(R (R (R Z5329 u29 29) u90 90) u93 93),Z696,Z696⟩,⟨Z1759,(R Z6454 u28 28),Z1759,Z1759⟩,(R u57 Z2946 57),(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4923 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R (R Z5518 u29 29) u93 93),Z971,Z971⟩,⟨(R u71 Z2016 71),(R (R Z6930 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380⟩,⟨⟨(R u7 Z314 7),Z5050,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),Z5724,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2270,(R (R Z7409 u52 52) u116 116),Z2270,Z2270⟩,Z3656⟩,⟨⟨(R Z518 u12 12),(R Z5193 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1605 u93 93),Z6122,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2657,(R (R Z7743 u28 28) u104 104),Z2657,Z2657⟩,Z3882⟩,⟨⟨(R u7 Z725 7),(R Z5349 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R (R Z6594 u52 52) u116 116),Z1794,Z1794⟩,(R u126 (R u121 Z2997 121) 126),Z4366⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4947 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5541 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R (R Z7066 u52 52) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1353,Z5786,Z1353,Z1353⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7483 u111 111),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3719⟩,⟨⟨(R u76 Z582 76),(R (R Z5226 u29 29) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),Z6234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2827,(R (R Z7788 u104 104) u111 111),Z2827,Z2827⟩,Z4102⟩,⟨⟨Z798,(R Z5376 u90 90),Z798,Z798⟩,⟨Z1827,(R (R Z6710 u52 52) u116 116),Z1827,Z1827⟩,(R u121 Z3055 121),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4968 u29 29) u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5575 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R (R (R Z7165 u52 52) u104 104) u116 116),Z2177,Z2177⟩,Z3509⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,(R Z5869 u117 117),Z1391,Z1391⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z7566 u52 52) u116 116),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3784⟩,⟨⟨(R u76 Z598 76),(R Z5303 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1726,(R (R Z6342 u52 52) u116 116),Z1726,Z1726⟩,⟨(R Z2875 u117 117),(R (R Z7828 u52 52) u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4180 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5421 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z6808 u28 28),Z1871,Z1871⟩,(R (R Z3123 u116 116) u128 128),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,(R (R Z5428 u29 29) u93 93),Z868,Z868⟩,⟨(R Z1920 u117 117),(R Z6829 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z194,(R (R (R Z4975 u29 29) u93 93) u117 117),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z5580 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,(R Z7185 u111 111),Z2188,Z2188⟩,Z3524⟩,⟨⟨(R u1 Z392 1),(R Z5121 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),Z5962,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2521 57),(R Z7593 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3805⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1741,Z6378,Z1741,Z1741⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7844 u52 52) u104 104) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4905 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z5502,Z938,Z938⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6867 u52 52) u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3351⟩,⟨⟨Z287,(R Z5008 u117 117),Z287,Z287⟩,⟨Z1200,(R Z5648 u117 117),Z1200,Z1200⟩,⟨(R Z2241 u111 111),(R (R (R Z7285 u52 52) u104 104) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3613⟩,⟨⟨(R Z462 u12 12),(R Z5163 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1585,(R Z6062 u28 28),Z1585,Z1585⟩,⟨(R Z2611 u118 118),(R Z7693 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩,⟨⟨(R Z704 u94 94),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1764,Z6518,Z1764,Z1764⟩,(R u121 Z2952 121),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4933 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5526 u29 29) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u48 Z2044 48),(R (R Z6990 u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5749 u117 117),Z1235,Z1235⟩,⟨(R u76 Z2278 76),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3677⟩,⟨⟨(R u76 Z526 76),(R Z5198 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u30 Z1620 30),(R Z6150 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2662 u116 116),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3939⟩,⟨⟨(R u71 Z745 71),(R Z5354 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,Z6638,Z1813,Z1813⟩,(R u57 Z3022 57),(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4952 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z5548 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7126 u52 52) u116 116),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R (R Z5082 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z5814,Z1369,Z1369⟩,⟨(R u126 Z2394 126),(R (R Z7499 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3759⟩,⟨⟨(R u76 Z587 76),(R (R Z5233 u29 29) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),Z6278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,(R (R Z7796 u52 52) u116 116),Z2836,Z2836⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5387 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),Z6744,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z3060 121),(R (R Z4416 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4602,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,Z5455,Z882,Z882⟩,⟨Z1931,(R Z6840 u28 28),Z1931,Z1931⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4979,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5584 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z7224 u111 111),Z2198,Z2198⟩,Z3550⟩,⟨⟨(R u65 Z422 65),(R Z5128 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5986,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2542 121),(R (R Z7616 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3826⟩,⟨⟨Z654,(R Z5318 u90 90),Z654,Z654⟩,⟨Z1750,(R (R Z6394 u52 52) u116 116),Z1750,Z1750⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7851 u52 52) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4910 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R Z5509 u29 29) u93 93),Z958,Z958⟩,⟨(R u7 Z1986 7),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3357⟩,⟨⟨Z291,Z5018,Z291,Z291⟩,⟨Z1210,Z5670,Z1210,Z1210⟩,⟨Z2245,(R (R Z7292 u52 52) u116 116),Z2245,Z2245⟩,Z3639⟩,⟨⟨(R u76 Z479 76),(R (R Z5183 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1597,(R Z6090 u111 111),Z1597,Z1597⟩,⟨Z2632,(R (R Z7721 u52 52) u116 116),Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u7 Z713 7),(R Z5340 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,(R Z6542 u28 28),Z1771,Z1771⟩,(R u121 Z2957 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4938 u29 29) u90 90) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5531 u29 29) u93 93),Z1046,Z1046⟩,⟨Z2083,(R (R Z7014 u52 52) u116 116),Z2083,Z2083⟩,Z3417⟩,⟨⟨(R u71 Z325 71),(R Z5067 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5759,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2288 76),(R Z7458 u111 111),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3707⟩,⟨⟨(R u76 Z574 76),(R (R Z5208 u29 29) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1649,Z6178,Z1649,Z1649⟩,⟨Z2732,(R (R (R Z7764 u28 28) u52 52) u116 116),Z2732,Z2732⟩,(R Z4060 u90 90)⟩,⟨⟨(R u48 Z774 48),(R Z5363 u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1817,(R (R Z6666 u52 52) u116 116),Z1817,Z1817⟩,(R u57 Z3032 57),(R (R Z4388 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5554 u29 29) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R (R Z7143 u52 52) u116 116),Z2145,Z2145⟩,Z3491⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,(R Z5857 u117 117),Z1376,Z1376⟩,⟨(R Z2427 u45 45),(R (R Z7520 u52 52) u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3763⟩,⟨⟨(R u76 Z591 76),(R Z5264 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1701 65),(R Z6310 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2859,(R Z7808 u104 104),Z2859,Z2859⟩,(R Z4147 u84 84)⟩,⟨⟨Z833,(R Z5407 u90 90),Z833,Z833⟩,⟨Z1859,(R Z6783 u28 28),Z1859,Z1859⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5464,Z909,Z909⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5596,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R (R Z7254 u28 28) u111 111),Z2212,Z2212⟩,Z3569⟩,⟨⟨(R u65 Z430 65),(R (R Z5144 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6018 u111 111),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z7630 u52 52) u111 111) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z680,(R Z5326 u90 90),Z680,Z680⟩,⟨Z1755,Z6434,Z1755,Z1755⟩,(R u57 Z2940 57),(R Z4269 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4920 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R (R Z5515 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6882 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨Z296,Z5046,Z296,Z296⟩,⟨Z1223,Z5707,Z1223,Z1223⟩,⟨(R u48 Z2254 48),(R Z7367 u111 111),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3645⟩,⟨⟨(R Z514 u12 12),(R (R Z5189 u84 84) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1602 u93 93),Z6110,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2651,(R (R Z7738 u28 28) u111 111),Z2651,Z2651⟩,Z3875⟩,⟨⟨(R u7 Z720 7),(R Z5346 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R (R Z6558 u28 28) u111 111),Z1790,Z1790⟩,(R (R u121 Z2964 121) u125 125),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4942 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3427⟩,⟨⟨(R u71 Z329 71),(R Z5071 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1305 30),Z5782,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7472 u52 52) u116 116),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3713⟩,⟨⟨(R u76 Z579 76),(R (R Z5223 u29 29) u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6214 u104 104),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7780 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4074⟩,⟨⟨(R u76 Z790 76),(R Z5370 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,(R Z6690 u111 111),Z1822,Z1822⟩,(R u121 Z3046 121),(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4965,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5558 u29 29) u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7155 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5865 u117 117),Z1388,Z1388⟩,⟨(R u48 Z2472 48),(R (R (R Z7559 u52 52) u104 104) u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3780⟩,⟨⟨(R u76 Z595 76),Z5276,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1720,(R Z6330 u104 104),Z1720,Z1720⟩,⟨(R Z2872 u117 117),(R Z7823 u104 104),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5418 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u116 116),(R Z6796 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z3119 u116 116) u128 128),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4716 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5476,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6861 u52 52) u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3326⟩,⟨⟨Z269,Z5000,Z269,Z269⟩,⟨(R u71 Z1175 71),Z5612,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2237 u111 111),(R (R Z7270 u52 52) u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3575⟩,⟨⟨Z450,(R Z5151 u84 84),Z450,Z450⟩,⟨Z1572,Z6042,Z1572,Z1572⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7676 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5330 u29 29) u90 90) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1760,Z6478,Z1760,Z1760⟩,(R u57 Z2947 57),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4924,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5519 u29 29) u93 93),Z973,Z973⟩,⟨(R u71 Z2019 71),(R (R Z6944 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R u7 Z316 7),(R Z5051 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1230 u84 84),(R Z5743 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2271,(R Z7420 u111 111),Z2271,Z2271⟩,Z3663⟩,⟨⟨Z519,(R (R (R Z5194 u29 29) u90 90) u93 93),Z519,Z519⟩,⟨Z1606,(R Z6130 u28 28),Z1606,Z1606⟩,⟨Z2658,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2658,Z2658⟩,Z3883⟩,⟨⟨(R u71 Z733 71),(R Z5350 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1796,(R Z6610 u104 104),Z1796,Z1796⟩,Z3018,(R (R Z4370 u29 29) u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4948 u90 90) u117 117),Z88,Z88⟩,⟨(R u30 Z1081 30),(R (R Z5542 u29 29) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2119 121),(R (R Z7080 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨(R u71 Z333 71),(R (R Z5075 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,Z5787,Z1358,Z1358⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7484 u52 52) u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3722⟩,⟨⟨(R u76 Z583 76),(R (R Z5229 u29 29) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1666 1),Z6238,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,(R (R (R Z7789 u52 52) u104 104) u116 116),Z2828,Z2828⟩,(R Z4107 u117 117)⟩,⟨⟨(R u76 Z801 76),(R Z5377 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1829,(R Z6726 u104 104),Z1829,Z1829⟩,(R u121 Z3056 121),(R (R Z4409 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4969 u29 29) u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1137 7),(R (R Z5576 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R Z7167 u111 111),Z2183,Z2183⟩,Z3512⟩,⟨⟨(R u71 Z366 71),(R Z5115 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,(R Z5871 u117 117),Z1392,Z1392⟩,⟨Z2507,(R (R Z7576 u52 52) u116 116),Z2507,Z2507⟩,Z3786⟩,⟨⟨(R Z621 u45 45),Z5304,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1729,(R Z6362 u28 28),Z1729,Z1729⟩,⟨(R Z2877 u117 117),(R (R (R Z7830 u52 52) u111 111) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5422 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u45 45),(R Z6813 u104 104),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z3205 126),Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R (R Z5429 u29 29) u93 93),Z875,Z875⟩,⟨Z1924,Z6835,Z1924,Z1924⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4976 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R (R Z7186 u52 52) u116 116),Z2189,Z2189⟩,Z3545⟩,⟨⟨(R u1 Z398 1),(R (R Z5123 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),Z5970,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2522 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3806⟩,⟨⟨(R Z646 u93 93),(R Z5314 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,(R Z6382 u104 104),Z1744,Z1744⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R (R Z7846 u52 52) u104 104) u111 111) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5505 u117 117),Z940,Z940⟩,⟨Z1977,(R Z6869 u104 104),Z1977,Z1977⟩,Z3352⟩,⟨⟨Z288,Z5015,Z288,Z288⟩,⟨Z1201,Z5650,Z1201,Z1201⟩,⟨Z2242,(R Z7287 u111 111),Z2242,Z2242⟩,Z3620⟩,⟨⟨(R u76 Z467 76),(R (R Z5179 u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1586,Z6070,Z1586,Z1586⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3860⟩,⟨⟨Z705,(R (R (R Z5337 u29 29) u90 90) u93 93),Z705,Z705⟩,⟨Z1765,(R (R Z6526 u52 52) u116 116),Z1765,Z1765⟩,(R u121 Z2953 121),(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4935,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u48 Z2047 48),(R Z6993 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3390⟩,⟨⟨(R u71 Z321 71),(R Z5060 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5751,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2282,(R Z7452 u28 28),Z2282,Z2282⟩,Z3689⟩,⟨⟨(R u76 Z529 76),(R (R Z5204 u90 90) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1637,Z6154,Z1637,Z1637⟩,⟨(R Z2663 u116 116),(R (R Z7759 u28 28) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3967⟩,⟨⟨(R u71 Z748 71),(R Z5360 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R (R Z6646 u52 52) u116 116),Z1814,Z1814⟩,(R u57 Z3029 57),(R (R Z4382 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5549 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7130 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R (R Z5086 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5853 u117 117),Z1372,Z1372⟩,⟨(R u48 Z2407 48),(R (R Z7510 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3760⟩,⟨⟨(R u76 Z588 76),(R (R Z5234 u29 29) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),Z6294,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2856,(R Z7798 u104 104),Z2856,Z2856⟩,(R (R (R Z4134 u29 29) u84 84) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5388 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R (R Z6746 u52 52) u116 116),Z1846,Z1846⟩,Z3071,(R (R Z4418 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5461,Z887,Z887⟩,⟨Z1937,(R Z6841 u28 28),Z1937,Z1937⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4980,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5585 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R (R Z7225 u52 52) u116 116),Z2204,Z2204⟩,Z3563⟩,⟨⟨(R u65 Z424 65),(R Z5132 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5990 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2547 121),(R (R (R Z7625 u52 52) u104 104) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3827⟩,⟨⟨Z657,(R Z5321 u90 90),Z657,Z657⟩,⟨Z1752,(R Z6410 u28 28),Z1752,Z1752⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4911 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R (R Z5510 u29 29) u93 93),Z961,Z961⟩,⟨(R u7 Z1987 7),(R Z6878 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3359⟩,⟨⟨Z293,Z5023,Z293,Z293⟩,⟨Z1212,Z5671,Z1212,Z1212⟩,⟨(R u48 Z2247 48),(R (R Z7305 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3641⟩,⟨⟨(R u76 Z481 76),(R Z5184 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1598,(R (R Z6094 u52 52) u116 116),Z1598,Z1598⟩,⟨(R Z2634 u52 52),(R (R (R Z7725 u52 52) u104 104) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩,⟨⟨(R u7 Z714 7),(R Z5341 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z6546 u28 28),Z1773,Z1773⟩,(R u121 Z2961 121),Z4330⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4939 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R Z5532 u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422⟩,⟨⟨(R u71 Z326 71),(R Z5068 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u112 112),(R (R Z7459 u52 52) u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3708⟩,⟨⟨(R u76 Z575 76),Z5216,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1653 u94 94),Z6182,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2735,(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),Z2735,Z2735⟩,(R (R Z4066 u29 29) u93 93)⟩,⟨⟨(R u48 Z778 48),(R Z5364 u90 90),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1818,(R Z6674 u104 104),Z1818,Z1818⟩,(R u57 Z3033 57),(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4962 u117 117),Z141,Z141⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5555 u29 29) u93 93) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2151,(R (R Z7150 u52 52) u116 116),Z2151,Z2151⟩,Z3495⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,(R Z5859 u117 117),Z1378,Z1378⟩,⟨(R u48 Z2459 48),(R Z7522 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3775⟩,⟨⟨(R u76 Z592 76),Z5267,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1703 65),Z6314,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2860,(R (R (R Z7810 u52 52) u104 104) u116 116),Z2860,Z2860⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5409 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6786,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4696 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5467,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1955,Z6856,Z1955,Z1955⟩,Z3321⟩,⟨⟨Z247,Z4989,Z247,Z247⟩,⟨(R u71 Z1171 71),Z5599,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2217,Z2217⟩,Z3570⟩,⟨⟨(R u65 Z431 65),(R Z5145 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R (R Z6022 u52 52) u116 116),Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7641 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3831⟩,⟨⟨Z683,(R (R (R Z5327 u29 29) u90 90) u93 93),Z683,Z683⟩,⟨Z1757,(R Z6438 u111 111),Z1757,Z1757⟩,(R u57 Z2941 57),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4921 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R (R Z5516 u29 29) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z6899 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨(R u7 Z304 7),(R Z5047 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,(R Z5713 u117 117),Z1224,Z1224⟩,⟨Z2256,(R (R Z7381 u52 52) u116 116),Z2256,Z2256⟩,Z3647⟩,⟨⟨(R Z515 u12 12),(R Z5190 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1603 u93 93),Z6114,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2652,(R (R (R Z7739 u28 28) u52 52) u116 116),Z2652,Z2652⟩,Z3880⟩,⟨⟨(R u7 Z722 7),(R Z5347 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1791,Z1791⟩,(R u126 (R u121 Z2992 121) 126),Z4360⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4943 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5539 u29 29) u93 93),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R Z7050 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3428⟩,⟨⟨(R u71 Z330 71),(R Z5072 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5783 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7477 u52 52) u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3715⟩,⟨⟨(R u76 Z580 76),(R (R Z5224 u29 29) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6218,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2825,(R (R Z7785 u52 52) u116 116),Z2825,Z2825⟩,Z4082⟩,⟨⟨(R u76 Z795 76),(R Z5372 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1823,(R (R Z6694 u52 52) u116 116),Z1823,Z1823⟩,(R u121 Z3047 121),(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4966 u29 29) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1129,Z1129⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7156 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,Z5866,Z1389,Z1389⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z7561 u111 111),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3782⟩,⟨⟨(R u76 Z596 76),Z5301,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1723,Z6334,Z1723,Z1723⟩,⟨(R Z2873 u117 117),(R (R (R Z7825 u52 52) u104 104) u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5419 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6802,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z3120 u128 128),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4717 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5479,Z917,Z917⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6864 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3335⟩,⟨⟨Z270,Z5003,Z270,Z270⟩,⟨Z1182,Z5615,Z1182,Z1182⟩,⟨(R Z2238 u111 111),(R Z7275 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3609⟩,⟨⟨Z459,(R (R Z5153 u84 84) u117 117),Z459,Z459⟩,⟨(R Z1574 u29 29),Z6046,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2596,(R (R (R Z7680 u52 52) u104 104) u116 116),Z2596,Z2596⟩,Z3840⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5331 u29 29) u90 90) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1761,(R (R Z6486 u52 52) u116 116),Z1761,Z1761⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4925,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R (R Z5520 u29 29) u93 93),Z976,Z976⟩,⟨(R u71 Z2022 71),(R (R Z6957 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R Z5053 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),Z5744,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2272 76),(R (R Z7421 u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3665⟩,⟨⟨(R u76 Z520 76),(R Z5195 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u30 Z1608 30),Z6134,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2659,(R (R Z7749 u28 28) u104 104),Z2659,Z2659⟩,Z3884⟩,⟨⟨(R u71 Z736 71),(R Z5351 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,Z6614,Z1797,Z1797⟩,(R u57 Z3019 57),(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4949 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5545 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7104 u111 111),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3445⟩,⟨⟨Z334,(R (R Z5076 u84 84) u90 90),Z334,Z334⟩,⟨(R Z1363 u28 28),Z5788,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z7486 u52 52) u111 111) u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3756⟩,⟨⟨(R u76 Z584 76),(R (R Z5230 u29 29) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1672 1),Z6242,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2829,(R Z7791 u111 111),Z2829,Z2829⟩,Z4114⟩,⟨⟨(R Z808 u112 112),(R Z5379 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1831,(R Z6738 u28 28),Z1831,Z1831⟩,(R u121 Z3057 121),(R (R Z4413 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4970 u29 29) u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1139 7),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R (R Z7168 u52 52) u116 116),Z2185,Z2185⟩,Z3515⟩,⟨⟨(R u71 Z368 71),(R Z5116 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,Z5872,Z1393,Z1393⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z5306,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1732,Z6366,Z1732,Z1732⟩,⟨Z2878,(R (R Z7832 u52 52) u116 116),Z2878,Z2878⟩,(R Z4190 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5425 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u45 45),Z6814,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4582,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z877,Z5434,Z877,Z877⟩,⟨Z1925,(R (R Z6837 u52 52) u116 116),Z1925,Z1925⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4977 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R Z7200 u52 52) u116 116),Z2194,Z2194⟩,Z3546⟩,⟨⟨(R u65 Z418 65),(R Z5124 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5974,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3808⟩,⟨⟨Z652,(R Z5316 u90 90),Z652,Z652⟩,⟨Z1746,Z6386,Z1746,Z1746⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R Z7848 u52 52) u104 104) u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4908 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5506,Z941,Z941⟩,⟨(R u7 Z1981 7),(R Z6874 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353⟩,⟨⟨Z289,Z5016,Z289,Z289⟩,⟨Z1203,Z5663,Z1203,Z1203⟩,⟨(R u48 Z2243 48),(R (R Z7288 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3633⟩,⟨⟨(R u76 Z470 76),(R Z5181 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1588,(R Z6082 u104 104),Z1588,Z1588⟩,⟨Z2613,(R (R Z7703 u52 52) u116 116),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R Z6534 u28 28),Z1767,Z1767⟩,(R u121 Z2955 121),(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4936,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5529 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u48 Z2050 48),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3412⟩,⟨⟨(R u71 Z322 71),(R Z5061 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),Z5755,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2283 76),(R Z7456 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3690⟩,⟨⟨Z535,(R Z5206 u90 90),Z535,Z535⟩,⟨Z1638,(R (R Z6162 u52 52) u116 116),Z1638,Z1638⟩,⟨(R Z2664 u116 116),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4051 u84 84)⟩,⟨⟨Z758,(R Z5361 u90 90),Z758,Z758⟩,⟨Z1815,(R Z6654 u104 104),Z1815,Z1815⟩,(R u57 Z3030 57),(R (R Z4384 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5550 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2136,(R (R Z7132 u28 28) u104 104),Z2136,Z2136⟩,Z3473⟩,⟨⟨(R u7 Z339 7),(R (R Z5087 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,Z5854,Z1373,Z1373⟩,⟨(R u48 Z2409 48),(R Z7512 u28 28),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3761⟩,⟨⟨(R u76 Z589 76),Z5237,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1698 65),Z6298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2857,Z7799,Z2857,Z2857⟩,(R Z4142 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5389 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,(R Z6761 u111 111),Z1848,Z1848⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4419 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z5462,Z889,Z889⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6843 u28 28) u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4985,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5586 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R (R Z7236 u52 52) u116 116),Z2207,Z2207⟩,Z3564⟩,⟨⟨(R u65 Z427 65),(R Z5138 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6010 u104 104),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7627 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3828⟩,⟨⟨Z663,(R Z5322 u90 90),Z663,Z663⟩,⟨Z1753,Z6418,Z1753,Z1753⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4915 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5511 u29 29) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z6879 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372⟩,⟨⟨Z294,Z5026,Z294,Z294⟩,⟨Z1217,Z5678,Z1217,Z1217⟩,⟨(R u48 Z2248 48),(R (R Z7341 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3642⟩,⟨⟨(R Z491 u90 90),(R (R Z5187 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1600 u93 93),Z6102,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2635 u52 52),(R Z7727 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5342 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R Z6550 u28 28) u104 104),Z1787,Z1787⟩,(R u121 Z2962 121),Z4334⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4940 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5536 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3424⟩,⟨⟨(R u71 Z327 71),(R (R Z5069 u84 84) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5779 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z7466 u52 52) u116 116),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3710⟩,⟨⟨(R u76 Z577 76),Z5221,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6194 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5367 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1819,(R (R Z6678 u104 104) u111 111),Z1819,Z1819⟩,(R u57 Z3034 57),(R (R Z4401 u29 29) u93 93)⟩⟩,⟨⟨⟨Z157,Z4963,Z157,Z157⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5556 u29 29) u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7153 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z5861,Z1381,Z1381⟩,⟨(R u48 Z2461 48),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3776⟩,⟨⟨(R u76 Z593 76),Z5272,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1704 65),Z6318,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2868,(R (R Z7813 u52 52) u116 116),Z2868,Z2868⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5411 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1866 u104 104),(R Z6788 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3107,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4700,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5471,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R Z6858 u104 104),Z1957,Z1957⟩,Z3323⟩,⟨⟨Z267,Z4990,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5608,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2223,(R Z7262 u111 111),Z2223,Z2223⟩,Z3572⟩,⟨⟨Z436,(R Z5146 u84 84),Z436,Z436⟩,⟨Z1558,Z6030,Z1558,Z1558⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833⟩,⟨⟨Z693,(R (R (R Z5328 u29 29) u90 90) u93 93),Z693,Z693⟩,⟨Z1758,(R (R Z6442 u52 52) u116 116),Z1758,Z1758⟩,(R u57 Z2945 57),(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4922,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R (R (R Z5517 u29 29) u93 93) u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R (R Z6915 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378⟩,⟨⟨(R u7 Z305 7),Z5048,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,Z5716,Z1228,Z1228⟩,⟨(R u48 Z2259 48),(R (R Z7393 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3651⟩,⟨⟨(R Z517 u12 12),(R Z5191 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1604,Z6118,Z1604,Z1604⟩,⟨Z2655,(R Z7741 u28 28),Z2655,Z2655⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R (R Z5348 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,Z6586,Z1793,Z1793⟩,(R u126 (R u121 Z2996 121) 126),Z4365⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4946 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1078 30),(R (R Z5540 u29 29) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z7051 u52 52) u116 116),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3430⟩,⟨⟨(R u71 Z331 71),(R (R Z5073 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5785 u117 117),Z1341,Z1341⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R Z7481 u52 52) u104 104) u116 116),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3716⟩,⟨⟨(R u76 Z581 76),(R (R Z5225 u29 29) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,(R (R Z6226 u52 52) u116 116),Z1659,Z1659⟩,⟨Z2826,(R Z7787 u104 104),Z2826,Z2826⟩,Z4086⟩,⟨⟨(R u76 Z796 76),(R Z5373 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1825,(R (R (R Z6702 u52 52) u111 111) u116 116),Z1825,Z1825⟩,(R u121 Z3048 121),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z4967 u29 29) u93 93),Z164,Z164⟩,⟨(R u7 Z1132 7),(R (R Z5574 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z7163 u104 104),Z2173,Z2173⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5868,Z1390,Z1390⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R (R Z7564 u52 52) u111 111) u116 116),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3783⟩,⟨⟨(R u76 Z597 76),Z5302,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1724,(R Z6338 u111 111),Z1724,Z1724⟩,⟨(R Z2874 u117 117),(R Z7827 u111 111),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5420 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z6804 u52 52) u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z3121 u116 116),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z5480,Z926,Z926⟩,⟨(R (R Z1974 u104 104) u118 118),Z6865,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3337⟩,⟨⟨Z271,Z5006,Z271,Z271⟩,⟨Z1189,Z5619,Z1189,Z1189⟩,⟨Z2239,(R (R Z7276 u52 52) u116 116),Z2239,Z2239⟩,Z3610⟩,⟨⟨Z460,(R Z5155 u84 84),Z460,Z460⟩,⟨(R Z1577 u29 29),Z6050,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7683 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3854⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5334 u29 29) u90 90) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,Z6502,Z1762,Z1762⟩,(R u121 Z2949 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4927,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R (R Z5521 u29 29) u93 93),Z982,Z982⟩,⟨Z2036,(R (R Z6980 u52 52) u116 116),Z2036,Z2036⟩,Z3385⟩,⟨⟨(R u71 Z318 71),(R (R Z5057 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1233 u84 84),Z5746,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2276,(R (R Z7442 u52 52) u116 116),Z2276,Z2276⟩,Z3672⟩,⟨⟨(R u76 Z522 76),(R Z5196 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u30 Z1609 30),Z6138,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2660 u116 116),(R (R Z7751 u28 28) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3885⟩,⟨⟨(R u71 Z739 71),(R Z5352 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1799,(R (R Z6622 u52 52) u116 116),Z1799,Z1799⟩,(R u57 Z3020 57),(R (R Z4372 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1087 30),(R (R Z5546 u29 29) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2123 121),(R (R Z7105 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨(R u7 Z335 7),(R (R Z5077 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z5810,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R Z7491 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3757⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1689 65),(R Z6254 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2830,(R (R Z7792 u52 52) u116 116),Z2830,Z2830⟩,Z4118⟩,⟨⟨Z811,(R Z5380 u90 90),Z811,Z811⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,(R u121 Z3058 121),(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4973 u29 29) u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1141 7),(R (R Z5578 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R (R Z7172 u52 52) u116 116),Z2186,Z2186⟩,Z3519⟩,⟨⟨Z387,(R Z5117 u84 84),Z387,Z387⟩,⟨(R u76 Z1426 76),Z5954,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2512 57),Z7584,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3789⟩,⟨⟨Z626,Z5311,Z626,Z626⟩,⟨Z1734,Z6370,Z1734,Z1734⟩,⟨Z2888,(R (R (R Z7835 u52 52) u104 104) u116 116),Z2888,Z2888⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z859,(R (R Z5426 u29 29) u93 93),Z859,Z859⟩,⟨(R u109 Z1899 109),(R Z6815 u111 111),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3211,Z4554⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21234 ok21234)
