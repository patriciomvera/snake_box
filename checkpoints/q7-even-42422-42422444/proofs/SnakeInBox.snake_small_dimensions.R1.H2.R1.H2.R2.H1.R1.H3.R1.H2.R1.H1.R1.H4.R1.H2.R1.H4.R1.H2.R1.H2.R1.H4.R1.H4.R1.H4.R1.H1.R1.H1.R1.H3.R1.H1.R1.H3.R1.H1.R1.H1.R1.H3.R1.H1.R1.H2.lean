import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 999883786651680794) (lf 90117)) (node (lf 106113677893785) (lf 1080969475765698624) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311491) (lf 81373255860236) (lf 125907840311491) (lf 125907840311491)) (node (lf 199018987479114) (lf 972852292208951304) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 81000833945388945089052676) (lf 1035930175722176523) (lf 792726998274670634) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1035933474257109046) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 137999044902938) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 101164465848332) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516071190675) (lf 900818891721736216) (lf 999903577189777470) (lf 99516071190675)) (node (lf 62126769446957) (lf 900825485704495168) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573102740) (lf 138002266783818) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293449) (lf 882786897804951572) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 1117015863359963164) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 9371954915616207143002) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 6272568599774962565128) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 882787997316579350) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 918817891967762443) (lf 7231979448788838760480) (lf 1597587)) (node (lf 2886000675) (lf 136353133527116) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1130525561656688652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897103) (lf 666609717644263436) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918828892453707908) (lf 1035937872303685643) (lf 999892582073499690) (lf 918828892453707908)) (node (lf 102816082649251) (lf 1144037459110920246) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 10738270240) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 6493929535256949604372) (lf 2105595) (lf 2105595))) (node (node (lf 7822122132367603810436) (lf 1026926278357811224) (lf 1071967769371213898) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 8855473088855513284672) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549291054346862616) (lf 130854635290686) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3162391) (lf 693636812966674454) (lf 3162391) (lf 3162391))) (node (node (lf 119857237680274) (lf 125355868733484) (lf 119857237680274) (lf 119857237680274)) (node (lf 140200686117039) (lf 1144040764491153510) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479630) (lf 693629116385280008) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3547567) (lf 7453205266386399789082) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 125354794778635) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 12148056227) (lf 1080987067951743072) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 137998642053140) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144046262788341966) (lf 7010456379322219577356) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435957261) (lf 1035947767908483083) (lf 1071953475720052784) (lf 5435957261)) (node (lf 130304007577741) (lf 1026926280639512634) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 1130507971215212582) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445881521099734106302) (lf 7231817312605183361044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619768341) (lf 8855473066865280729112) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 1035937872572366920) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930377) (lf 852048) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522845) (lf 6494001593950499291158) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 1080980470345105452) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744825) (lf 16845471756) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976714764448) (lf 6494019600652427411464) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342673) (lf 7010528444612839030810) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9731907717) (lf 126455917625355) (lf 8781442903887011250214) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 864793387331960886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 137998776467478) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731837104) (lf 7969741114352389636108) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 136354877718539) (lf 111063023288394) (lf 1812111379)) (node (lf 7449468967) (lf 8855419042361449857082) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 1130522265135022122) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 765693305882492948) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349911) (lf 1144000075715231772) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 1117024662674341964) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675210) (lf 7453115184498247565320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 792716003158392854) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 119858847760438) (lf 4228112411) (lf 4228112411)) (node (lf 1614019) (lf 1130491476527284232) (lf 1614019) (lf 1614019)) (node (lf 1062975421309026468) (lf 7231979435594699227144) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539297) (lf 101165405175834) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286727) (lf 3539313) (lf 7010528447911373914144) (lf 286727)) (node (lf 123708011454621) (lf 116561655791688) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 87970325725196) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545428901930) (lf 972852293282758664) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95117487743109) (lf 1080966172666970123) (lf 7453340383171314171946) (lf 95117487743109)) (node (lf 96768164659336) (lf 981896874993221686) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104460) (lf 1130494776672829472) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2089207) (lf 7453367388276404027404) (lf 2089207) (lf 2089207))) (node (node (lf 117110136283283) (lf 1035926880543096856) (lf 8781623061066245931070) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 125358554218560) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1827033) (lf 138003608961118) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 909808495569223700) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 136349911695388) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9371981937213971415130) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 7231799291609604079624) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473723) (lf 8191264178321450680342) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 1035911484024225803) (lf 8191210140623480274976) (lf 872488965)) (node (lf 15235063971) (lf 126458065748070) (lf 15235063971) (lf 15235063971)) (node (lf 1695945) (lf 1130485979774369812) (lf 1695945) (lf 1695945)) (node (lf 69826438324303) (lf 6124994649384040972300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253963) (lf 1035940071326973963) (lf 972878686393663536) (lf 253963)) (node (lf 102266259726498) (lf 1080990361923141686) (lf 102266259726498) (lf 102266259726498)) (node (lf 6375989323) (lf 1130500274499485732) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 7453160227091591118868) (lf 2105565) (lf 2105565))) (node (node (lf 7822230220957885309060) (lf 9371810764144247308312) (lf 1071967769371410506) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 136352327614528) (lf 16174817457) (lf 16174817457)) (node (lf 14564368537) (lf 13556645962) (lf 14564368537) (lf 14564368537)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 7084387488397454164012) (lf 1286173) (lf 1286173)) (node (lf 1144019871287689390) (lf 136355549839472) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332689952801) (lf 828750301493461000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162443) (lf 738675006653104154) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 98967589584907) (lf 909828290805055524) (lf 11074183301)) (node (lf 12148121765) (lf 15302295658) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 1130491477466808342) (lf 57729796874249) (lf 57729796874249)) (node (lf 9372026984762097385646) (lf 693631315408535564) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 1144034160575987723) (lf 882809992917844030) (lf 3288604689)) (node (lf 1062946280693907596) (lf 1116998273186922554) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 1130522264866586662) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249067249) (lf 8781343814799604269076) (lf 17249067249) (lf 17249067249))) (node (node (lf 48930482233367) (lf 1117024659184680984) (lf 48930482233367) (lf 48930482233367)) (node (lf 828761849185206420) (lf 136352864485448) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 1130525566756962392) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 747680008495218710) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 8855473077860397006892) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 16845668388) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430691488) (lf 765686708812726280) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391835) (lf 7969759136447480545306) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490135177) (lf 139650057355275) (lf 7453340380972290916390) (lf 13490135177)) (node (lf 11745419427) (lf 1008908577555300406) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385788735498) (lf 1130493676758532122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663525040) (lf 7453250294686092181516) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12013707411) (lf 139646433312779) (lf 12348883024) (lf 12013707411)) (node (lf 12819243183) (lf 125356808683578) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 138001058758704) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7453277320681902964756) (lf 3260675) (lf 3260675))) (node (node (lf 88520954912905) (lf 1116994972638724124) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998273120764056) (lf 125359359688800) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 9224371956382669815962) (lf 5534689829625983565832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326251) (lf 8781442895090918227990) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 864793395116638266) (lf 6375858207) (lf 6375858207)) (node (lf 1663171) (lf 96766150443016) (lf 1663171) (lf 1663171)) (node (lf 196819964199015) (lf 855758702970912776) (lf 196819964199015) (lf 196819964199015)) (node (lf 3359083) (lf 882790194729222170) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 7453277327278972731424) (lf 286739)) (node (lf 864779649611399312) (lf 1080973873812209736) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125908377247941) (lf 1130496974353940492) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 981890277923356683) (lf 8781505956480817807402) (lf 95118293049477)) (node (lf 1400875) (lf 15302557750) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 138001058627616) (lf 130305886871693) (lf 130305886871693)) (node (lf 140754200477912) (lf 909804097522712588) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 99516071190661) (lf 837753097467379736) (lf 972885277557784644) (lf 99516071190661)) (node (lf 106114751783085) (lf 1117012567240949824) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577667223) (lf 111063425695806) (lf 16577667223) (lf 16577667223)) (node (lf 3211535) (lf 81370840432660) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 900818893063913516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 9372026973210245202010) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 8781325793804024987656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277119) (lf 999881586957221910) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 85765531074571) (lf 909815092638990368) (lf 1409392645)) (node (lf 12013887651) (lf 139652205281406) (lf 12013887651) (lf 12013887651)) (node (lf 1892547) (lf 1130496974890811412) (lf 1892547) (lf 1892547)) (node (lf 110621361574202983892762670) (lf 675616915288408076) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433745) (lf 119860995244043) (lf 909823887121399856) (lf 1433745)) (node (lf 24741897609229) (lf 16643866678) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130514568150859812) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 675621314945531924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 125358553890840) (lf 1071978764487606352) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 1144050657679884352) (lf 12550840499) (lf 12550840499)) (node (lf 16711885001) (lf 1130525565817438282) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 720658410730946582) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 837764095804915756) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 136354877751398) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 720650714149552136) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391821) (lf 6494001596149522546714) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 102266661453835) (lf 909817290051633188) (lf 188423)) (node (lf 15369412773) (lf 126455917658214) (lf 15369412773) (lf 15369412773)) (node (lf 14564270217) (lf 1130500273559961622) (lf 14564270217) (lf 14564270217)) (node (lf 62129856913457) (lf 7453205258689818394636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 1080987063388209163) (lf 104465953521726) (lf 10805715085)) (node (lf 3288719403) (lf 8043699252721969889338) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 1130500274902138922) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018081) (lf 7453205263087864905748) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945329673) (lf 900818891990171676) (lf 48929945329673) (lf 48929945329673)) (node (lf 170428463505446) (lf 1144050658216755272) (lf 170428463505446) (lf 170428463505446)) (node (lf 1558297154224209946) (lf 1130534363252768862) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 7231889371298733047830) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084556) (lf 1144008871808679980) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 869299194036617376) (lf 16845979722) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 8781442887394336833544) (lf 15504007363) (lf 15504007363)) (node (lf 3162463) (lf 7453277323980437848090) (lf 3162463) (lf 3162463)))) (node (node (node (lf 352267) (lf 112155286749195) (lf 7969903258232626429990) (lf 352267)) (node (lf 11879637157) (lf 1080966172666970166) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300482) (lf 1130500273828397082) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023603) (lf 8781415867995595816972) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 954848893110288408) (lf 130854232637544) (lf 12013756563)) (node (lf 16040452267) (lf 8855473085556978401338) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1130514568956166192) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 8781442893991406600212) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 864776897476165660) (lf 119307280490633) (lf 119307280490633)) (node (lf 172627486793754) (lf 16644866260) (lf 172627486793754) (lf 172627486793754)) (node (lf 14832853149) (lf 828743704423596040) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 972878684648833046) (lf 3522861) (lf 3522861))) (node (node (lf 53328528777241) (lf 136351925567546) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 1130511267736879112) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 7969876220142187741192) (lf 16577847527) (lf 16577847527)) (node (lf 3506539) (lf 8191264180520473935898) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 101165807829024) (lf 1204357)) (node (lf 1008911880453030032) (lf 1008918478797406284) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172896167502018) (lf 111060070252556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 7010429357724455305228) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 105560230330375) (lf 8191264189316566958122) (lf 774704907479523460)) (node (lf 90068884532267570048622602) (lf 1035947767908483126) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 1130514567882424352) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140754200232120) (lf 972854492306014220) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 117108525670533) (lf 7084387477402337886232) (lf 999906876395864132) (lf 117108525670533)) (node (lf 132504104607919) (lf 9371954901322555981888) (lf 132504104607919) (lf 132504104607919)) (node (lf 2023575) (lf 118760007204926) (lf 2023575) (lf 2023575)) (node (lf 3326223) (lf 6493947550754970746902) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 136351522848812) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1144050659827368032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 6493947543058389352456) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 8781623039076013375510) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 900805692213133323) (lf 8781650066171335786528) (lf 4630683653)) (node (lf 1315075282931302404) (lf 1144034164200161370) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933703852101) (lf 1130507970007253012) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735759) (lf 6125012663782550487052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 131955623329803) (lf 8781560002974881234992) (lf 1187857)) (node (lf 97318390292621) (lf 139654620758070) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130496976098770982) (lf 16040845519) (lf 16040845519)) (node (lf 141304358887615) (lf 6272586620770541846548) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256632915856606773254) (lf 1117015863091527704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1117012567777820744) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493337) (lf 1130534361910591562) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326235) (lf 6493992586751244533782) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397525) (lf 8855337969871575646252) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 136355548889194) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490593) (lf 7453223270889304653832) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178833) (lf 7969741122048971030554) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 14228553739) (lf 8781559996377811468324) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 139650057355370) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 1130514567211335702) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662138928) (lf 8781388846397831544844) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879587985) (lf 131956697071627) (lf 107764488405060) (lf 11879587985)) (node (lf 3154468903) (lf 136353670447162) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 1130511270018580522) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 747678907372978196) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 837755296490635292) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184565) (lf 9371927886321861476428) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733373595) (lf 5682227753418909384712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 765694407004733462) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 102266661453878) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 1130484879457419272) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 130307497435301) (lf 101164197216264) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375457) (lf 792718203792261146) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42334217707533) (lf 139646432886795) (lf 91266445082662) (lf 42334217707533)) (node (lf 11879637129) (lf 116561117970486) (lf 11879637129) (lf 11879637129)) (node (lf 119860593516738) (lf 111061009776666) (lf 119860593516738) (lf 119860593516738)) (node (lf 1859795) (lf 855785093665898508) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 810742501127585816) (lf 7969903271426765963326) (lf 10182728842672787832836)) (node (lf 8781505959783715651750) (lf 136351924961338) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990910679573217476) (lf 138000521297968) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3178761) (lf 7453340371076686266388) (lf 3178761) (lf 3178761))) (node (node (lf 119309428072601) (lf 1117004868243521564) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276699) (lf 136355549708400) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 8781316786604770230280) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 855766397941694486) (lf 3260721) (lf 3260721))) (node (node (lf 87046200935750735069642768) (lf 1008911881727639616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342723) (lf 1130522262853320712) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 7969903241739952013320) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244399) (lf 999883785980477466) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 7453223284083444187168) (lf 155653)) (node (lf 123705863938201) (lf 136352328220736) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 1130485979237498892) (lf 125908377182403) (lf 125908377182403)) (node (lf 199018987479082) (lf 999873890375827464) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 81000834017446539126980612) (lf 102261695397895) (lf 7969786166841337839658) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 105560230330422) (lf 12416589961) (lf 12416589961)) (node (lf 44535388872717) (lf 130852219371546) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 7231979437793722482700) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 116560313384984) (lf 104460584615998) (lf 117108257235091)) (node (lf 62125695672337) (lf 1117002671636152384) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967054547) (lf 1507408) (lf 14967054547) (lf 14967054547)) (node (lf 3326217) (lf 909808493958610964) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161576584) (lf 9371954881531346681884) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998013082) (lf 136354744451162) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034767) (lf 6493929528659879837704) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359035) (lf 8781532967083465801750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 116558433288203) (lf 7453340377673756033056) (lf 1597603)) (node (lf 11208532131) (lf 119860995981402) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 137998105378828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826572574799) (lf 8781316788803793485836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 139275) (lf 109958276907019) (lf 93465468338218) (lf 139275)) (node (lf 95669055742114) (lf 16644866102) (lf 95669055742114) (lf 95669055742114)) (node (lf 5436465227) (lf 137999447556128) (lf 5436465227) (lf 5436465227)) (node (lf 2056429) (lf 828744804740546580) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957885309074) (lf 864774698452910104) (lf 972888577166475338) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 1117019164310814784) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 1130534361105285182) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 8781343815899115896854) (lf 3211543) (lf 3211543))) (node (node (lf 119859250954395) (lf 94565113970732) (lf 119859250954395) (lf 119859250954395)) (node (lf 140200551866543) (lf 131956697071722) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 8781343808202534502408) (lf 1843297) (lf 1843297)) (node (lf 3391811) (lf 720660608143589402) (lf 3391811) (lf 3391811)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 7969759141945038684196) (lf 10000375941)) (node (lf 15369281699) (lf 136354475704416) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1130525562193559572) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144046262788341934) (lf 7453178237092054122508) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214731785) (lf 119853881704455) (lf 972874283515314224) (lf 2214731785)) (node (lf 130303739076749) (lf 8486367067296275890234) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 111061815083046) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445881521099733975230) (lf 7453178241490100633620) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 13745439023113) (lf 1117019161626460184) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 8855473093253559795784) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930329) (lf 16845176912) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178785) (lf 7453232285785140805654) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230797) (lf 136353670332460) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 16845553686) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005191840) (lf 7010528434717234380808) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277145) (lf 7231889373497756303386) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004101) (lf 12080463883) (lf 909828290939273254) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 918836583665713206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 130851950936086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 6494019602851450667020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 1144040757645852683) (lf 1071967774337515594) (lf 1812127763)) (node (lf 7449600047) (lf 9371927876426256826426) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 1130525563669954602) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 765693307493105684) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394327) (lf 7084387479601361141788) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711688377) (lf 1144050658485190732) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 630578719991365640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 7969786155846221561878) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 123157382692918) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1130493675550572552) (lf 13624713411) (lf 13624713411)) (node (lf 129757741613220) (lf 7453340364479616499720) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408231) (lf 7231979445490303877146) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 7453250305681208459296) (lf 548871)) (node (lf 106113677861009) (lf 1008916279774150728) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377215173) (lf 1130491476795719692) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177957) (lf 8781623031379431981064) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 1144016568389681163) (lf 855777393057972266) (lf 95118293082253)) (node (lf 101166211170440) (lf 1035940071326974006) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495237412451287052) (lf 1130496975696117792) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023655) (lf 909804095912099852) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657349) (lf 98966247915544) (lf 1071961172301643838) (lf 86321931657349)) (node (lf 91882494649641645491191824) (lf 136353670496320) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967054487) (lf 16845832296) (lf 14967054487) (lf 14967054487)) (node (lf 3260685) (lf 8781559987581718446100) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 1117024659453116444) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1080983764853407834) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 7453160220494521352200) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506491) (lf 909809595080851478) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 83569997447179) (lf 855771897110446112) (lf 1409359877)) (node (lf 11476983971) (lf 14228553834) (lf 11476983971) (lf 11476983971)) (node (lf 15503843529) (lf 1130491477332590612) (lf 15503843529) (lf 15503843529)) (node (lf 110620845065368920025317422) (lf 6272568601973985820684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 112157300195339) (lf 101166881767472) (lf 385055)) (node (lf 1417261) (lf 136354877718582) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 138001058660388) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 675621313334919188) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 1117002668951797784) (lf 118754235842640) (lf 1237015)) (node (lf 16174686353) (lf 1144019866924957760) (lf 16174686353) (lf 16174686353)) (node (lf 15101272265) (lf 138002265931850) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 7010483406417541988374) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 7379535393577343860780) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650863194286) (lf 1144046262049292400) (lf 139650863194286) (lf 139650863194286)) (node (lf 53332287299617) (lf 7010483398720960593928) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 7969732114849716273178) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 7453340379872779288612) (lf 13221666949)) (node (lf 11611185285) (lf 131956697628784) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 1130493676490096662) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712428351662) (lf 8781343810401557757964) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436088337) (lf 125359358738443) (lf 909831590682116158) (lf 5436088337)) (node (lf 1062944631225090188) (lf 9371810782835944980538) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 1130525563401519142) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249067233) (lf 6493974571253223391252) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346057) (lf 1144050654995529752) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 1144024264971468872) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909840411) (lf 130856380121176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293473) (lf 8781397859094644441110) (lf 3293473) (lf 3293473))) (node (node (lf 121506572181645) (lf 1117019162968637484) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695665) (lf 16845766704) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 765696606027989018) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900803498022609028) (lf 102258474139655) (lf 7453367402570055188518) (lf 900803498022609028)) (node (lf 15503515811) (lf 125356808290358) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 1130494776270176282) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 765688907835981836) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1144046255204073479) (lf 130854232637520) (lf 14161191059)) (node (lf 16040468655) (lf 136354744188986) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 104465416306736) (lf 119311307530437) (lf 119311307530437)) (node (lf 3285391) (lf 792714903646765076) (lf 3285391) (lf 3285391))) (node (node (lf 101715631349909) (lf 9371783744745506291740) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 136354475966560) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 5682263782215928414216) (lf 15101305051) (lf 15101305051)) (node (lf 3375405) (lf 855785094336987158) (lf 3375405) (lf 3375405))) (node (node (lf 1318945) (lf 900822192135667770) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1130500272620437512) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 8781505937789120135176) (lf 16040911075) (lf 16040911075)) (node (lf 3391851) (lf 882790196339834906) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 855785095008075808) (lf 548883)) (node (lf 1008894837687255184) (lf 136352865091656) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 117111747289221) (lf 1130500272888872972) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 6272559594774731063308) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 1008911876090232843) (lf 882798992432857130) (lf 112710479093893)) (node (lf 58827831877675) (lf 16644735030) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 104464342564896) (lf 121509793800333) (lf 121509793800333)) (node (lf 140754200477880) (lf 8781559983183671934988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 117108257235077) (lf 864774695634255896) (lf 999906875724660804) (lf 117108257235077)) (node (lf 132503030849709) (lf 9371927879724791709760) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827027) (lf 1130514569895690302) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 1071938082557263892) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957988797898440714) (lf 116560313548844) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576148511) (lf 136354744500320) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321423) (lf 6051225685288554807304) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 82470352060438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 837755296490422283) (lf 999887084515360800) (lf 2483134469)) (node (lf 15235113123) (lf 125358956773466) (lf 15235113123) (lf 15235113123)) (node (lf 1892559) (lf 1130500273425743892) (lf 1892559) (lf 1892559)) (node (lf 140203907735783) (lf 8191029985643268849676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695889) (lf 15302557707) (lf 7969903263730184568880) (lf 1695889)) (node (lf 26941055082509) (lf 139646433312822) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 137999715794980) (lf 16040714443) (lf 16040714443)) (node (lf 210015244632158) (lf 8781325800401094754324) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10256524826167014998022) (lf 136353670168600) (lf 130849266532432) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 1117004871196311624) (lf 12148170915) (lf 12148170915)) (node (lf 16711884953) (lf 13556842570) (lf 16711884953) (lf 16711884953)) (node (lf 3244315) (lf 8781370837496880168982) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 9371783753541599313964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 1117024664419172454) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401054597152) (lf 8781370829800298774536) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457357) (lf 7231871359099246788634) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 105565196386315) (lf 7969903257133114802212) (lf 319495)) (node (lf 15369281669) (lf 136354878357606) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 138001058545686) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856716849) (lf 720652911562194956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 1144037459110920203) (lf 1071961177267748926) (lf 11879456909)) (node (lf 3288719399) (lf 918836585679126586) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 138001058709546) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018049) (lf 720657309608706068) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233353) (lf 116560313417756) (lf 48930482233353) (lf 48930482233353)) (node (lf 170428463505430) (lf 125358554316876) (lf 170428463505430) (lf 170428463505430)) (node (lf 190221619118106) (lf 15972810856) (lf 190221619118106) (lf 190221619118106)) (node (lf 3162407) (lf 7453250300183650320406) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 1117024660526858284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231119024) (lf 2056272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 792718202181648410) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 123151745204235) (lf 8191264187117543702566) (lf 614411)) (node (lf 12416508069) (lf 136351924568118) (lf 12416508069) (lf 12416508069)) (node (lf 113263389532354) (lf 138001058578458) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056419) (lf 7453277316283856453644) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1026906487148216344) (lf 882809985938522174) (lf 14161240211)) (node (lf 12819226791) (lf 1117019163908161594) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 138000521101360) (lf 121510599237781) (lf 121510599237781)) (node (lf 3482023) (lf 855785094202769428) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 1116998271173656604) (lf 119309428007061) (lf 119309428007061)) (node (lf 1414164371814563866) (lf 139653279285374) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305045) (lf 7010429355525432049672) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 101165136936982) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 900825490670551104) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 111059801817096) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8191237149027105013768) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539307) (lf 909811794104107034) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 972878685319921696) (lf 1335429)) (node (lf 1335331) (lf 125358017249356) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 1130514566540247052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 7453151215494289850380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918820095555379332) (lf 105560230330379) (lf 909820590197129258) (lf 918820095555379332)) (node (lf 90068884532267569981440010) (lf 119853881704502) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 137999447359520) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089211) (lf 6051207677487115059220) (lf 2089211) (lf 2089211))) (node (node (lf 117110136348821) (lf 837753100688637976) (lf 1071964470836527172) (lf 117110136348821)) (node (lf 12953460909) (lf 136354744238144) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568621060246) (lf 1130522266477199422) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195157) (lf 7453178242589612261398) (lf 3195157) (lf 3195157))) (node (node (lf 120409073885339) (lf 837764092583657516) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 126459138883686) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114587355) (lf 7231817306008113594376) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 999881587628425238) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 918820090991050763) (lf 1071944679627227168) (lf 9463472261)) (node (lf 1315075282931302404) (lf 125359359426656) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874309) (lf 111060607123476) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735727) (lf 6272586616372495335436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 139652204838923) (lf 972874282441506864) (lf 1140957193)) (node (lf 95119232770189) (lf 954868686601584698) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1130500274633703462) (lf 44535523156041) (lf 44535523156041)) (node (lf 141304358756543) (lf 6493947549655459119124) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10268893331) (lf 9371954879332323426328) (lf 10268893331) (lf 10268893331)) (node (lf 837768498751226002) (lf 9371927884122838220872) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762026697) (lf 14496235600) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375389) (lf 7453223278585886048278) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 1117002670293975084) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 139654620758122) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961569) (lf 6494001586253917896712) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211601) (lf 747682207518474266) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 119858847760395) (lf 7453250308979743342630) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 136355549446256) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 137998776270870) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792661942320) (lf 6272640659568023879692) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 792721505079361672) (lf 139653278580747) (lf 111063023091786) (lf 792721505079361672)) (node (lf 4228243499) (lf 1144030866067931194) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 111062083518506) (lf 14698586323) (lf 14698586323)) (node (lf 9482770504547611443392) (lf 6494019607249497178132) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 101715094462613) (lf 864776894657511452) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 1117015866581188684) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 6051162634893771505672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 8781415873493153955862) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 105565196386358) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 82472499068936) (lf 1597507) (lf 1597507)) (node (lf 129757741859012) (lf 972878683709308936) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408225) (lf 8781442897289941483546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42334217674757) (lf 864793387331960843) (lf 972868785957175334) (lf 42334217674757)) (node (lf 12416508041) (lf 981890277923356726) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 1130514567479771162) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 882806691430170636) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 774702705905336344) (lf 8191264200311683235902) (lf 10182728842672787832836)) (node (lf 1450033) (lf 1144016568390074426) (lf 1450033) (lf 1450033)) (node (lf 990910679573217428) (lf 1130534360165761072) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211529) (lf 855765298430066708) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 136353670201372) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911211163) (lf 139654621462654) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 5682272789415183171592) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 125357211942976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 1130525561388253192) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243913) (lf 8191264170624869285896) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 84669375315994) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7453232291282698944544) (lf 286725)) (node (lf 106113677893777) (lf 1144019870549000256) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747322053) (lf 84671790792716) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545428901930) (lf 74773770665992) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017453136398098442) (lf 102261695397899) (lf 855785095679164458) (lf 81000834017453136398098442)) (node (lf 828759099600830600) (lf 136352327270454) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104516) (lf 1130534358689366042) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040055) (lf 7453340366678639755276) (lf 2040055) (lf 2040055))) (node (node (lf 99516339626131) (lf 1008905282778824728) (lf 1071961172301447230) (lf 99516339626131)) (node (lf 62126769446929) (lf 8265060184905422045248) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777875) (lf 16845832272) (lf 1777875) (lf 1777875)) (node (lf 3178765) (lf 7969903248337021779988) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161560200) (lf 136354743943196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126002723126591642) (lf 1035947768177016922) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 828744803935240200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 909809593470238742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106663500726404) (lf 981868287690473483) (lf 855771895499833376) (lf 106663500726404)) (node (lf 11476967587) (lf 123159530864736) (lf 11476967587) (lf 11476967587)) (node (lf 1646787) (lf 130851279847436) (lf 1646787) (lf 1646787)) (node (lf 69826438324327) (lf 5682272791614206427148) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 981896874993221643) (lf 855785096081817648) (lf 253969)) (node (lf 102266259734699) (lf 139653278580790) (lf 102266259734699) (lf 102266259734699)) (node (lf 6376005711) (lf 1130534359092019232) (lf 6376005711) (lf 6376005711)) (node (lf 2056413) (lf 7010438369321756573716) (lf 2056413) (lf 2056413))) (node (node (lf 7822230218758660702340) (lf 8855301930079440338968) (lf 8781623067663315697738) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 9371981922920320254016) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368585) (lf 1130514570298343492) (lf 14564368585) (lf 14564368585)) (node (lf 3227927) (lf 6125039690877872898070) (lf 3227927) (lf 3227927))) (node (node (lf 981886983818403986) (lf 136350985011244) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105565935583406) (lf 16644866154) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332690018385) (lf 6125039683181291503624) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 6125057707475405668378) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 7453277329477995986980) (lf 11074117765)) (node (lf 125905692565667) (lf 1144037462735044704) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 1130534358286712852) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317645164718) (lf 693631313797922828) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 119853881704459) (lf 8781623053369664536624) (lf 3288473609)) (node (lf 792728653582860428) (lf 864793390150582330) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 1130514568285077542) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445881521099197104318) (lf 693635711844433940) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945346069) (lf 1080947480969691160) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167217918116) (lf 9371981927318366765128) (lf 101167217918116) (lf 101167217918116)) (node (lf 136903761928345) (lf 15972810832) (lf 136903761928345) (lf 136903761928345)) (node (lf 3211553) (lf 747680006884605974) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 1117012565898772524) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744817) (lf 16845586458) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564941984) (lf 7231889363602151653384) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342681) (lf 7453250302382673575962) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10268844169) (lf 131953475846155) (lf 972878685722574886) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 116560715268150) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 1130534358420930582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153054011731837104) (lf 828755799320117260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 131948912394247) (lf 118759604551760) (lf 10134659219)) (node (lf 11879702699) (lf 1008908578226700346) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 138000118644778) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 8781415872393642328084) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 7527109337371195686940) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184537) (lf 125358957035610) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029609626) (lf 8190984947447971807240) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 8191147084731138834454) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 12080463926) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 855758701360300040) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 7453340374375221149722) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 765699902952259616) (lf 155659)) (node (lf 123708011454617) (lf 125357748813896) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853765) (lf 1130493675819008012) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177933) (lf 999873891047030792) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 918839882200645643) (lf 7969849217236121141290) (lf 112710479126669)) (node (lf 101166882275464) (lf 136353132675126) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920055308) (lf 1130500274231050272) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 141303956299993) (lf 7969903243938975268876) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 99516339658901) (lf 1080962876816883736) (lf 909834882237677636) (lf 99516339658901)) (node (lf 11216124835161333678096) (lf 1144030866470584384) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2023641) (lf 15973417070) (lf 2023641) (lf 2023641)) (node (lf 3293453) (lf 972858889278717972) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 1144050655263965212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 136354072445018) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 675614716265152520) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522875) (lf 8781559988681230073878) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 1143997876691730443) (lf 909815091028377632) (lf 2483101701)) (node (lf 12013854883) (lf 131955623886960) (lf 12013854883) (lf 12013854883)) (node (lf 1892553) (lf 1130493676355878932) (lf 1892553) (lf 1892553)) (node (lf 110621361578709332567638062) (lf 6493929530858903093260) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647199) (lf 1080976068271767563) (lf 7453340386469849055280) (lf 647199)) (node (lf 26941055131685) (lf 1144040757645852726) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1130507971080994852) (lf 7449862223) (lf 7449862223)) (node (lf 140754267504860) (lf 7969669061156398088212) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 30238247673875) (lf 8855355973274968883224) (lf 1071975465952673872) (lf 30238247673875)) (node (lf 132504104607889) (lf 1117024661869035584) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 118760812511306) (lf 16711950553) (lf 16711950553)) (node (lf 3522841) (lf 7453205264187376533526) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236557) (lf 7527109346167288709164) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 139654621593726) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315920) (lf 7453205256490795139080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342667) (lf 8781388854094412939290) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 1035922479140667403) (lf 855774094523088932) (lf 13221798021)) (node (lf 15369347237) (lf 16644866228) (lf 15369347237) (lf 15369347237)) (node (lf 14564270277) (lf 1130494776001740822) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 828750301761896460) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1035951066443415563) (lf 104465953325118) (lf 5436219409)) (node (lf 1062946280693858444) (lf 8043681238323460374586) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487368) (lf 137999850209318) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17249067201) (lf 828750302298767380) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619751945) (lf 1116987276057215004) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217803412) (lf 1117024662405906504) (lf 101167217803412) (lf 101167217803412)) (node (lf 190221820584010) (lf 1130534362850115672) (lf 190221820584010) (lf 190221820584010)) (node (lf 3178789) (lf 6494019608349008805910) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 1080958476085968940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695649) (lf 2056376) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 7453277314084833198088) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 8781415875692177211418) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 102258474139659) (lf 882796791798988838) (lf 106507)) (node (lf 15503581351) (lf 1035930175722176566) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 93468823470106) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 7969759128750899150860) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1144046255204073483) (lf 118759604682840) (lf 10403111059)) (node (lf 11745452199) (lf 1144039662160953402) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 1130507971886301232) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293443) (lf 7969786154746709934100) (lf 3293443) (lf 3293443))) (node (node (lf 119307817394325) (lf 8043645193033766928412) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576050203) (lf 15302557802) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 6272559592575707807752) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 909828289865531414) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793625) (lf 116560716267578) (lf 53328528793625) (lf 53328528793625)) (node (lf 1859779) (lf 138001058430984) (lf 1859779) (lf 1859779)) (node (lf 131407143526567) (lf 7453367386077380771848) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 909811792493494298) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 882806692772347936) (lf 548899)) (node (lf 1008911880453062808) (lf 1144024268595511368) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125907840311429) (lf 138001058463756) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 6493920523659648335884) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 125357210992651) (lf 909820588586516522) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 139652204838966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1130507970812559392) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315055288) (lf 76972793921548) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117110136316053) (lf 136349642833944) (lf 107759119499332) (lf 117110136316053)) (node (lf 12953460911) (lf 1026943873228472384) (lf 12953460911) (lf 12953460911)) (node (lf 2023647) (lf 12751339582) (lf 2023647) (lf 2023647)) (node (lf 3260687) (lf 6125012669280108625942) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 1008905284121002028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 136354475098208) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 6125012661583527231496) (lf 17114603743) (lf 17114603743)) (node (lf 3375425) (lf 1071939182068891670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 864776894657298439) (lf 972865487422292000) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1080983769416859738) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663258818) (lf 138001058529300) (lf 126457663258818) (lf 126457663258818)) (node (lf 132507192058063) (lf 675616916899020812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695919) (lf 126458065109003) (lf 8191264192615101841456) (lf 1695919)) (node (lf 1351106279510458380) (lf 136355548889142) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1827023) (lf 1130525563267301412) (lf 1827023) (lf 1827023)) (node (lf 210015244632126) (lf 6051225691885624573972) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10256632912558071889926) (lf 1117012564556595224) (lf 999917871512141912) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 125358554284104) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493385) (lf 138002266128458) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277083) (lf 6125057705276382412822) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 1116998272247398444) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 9372026979807314968678) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212065) (lf 6272631650169745866760) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490125) (lf 7453232287984164061210) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 109963242962955) (lf 8191264186018032074788) (lf 1122313)) (node (lf 99517413499013) (lf 131953475846250) (lf 99517413499013) (lf 99517413499013)) (node (lf 118760746287240) (lf 1130507970141470742) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129454063665) (lf 7453223273088327909388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715081) (lf 126459138850827) (lf 909834889216999492) (lf 10805715081)) (node (lf 4228259887) (lf 1117004870256787514) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 104465013653546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952545) (lf 7453223277486374420500) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573015638421438472) (lf 1008905283047260188) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953526453) (lf 136353670594636) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350219) (lf 138004682096744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211559) (lf 765694405394120726) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489035404) (lf 9372026947921477763116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 16846143582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1035953273856082082) (lf 882806691161735176) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 7969786158045244817434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 7113981963) (lf 909818391173873702) (lf 1155085)) (node (lf 11208532105) (lf 1144016568389681206) (lf 11208532105) (lf 11208532105)) (node (lf 119860593524939) (lf 1130507970409906202) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056403) (lf 792710505600253964) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1116978479695626264) (lf 882809987549134910) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 9371981919621785370682) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1130522265537675312) (lf 119311307415701) (lf 119311307415701)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349897) (lf 9371810766343270563868) (lf 101715631349897) (lf 101715631349897)) (node (lf 172627285327898) (lf 136354878619750) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101305037) (lf 7453151213295266594824) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 1071957876451164182) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 116561118920768) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953832472922519257092) (lf 1130514566271811592) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 882780300735184904) (lf 16040911015) (lf 16040911015)) (node (lf 3162479) (lf 8781559990880253329434) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 101165808025632) (lf 1597573)) (node (lf 2617548835) (lf 112162266497100) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 9395896332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574827) (lf 666609716033650700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828891648401540) (lf 1080969471201902603) (lf 8781559999676346351658) (lf 918828891648401540)) (node (lf 102816082665643) (lf 1144034160575987766) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464460) (lf 118757993938976) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056411) (lf 6124994653782087483412) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 1116994972370288664) (lf 972888576092667978) (lf 117110136283269)) (node (lf 11879686289) (lf 1144039662563606592) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 693636811356061718) (lf 3277077) (lf 3277077))) (node (node (lf 120409073868947) (lf 864785690750533676) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 1080990369707851878) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612367) (lf 7453178234893030866952) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506497) (lf 828750302701420570) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 116558701756427) (lf 7453232293481722200100) (lf 10000343173)) (node (lf 160531180961796) (lf 1035951071677956192) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120437257) (lf 1130514567077117972) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452495) (lf 6493947545257412608012) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 1008926169741606923) (lf 999895880608383024) (lf 2214731789)) (node (lf 130303739125901) (lf 8043645209526441345082) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 12349390886) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773386943) (lf 828747003763834900) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10201784466) (lf 125354526982168) (lf 10201784466) (lf 10201784466)) (node (lf 101716973740197) (lf 1117015866312753224) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307448473) (lf 138003205521488) (lf 119311307448473) (lf 119311307448473)) (node (lf 3473693) (lf 738672807629848598) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682651) (lf 1117004869317263404) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 1144050660901109872) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441441) (lf 7453232278088559411208) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244369) (lf 8781397861293667696666) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 123157382692875) (lf 7453277330577507614758) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 1144046258828066928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174300739) (lf 1130522263792844822) (lf 58829174300739) (lf 58829174300739)) (node (lf 141303419363505) (lf 7453232280287582666764) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 126450951569419) (lf 972888582535184458) (lf 1204243)) (node (lf 7449468971) (lf 8265123232001670463546) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 1130514568553513002) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7010528441314304147476) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 918820090991263772) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622837) (lf 136354744336460) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 6272523563778688778248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 7231916392896497319958) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 109963242962998) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 129757741858980) (lf 101164197412872) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490145) (lf 855785094605422618) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217805837) (lf 918836583665713163) (lf 828759099868315690) (lf 42334217805837)) (node (lf 12416589989) (lf 1008911876090232886) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921925) (lf 137999044706330) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 909828289194442764) (lf 1728691) (lf 1728691))) (node (node (lf 1243006692703223812) (lf 1116987275788779544) (lf 909831585313407038) (lf 1243006692703223812)) (node (lf 35737416622125) (lf 1117024661466382394) (lf 35737416622125) (lf 35737416622125)) (node (lf 972894631594852500) (lf 138001461477438) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227913) (lf 7969849205141493235732) (lf 3227913) (lf 3227913))) (node (node (lf 6789122479188201341064) (lf 1117012564825030684) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 1008926170412744794) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 6051207670890045292552) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 7453367393773962166294) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 1035933479491911744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 137997836943368) (lf 125907571876035) (lf 125907571876035)) (node (lf 197919610052680) (lf 909801898499457032) (lf 197919610052680) (lf 197919610052680)) (node (lf 3309935) (lf 1071941381092147226) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 7969741125347505913888) (lf 548869)) (node (lf 123705863938193) (lf 918844287226576968) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 1130488178260787212) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018785882154) (lf 1071931485487497224) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 81000834017453136196747268) (lf 1080966172666970119) (lf 909828291207708714) (lf 81000834017453136196747268)) (node (lf 101166882275492) (lf 136352864206902) (lf 101166882275492) (lf 101166882275492)) (node (lf 12248998395249496195084) (lf 1130493677161185312) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114783975) (lf 855760900383555596) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670547) (lf 125356406407192) (lf 8191327250706466537534) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 1117004870659440704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564352151) (lf 138003206307928) (lf 14564352151) (lf 14564352151)) (node (lf 3195149) (lf 8191264177221939052564) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1117019161894895644) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8855473103149164445786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 7010438362724686807048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440955) (lf 7969903249436533407766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 1008889885857349643) (lf 7969849211738563002400) (lf 1089541)) (node (lf 12013838499) (lf 15302557876) (lf 12013838499) (lf 12013838499)) (node (lf 15503794371) (lf 1130534357749841932) (lf 15503794371) (lf 15503794371)) (node (lf 61030076833871) (lf 6051207673089068548108) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385041) (lf 1008918473160097803) (lf 909828291610361904) (lf 385041)) (node (lf 102266125508770) (lf 126450951569462) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449747535) (lf 1130496975964553252) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 7231799298206673846292) (lf 2105581) (lf 2105581))) (node (node (lf 7822230220957683957892) (lf 1116998270905221144) (lf 999910174930747466) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 1080969471202246720) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 1130534361507938372) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079))) (node (node (lf 119859250946194) (lf 1144008871808253996) (lf 119859250946194) (lf 119859250946194)) (node (lf 139650863194298) (lf 139653278580842) (lf 139650863194298) (lf 139650863194298)) (node (lf 53332690018337) (lf 6493974564656153624584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 7453223280784909303834) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 1080949679992307723) (lf 7969786163542802956324) (lf 13221601413)) (node (lf 125906229436579) (lf 126459139489894) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 1130488178931875862) (lf 48933703852041) (lf 48933703852041)) (node (lf 1144046262788145326) (lf 8191048000041778364428) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5435957257) (lf 1080983764853276683) (lf 1071953475720249392) (lf 5435957257)) (node (lf 1062946280693907620) (lf 8855301948771138011194) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 137999850012710) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249067257) (lf 7969687075554907602964) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619768329) (lf 136349643259928) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217918100) (lf 1080973869248757832) (lf 101167217918100) (lf 101167217918100)) (node (lf 9150593986187708924056) (lf 138004682096720) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3244321) (lf 7969741119849947774998) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682645) (lf 136354744074284) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197744801) (lf 16845635616) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564909216) (lf 7453250292487068925960) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359067) (lf 765696604417376282) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 16644472843) (lf 101166210678822) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 981886979388424246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1130491477735243802) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140753663541424) (lf 7010528436916257636364) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10403094675) (lf 131948912394251) (lf 122058139484240) (lf 10403094675)) (node (lf 11879702695) (lf 9371954898024021098554) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1130534359763107882) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7231916391796985692180) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007063) (lf 8043618171436002656284) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622809) (lf 136354073313370) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 8781280757807751200776) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 792716004769005590) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 16644472886) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1130496974085505032) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 7969849198544423469064) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309929) (lf 855768596964950042) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 7010555469509138186272) (lf 548875)) (node (lf 123708011454609) (lf 1035937877538422856) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 1130494775330652172) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177901) (lf 5534689831825006821388) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 116561117970443) (lf 8191210146121038413866) (lf 112711552868493)) (node (lf 101166882259080) (lf 1144026463994478646) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871749) (lf 12349341728) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956054201) (lf 8191264172823892541452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525703317) (lf 136351522684952) (lf 909834883848290372) (lf 117108525703317)) (node (lf 11879702701) (lf 8265123235300205346880) (lf 11879702701) (lf 11879702701)) (node (lf 1777815) (lf 138004682702958) (lf 1777815) (lf 1777815)) (node (lf 3162383) (lf 999880487445594132) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 837768498280611884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 1144034160576118874) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321435) (lf 675614717875765256) (lf 15101321435) (lf 15101321435)) (node (lf 3211583) (lf 972859988790345750) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 98966515712011) (lf 8191264183819008819232) (lf 4630585349)) (node (lf 15235080355) (lf 16644735156) (lf 15235080355) (lf 15235080355)) (node (lf 1695939) (lf 1130494775867523092) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332299202606) (lf 7453160222693544607756) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044590002182) (lf 1144026463994478603) (lf 882802289357127728) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 131948912394294) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 111061680865316) (lf 1695947) (lf 1695947)) (node (lf 2089087) (lf 8191029990041315360788) (lf 2089087) (lf 2089087))) (node (node (lf 30238650327059) (lf 1117004867975086104) (lf 122052770775120) (lf 30238650327059)) (node (lf 8855301943827497320592) (lf 9372026958916594040896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272217) (lf 1130522267282505802) (lf 15101272217) (lf 15101272217)) (node (lf 3162395) (lf 720658409120333846) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 8043618180232095678508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1080990361923174502) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 720650712538939400) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375437) (lf 6272640667264605274138) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 1144008871808172043) (lf 7453367401470543560740) (lf 73735)) (node (lf 12148056197) (lf 139653279023230) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 1130496975025029142) (lf 13490495625) (lf 13490495625)) (node (lf 62129856913489) (lf 7010483400919983849484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 123152416636939) (lf 972881985465417790) (lf 9731940489)) (node (lf 1433647) (lf 1117002671233499194) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1130534359494672422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018097) (lf 7010483405318030360596) (lf 17249018097) (lf 17249018097))) (node (node (lf 48930482233365) (lf 864790094971142172) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307581975) (lf 9372026963314640552008) (lf 34638307581975) (lf 34638307581975)) (node (lf 190221820583962) (lf 138003608305758) (lf 190221820583962) (lf 190221820583962)) (node (lf 3195173) (lf 7010528442413815775254) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084564) (lf 136350985437228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197630113) (lf 16845881406) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 792708306576998408) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 7231916395095520575514) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 105557411676171) (lf 909818389563260966) (lf 221195)) (node (lf 126455515504802) (lf 102261695397942) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410416439491) (lf 1130496975293464602) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 8191120057635816423436) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 810733705034432536) (lf 1071975470918910040) (lf 12013723795)) (node (lf 12819226795) (lf 1035930175990972474) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 111062486171696) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 8191147083631627206676) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1026926278626246684) (lf 101715094446217) (lf 101715094446217)) (node (lf 172627486793770) (lf 131956697890928) (lf 172627486793770) (lf 172627486793770)) (node (lf 14832853197) (lf 6493920521460625080328) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 101165136740374) (lf 3506477) (lf 3506477))) (node (node (lf 35736342732825) (lf 1008908583192756282) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1130507969201946632) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 882780299124572168) (lf 15504007335) (lf 15504007335)) (node (lf 3457387) (lf 7969903251635556663322) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 909828290536620064) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 116561924227148) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182341) (lf 1130507969470382092) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 828743704692031500) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 1035933474257109003) (lf 7969903260431649685546) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 125358956036150) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 111061412429856) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905708208312) (lf 1071933684510752780) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 99516339626117) (lf 1143997876691976216) (lf 972885278631592004) (lf 99516339626117)) (node (lf 16174686383) (lf 1117015865775882304) (lf 16174686383) (lf 16174686383)) (node (lf 1826967) (lf 138001460625470) (lf 1826967) (lf 1826967)) (node (lf 3293455) (lf 6272586621870053474326) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 125356406571052) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 1117024664016519264) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862863) (lf 6272586614173472079880) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408193) (lf 972859989864153110) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 8781623044573571514400) (lf 2483200005)) (node (lf 1351717) (lf 136354073051226) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 104463537258516) (lf 1646665) (lf 1646665)) (node (lf 132507192058031) (lf 8781325796003048243212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13825851536) (lf 14227947531) (lf 909823888732012592) (lf 13825851536)) (node (lf 97318390292645) (lf 1144046255204073526) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 1130534359360454692) (lf 1958095) (lf 1958095)) (node (lf 210015244501054) (lf 6125012668180596998164) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 10256632915856673923078) (lf 1026943870544117784) (lf 1071975465952804952) (lf 10256632915856673923078)) (node (lf 12550824099) (lf 136353670561864) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 130855440597066) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 6272631657866327261206) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 9371810775139363586092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 1144050660230021222) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 6493992579054663139336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539277) (lf 747682205907861530) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9739988966106397196292) (lf 112162266251275) (lf 909817291662245924) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 16644472938) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 111060741341206) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 7969732107153134878732) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11879456905) (lf 15301689355) (lf 107764488208452) (lf 11879456905)) (node (lf 7449485359) (lf 125358554169402) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461164236816) (lf 1130507971483648042) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17248952513) (lf 7453232284685629177876) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954929301) (lf 136351522717724) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 1117012568046256204) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610379350171) (lf 5534653800828964536328) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227943) (lf 7969759134248457289750) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 1144050656337707052) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 1130480481410842632) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 125909316706469) (lf 909828288926007304) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342687) (lf 8191147086930162090010) (lf 3342687) (lf 3342687)))) (node (node (node (lf 24740152582149) (lf 131948911968267) (lf 999890383050244134) (lf 24740152582149)) (node (lf 12416589991) (lf 918839882200645686) (lf 12416589991) (lf 12416589991)) (node (lf 119860459299010) (lf 1130511268944838682) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 9371648634557661675544) (lf 909831583702794302) (lf 1220629)) (node (lf 16040583343) (lf 1080966172667363386) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 1130525564072607792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 101165002522644) (lf 3383707) (lf 3383707))) (node (node (lf 119307817394313) (lf 1117002669220233244) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 16644735082) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 666607517010395144) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 7453340372176197894166) (lf 3244337) (lf 3244337))) (node (node (lf 87045020344130017658339344) (lf 981890283963367488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1459205866317692932) (lf 137997836746760) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781927) (lf 909801896888844296) (lf 16577781927) (lf 16577781927)) (node (lf 3211631) (lf 972862187813601306) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1071957877122252832) (lf 1335443)) (node (lf 2885984291) (lf 1080976072835465292) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 137998105182220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 8191020978444014092300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453732493) (lf 1144019866924613643) (lf 972870983906623530) (lf 918828892453732493)) (node (lf 102815948431523) (lf 136354475016246) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097415308) (lf 1130525562998865952) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056379) (lf 6272568606372032331796) (lf 2056379) (lf 2056379))) (node (node (lf 6641530511650192507012) (lf 9371783742546483036184) (lf 111057654382666) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 1035933474525855808) (lf 16174686381) (lf 16174686381)) (node (lf 53332287234073) (lf 138001460822078) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326229) (lf 7969687076654419230742) (lf 3326229) (lf 3326229))) (node (node (lf 102265051635858) (lf 981879282806997036) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200686117051) (lf 136354878750822) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587343) (lf 693629114774667272) (lf 17114587343) (lf 17114587343)) (node (lf 3522881) (lf 7010483408616565243930) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 1008892084880637963) (lf 828755800930730020) (lf 11074084997)) (node (lf 11611185315) (lf 123157382774880) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 9932767252) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452463) (lf 828747003226963980) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 125358956036107) (lf 96764003221552) (lf 3288473613)) (node (lf 97318390243469) (lf 8265006138411358617658) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 138001058676774) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445881521099734106334) (lf 7010456383720266088468) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253401) (lf 136354743910424) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 136354744303688) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762026649) (lf 138003608223824) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490077) (lf 6272640665065582018582) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 125358554054700) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 16845438984) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564942040) (lf 747672310303211528) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293521) (lf 6494019610548032061466) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205143287027277830) (lf 15302295563) (lf 792724799251415078) (lf 9740205143287027277830)) (node (lf 1368103) (lf 139654621200510) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 747674509326467084) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 1080990361923141643) (lf 999910180299456586) (lf 1543675923)) (node (lf 4228243495) (lf 981886980462428218) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 138000118448170) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 136349911269404) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614280857) (lf 136353132920908) (lf 136901614280857) (lf 136901614280857)) (node (lf 120410684874907) (lf 6493884492663606050824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 7453277321781414592534) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 14228553782) (lf 2080595991) (lf 2080595991)) (node (lf 177026338684995) (lf 1130488177992351752) (lf 177026338684995) (lf 177026338684995)) (node (lf 125909249589412) (lf 1071957875511640072) (lf 125909249589412) (lf 125909249589412)) (node (lf 3514795) (lf 909828290133966874) (lf 3514795) (lf 3514795)))) (node (node (node (lf 80999653353768227677749252) (lf 981886979388424203) (lf 7453277332776530870314) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 125357210992694) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 1130525562596212762) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126035161941164210) (lf 101164465651724) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 86321931657363) (lf 864790094702706712) (lf 972881979022901310) (lf 86321931657363)) (node (lf 35737416605713) (lf 1144050657277231162) (lf 35737416605713) (lf 35737416605713)) (node (lf 990909030104334484) (lf 13557497930) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260681) (lf 7453367392674450538516) (lf 3260681) (lf 3260681))) (node (node (lf 7969714099905612644488) (lf 1026943870812553244) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078634) (lf 1117015867520712794) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8265136760400524181660) (lf 6124994647185017716744) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408183) (lf 882787995705966614) (lf 3408183) (lf 3408183))) (node (node (lf 88521223381137) (lf 105565196730432) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 1130534357481406472) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 8781559980984648679432) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 8781623041275036631066) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p38676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33cc32789c90c564a0e1498af0965f1a8434f869b165d49be941927119761bac94a926719a24a1c937928ea50f08841708053250e484c6388d4305c2014c3ab86e70e264a2c05752678d3e1a6c93352958d3e01bc0388c7119a247ac1779293803e0aa2947cd4305c2014c34f869b015e1c4c3738757075a0bbc6688221250d4a3617782a8a5031a7c34d9281074d49be947926f2513495c64652838dd6350c9388cbb05c2014c34f869d0d364934609921100da33441d39283251202bc1d680b5251e32349468c5124de079c91d8cf7252308242d0528f83ae0764638921318a14a369098c712517078c28b8cf6a513088417080530e261b9c3ab928784c64a162f38cf8a5071a7c34d83a7182602f46469281877e33a26a1c69d0956465467849d58ca619446a149cd8d3627244e6862513a9002603882af017e002293fd19518f549f602b800302611dee06684a70ef549ee03f83070e0e49e64088774965f0f641d34b2790161c92590c69b165e2c9c3128b20a4ef1c9493ac80b0e251dee05786530e2e0c2c377c6ef0ef5002616b869d060e48043b9800900a21b7c627875f232a0a5c2ff8c58a4e701bc0388c6ea4e30bcc910526f98e2077c628526d98de077c627526ba4d632aa8fbc1c523ed49ae1568cd2a4d3203c390523580a248d2932c05724a302bc8fdd1fb0df148963fd8734a40b1a7c93246eb8d461a7c3759251240a0bcc91282c724cb08ac1545205a4a21bac351869f0d3649949028ca5248a0b1c933c2ef07594996932922519f549969288ccf0dd60aac351869f05f60b1c17782a9003e47ac642806f24ca49840648ca5246e343a932c2ef23e2498e25080b6a4c30b4c029869f0d36497e900925d875e0e9a928c69f0d36494492dc2f307594946687925124163292928d2510dd60afc67d82bb19ce333c02982d100e20aac34f869b240a0e9c1d79222a4b3077c0985257837648ea92ac80f0ea54896174869f0d3648941d4525390221cc2928c6eb249a0ba434f869b07521bac912924d8d461a7c16482cd05de4932927c2cd249b0894154524b815e4926398924790221c42922c69f0d360ba41e183a88dd71bac68752438e8607e28f7c6a10d3e1a6c8f7524183ee48fe057923da3f61d0a91dc69f0d3a068a91cc6df0df2015a91bc69f0d360efc1d446eb8dd6488291ac0e3246702bc389920d8dce1c9409946eba41a484467380710d3e1a6c05882cf05e60ba46678cfb055a0abc65b8c27008a02640d483a7075e0efc65286eb05022ffa375c6eb027e05340a38c4518ca1de6072813c8dd70324902805303ee1d0c3a387490dbe1b9c375870f0dfa1de4057805f061a13046a3523184c248be39387fb0eb148b6098805724571c8440786f8a4531d14913c8110e354836908920d19cd48961de8d0ea41b01c490a83af241a1a7c34d83ad059e0bcc1748ccf19f6014c911d1f91a8d488634f921f8d360eb290ec7290442098490dc6ef0eb5486640c87eb90261faa90bc75b015e1bbc38b52158d3e1a6c1d352138d3e1a7490152118d3e483e17782a4a41b48146528d0f24171a7c34d9209877e0e9a902c69f0d3a075c0ec9204a40f0884130520598ca3214901c0ed034d480618391ff815e47f63b991fb901e1c3a8fcc69d019a0c1c3b986df0e1e02bc25191f2a3ef010c04c51f58d3a12a48f9d1951a7147c634f869b100702c41d646f38de6200a8f7c0b101ae0f641d446758d4a19d420584f8a3db09448c951eb8d3e1a740d351e98cea19ac8f3c435096a146a8f2c6730cd617e28f1c6c90c661b028f0c40523bf15e427c51dd8a4e1a52117c22d045e19fa8edc20b23b30c9c1ec51d7811a127a8eac1890365474e3678692a3a31b3c34851cf8452009237bc6f70f291bd63ee86f5239b1e741da51cb89b2149c8e451c5821a47128e4c11b09f5471e37b879507691df61da83530f2a205c3be51c58662470e1af8346a383136429491bf8af6043c27d51bd866204541a351bb8da60d8c34a51b98d361a0436051b781e603c433f51b58f9a1f7c3c547c7902e1f1a8d9c69f07020e0c19b82a2865b0f5c18cc32d063202da8d8c01f004217528d7c23305e20a8a8d6c2ed054546ae2bc86110822125a40ac6b30cae205440b87fea353176c8d3c6ab09f146963638692a3470e441a851a18032008420d519f844e08941c2519d87020e14112919b85de0a8a8ccc39f0701465e1a080e9023d45661f49158a32b12bc1f48478a3270d541a2519182ae039408f518f8da21a628c6c3090ea6462e4078772870b1a7c1c251898d361b3435651878d1610d28c2c0d502d201aa8c1c7fb0e4d460619883448453089c114867ea2ff1a2c2578434a2fb12c423c517b8d0a1a428bcc0d502be08428bbc4b9016d45d633686790a3545ce3698698a2e31a0c34b516f8946134a8b6c5850b6145ae06a815f042545a606a817708a601aa8b3c16d0a8d459625284d30b161ee43e8c80f0fa1458e2ba849ea2c3150434c515f8c2a1ab257dc69b0d3e2bea8aec0d9065d456e1758648a2b312bc238515797ea152c5fd515584a2178a8a9c25b22a3091c012514f8afa1ab28a6c2f10549452e22d8604a29318548a3c5750d59451622d8552a287205c40a514181e6068289fc4dd09be009289ec38b06dd44ee11582ed04dd44e626384cb16b5) (ReplayFast.packedGroup 6 0xc34642864d0c854b2696492dca5bf09cc13b8cad055a33b296ed221179d4b6e68984ab1a454b5e34f92d6a5b3089415352d7854e4b5600f91eaa5a3086c15352c98d364b241ca838b25a22caa969c2910792495c6068c13056232a2968c69b0cd61a84968869317754b4634d836317754b26968838d25a64b2454152d38cd61a843498ab0a5a31a6c55952cf85060a0463882ad18d107b606580af03da133a965c69d0d3e4b2a966c69d0d3e00a40158c1718724b2e07381bf03494b261aa89e4a4434884963c2f705d20022962c2f707594b0e1ca8370a58303448fb52bf98de17fc63d51ef81aa47ba8abd15717bd4af634d86a10d4612e495b52bb85f6002495cc2f724414ade3348646a56b033c94752b381ce47aa958c0c9193530b6616814118954abe34f83aca55b0bec00452a782ea0efc06a8210a48f02bc9238760a423203c3af4c0da42230346085291828e015a941c69d24db465466e525f875e0c3292ec80b0ead49366278c3117ce48de0a18130a42b031405f8bd6a4230acc1578ca6a4171d1c904c80b0df9463634e919517e92ebe0299290965f168c0fd49c98bfe33124a0c69d09561b9a181c05124d90026181927100124ab2181c69d232a0c0a3fcc0cd015d0c0e18180091a010c0e029800906061bac4e482d724e21a8c35086730cd6482c3fc82810cc217e49548c5917ea34d432885e71282051c64c923705de3374941918c963f205c3c147f98012272493886eb0d461a84339866b0cc217e433986a30bba1a748ca8d350ca2179c5ce46e7a32a331236fc0c9018a2f82004c9c924e21bac90480090ff217fc36f80c9242a0efc59746df8dd61fe42ff925f00124824255807313920b5c93886e703b2077c36f82af165e0efc35186a10ce619ac33085f9163e0c045d785e71846495c6404b1f8d362c7c590861f16551b7e110869f0d360a5c3af86df0ee64974183520b8d3e1a6c1b083a6965f1a8c35086730cd619842fc8b2f19451b9e02982d70d3e1a6c057870f0e261b7c37387730eae33e41d383af06aa0c3430f8a588ff3497c004920900a61bac255807313920b5c92692110ff2482c64581d9015e1c4c3738757254e2f9c1408ce5194e179c10e8262a54f014c0ec80af0e261b9c3ab870f0dbe1be40a38057000a33942f38262a417482c004526d815e1c4c933c6e70e4a04e23fcd2110ff1493692f80092412014c37584ab00e60c0c4e482d70d460aac9269267058e0a046728be70ca203148ff81d924da495c645525fa4121bac18189c924e2497c9338c4ea4bf17fc92f52a18ec249e693c8308a4bf1a8c35086730cd619842fc8c61165f19442f38bae80130c0c6298b2f244202d434f869b074e00240ef81e70d3a1a6c639925f1a1100261818b2f24420bbc34f869b074e0ebc37584ab1392334c0048c1524ae31cc375922105de334c2ff9209095601cc4e482d70d461a843328d05019a194c9504c0d855a30328c2c03d23092abe34d8ab3155e187c5535209a4e2482465f52918056015a92fd29124754826938869f0d36497c9048c88a4bf1bac93889c90606313402884ab00e60b5c34f869b01920764057870f0dbe1dcc6668651254d0c0e933927124be0c0c956d2a919894aae4088706a3ff47fc18452a98d3a4652181c6eb0606497c34e85e7232a34d2950c22100a61a7c34e869b17164a8436f8773254f4974186525fa4260c0c93886eb24be31ac2f38c80a54b033466352a3a51645aa92fd25f0a2e2f52950c70f0ebe02bc0c5829aa53b145c69f52998a2e308292fc3030dd6497c2ff86a30d421a7434d854b171e187c3308b8aa4bf484c93983030dd6272416b92710d3e1a7434d8cb918de014c8ca85170ff2337467184ab03c6152c057870f0dbe1dcc1d383af061a230e30f861b171d1b8e02280988607484c37589c905ae49c434e91950a2e0c0c9338cb919c631bc66e84ad00e61fe4029851719c61a7c34d81e324be145c671854b03c601cc02986e3015e1fe60668cde8dc70aac03980530e221c4c37186e70e621eac3ab8263002200548f8818f08c606a423d807d013e3042181c51724261bac4e482d724e20c0c3fc85ff24ea31ac4618ccaa4eb01c4029822119f2498614b8755170b20443b048c38dd649c44e483030ff217fc34e86730cd6152c2fc8b848ff301c428b869d232a484c63d8cc51a62078c256929924c10c0e03885170d3a465490982d70ff2194c3288303118631ec6628d3103c6014c67c84ad242d239693a875691871a742ff8d3f11ca014c94e88c291cb12ac69f807111ca1b9c3ab8cf919994a6e10483d891cb1c4c05781e318f91fe628b921305ae4a6c25585ff0c561fe4373875711ca332c94fc05319f1239635186a10cc21a744728b8b19f24a762a58c6aa53701c428b869d232a484c16b8c7b198a34c40298cf9095a078c3ab86e70e2602bc94cc0cd1a554a0e34f9283175d46366628bf519f203148c652978e1e203c3825295808e0272947c03b01312bbe34f869b15ea1874577528b8d4a4a1c035815f02b2073a943c6a5007600f40e946f1815e1bc438c52818e2602ba937c21b055133e61108262939349bc4e48beb01864a0464649c9a4e21bac9338ce9197633441108d4305c2014c35186a10d3e19cc33582810cc217e467c82c70bce098c3ab86e70ff2)) (q (ReplayFast.packedGroup 6 0x26de1568cd693531c3c057499d935226dc1ca899ca6a30ec41b689a8a69f4c9416a8cd6a69b1a74254927ea69712a469551fd815e0ec48fe830ca6930db456e5347a68e0b841718cc0a68f333c16f8d22a68b465469853438df24ce29a0c54b0b194cfe34e869b0d3e1ac41b68ae30a962f4299ec5ff15bd485e90b8262a6331a742559318a67718640045339886a10dc02d53378eb61f543948138a66b4654695531b8d3a1a6c34f931b07160e445714a7b8d3a1a6c34f8a7b16260e5455e533387c213d420d532b809e4caa998c36d073148369068762a4a3494402f532f8df2203c3908132a65b013c02f532b805a015a994c14701860b4c8fa532799ce4bd465b526d8d3a01c4039926ca4cb013c932532585b60b446765239809e48e2991c5f50c954c86014802b181e4b2c617531f809e00bc2218058a63b0b8c673527d87620c32916c5a909a947d602791f50faa1d6c1308011000a48b28fac04f0e021ca493e44ad895a47d2472c8e504c94c6e34e869b0d3e2a741c68a66a633465464c5317835207e298ac7fb0f2148f6057923d03f948e691c870ea62712a4057531199da0d3c628530f8d361a7c986c2e907594c2e07181df00e20db41a7818d25d62c9c39953098faa1d9a983d30719094bd611292f4a60f0db46735305844a0b22981c69f05720a92980d297015d4bfe40892fd8e2202ba924c0af2492063297dc2eb0cbd4be6668836d19d94bde1fe9152a5eb1a7c15b82a6a5e7482c0fb52f195520e545da4ae58ce619ac34d8ae4a5df013c05d807f00b24bb69048708a5d7038c09852e985d20ea2973c07105292a0e54180aea5cb05440a58c28a5c30b9415452df8d3e0bb296ec8190f0b204c3c252d38ff61d92964c07f247f1d9c3ea870ca443034c15f86e2a3f708342e446f18de21f02176c22b05da0aa28e3c7d50dd9462e05791fb00b12cae00c803b03aa069257dd23f03f52a0e3fd87148f93204c3e449d1964e1d8a3c1d1c70f051dee38b80ae8ebf31d49098c5485fb0bf44e892210ef6484c5418c550ebe32540ec805119da1a9434e869f034e068c00f802101ce07548c58cd716564b246918afb094212ac23c8d1295f70b4403880c915f54b2625b92798d361a8435192b6965733b466b82d100e2032434e869b016a11e46898b2b05ea330493a82210bca0a5c32087610c9a49e2595cced19ae0b4403880c91656348a8c5d21318aa076406480510d3a1a7c96b82a9012e02d416782f108ea348c6898073165712ac57dcb2b23fd1d7e5418ced0d3a1a7c0d381a324ae007c07381a9182e30e403680bf006201fc38387051022203c3ba875f15f60aa416782f10612348c595c6531a2d2bee60b806d19da335c16882970442087c6608cad04e633f2559cced0d3a1a8434f83af07ae069c0d19257003e039c0d48c17187201b405f803100fe1c1c4088775060e0b3c16882a919ad2a0e34d86a113462acc1e9836306aa296496483951561268e1d7869f13451dee910869f18ea1dec1d789a395064b7c57d477b85fa488463a89a313a231c416a86a10d462acc1e9877b18de49cc59582c718d60a041108bdf052e0314569c75f23160c1a3bdc6a113a2488463a8ab307a60d545698c7105fa1a6c17682f118d6321402992d314b20b541ca839710ea1dec63e4ab38d3e2aca969cc8518e21a84351869f18fa1994967c65315ed49861109205a4c2481a569d22113a20bf49028ad318d548169028b2b98ea1a8c4d182c704e631ca4d1c69b0d3e268c4d84ad393a248843508b2b075e0f4c1b189d118e2488463a82d505fa4b3c5698753101e1dcc18380cd18f94b3e964922118ea1a6c1ca8bbaa5931a7c57c4b2ba44231d434f8b2b24df4b9457d4b2ba4422a0c63a4ad380a61a7c903826124de31ba559ca831589274617e922115a61a6c5e78a830636268e4e8839513452a0e34d8a8307160e545954a838d362acc1c68a8295d30ecc37bc6f70f052b4e34f8afb13620c6c1878ac515a64b3c9704ae58bf212dc3234ad38d3e1a6c1d442fda4420bf496486730d461a7c5698ae918e52b4e57d869f259e29bc56992dd15892b4e34f869d15be2bec35286a10d460f5418a8329064e2bdc0d19257016e082457285851a1212c424e8d0509922b4a967c6730d461a7c574c27d0bba2ba217ed2c915f61a7c91092cf05fa33b496992e5a5be2b12969c2ab25ae33449098c5119da4b94350869f07ae29bc969834f04e632ea17ed2e50d3e0bf4562836315f10bf69728afb0d3e0bf496fc39114dd0bf617f82fd05564b5c909869f110a220c62a8cd725be0ab41578cc1195a305c110828125960a6c5f78c390ec64b340a1880b0dfa015a972cafb0d421a7c1e98ac525c329bc96ec39119f94b3e6398c712592488463a869f15f60aac34e869b0d424b3c05880b525ba31a415682b318de301c15382f10036321404c86b118fe16849708af706022b14971c20907ad4b8635086a30cc94b76964922118ea31c4967869f055609cc1408bdf018a4b6463580b518ea31c416a869f110a220c57d869b18de0be4110829b0ec61d8440588110eae1dd49038cf907221794186864d0c814b3e16a869f259222144418afb05561a6c1528c6f055a4b3c6348bdf04e603146358c8104420a6c3b18761101620443ab8775240e33e41c885e50bce) (q (ReplayFast.packedGroup 6 0x335c23f9303182d4cee3588d30a5b71a9434e869b0d4635243588589098a118c5ac9283260612726a4cd3119c6118c981847f184132d60278af1096e128403781e1268e02bc69387150ff61f4c96d8cb5088e0784250939d26d2317c2878d489a4f1c4440887610e62078403791f3264e4d5c69352db83c212846659369199d32d634e91950e2220443d58af10d361a8435192711a4e32d43588b8f167610ac5c4861b0cbe2e4265ac1e1094202d4578806f1969349e38888110f561cc40f084a101662bc403791f3264e118c1b6847b08fa11fc0c88d27184e06a495bc047013532d665a8d3108d2338a938c70f101e1be45e45251879208425e1c6a10d4a1714578869d0d3e354465293270b524d22578cbc3272e1a6c34f925124b62bc2928d25124e24cec9879271a4a218645e1869d256e465496d525197862bc495c86ea95e32f0c5788d1697a314242e44af195e22f0c92893b10dd6129c9e6927119da0b5c5e853cd8d36494434f82e7075a2f0c578925127621bac253937317a149465e192510dd6129c95b930f00114ade9a38bd197a22f0c037804f1a37145c2848c551a36038c0ef814b246549465788bd10d361a8435193a324a20b3c95b525197a22f0c57893a30d3a4f2c92891950946344a9e5c69b0d421a8c17b92b6a4a32f445e1806f009e145c2848c551a36077c0a5844724a14ece34d86a10d464eca9e4c69b0d3e075c1d68c94a78b1a7423c4af1896a2f42577c69f15de2bc25e1cbd1178602e406280bb018e33cc9df836d096a4f0c95493c4a78f0d3c2ff8a6ea78b160434f8d2b253a331c1a793a314de17fc6a353c385ce02da9dfcc1f2606337a9dccce72606309a5e0c7310ec21eac5e04bc3a5522f0a95ec69b0d421a8c25393b323e534f621e84ce9a5f1a7423c83e308ea1a8c17380b701a6458a5e1cbc303c22f4495e84a11a7a145c2848c591a5e052c9dc93b11a72129c69553b998b20b6c9d68cc49a7b2f445e192bd09420db425584a308be34f49d88d469a7b1a7c34e869b0942168469e93a32772333c1a78a6e9a7b0e242c086a10d3e14244d18ac507ae083448d929d029634f29dec3b11589482e02f920b03f94af65e182db03c22f44037804f015e1c44389881110161cc43b087ab0e4a4af45e0851718b2038c2848133029634ba95ecbc305b601bc0f0804f015e1c4c405872517a212d49e092bd19ea4ef49ce851718b14af617a93bf25794f0602793b90a12038c099814b1a994efe1739322a77b1a745e8869b096a16842d18bc305b601bc0f0804f015e1c4c40587250e2220443b0870f101e1ee41b6858119ea088414d845b273a4ee49dd86410c9a45bc94ed29d18b54eee0279384a773145c632539d83c201bc9ce5387809e1a6c9c34bc9809e001c02d4bc186da0b6c0f0806f26ae17fc232829b053211ec008821f055606340d4807d17822f249dac04501414ece17a92b6a73312e46a34bc3a5524ecc5e184a7095634aa5e1d3b305c607845e8806f009e02bc389880b0e4a2f0c96f91e98a2e313c07185090266052c6704bc3a7662f449d393b517a20784171806f009e02bc389880b0e4a2f0c67ac04f0a2e313407185090266052c6644bc385c6013c057871310161d5c392870f101e1dcc1c4869f0a2e142409b8cf5054e0aac18383091346186c132834f178533d6389880b0eae1c3c40786f9009e008c10d822504c609842f2834f23d2312c21b9398826f013c9888cf518a2052c09b53b7827e04f29dacbd105ca4e86352869d0d361a8425a93a10b414e9e171806f03c232e428b93a6a7672f449d78d3926de339c96f8ccf07124d1c0f0806f0a2e4e7463253278e26202c3ab870f101e1be467392df199e0e249a3804f0d3e4c9c172821d26560aa4130813f003e0d3c09e8c64a75f12e49d793b185ea4c8a9d7c4b903c24e8c9d585170a124e9465c8ce1189e052c9d6c34f23e94eae16a82df19754ea625c81e100de145c9d28cb9274f4e7462753a58d361a8435182f1256d4e8e34e869b0972168435286a105d64e8628485c9273f036405b539d81c60d3c1814af78c4a2bda981c2e526054e6e14d801103194e66016805aa72f030c06280c71a2e33cc9228c9a9a470f8c069849e8dd71bac69153958052020a9c9c5e71a694d0e69586a50d361a8434f85c5193216a457342e1809e1a7c96f82a9198a008c10d822505c232c4057802d0e1e485c40785e526854d96904876297a32f445ea4cb5809e1a7c96f82a91996089416f936519694e4606280bb18252f462a5869d232a2f429c7c7b909a14e3660d82c926a30abc9a8538b80520abc980807ea713179425b864aa70f192c9c2c5e5242d4e0e17882a8a6cb02bc0169364a7034b7c66f537f98ca348c071836d03294df662a8c5926ae11a29bdc719015d4de662f854b18b14dde6a8854b23e54dd663284ab18b14dce9b982db05ba4c8c6915373a5be335c991931ca6e31d8c405872526c14dbe2518d46a6d74c749b551f38d3a47ca9b6c69d1a3a46542a58d12a6d7335c16e8d22a6d31ac42c65367815e4d96387880f0df2016a9b1c04701314d86027814702654d7e1f18478a6bb0bf495f8c8488d317fc234535b871607da98ec2db26394d6690487bca6471a6c991535785b60db40098015032a118414d5355855a0c1a9a9c4010bc1) (ReplayFast.packedGroup 6 0x20443d587610e621c3c40786f9030e1a7434f8588800f1b9c0099347026e0b8435086a30cca2bc4037804f0d3e001c3758cc11676194c8f485e523fe485c15592d0800f004c9a3806f009e02bc387880f0ee604dc17086a10d461994578869d0d361a7c003865317222b845c5c38d0619001e009934700de013c057870f101e1be409b91f3199e001c02d84471a9a143c9ce8c64800f01bc02780af0e2220443d5873115e2009c00380030052118c0c78a9b184e11ec0d482ab01412cee34e86eb19ae194c8ca8b8a953701bc0278af1263648022c4d1f319ce4c1c9ab8bc915c2131c23142e38d3a1a6c32986b1172104de17086a10d46004c3328af100de013c34e869b19da33ec69381e1232a0b8c96f8cf1015e32ec389880b0e4a04dc67b86b11536162209bc5170a1204da2c4c1e100de013c17180af0e2e1f543fe87150ff61f4c38888110f561c3c40786f915e21ac42c4862f0996132459d4a9b971e186c5c840138d361a7c96282e1002612dc9d9401380261b9e0f081df1536145c62a4013a4e212dc1708af100de013c34e869b002633048ca93a505a6344c66b80af04421c449dd88110c96190439887ab016219348ff82ab055e0ab460b8cad008a027404c847b0352119c149819080270b8435086a30cd201bc027927105aa02bc38888110f561cc4387880f0df212dc578869d0d361a7c3208d2f06da2f240ca8ae10026004426393bb08c61b9a697c69b24e212dc32382f11a5e112467252af8c9a4c6c186527185c201bc34d86a10d4633b40f084b7274a4ec46688cbb275608849dd92518cd219028f4c653170d34be037804f015e1c4c40587570e222044398870f101e1dcc37c8af10d3632e466b93cf00b6179400180050c820654130864d07160c325c5cd130bfe2e2a5e4caf100de013c5e44d278d3a1a6c34f92f919f62b7c5718bc38c3a2b825c3c69d0d362e445c58625170d0b8617092df05ce2f0c25091e9264612b469386eb095634ba693c4ad1a4d34be34e869b1a7e34ac69785a0a3d3128425384a3276247ca6a4c4b5096e337c5e98d1719c2336634e869b0d3e0db43588ae297a712dc6a34bc397a60b841738cd9178607849cf93c897872f0c170869b05ce4aba5e1ccd905c20b9c5e193b11a924e8468e4d4985ce4b7c693caf12742338268dc04f23d1338634e869f19c635448ca836d267a34c25e1c06f009e336417082e726e602bc6708bc3179d338666c93b105c12f0e66c82e105ce4e7c38a87fb0fa6160417092df15e21a7434d869f17861ac4571858906da16a46454cd985c20b9c34d869f075a336425a8a9a99b32f3c17092df096e4dac037804f015e1c543fd87d315e21a7434d86a10d461a7c693936919b20db456f8ae30c3a197c5704cd9896a338a5e4c1950006016a54dc1e103c63472170c69b0d3e4c3417048e58d360ba434f83a9077a4914648474d91ca02ba234c2d9240d0b865e782e115e21a7434d84690e9a4e8c8ca851726ea351c4a0834f153a18a454d474d8d3a46549a58d3e88d30784037804f08d24e8c9a380af0e26202c3928cf508d20b849d193470b024e7494e446983c201bc02782e108d21d349a380af0e2a1fec3e98d471a7e078457893688e9b1a6c175864727a2331c66f82df04424e1a234c1e105c22bc4037804f0d3a1a6c34f80b5096e4d1c057870f101e1d3469f8d470d622b8c1b68cdf277e4bd415482a5005232cc10d82ab04710b861708bc908d20b84037804f27464d1c68d4cb590221eaa234c2e108d22f2625384a3274647ca234c1e105c22bc4037804f0d4a1a7434d86a1179216849d19347015e1c44389881110161cc43b087ab0e4a4f0467a91950a2e14249ce937d0b9211a49d34c2385ca02da5e4c4b505c12cee5e4846285c32bc4037804f0d3a32d456682e11a3a33040f191951a26308c9a386eb015e1c3c388880f10221be43d5934907b600545e484371675308e34d82eb0c8e192c9e885e51a3e335c22482d9279d2b3634e84a509464d12170c1e1196a2bc4037804f0d3a1a6c34f8acd268e02bc38a87fb0fa60b846658ccf0d622b8c2c4836d0b5232e4644846985ca4e7a170c69d232a01bc0f0804f015e1c4440887ab15e21a6c34f82e1088e308c66c836d15c611a40f0806f15e21c44408873126fe143c6a64cd98e2a1fec3e9871110221eac0f08af100de4b6c9934c23886e01bc0f0804f07b6005459dd38508690b8634e91950e2220443d587310e1e203c37c81e115e201bc027869b0d3e49c4170836d15c606440ca81a90006016409f8b3b08d311a499d4b3b9786308c68742e18d3a465438a87fb0fa61c4440887ab03c22bc4037869b264e352435885891676169466c82e505c24f4423184c9172133669418ce108c6113423e8cd8984703649284acd95e21a7434d869f05d6191c32591950c9a17949e893971846333465c844906da10b45664c2383c22bc4037804f05be02bc38888110f564f3c2248d3508c611fc61180d3016d4f3e02780af0e1e203c37c805b000a485a9cbc1e100de013c0038013272e332c666844919724f3c16d80aea7a31a7c1528325864a02da9e7caf100de013c3878711101e204437c87b90e62016426a922d031e04fc2d18c8903524f3606c8212a72f00540f0806f009e0b7c90b4cb5996a2f3a9a4c46908c6)))) (q (q (ReplayFast.packedGroup 6 0x495c62e8c03253a4b94157844725dd0c6609a84b7178a484c5e1869d0d3e069c073927905e203749d5804f18de32e46268c2f198a01c40a181330e421c9c40787fb0df21c5418c80ae98df12dc34d81350d421a8c92884b70d3a04d45e2921317861a7c0d380e724f20bc406e93ab009e17946378cf900e208843ad93bb0faa1c04394831918b20d3c09c431989460c62637cc3118de313a5e2c0071789346e6628c59187a31be1a7814323e92f0e06180c525124e42570c34f240d10ae992934f19a10c666378cc718b631040a18bae826b001c17e869d063204d4375842b0bfe27268ca8d12885704d44e482e519ad04d618c86a50d3a1a8c215813525be0b9c570862f08ea11e469193c2826b1a748ca8319268e10ac00382fd009e1a7434f8bc32426069c57080dd01ce0b946708d1b0bfe331462c8c3d04420d3c0a181350e4e1fec3ac939304cd346e9098cdd189e07945e94ce1809e31946738ccf03ca0d3c90e8cf497a71a7434f81a701ce0374909800705fa013c03984ab0bfe32e46188c4f02860d3c09887270ff61c5405780c30176322c92b8c1097871a7c31782e5054a2bc618e80b695c31a9434e869f178518be003935c8857001c17e869d085618bc96f8bd315c2337a317c007085618bc47280b506321a7434f934718fa484c0d3801f01ba039c154919518de2bc2317c0b5000e0bf434e869f273212c463e8d2b034e17fc00f82a919bd10ae05a8319000e1a7434f84b511ca346c96f931d19c2484c0d3801f01ce09bc8ca85e525be4c7400388e5018e128417e804f0856349c03880af0e1e1c5c40787d50df21ff469785ff167634d4358864f0c5d34be063804f18ca31146aa802b0286112402c4d278d421a8c32f869b19ce338c67286b10c9e11245a74d1b800e12d44728319268e031c05a869d0d3e338490981a7003e037407382a9232a2bc6250800705fa013c5788071015e1c4c405872519ea17fc6628c59159a30f267ac04f18ca31145668cce95e3128405a804f00aa2bc465c8c4f00e60d3c05792772499338606384a1016a001c17e804f0d3a1a7c6429195257e31ec97a9303054a01cc6348c07055602bc016847f252e020a659c1e518ca31645c5c5ff189d2b361a792368633001c352869d0d3e0bac5c5869b05d612dc3238acd063229ea651c2df19712b3617580070d4a1a7434f8acd171731d491d81a701ce12dc5c54acd85d6001c352869d0d3e12dc5668c7d178748ec0d380e717172f0c05b4acd896e4ec434e8c6f096e465434d82eb0c8e192c2f28b8b05b601c4003804f274602dc4728acd01b202bc387880f0f72328c6628d3508924f3a651c64d18de001c17e845b22de13442248d4f0b52328a637c007018602ec0638c9b183e495c63e4c5f805631560a180569717001c352869d0d3e2e2c96f8c6f2476069c07384b727862f0e06980d903a92726003869d0d3e31d44e48cd697172e2c17580070d3612dc32586470bca4f449418cdf1972339403984a305be11249d088e5279d2e2e05d80c7277d2bc6003869d0d3e31ec66e89c9a526069a472c1e503d2317c9098c7e800f001c06280c719e6272400380c311c927265788007018a02ec06389c90d3a1a7c6798d171a8e4efc1b68adf15c317fc99a49c9800e031c06280b919e60bac170c4b7016d001e170800700124ae4003c00715c10b8e1d88abc802706a4108400793920b8c250800705c22bc434e869f1a2e4ecc1b68cc7232a34ac2548013253929ee98d8a7a939327245704b3b8d3a4d12571c3b114f52b8617180070d3a351c25593349537350c67d49c985c60b844618cd7250612a49d78ce2918712849d242e385c20b8c00492b905c7001c68b88c305c6001c1708af106da1a6c34f869d15c62b7c35086a30cca2f0c6a348c391864b7c0038cde85c7001c570806f009e0b8c17088c325be4d3c057871110221d8439893811a2e001c1708af100de0db40ca8191002203840d4829505560abc1568c41183e32cc9d9804901660262461c00715c20b8c037804f15364d1c057870f0e221c4c407881110161be43b987310eae230c68b8af1268e1a7434f836d15be4aa459d89c9199d2cee0038ae100de2bc41b681950006037434f869d0d362b8c0278cf900ae2e2c09f813d26fd230e0038d17000e2b84037804f15364d1c05787150ff61f4c389880b0e4a2bc44618ccf19ea2cea461c00715c201bc0278a9b268e0b8c1708af111852e2e34e869f0c4a187c5c58ade91871a7434d86a10d46337c3328d4718aa17944618b8698ab02bc387880f0ee61a7c90b821b26360a9c5e4c2ab060d2e4615382ab23fd2cee9b48cca9537001c570806f009e0b8454d9325015e1c3c4078773096e0b8c578869b198e345c11093bb255e1902570c1e11a2d2a6e17180070d3e331c66f8d1705be0bc415281e105562a6a3d5c6f900bd16262fc8b8885c70b845e5400785c21a8435180070942129c25191f3257a4f2c33484a7094647cc56684a115e21a7434d869f0c8e0bc494191950a2e344c6628c59026f0db4009c34f14cd001e170801300120b8435086a300261994578806f009e1a7434f8137000e4b7c9b58b3b03c202bc389880b0e4a162432982e315c233841b68d1a8b13004c00392df26d601bc0278af105c21a843518665026e2cec0f080af0e22) (q (ReplayFast.packedGroup 6 0x1d6634f8c21193e34fc38ec1ad08fe2592373c6a10d4a1714003869d0d3e455c5fd8bf717c216a456e41398d3a1a7c5378a6708b6298a03bc077000e24b203bc86b00ee0b9435086a302721bac9d091e526da345c32f8d1f0c9e2e1a09cc06f10d61a7c03b82e5054a0aac98192f505221a6c35086a303c24e84373871d23ca197c09c8d35198a34e46958b3b0c9e179c3588bb482731a84351865f0d4a12743ac8941110604e41a78b87198e193c66648838d36220c55786250c362ada4a0cccf069e1a746a393b926ee11fc54446e7800e1b9c5fa471d80ee1a7c17282a92742007c3508283027a057c1ea871c8dcf001c5ff84ab17ca014c37348838d3a2a64553845b151521ae03b84b705ca1a6c9e886468607030418147598d461a9424e869d0d361a7c9bc8c5b18061c9e23f8ad116b20e5454446e7800e2f945fb8be317ae0b7c019847f018204de980808280ef01dc3738c4718e901de9398007110604dc9ae875912c6272434d869f06da01dc6628c591a72014c11080e3069e29d45378625266e099a03bc36d13921a7434f8bd301ae01dc3938adf171617fc1a78cce8e4f0db45e980d700ee1a7c09c85090e4e333c6268941199217fc5e0805101c6268c4088cbf158a1c8c1e4813302923222393c34f0506314a09cc54b26f20d3c665407786da1a7434f886b14ce29bc22f8b8b0bfe11840718ccf04424e7409c87270e4a1fec40586e90eca1ccc00b8295031a009c03b82ab03520264613496396fa2fba4acc9590722258a5e9c0070d3e2f945ee93c717fd1d6609b935d110627240038be719ae32e4627805301c60d3c09c87270ff61d6413f8ca7159b08741304a9d8d622a7209bc00705d631141758883159a12dc9d082eb182e04da5bec28319f904de003869d0d3e2f945ee8bef22ae04da566c2eb000e30bc5f348838d4a1a845668bd326ba317c63b80d70a2e220c0af8cf50a1e3172441cacd17a64d7428b89c91106344c9b686eb0bfe347464a86a50d3a1a842e28d170b522df2441c51726ba49cc68d8883267e2cea441c36d0a2e04ac34e869f095617fc4418adf0a962f0464f88110e2202bc065929c9a37145c9bb8c6f9aa21a943508c6e99eb035c670c315016d32ce18b80b698df17146378d4698ef02cc5e98acd0d4a1a8462f8c77096a143c21485bf254531de5668bd324e6145c63b4ca382b204f263bcc771a2634c469c836d0d624d0a63bc6a10d4a171425089c918ee34746658d51193e34fc02980cb25fe2f0263bc69d0a9635246378c950dd616a42ff8b7c98df1a7434f836d19b22b742d48ca498bf001c34e869f17de2fd45ff836d0bfe2b7c28b915697a70bac5e980d905c131762df8218977f001c5df4bd385d6001c5e98c4597be30be06b82e097a70bac56689c924e61a6c25b864b0a2e17945e98ccb1a62327c69f80530442128c065921697a7145c175800717a6305c8ab4bd38d421a9428b85c505d6001c5e9836d17de305e06b80b697a70bac003869d0d3e2b7405b850f01ae2fe42d28bf69787001c5f080cb17ed2b360038be70506334a4e4c9c905b60b6466049c99946335a496cbdf050631ca38ec00714f6455c1418d010a963422317c54b14f50c6614a801104420654662854b199509965728642826b1fec38e4007800e4b1c34f921f000f1a7413289c9000e09943af8c750d3a1a7c0d380e71872050c09a8bc3259a0bf4039831919824b7c66b842b0bfe1bac317926503ce34743a6c4b9276518be25093b0863301cc00382650ebe31d434e869f034e039c61c8143247606a409a8bc3259a2ebc37d88110e0e0c640ec8c951a2e495c60b847f01010c6609a8265000e1d7c63a869d0d3e069c0738c3902862f0c5d786f9101e1c8406e804f0265099634e9195000e0bf418c826525be18bc9098cb30632099496f862f0d3a1a7c0d380e7026a2f0c909931d009e1d3462c8c3d19ba00ac0a18071247202bc25092bd1a551d3618c826525be18bc34e869f034e039c09a8bc324264c7402780730e9a2b34057474d800e0bf496f8b8b009e1c3c40786f90e9a17fc62f8c308e9b1c3c40786f9009e317c6224265863204d400386a50d3a1a6c35086a30d3e4d1c3a692132476069c073826503ca076c4728c5118ca316462484b50b42495c28482030cca316c24e8c0318ba194c23f92e51259099609a8319268e1d3434e869f034e039c5e192131a360c649a381350e9a2f4c1328acd89564dba132d2d700e61a7434f81a701ce03745e19213009e02bc3878713101e202c37c872519ea2b341329321189a3154617426580e6013c057871310161d5c387880f0ee61c14155800705fa0c24900861b2636485c132845b000a08741a7808318960aec6014acd809e31446198acd19752f4e34e869f034e039c06e921317a633823a6c007190a18bc6388c7b18d601cc255874d188f07944728b918a2e311a3a6c0c5000e0bf4027869f015e1c3c389880f10161be43b9875718de311c1a7874d04c2186c10d8b9098df0314003869f18de007c15382ab0612194c63e4c6f800e013c9db932b00ae31a4013802f044a00941f08c7697172e2c6324bc599e233442ff8cfa863304d425b93b3096e04d4003869d0d3e2f14909923b034e06a4073927905e20c6405481e503d2076c4728c511852313c62485090056) (ReplayFast.packedGroup 6 0x1a8c34f8cdd06da2b14565861d0cca2b1a171c6a100ee0f5c14a82e30dce1e4441a8bc72756001c352869d0d361a84461875917c9230e06483b103c201bc352869d0d361a8446184ab12ce00ec0678a89135b014c34f80b5054a0aac9004967819212ac003939d0a2e2f72461c3b103c201bc00386a50d3a1a6c3508bff0076033c544886b80a61a7c05a9399054a0aac8fc48358b024eac352869d0d36074418c80b50b42168c41a8c89194a4c6460580bf273a145c624483583c201bc1d880c91186303c0d6883510d5230e0f0806f00a621ac0d68c2709562c12435c69d12cd1e4603b86a107ae18bc5ea46e78d420f5c9d580070d4a1a7434d8beb1976323454d862f19ee1b9c3acc03b019e12d454446e7982602f49ce851718a10c66351869f249e0a92171c6a100ee0f5c14a82f90dbe0b8c18c86e7019e1c7625a80b68dcf1a8435282e30d3a1a6c25a871c8633001c34f8bff17ce2f842ff836d27790b8e03b82950d420f5c18c875905c64eac531886b19951b7e34f8bc525f249ba14ac0770d461a7c14a82f1054a0aa411282cd0dbe034417046df852a1a7c17882a5055601dc9d581e100de1b7c6628cf11932014c1d880c91186480236fc077052a1a8c178869f054a0aa411282cd05564eac0f0806f000e230c37384b9016e033c36f8bea8dcf1a841eb93ab03c201bc37386df019e0b8236fc00717ca2f8436f805307624802373c6a50d3a1a6c350869f191a33dc2a585c519e616a45878add071a2e0218cc6a100ee0f5c3c8429580ee4eac0f0806f000e1a7434d86a30dce2fd46628cdd00a608841b689b1052a0c6425c85a115be0b1c1408d0086330db4662805319e24eac0f0806f1a620c644088711097634aa4d5c1751a0112ee06684a5015d0c660038bf501aa01bc398876106320aac94792c103522b4461e429599ba33c40038bf50d4a1a8c34f82c918360abc05f82950ec2204438880af1a5612744d684bb090626ac2278d24936333741b6800717ea33c4352869d0d361a841eb8c99076226c4067803b15161a7434f8abd0d362b2c0038bf50d4a1a846988585157e29d42e149b199ba33c4351869f271925b614082c692cf07ec4b8896d0e92117c54147158e2a02ba3acc6a50d461a7c16481d10eb20db44b389b10a96327c9a88c2093631a7434f8abd135e0ec41578c0a92cf1a7434f8c8d182633dc0d6854b12cd1d6634e8cd11822322c67181ad0762152c4b642e3800e1a7434f8be717d62f848ab836d05c51b9e03b869d0d361a8c37389b119720db43ac89a30972168454c8adf058e0a0465f4a99997632e466386a50d461a7c164849d181e11fc15789ac9347268c6654759936232e41b6807719761b9c352869d0d361a8434f83d70eb23224067803b07622af42a58a8b199526c603b86e727560784037869d0d361a8c0298a990e4e12e42d089b1153a0db41108adf05560b1c553829505021d9c3ea87171a0a1fe625187f895bf00ec06a86a50d464a3c04e8203092e113c0354aa78d460b1c1408ce8953b4eac6688cdf019a2a724d8c4b90d3a1a6c2d085a30b024eac35286a30d3e0b2424e8aa706da2b7c6798c1f055e26c44d7845b13592b7e2518adf18260334582d39d2532300a56fc4a306da035402981e100de1a7c060847f015e4e744d6870f055e0ac44078c5119521ee40af803f099e10dc0354aa7a75633446088cdf017e2a7625193a88e4f014c9d581e10e4e2a741b68221134634fc2518ade93471c9c01d80d50d4a1a8c2a58aa702ea0a0403582c71346027256fc0d500de33dc06680af0e2220443988761052a0aac94792c10352310c568c0e103192a7601d80d52756078403786a319a2338c66f80cd0952152c0578aa70e1e05d4140880f00d60b1c3dc8437013a339423d865509a11c9e352869d0d461a7c164849d0e4e0db45688a9d19e634fc157854b135d2b4635182c90d3a1a7c6098c210a9626bc6068281154f1a841e98a7a953b1a7434f847f135a2b44157854b19ed1c9e34e869b0d3e30446718cdf0a961c9a54cc0770dce4eac352869d0d361a841eb8759019e00ec5318a8b89722a262d085c914eb14bc295806a94c7033c02981e100de1e441b6822114ea1c4440887310ec20a54155928f14c606a40c8818d01c64de253aca6719e6326c69f80c92625299e25180af019a032c6464a638076033c35286a3251e027494589a3889e125a3c8c6a10d4a171434e8cd11916338c66f83b10a9616a458747598d4201dc1eb86a50d3a1a6c351849d03a21d6425c871d8b421724285871c8eb31a8c16486a50d3a1a8434f85c50f220db43ac854b12ce2b4456e8abd135e01f40f98c0a8f231a8435285c519a230446458ce319be11fc1d885a916091b9e9d581e100de001c5f28bf717ce2fac02980cd09460db411080af0e221c5440887fb0e621d843c8829505560abc1568bd717c6011437392c101a22f6404c80e103520632373c36d03c2001c352869d0d361a845f086e7076212e42d093310b920d3c2858bdc92cb351c613847f16b925762ff926e9283014c985492d800e1a7434d8be517ba2ffc8ab8bfb069e2a72435c54b19b231ba38ec6a50d461a7c24e81d110d60db409c892d069e331c644871d181d24b634f8c4918b61c74601486b99be322c65c8c11189e11fc0d6834f12b9))) (q (ReplayFast.packedGroup 6 0x127425084b911ca0e5c66e8c591a56306c0388302872f0e5c53d43198632314a10dc00717d904e653d80070d4a1a8c5f28bf517ba0d3c22d849d027107b6003896300ee061c90982fd0d42086c14183d503da4c0c35286a3093a1622256c4ad14f507b603b821b050609fc06b81ec8ccb039c012462f807a18ba1fcc3f91a0118be352869d0d3e2caa1fcca7b1716116c09c834f197217fc66741ed8d420f5403b89c91a0219cc33b823514f6484c133818705fa1a94351807308be118422d8cd318a6079418c8139093a125c965803b197e0884903875b0faa1c5c37687bf0c5e04fc035843707f2009406e801703da30ac01b8c8683db07b4682462f8e2e1ca4057813101be30ac0658c4084cb1a6c132458994f63404256c45b18a60c6409c439788b604e218cc34f197d04e609c8a7684cf01440298c4c8437061c17e9213000e1a7c5f28bf517c22f7416f81db069e086c5ff85ff17ce0b9496a82a8843701cc02980070d3e0bac5fb8bc3094602bc389880b0eae0c64133821b04420aa45f3431985d61a6c9c44077800e01dc18c8bdf04f631ca18cc077000e0e5c03b92df0d421a8c2c486df095a09ec13a83d3058e3404317874d063118be1b6869d0d3e33a4684854b135e0ab465544ad8dbe0db42c4807725be001c3178665095a09cc5f644ad800e2fac34e86a30d3e2f8c16384ac8ccb001c3a691568c5f001c5f58bf50d421a8c5ff86650c5d1b7e03b92df000e2f9c13d8cd28b1301dc13c800704ee2fb21cbcbef04f633f218cc86b1a1d0bfe923829a852b12dc9d840778d421a8c03b829518ea31ec63893ab00e6162417f8c7d0946033418c8c850cca194c6398c8518d6014c0038bdf0ce619ac34d828118d217e4640821d0bce2ed490b839715dd0c666388c7d18d6014c0398c7527561b7c18c86e70ff10c6663e80cd0946001c5ef870f101e1ee418c46df8d3a1a6c25c85a118e231f406684a3000e2f7c06a805300e631d435083af07a608241408c690dbe1b9e0f28b908dbf001c5ef9201106a0aac9478c0685ff162414a8c7b00e601dc63f934d18ea23946358053275631c40038bdf18fa033425d870f101e1ee417f831998e605d4640865506310bfe63a88e518e2014c63f84bb0e1e203c3b980cd075e0bfc1864589852a31ec03b8c75275631c435083d718ce31d463582fd0b12117c571458980e6162417f8c7c8b1303240ed805323f90bfe32a8c8085f3087406684a305a6014c34d87f9242e1c3c2f2880f0c82192c3b9864d05e226dc1844295852a2f3a171c2f10c950a560378077000e07849d5829505c60be45fa8cc519e234e46958053094e033432980af0e1e203c3b987b905fe26ac18cc0d50422086494385a30dcd0bfe92f8cf085f32f3403b829505c6162434d83190eb22f2c25586a10d4619949d581e100de001c34f86df05f22f949528cc701aa05d4329821104324a1c2d1806b086e13543e087930e321fe4443838d11d50be603b93ab052a0b8c2c486a10d46199418c875909560be45e586df0cee19cc335879101aa05d41408211043217e44ea85b70d220bfc0e2834b06d10bfe02981e100de1a8c34f82cd054e273410d82ff242e4e742f387268f231a6c003869f17ee194c28b8bdd069e29c41c68ab68dbf19cc33585f913aa2c8209cc69b02720e3454742f980ee0a54171858906320be43c886de90d71a7c1b6895c8f231a8435186650eb218bc06a871c8eb34eac0f0806f19f6333c6a3805309460334057870f101e1ee468780cd000e2ffc06a8175042208646aa92870b461954373c06b086e135218cc6a10d4619949d581e100de19cc33583d306322f2c2fc89d50d360d8c3738bbc8e4f145c63046e78d3e1b9c1ca8af715dd1b9e5548625155d18be003869f17ce2fdc1b685ff259d0c661d7869d0d36001c5ff8cfb199e351c06a82810946033465b87270632309c15582ad251e339c104886b0b41162614a80770b1234e469886b11a7233c466286730cd61a6c35086a30eb11626373829500ee18bc2c48791199619cc335869b0d421a8c33085f91a9e19442f38b2115de0e345da47918ce619ac35086a30f2118be3178d508dcf0a5403b86730cd61a6c35086a30dce33146788d391a621ac43acc6610bf234d432885e717691b9e350807707a60b8c14a86730cd61a8c37387591186332c3c8c6610bf21e42461c7590b1219cc335869b0d421a8c33085f90f22353c32885e725e22bba41ac2b3017e48023c8c69d0d36152c3588b87171e186c5c447598b120ebc9d581e100de001c34e86730d462ffc6678d5102ea0a04029854b0bba2a5c1a78c650d3e04f400f82a70556488a393ccb7017e0acc18c458999f633dc2a586b119f632ec34e86730cd61a6c94285888dcf01dc17180070dce268c5f246e780ee0a5417186e70e4e24b2373c2e3052a01dc373872718bd1b9e003872717cd12b615689ae8633333c029920085c71a8403b83d7052a4eac0f0806f000e1a9434e869b05c62fd46628cf11a72326402983b101921b9c2568d31063200ec0678a89094226b218cccf11932032403786a50d3a1a6c60d81d1063206b405a897512e2168431485a315f512b664c8d3903c201bc34e869b0d3e12b435880af16262b2c3878189101e1d0c0fd85a91a551b9e6788c99076234e435083d70d36) (q (ReplayFast.packedGroup 6 0x1d0c3dc81fd0602134a185c1c523ee0c2c15590fb052e1d844088711097643da131d20d052d079617c81e520ba416c6de8fb51e8601c41b681e101c60e5c0c68263200a051c9b880c5009e01c416a829b000a41bc02b90750dfa1954405877724f9098e0d4804f00e20b54068842b0ec6202c392845f20e6098c099445f8ec22044388845e885701c414d8299043e0aac371903c872f0314027836d00e20b54399873510161fec37e876505360a6400282ab072e4a448024397809e4b0462a8ed684c704fc0a5830b20e1079617c805305be079414a834f1e363d7c6c58f5300de0784062836d04420a6c3b187610ece202c40887d50dfa1d443ab87110e8a1dd43c7873704c602bc2f284a1072e15242158f89097e3cb41d8927d07360c1c32686230d5e0aac1568f8d1e76192402280b1013216840d48b2e897f03140f080d1097e0ebc2a08211027e05ac5d78ea88a8301bc0d481c5031a038475444bf818a0b7c1cd83070d5e0aac2d092c10b6e3aa47c38151175d10ae25d8f84872f031403781950322037400180e10352015c754813f0086047c1a18f3b055a08e20f2c2df00a60e5c6ce8fd11f8a3c6c062807104420794994920723ea3e843ab814310163b0c3b192c105560a5a1cbc2df00a601bc2a08cda861716dc10942f988560e5c14a82f920ba416c6de8fb51e86397416a807106da013c06281e100520abc14c87630ec21d9c40588110faa1bf438887750e1a02bc9ca807f035206b40d790051dae05ac22f907306160ebc10a85b720e241bc0a5844700b10c2e16a830b097e41ba22fc04f05aa12ec83742f9869e0be478d439788560e5c215806f03c2117c82e905b1b7a3d0c72e82d506da013c07182af0b120a6236fc5b70429117e0f0806f00a60b7c22f907f1ebe0db411080e30c5f0a6c2c4d2670ec5117e16f805300de117c2a0c36d044212b614d876310161d5c903445f85be07847a98dc7018a47d40a590970a12426406282df212a12949ce442ba0d242b47f290891bc63ddc742805305a601bc11080c503be00a415782970ec61d8440588110dfa1c443ba805b07f302bc18484c121ed0e5e7da8fd11c863f1402982df00da0abc930431985fa0a6a181c5a109c2159a17ed2d30e690be60f0806f00a60b7c1a78f5f1b163d4c71780c506da088401482af05361d8c3b0880b10221bf4388877500b602bc18484c11f090a56831834f1ed9099e987807684cb1e4c3d641ed8e0a04e6407872e80ef0be4680807705f233f203bc1ed00ee48ec0dc925700e6061c90982f905fa1a8409c83d3060629ec22f845b04ca4b7c2158c5300a207941338275181a32ac61a8c15006e02fc09b426782720be4674426580ee061c90982f905fa1a8409c83d303da495c35286a3063212741cb41ed85f233f403b813905f2086c039818705fa1a841e98a7b08be07b496f8275085609942158ce91922079402880c9076249ac900426580e6484c6248c5107f20ec414a41ed80ee0be4350813907a6086c0f69213030e0bf425693ab0632099c53d845f0c5e1a9434e86770ce61a8c34f923b034e007c06e80e703aa0d1c067809704ba176c203806b027e314c0f2813124ee099217cc13900ee484c00382f917ea344c6788c5904f60a049d58051198a32c41a7821d04c21d6c3ea870d0a82495c91d8c1b035201b405f82b3006601fa2a0c07702720be40038bf504f633141408cb1043a344c9d5921318b201441a782610ea6203c3b98cf1030e0bf4350869f07ae326406483b114c20c1c14982ab25ae337217cc18705fa484c34e86770d461a7c0398bbf04f60a0413382f924ae03540ba923b034e0b340d481b900324b5c1a5806b1392162436f8c0d0a820ebc1048ab300e61a7434d81e50dce480425084a908be1684665834f133d1b9e33986a30bba02fc607834f1341150633586a104320da42a086908dbf272435182cd04ce01cc34e8cbb1866304c6548cd1262200dc158821d04c2267c3ad845b0faa1c340434589989a31446258c031852303410e80bf006201fc230c70908bb202c3a8823a85f3484c133818703da1d7c6608c9519da347c65681d9019247ac10e82d300e6061c17e80dd01ce30e401b82f9242e098c22e858885f301cc2f386eb096e0be468b41ed8d420f5c039818705fa29ec22f84612426099c9d583f90d3a1a7c0d380dd01ce07b46448c8718560d3c10e803704c2162600b91c70eb507b634e869f034e039c91d81a903ca4eac909826703da03241d880af24021c3c155880f25ae1d0c0fb8141185a0ab461841ed84ce32ec6198ca92622087491881ec87f3484c6248c511896076c06483b124020aac15692d7189d0c0e039923b037206a492b9213000e2fac5ee921517ae2f6416a805103ca00c4181807f0e0e204438887f917ed0c0e00382ab055e4b5c5f34295a5be226414a8b8a84cb01cc53380af256233ca0f6c0df028204c209cc007027209dc13c8bec827301dc003869d0d3e07b40d3801f0b1227244b1869d0d3e069c00f858901b2495c0c382fd242604e418c826506061a94351849d07f109963509213030e0bf492b81390cd6086c349867304fe1a8c2ee8319062a0ca41328ae51a021a94351849d1106259209cc3c9050604e22c4c69f25c10c0e34e869f034e03740c382fd24261a9435182eb016e) (ReplayFast.packedGroup 6 0x3fcc7f6844916011d6e7f98d9d0a563fbc7f6851702a219542df86d512491d661e686ad0c220d5412e473180a601c43b187611016204437e87570e22016c67c80af086e1794250843487eb034418c81a907e91c2611d81e51b7a3ed4384816120c51c261b681e101a204f406e80e51dae1c2401580c5009e01c41d7821103520634399880b0dfa015c0a8850f20e11c2601580dd00320db40f080c5009e01c416a85890352063439987311016204437e87110eea016c057830d098241ba2c4c0d107eb026c04c821307ea0842131c0dd00320db403882d505360c643b081a9102202643ba8bc88477079411d8fd120ba41fc03781e106da0b7c110829b0ece1f5439b82631ce611742a09011017a06b438482b1208a0a04853454182be04f222ec06f01ba03940c681af1dd1098e83f82df00de08841b6829b0ec2204438881e104c6404402990b1019602bc25285172169098e01d815f0b1204f40d480dd063108ee0f282d504c608ec2a0900b0762117484381650ef239a476f803120163f140d680c900de49ec15982812081117680583b105aa421c0b2877908b91d4e25290948e9b026c39ac615058d117601d828120820874067900b01923b7c01b845d0e5f0aac393d28f0e4b02742be81ce8dcf14c48bd454185aa03540af813d003203bc072806b0a8239a48438edf006202fc06a828120820874159845d075e0d2c373454182be04f400c858903921c9410e85408e4b057c09e801901ca03bc16a90871dbe0354035828120820d2c84d80370dce0ebc1e686ad212a033432a845d05560274306861117451176183845d0eed1b9e10c83690da214ac8bd438788ba1d8a11dc2d500e208841c386e70476390c7d082af0ddb0a5c3b088110eea1bb211dc22105aa08ec73e9017017e0abc0d687088e430abc73e471981ba039418c87178e2e06b40d58e1a8e2f39440d78ed08477088411d82af055a1c4e1408e548477059416a807106da0a6c3b088110eea1d8c40587510dda394405f8709035e08ec01e8ed08e1301c41b6829b0ece1f543868319000601fa376c2d50dd908ee0d48e51035e3b44072811f068608ec80146e78e123f7c110807105aa0a047d382ad0dce0a5a384c22100e20b541b6829b0e120c6406e80e10e26328c77a471382ca04f2384c0cf03524a3c15586e68e0f405c0d58ef48ddb03241d883068dcf1d8440887750dce0334064902c8dcf0b541838309076240c425dc65520590e1e110807105aa03540af813d01ba03bc072838709761b9c7218ec3017e0abc0188013852e1d843b388110faa1dd4386830700fe0ebc00946e784420b541b68319035245e43738e7d035e3bd2373c28106aa0b144c786e3855e0ab472a44bb82be04f400c80dd04420b542c481a9063212ec0f4c1e90c5f145c7f844bb85aa3f7c110807100a60a047d382ad052e1d8440885170e223fc425d8fec863301c40f0836d063206322c4c0d522f245ac947809b0db218544b683d284c70b5482d8fb503c20db41319005076203241b682d50b12418a311c0710e921d143fd88110eca1cc49cd458980e20a0481e821f055a2b4c14d426380e2057c09e801f0032037407780e51dae098c72e80bf055e00c40d783f9a5920a62131c15f01aa01ac131917922d64a3c04d83f58db24522131c43701aa01c40d4818d0e661cd440587fb0f4a1d9414d8299002a001410f82ab207a0274140847b068e097420383f520d507960f2826320d242b48448fe500de0fe2256d04b0502432a215c76310161d4411d43f9a1960fe406690f687f308841698281209643f415682970ec2204487b87750caa0c22131c2631fa2417483f8f5f00de07841b680e300a60b7c110834f0c5d098e16a826307f212b42154541a0820a0484344ad85aa01c411084ad1e3638bc1b6829b0ec6202c3a88f6d055e08841408f3b047700cc11d44ad869e0884038805305aa12b472182af240912b61a7822100e2014c16a836d09590fe616a905b1f6a3d0c72e807103c20db407180bf055e0a643b0876710221f543ba8737031a06a40d681af200a3b5c06a8169060e0ebc108426385aa098c1fc842b9f8a3d4c0f0834f210e038c029933700a60a04566904087f30b541fc8f1b069e08840388053240e1d5c4058763052e0ab47d382811fbd0fe6110807100a60b541b6829b0ec61d843b3880b10221f543ab87750e6e0fe40668ae11f090fe61b681e100a60b549038295069e0fe41408f2d1e760ec49aa43f98a82033c947803b013618544b6430b83c2014c1a792ea84c73ed413180cd20dd0be6028920c84c73d0c07181e120b60db403882d504c606a40c687350ff61d9414d821f207a0a048314263819e0b54947842b05561d844088775061241d432a906e83cb0be40f29069215a3f948448de31eee014c169806f0442077c131813f028e052c0a1902321f23be4068830a84c7038c0ef80c5044201bc1698053097e3be42c4826307f2408a131c0d123ee0aac1314589897e3be40628053038a408c269805f21ee112487e44d381c6077c37c880f0e424d8225fc0e303be117e0628053265e2eba1fcc45f052e1d8c3b0880b10221bf4388877507f2017a22fc147018a0b4c02982ab055a412c02280a108f643dc1cb90fb0a1204cc87c8721088e203c3d54397897612942d4870f101e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cb21fac1d7035600ac1fa49a987c2107a4d1c0430252047c050801f235609724d0c3c106d21b1c1d3499f843e00b44c7c29726ca015a4b8c033043e25b603f8967a47e0a5a4b2cb270265258e03882ad043e08ea4aec79f07690f961f383e50cfd24b602282c3092a0272492c2c311d623ec180892291d70114161809d0c1a2512472c653094e1342461c2f70d720eaa2c4c16b0b11226609e80ef070a221e1d283a705ee220e36586890b2a1afa435c6f9106b49a409948178d9e1a62409c03b01a2057c2a0806b003e03bc1c2834710260b0c35683c704321b2c1d3481381a2027412e8611080e125a408c387052d017e03b805e901f06bc3fd480d8f8216b2405c25d100b173401247fd835202623a9c5b70ea642622c4c043038a16223fdc0e106310e5e06683968ff3078c91a4263809e098a11dc2d1047504de03681368feb014c90b47efa2fe146a18cc2db06311fa60638d3c8fcf129491647e580da4bba3efc69f23391f760ec93608faf01b49ca47d585b249d23e9c00722ad1f3634f919880b7013c02d4057809e015a02ec04f00b901660278058831b01bc0c6426180a60982041c06d0105021e0368086852f01c414b418f80de063a0cac06f032901fe036807e88cb01cc232419180de0642099c051026504c6028813088c701cc231446780e6119a040c06d010102160368084890b1324242429b80e20a6a14cc0710531064e03781928f8b20343f24781901a1e021efc81307bd1ec640987b08dcb202c372475190161d423e1c80f13511b7640786dc8f53203c3fa47a1901e1ea23cfc7a10f3d1e363d0878c8ee31e843b847418f421d02396c7a10e591f063ef87dc8f7f1f7c3e647b58fbe1ed239fc7df0e7d1ece40287ee8f5b20143d947ab902e1fa23c9c7930fad1e9e3c987c48f4b1e4c3e047a38f261e9a3c8c7d50ff91e3e3ea87e68edb1fec3e9474f8ff61f0a3a4c7fb0e911b8640886e08dd320443a743df8f460f7a00bc6e9002d1b9637280168dc31b8400b46dd8dba005a1fac0c3009e0fd21ccc36d03c20b6c1cc4767809e075c062814d005606ac1fa446980a611a23b0c0e300a249621edc1d707b51d7e2bd91ca8eb71a148ee47598d36478a3abc049232d1b1634d86c48d831a6c36043818d3e0e0235fc69b0d7d1b0e34d86c28ac71a742b145658d3a15922b3c69d0acd158634e856087071a7c1c1437f8d3e0dfa2b4c69d0ad1099e22b82668e8f001c8c6474582b61de239bc68323a11cc602091688e37001c5ff4719800e2fe2388c00717ed1c3e0038bf48e13001c5f846fd800e2faa376c00717b918860038bde88bb001c5f7438f800e2ff216fc6cb0d59017e02f8d1084772b4c14b41e58df6204438d80f882bb1844356405f83ca08ec0ae805f1fa2417483f8e7300de078416f836d04420a6c3b387d50e6e117485380af20220f6c77482d582b604f2057c1610279017e16a80af00be3ed47218fc51f4201b415782210dd9017e0f0838f00a6017c6e38e692016031401483b1035a0fd40a983f98a1e425a1fad2f300ad017e16a822100be1c6409e438f80de0b5482d8dbd200a39741b680c5035a00a415783f8815f336c1cd82d500e202bc7618fb51b3a390c01580530442031415782970ec61d8440588110dfa1d5c3ba862f240e0c1c09f838f027a008439840af80e20e6c16a81e106da0fd4110829b0ec6202c057813d027e05843ac40af85aa01c41b6822105361d8440887110ec6202c3ab86fd00a6078401080dd0632161c06280af19f212842f2862100564ce2310c5e50942386c01493388b0f35d40d78d6087eb01c472e8ed7055e03840d7829905fa06321cdc1570ef105760f2815d1fa2417483f806f03c20db416f822105361d9c3ea8737214e0e6c80883db1dd2056c1ed87791dd10f6e03780e1035606321cdc161027a006406e83f482bb057466d42638b56111c90541e9900a1db20aec23b03ca07a4131870900be36747d0870f1d86056c7ef405f8442014c09f807105aa07841b683db05361d8c3b0880b10221bf43ab87110e8a1dd43c7858702ba056c86e90171bae030c1d881fd24fa017c67c80af0736130c2d3844b0c4220522c3c36d03c2014c09f807105aa35d47688ef5018a0ec40fe927d02ce02bc02f8cf90736130c782844b0c42161c40a470985aa36f47da9005018a07841b683b10e123b5c0ad906284c71d6c1318d9d1f421c3c3bc8ec28e1f0ec40ed80c500a601c416a814d175e1be437e880f10161c3c3a38777015e07f493e84c31fd9098e1ed877904c50f6e16a807104420db414d876110221c443b1880b0eae1bf437281e100a6038418c81ab1b5a031401580af19f2005c02d84a10bca0f6c21b843484c70b54038822106da0a6c3b088110f1e1dd4388876310161d5c0f080531aea3b4406283b1015e33e493e839b0942179432686210d5e3c2c32480b104c604f23adc2d51b7a3ed480280c503c20db41d887090ef23b5a384c14d0356188c0fb41e980e20b5411d81e50e1208840f4813f02c2055c3ac880b0ec60a6c1b68fde8eb31bf46eb8ef50c5f03145d741e984420b5409e801f0032008406e80e507ea3b0c0f48fdf0b1207246ce802b018a0884068807105aa1cc414d829705560ab404e8fa708f61d6410c85a31fda1d6c1c6830122ca18ba3adcd9d0eb6) (ReplayFast.packedGroup 6 0xb443b686df21b639f41578029052e299c3b1930924121c3402d84c70fad1b7e4d580c504420b441df8745127a1c1437c86df055e00a43eb8a6700b6131c69446df8442014c7458e2f03be038c0a58e8d0f7601c414d8765170a489497e818d094a06a436f8e8e935708841688a831cfa0abc4d59211052d2a0e11082d1077e24f44d58e1b02860544717850f1d1926ae37c8705018a0abc01487d700fe299c02d81af098e3c0a3b6c0c504420b444d5876c936f015c0148e7c9357031416883bf127a1be402b932d0052263e74584491d2124f6110921110d70a6c3ddc36b074912fe062862f00ae00a470d401387be08ec0628cc304420b4402f84bf002604fc0b5876d9cfa162e1578029131d004e062822105a2004c3dd8e7d0442014c03883bf0e8a086471785a303be052c74685b71d163a3c252877b0e2a4c243b6829b06d6162c35783a68f77088400980c51cfa1d1471781df01c63a443dd84491d151fa6062822105a21f5414b8a670ec617ec4d544bf87be08ec66187e9027e21ac09f816102f223ec1578e1b097e38ba47dc22105a20a5c3b19209136d1fa666182210476017c00983df0fd239f2009c0c505a201c41578029002521ae11082d11cfa3bd4157862f26ca0a5a3f4c3bf043224f410847e387821a3c1b447bb90d64cb2372c36b05fb063417e829a85870d0c02289a301361d5c09482c3070a15e44d086ac87bf325c11d8cc300be23ec1ef805505191446114825c87bf04fc06880c500a60b4403883bf043208442bb81c507be226437280450a211b9606880070056050c0a88f870b6e16f47c28f890d5a078c252892d1efa4a0421e920900b5144606880071d52052c78285bd1e061ab43dd847b0b46001c0ef814b1e0a16dc2de8f070d5a129424a87c31dfe1ee43f443df81a204fc1df8211038a086411082d107be1be4908829705360ab41b58ed5074a0e9c0a1815105ee1b2c79d90530b6e144435f43df81a204fc1df8211038a031454180e10056050c0a8805b1a5210f41ef82ad1e76143c82943df8442014c16880710faa0a5c53387630bf61b9432985e907be1f8a541c0c504423b5478182ad005a1f54533805b0bca194c21b843d1e163bfc53dc4b714c70f8421a499fa1ba111c86d48fb91f6267c67f48e5818a111c472499f933e01140b5816102f2034411082d1136e1be437d9211244e0a5c15580990352298c0708a77805603e2531d269135e3aa24dbc0c50c5e4cb478284471e05267e4a29049128a05ac0b08ed5097e3cea47dc8fb19fd251606282d1055a267a47dc0d1000e088416883bf043208442bb81c50976249447d86f924220a6c1b582df074d23ee06889250422071410c8577018a001c317932d0d5a3c0c2de84471e0912ee25d82ad195d12ee062822105a2267c14b8ed50ec64824317423b9986017c11d8c9711f62fcc67f828114ee4a9a1e3ce8b12e2414211dccc3047636b41e380cd20590f1e80b82210502400c81882ad0976299a11dccc3047603341e38df692470e9c1d2868910270bdc35f43c7819a017c1e380cd10260ab4828481381a203343ea8305a23e179c1709120847708ec1828bf28f770b0c04e430580be330c182828114c60aac01d80d1258204fc140806b0f764ad40e492c10502340440947bb9dea3db40a2845121b90c16143822105a24a9c3dd81c5052e299c4d88763136e273211dc23b060a23ee05f80cd1d150c1611d80cd205a03346fb805f019a0c140e292a721b50c160668305055a41441e3c28121b50c1602f8cc3078e0c12390cd0121c21ab42f388c321c50f1e14080cd21b50c1611082d1052e1d8c59380a5060a057c0ba8ef51eda03840994305850e0f1c18288fb058e183c4a243c7877e248a11dccc300be0f1c64b822105a208ec6b082af052e1d8c9848b270e1a1c841cd8d8b135f077c475c0e302651c866b0858711d635d211dc9af04760a043908a638442298c533423b82d20354110823b075e084453bc1a914e308843718a6705a227344b88e910caa3a2a4d7c9af050233fa170c2f705c126be06a822104760ebc4d78a6102ea33fa530c219127b15dc0e9423b80e2258c11d82af1ca923ae018807e878f330c1e38a711b5a29d44758a61055a23ea475c8eb058e184c49e474d819e010c3a64a7582de405a538c22100e2034496081c5055608ec1d7821102d205ac6eb43c7878e325a533c2d125420a5a530d00311d70a0480b472f8076033c03883af0e5e08ea1e3c3c717e51ae617b86b907511dd635e83028de31af417b83aa878f017c66187750f760f1c15592b5040205dc01d80d1013a072453190e121ba01a468090db088a1bc43068b468de31ab44618663168d0f1e02f8cc3055a00ec06882ab013a4ad40e487bb00a6034401d806b086e11ec16880711a0241248708a6111d61ab41e382190b4616e486d90df09ae078c25286f08ec311a491787608f7b0bdc05b47bb80760344155809d08f60ab411082d1077e0a040ba9057043201ac2d1843720a2195426b87bd0f7649745c2929f0536179c1b5905913ab0bdc1d24775998608841688297170a1dd418489d514c74384530c65521b527561688b850eea0c2414089b11392273682b865520a127261108763136f1d4401b823893633c2432a8f02935f4a9c67f49ad86d60ebc1d249aba412)) (q (ReplayFast.packedGroup 6 0x6a407c41f7998605ec387805f071213340fb8d9d04c23b0c3a28f1b028e07644a28fa7058606a40e584511fe5098611082d1029a00ac31789450df21bec7d392552422489c0228261052e0a6c155809906e206a43c380f90f02037c1a941f7899a330c0bd870f00be04d40fb80190086011409e84bb029a051c75444c185a201c4156802d052e299c3b18b8524124bf4260805a8c930b44038829714ce1d8c5c2920925fa130499641f783ae032411082d10c921d143a68f8b028e038c4a2905706860b0c0d481cb05fa07dc1b58057134200bc3aec6ad125a443a3a6c74503ae0324110805305a201c43a681471f0a112432a8a670556027423d84c30942129c3de8f8c8e9b1d140eb80c9128a1fa41558099013a06a42be845120a23cec224874b89a64cb2228c0c9068607dc996931f0892112c886911d125a1ee20fbc0c904420b4437c86ff24221d2414d81f706d61142324cd3303d61924372c14d02a6051c782850f1d51192639287e8899b330c0bd870f00be004c6ce8fa1077e0864108858903523b0c44c802b1e36050c06f81fd83ca18ba0bdc0cf00be07f482e8fd120fe42c402982d900de1d0c266813f02ea05bc0bd90111dd242cc0eb80cb0c91133606787431fa201bc83f82d9044242dc266901103ae032c37287f4899b033c01d90b700d610dc83f82d904423f441df92a7043207140d485a311323ba47af80e103be0bf41b586e50faa4a7c155875d013a1e9423d8743099a193c4ea90b88e87128425380b705ee42e2372c5e705c242e20fec1fd19b519260d585ab0f86490a261c7c3271d0c3625084a7016e0bdc84e41fd83fa3ed47f68221019a0a047f98fa70caa1b920fec055026907ee17b864882cb130c0fc4135802603240eb8cc30442014c168807100be04d40b280b1019e37dc0fd813f02e637e42d5830d0ef61f0c9848743053626b40fe430d894a129c6fd8dff0d7a0d841d541fb8e8a362c07180430192075c110805305a201c43a6877b0f864c243778743052e0a6c15582ad06d60c146dc83a506860ebc4d1830d0352194c0fd8dff0b521d2a3a6c7451b16038c0eb822105a212942538dfb1bfe1af4182c3ad06d60e1417e8331067206a408f416580be330c0098135008603240eb822100a60b440b2874d027e05cc6fc8df700e20c142d5877b0f864c243a1829703f20aac3fe474d80be330c009813502ca03240eb874d1bed1ee63f186ac8eab0bdc322474d8e1e010c110805305a201c4182877b0f864c243dc829705360aac156836b013202746dc81cb08f60d0c4d086ad125a37b46fe865508761342393c3051bed11464d083af124a1ab2182c4a1094e1ef46ff41658e8a010c0eb822105a205bc035828102ca06a447582fd06d61c9c21b80c90442014c168807108a20c143bd87c326121ee414b82ab055a027482889cd0e99114606482d10eaa1d7492a8b850f4a1dcc14b82ab055a027482b905108f6195426b81f506190c164d580c905a24a7c18284a70fce3cec0a4845120a51f9e11082ad12c6299c1d787e7074d26ae2528f850292114488e47e7860a195489486bd224d1c9e0d4828100d623ac21b81d70442014c39387e691d70884168800301c63cec409c2ad10211f9e06482d100e21dec3e193090e861ee414b81f705560ab4180809d20a21d3623d84d08e4f088416884a10e4e0a5c1569051094e1ef482c47278192075c3b18765164e1d240fc84510fcd1b961568a6682cb1d3495a413583ae08841688135027e05940678d751bee06ac07086e50e4d059609a816517e51cbe0eb87630eca2e1459392250e924bf40c781f90b0637ec09985171b151c9615587248477129c329877b0f2218b20b2c13f0192075c0f5822105a200ec397816510260a5c14d82ad06d60a0476a8f3b01c20e9c82882ab013a11ec15680c900a60b4403883970476415435e9058902703240eb805305a201c43b18b85164e497497e929f0942204c07080b705ee04cc7c685e71f15204e4758ea88fcf128405b82f70fce129c2d591248fcf04cc7c2476d89423c0c25387bd1e1504d60eb822105a204d40678d751bee06ac07082fd06d61c9c0a0814f1b16143c6fc4727816203240eb805305a201c41d283ad075e07dc3a187270f86194c2528dff0e971af46fd472781620b443a587430dbf1bbc92f893c826b07ac11082d1026a1b7c14b82ab055a1c9a3b4c81307491b7e1688053019201c40eb8b8525fa1b7c6ba8df70282053c2528d8b1bf2142c6fd46df8ed21e94064803b00d60a0421b876d139a3b548288141029e1f9c79d90530a16415209ac22105a21b7c14b82ad1355005e07d8135002d26ae15581eb0e4f1c9c6dc80450e4b1c9404c472783d600ec393476d819208841568a67139226c236fc2d100a6032403881d7170a4bf43b28749244a1b7c6ba8df703560f6c25284a703ee0dac6fd8dff075e1db236fc22105a21d8c92e929f0eca489406481d703d6014c038803b0e5e0a0436f8a6705560ab404e8ed520ae414423d83db0bce0e5c1b5905920aa1db635e83a68dbf0b4402980c900e2075c5c292fd0eca1d244d881ab03f2130c69444bf838a0f7e0b582108477014c1688071094e48ca009cc9707be08ec0628cc305a2017c00980b10dbe04fc105893d0df2015c25f802902d639f236fc0c50442) (q (ReplayFast.packedGroup 6 0xaac26982968dc70a0c86546df8506437c25290da8c930c6c95a462b88c206a466182d9044201c402984cd0c56378a266ccc305b20884038805300261334742862b86da07842c4c29b09a72e1493192fc899b0b6411092b505560a5c3b18b27063645e414190cb06163db2230c1a919860b64110801305fe11846f18dad06da06ac14d8d750ec60e0c593891b0616362c0ad8dd688c30bac16c822100a613342308e8a899b06a426644c183c2075c81144bb964e0c2a17fc01305b2088402984bb0422004c1758071098211842668de305fe37fa266c30f2569130687b8df706da45e40ba8295070629ba25dc311079239f495a8dd688c301c47428e9305ff0db40f084a705fd117e014805687330ebc1e4839907360a52228c6cd0d8110ae2bc86ac87eb0b6c37c80570006001418c42db86da0b6c09c921107ea004414d43f987860ba40699221008a0afc0e4809d065e183435686c907550fd61b681e103190f1e306914e872f087c40842c3824204a4074834484c3149426c91e0846f013420d421d8bca10d20fec3e5083d05ee16985e70ca218aa046c2f722ed004e0098cfe80bf1c8494f4013802633ba01bc2b112e1004e046805f19860b4c00980c9006e3f147218221055e0a5c3b1920902f63b0c3a28f1b03fa3674014814700ad07f67e2822105a6390c1578297050210ac7d3417b819206c401881fc806f00dc66d82d3044230640148260806f032401b8e691b8e06b4140817b006641020bdc28120820874159817a806f00dc11081d700de03240f582d300a608dc6b082af052e2e1497e80db0e4d08de11b81ad01920abc1698971050232ba11bc713019208dc4b181ef14e1059605883a4806f0884169805302ca0b0c01b8d611b1600c43a28d74806f032401b87451c5e0abc0d6897105023cea01bc0c903d600da0b2c22105a6014c0b280e300de03246b082af035a1cbc14b41658442032416982810dc6299c0b281ad12e20f1c32a905682cb3a2c72a82ad14ce195474840378e2e00dc0b280310e2505960f5871703ae01bc0648e1b1e060abc14b8a670eca2e143a4816525f900de1568971006e386a161c22105a609846b0871304420b4c4094261819206b40fec2af12d9004e66182d3011a017c0098fc51c863e8411082af017e0a5c3b1930924121c340fe8d9d0052016c3eb8a67098e3fb20fec281254e3e9c0d489708027330c1698053011a017c0098e69201602fc0fe8dc7058609847a987451dbe05441fc4261827e01bc0ef814302963b7c84b8e6900520efc84a83970f861be4130805a872f33742508753094e129410a909d2132071c3ba42c383fa371c01480bf00ae1bec91382c31ea61d140578edf01ba0c360d780f8858700a4131c0570df249a44d741fd817e0a04953904103520874159803302f7118403f408d80be05ec387808d20ba3f4483f8dcd04c6404416181fd21610b0e0a681471dd21d147af41fd8186075c1618f5f0e8a3ba401580c303ae01bc16c83f500ae0ebc37c81fd016224f2161c0e3106a1be49968449216d098e7e8907f03ee16247af8ee9028600ac03781df01a242c40fec0c705b2014c02b86f90e861f0a046c17b0e1e017c046905b1b8e014c16980c503fa3b7c2c4900b212a1d147a981471f8a077c03782c3061a129c25280b1213a426435e83ab075e098c28490968587051c3e186f9265a0986224909a83fb3f14070802b04c2402c0d5814d03f909867e280e103ee3d4c0ef814308bd07de1df80d10397058444c8218826b00bc02b412b87821ab2046cc7903ee034413080b919860b440bd870f00be04d40eb808d027e04ac3a28173039612ec05c80b122461f741cb826283971d347c2412b827e0b0c0eb80b901620b4469481cb025611441318447072f0ebc11d932c839704fc06880b905a201c40bf8ea9039612943fc42c381620b443b3862f075e08ee49e86f883971424783408d83ae02e41108053099a010c3a2808d02a6051c7c28f8709823cec11d82ab0dbe072c1cb8f7d005e3e2c05c80b105a2112432a82c300b50e5e1a184f5024a007c12e85d90f7108ee1108a670caa3e2a046c4cd0e8a010c05c89450e4a192425d823b011a3e2c3a584d300ae4cb401784372666443a182c3e1083508ee15587450086075c05c80b10442014c1688071014211ec1cb86df1e76415407183050d5e1af411d90588dbf0d0c4d146498e8a1c9415589450086075c05c822105a241447c2834301c6268c0d4808d03960bf4269836b00ae4cb44d0802f086e1ab488685d904ba135e011841c899b34a43728d33097702e405882d10892195499682c38df21b7c380426180263e820fbc1f7027e330c110805302f6017c1c482c3019212ec6ce8fed04c23b0c021874502e63c6c7f781d9088e16ac324932d05561bfc04c8749262d12ee0fb82c3027e330c09a84cd0086011425d44cd827e13343a281730e4a0aac04e847b01921d2c7c28f8b1f0e1f7432a85ab265a4d6426b474b81921f543a587dd8892111c89147d581921d3688f911d09a6112c996472583ae0324110805305a20a5c32487631f0a2c9c07187dc899b075c06481eb027e08840298d290e4a1922228cf0502ce3aa2161c13f198605ec0098d9d1f4225140b5816102f23e9c7618f1b11f60114015862f01be0aac37d8099244e) (ReplayFast.packedGroup 6 0x55e0e2815680bf02e4053823d038a017a065c221014e02e406582950b0e358405e8dad095a072a14ac283052a39f405e9016852b0a0c05c83c3052a057c5309178852b0f0c05c8e7d05b612b47b640cb852a35d405380a50196375c07081f71b16088423082c186d60be414d42958172029c11e805f035212b41e182e9050613047b6405f85060f0c01d8221042e4ad404d857505560b0414b876324ba017a11cc239006e004c11e80cb9b5a032c6fb423d8506405c06590da847308e40098cc3006e029c05c82ff047a375c053827f052a3a14825803380660ac41cb429584420db414d876324ba0e6c14a423d814e0a0c1cd823c85ff03dc0e282ff0726375a11cccc3002600dc05c80a7047216246618221002600dc05c80a704720a0c6f187fb1ae90e4e2698283047b08846f18d8b06da0c2c4e8829a84730e4c38383931bae06a41cc823d22f2192411c8e84847b088411e8e7d256a0aac14b8763219612ec7b6439387260a0c6ba81ab1b590e4e0d484d3050608f66f18d8b069e1d8211dc6390d7d00de01b8cda83b70a0c84340379986004c01b81db047a3f7c1de827d1f4e0ba416c823b265508f61fa81e303ae08f42668517205d08f611e839305d20b641e18468847b0e4c1fa800708be08f406981e303ae0ba438e902e88bf075c17482d926561be449e83c3202d0e4e17482d9077a24f437c932b07264cb21fac3f508be33fa234c93d0df226da22fc2e9077a09f416c823b2656015c0148e5487f30ba41d243f599fe0fd437c82d90442484414d836b0b050fd69958057265a009c001802f0726034c17482d90442412491082bf0352027417e857d06d60fd41e2832f0d920e9a1fac0070eba112486d439384fa415c2249050847b0fe482441db806e330c00983f51fca076c11e845f07261be222fc45f1c8508f601b83f50026330c0ed8e4305b20884250829705623e9c13e8fde83b73f9411e81db1f420e4c37c932b00ae3e9c0159221038a3b0a1c9c2d904424954908846907260a6a11ecfe50dca3e847ef82d9044208f437486f90dfe4954908874908d24d6c14d46e9a65609f47d3423d844206a49108fa726561bec374802d04791b967ef83c901a63f9416c8221275a3c6c0b084d304320714761802b00ae1be492a921108d20a6c1c5839512521b8e34486cb0b2a1b0a36fc029087a120c315c05925da020226ac7030f4a1352311c04901ca0d0c0adc15b023d037606e8e7c8a8338bc4078ea889a70f240b0821087eb0fd40f08d1087eb330c01b82d904420fd4250829b06da3442250c2d900e2014c3b18b852412497497e8057265a4a7c250802f005210dc2f28a631d110fd60098cc3006e344416c822100e2014c1b683f5053606a43b18b852442482492e92fd2656015c996929f094200bc21b85e514c6413a11cc2211cfa0e6c06ec80f1de900de661801301ba064416c8221006e035c06980d91ac236b40d681d70472362c6eb87450b0635d41b580e105f908e60eb82e905b2088407182fd06d608e2230c2e9047315046eb403785b2088401b82390397362c6eb83bd0e8a160c6ba836b05361d9491283db039636b211cc2391bad0f7e1de84ad03520f7c2c34239877a077c1748727097900de11c846105b20a0c01b81ad202d118616c83c3050611848bc81a9006f00dc13f904888c30f0c16c82db006e12b423042db835206bc10881691de908e616d823909a5160e1748541877a0e9211cc2db0e2e0ba405b823903ae078c25a902e84730ba405b84a100760b64110807100a608e43bd81a92612150414b82ab013a15f40e780e514ea04f2269c71709a60a0c26682e9202e150616c807100a602dc25084bd075e4902269c4cd05d21b92266c1d703be3cb216dc2db07860ba4260c3a50a8203bc1c244bd85b2088403880530ef64c2443542db85b606a426684ad87860ba416c822103be038c3dd82fc85b70ba49538f6d05b2088402981df1cfa08e603884d281bb330c16c822100e2014c00980dd01ae034c06c8d9d1bc636b46b084c11bee0db40d6862305fa0a6c16d81f900062e1438292fd097a020206ec01301ba06466ce82831fbd037666180130322037411c8bf305b200dc13f82832091118613f8f3a84730b6411081ad1b5a408c1b6829b0ec61d4413f900300660ac411c40dd84420e6406e8de3101e25046ba839b1b15037616c8037095a0b64110836d06320a6c06e876324ba150414a439980ea0b6411081a9035e0bfc6f1858706da0a6c3b18765164e4c5418583991b16055e0ab821085ff1b8c16c822106da0a6c3b1876524ba4c5414a917907920e6477a429585060a54234419199860b64110807100a6118417f84c10c56378c6d6836d1282188c14d8d8b03f21d945c2922525fa06442c185171bf518ae661801309821b8c16c822100e2014c1b6894105362e1497e84cd0a2e1b7a266c2831ed90bfe2308cc305b2088400982ff1bc635841b6831912820a6c0708d8b0eca35d40ab9315038a0e6410842ff88c2330c11082ff1d0a0c644a080dd0a8238ba17fc4611986004c14182ff0c56133217fc0130506118466182ff0c5707142c4d0cb04420c640708ef488c3004c66182d9044201c402984610c5613043898de306da1622389c7130e2f0a0c73e471389821b960d482d9044201c402984d3a56a)))) (q (q (ReplayFast.packedGroup 6 0x1a420bbc0d502ee01aa46ece2d1d423d7478c81af0dbd2356168821f055a0a5a466c4af12e1230675685091d5d22d61bd82ef074922a63e587b30c3a180244bc0d301392206149861d212121862be809703a921368a186b28a87150c8c748438b5e1f0440e482986ba0d1a3fdc36322e51d7608683468dcb09241a245c7822a0d5c1a345838ae61ab2260c57309f104a6073819e824704a400c81228847187435a44058b061fc426085830fe21fcc3a0806f00da108c42181b701ee1ed42e388cd0dca101445a44c18e7e01b4211884300de06d4470875d119a07c426045c78e7e01bc0368423108606dc07b87bf0b8e238c039877b116a2494460475d91c214dc45a44878ce2470a211c423119a2384368875d12c5108e45a807300de171c471848711821dec3e587ad0eba15ec21184048f6f13e433c85da880b1edc039806d0a020fcc202848b11511d764708527116913062998828890f23842b8869d09821ab436988970da223342e388e3090e01bc03887fb11020e341b987850f2e0ed443081f50eb91fee47085710d3a130435686d1119a121c4cf806f00da066c602476b85de0eaa260c4c111be171c471806d00e21a9c46a861311d621343f987b311ba1dc440d861d056a171c47188e105f60c0444b836307a60e2435a454189b613e2260c5710d3a263a243c5710d3a238424384c111bd121e2b8869d11c2171c471806f00e601c42a086ad0da6121c44b81d3033622041c683730f121ecc3fd45418ed61504466476b91c222d429b8924890f23842e388e300e601c436888cd090e213404b88a90b121ebc3d587fa890f238436988970da22334036807106020ad43b5876f0f8e1ed446a84871169267e2b8869d0b8e238c037807300e206fc46e898f11be1fe430e87f10f6a1624454899f08d61904641499f9f8a3fd41788642931f2384260c6cf09821ab23dbc7b7116925c61f484348f6f25c435487b7039525c647089638d0a1a4447047b78f6e258c45a496d8d9e1ab24b1c41111a9228630586688f6f0fcc03680731152228445a848b0f6e1d0407b806f00da06dc42184238236218220cc419003a108a49ec6910cda1772450c8a1127a22d24a0c67b0bc124f62e388e300de01cc0368925118220142bc857311522334262877b0f961eb424449258ada136c27d491b89b613fa47dc38d06e523ae2e388e300e601c430587fb11bd226612b834a90d70d5c1a645c18336074a243c5c711c601bc039806d0b821dec460856d09fe0fcc2058411114222a42628486906b104427f47e38fc61fe2409c40b1023136427e480f84a20d32405c6d50d59201626c84fa8ffb10442f047fb91ba1fe630e86048fd31b6410483d48fab15c43ea47e78b9a176a3f1c7ab0f5d1f763ed85ac8fab066c2b147bb881646a23dcc5cf00491dee2c285508b8301bc03984db0b811dd603484548ecf1b5c19483d88ec30bbc1d4475d821a20a23a9c1f50b651d4608c84fe8e9b173c40245c78b8e1b1c470474b89b615823a4c19b064b13842b1431386260c922e3c5c711691d0e31d80b68b8f171c46685950dca1cbe29185be8e4f148c2e14725840e02da390c11b06951c5e18082b48e2707a43c4470784a20d12374c06f00e6154a372c573116919261c483b48be32c7c39d45c791ba171c037807300e222d4303856d0fe223043df85528b8f150434d86ac8b83154c46045418a82130446f458b844a0a8a2a0c5410b051626039806d09a5160e03980710c0e23722a0c07300da1fc43da85410c2223522a0c8a909a7132424444cd80de01b40f981b48983182c46a44bf85de0dec1d644bb8f5a1cf2256c07309561f0a250c0d1016d11a62b7856688c311d423c83e322c5117e09f817900b2111c78f43f5818e02ec0628e7487bf02fc2408035026d0f3e2bb81d4877b00ec04d43998b320e5e2708560872703b40cf436d8ab6450218cc5c70d521702185c0f10662067a17fc62f0df6489c01580df01f90be633f822910150b6e06282d90442162a160c44720dd0a56270856b0b1e158211ec13d0a16061211cc0e70372067a0edc19f034603cc2b041918bd617c433f40dd8baa19fa053c27d1e7502962bd86ac80bf0ba419740378b2a16fa019c3ed07d619fa009c0370066004c6e380c72129004e00981db006700dc01980c71fda00dc01980bb0186029c05c8cc30026017c72880a501ba3a1473e83c30e8a05ac7178211035212b206ec22106da0a6c3b18b2706160e6c71740a59c3603840528e8507860ba4015893d0df2263c02e40a584420db418c829b03521d8c593830b0a82134c06e405f806e00cc06380c3014e02e4661801300be029481682e907864b040e284bf127a084415f90490df205b4016899f00b9029602f80370066031c0618cc3014e40b411092c105560a5c3b18b27073643dc1858f8480bf00dc0198cc30026017c06380c3205a031c05280a721b63c0c070819083ef0f9420d419183ee0f0c17482211f0a0b041d2405f806e00cc06380c3205a00dc01980c7014e02e4661805f0025032e1e786ac80bf088487b8f0306da038414d83190ec606a4593830b1f0a134c86d40338026064401b80b91986004c11c80cb00be00cc6b080bd1b5a375c3a283df1b1500ce141827f0065072e26c84f88067029c73e80332091017e065805f17e5) (q (ReplayFast.packedGroup 6 0xbcc17482ef0b361aec10b81a92382301437086ad0c5a04bc0f2802f1f7e3ec475d8fcf1fa201c411080df0056005a0f2c0511ad636746cb8d951b36037c03982210072005e1ee8016825f12448ac402f818a01440f28ec11d8e3b2475c8ec31d6e00bc22083dd00e2088402c86f9095a04bc36e41e5818a037c17f802b1f723ecc22081e500b123562ff8c788eff03c41bc81a70b360e9a10fc0df01c63842016c67d02f219c40b0851b03da12d40b5802d043e1dfc71682e9016d1dfe338867d02f2058428d84b502ea12841748d830efe031c7b047f7808a19dc33e867104520e9c19c87628eff05840ba86710cfa05e428d84b509420ba46c1802b077e1bc47b482ef1e9a0bcc7a082cf027e1552370c5b50392085a2aac0570df2495494f85e71ecd087e7508e0f05d21282016c3bf0cfa05e433881610a361bc40f684b502d605d409f8677016e0b3c17982ef043e3a747078e9f1ad23acc062802d042e16e42da86ad0aaa0cf2016c3bf0de23acc33886770cfa072419e8027005a00bc2aa8e9b1d4e1ab411483e10d76009419c83a68aab00b40178e9b125a3a9a19ec0570df2495494f85e71d61087e0b0867d02f219c428d84b503da02dc17782f3059e0efc3788175027e0e2410f83a712c61abc2cd86bb042e0cf426ac0f1034d0cf60d4855509aa0cf22aacd571c5603e4714433d835219dc0e486ad067a360478b802b0aa918b61f08047092a02743098420867b0cf401580f91e2a155607081e50056237207cc02b0c5e088437c86fb2422489c1a9877f0f0a155414d80f901c20dc22aad19518ae17fc631433d9b2235fc1108d8d0ca6129c19e85ff232a362a19ec6710cee19f431687f7170a0a5c46a82ab1afa08a4022833d013a184412e421f82c219f40bc86710a360efc3788175043e135606680c51b19087e19b833906f20ddc1b586710cfa05e40b0851b096a05ac0ba813f077e02dc16782f3074615543b18027043e3d6c6c08f171e7e038426a862f042e168437c81a90a9204e40c944d59eae168c7aa84470ca6129c26a88dc843f19f4338851b0ec604fc10f86e08ec712d433b802507d21ea410185b90b6a02648af809a8dc3009c02286e10ec648245ed88dd8c5e01647a284471e8d1b8614d88d504423cd210fc6710cfa146c25a813f0cee1b7c3d482030b7216d435684fb11ba026c04f8027008e011415586e11b163cec7a1821f13551b8603886e091bb01c424a86150c1a0264013804511ba1b862ff8d911e963c8c7c1804f0c5e088407083dd0dc21bea46ecf8d1e763e14156865313811ea610b81c906051b7e25a83e9232a11cc012858f0126085a2aacd571c6e38ac714862f04421be4908829b0bfe38bc8ca85550b1e074c10b41ed8cfa05e433881610a3616040b58175027e0efc05880b901a203641d583a50d5e166c35d86bd06d60ddc1bc8339066e23740f686df1c1e38ac6ab8e311c6e0b444d88653094e1be43d4862d0bfe465471746df934600c436f8f551b1a3e3c78e82d1055e06bc3f2807f08821c147bf921107c2263c012804d1e791b7e01887d71eae360478b8447035e1b7c3f28f5105660f843188f368faf00c416882af0fae0a643b1930924121c3402b807f035e35ea3ebc2af232a1f5c6c885ff1b151f5e01880570df64aac3eb807f08fe06bc78d49a391823a7c7558d69088e0b44157802900b21be4908898f25ce3a6c11082731d3907b60f689b700da268c7708ec51e260b440ef80e3135a12ac8ca8f02934701b44d18eb91dca077c07182d71341268e03682d113723b1c6b584470052016437c87010e06484437787a5131e268c75a82731d6d26e60ef80e3135a129c25191951e1526de7098e231c22387403882d103be038c4d0c4a7135907b606f81ed134239c47358e3b05ae129c03781df1359268606f807105a226840ef8133135a460c37f89b11ac6129c6b349b18056015a4d0c2d11ab23914725802b00ae194c25386f90f5218b42ff91951c8507b64d081ed133e365c6d182d1055e194c95089af931e4b9c6c9822104e636524d6c051246507b601880df1b9207b46cf49a18062037c05589a11fee427c0f6c1af03be0abc0c681ed00fd26864cf8ffd1f8e268416b82af044226ae317936525cd26867db8ffd1f8e09bc13982af0cce3fec21682c50ca2112c4dc40ab8062037c02b86f90e021c0c90892690dde1e9409980ab03be25c44d189a104e60c247d6898f1f99268e1848fcd055e088497343098ca62394184847b08fe0abc8ac8fc493433ef4472847b08fe45647da49719ffe3f2432982af061123764b889a1009e23748628f63210639dc85d8fd5094e0b7406f8071035e077c92449a19b32357c6e78d831ba2370403781af01c2077c02884a705ba492246ec02b1342111c02c86f9027223747318fbf1e9a06bc07081df0319268673a8f611fa6267e06f81af12cb077c4b287330319237690880ad1ed20b74716898f1ec2237479c83e10c63013401240ad8f5249a490880df026602ac05681df1fb6267c14d8631044217941378fb0933f17fc8ca8fd0931f087c15892e692e335bc7768ea11dd638547788edb1d76013c223806d0052129c16e81df2315238633883bf01aa05d410c88e10662258e1d283a705ee1654475c6cb0d7d238e2ca83a691c30da434288df8da2) (ReplayFast.packedGroup 6 0x11fc6cf4013827e05d40bc816b02c219f4338851b03da0efc378877f002e01d40f284b505fe4654017805903be038c0998723170a494c0bd8013000a00c46b68d791aea0b742ff801500f60a5a009c1df01c604cc39192ab00ea12d417f83bf0de2017403c8d751b8e161c4cf808706d60a4c1d282f3002501e60ef80e302661c8c913830d002b077c07181330e4632d45c2806d1ada35e416e85ff095611944d68015017e0a6c6b7836b07f1017625a82ff00ba35d423f8d7680bb038c0ef806d133e06bc1b583a5059e0bcc174805d1b82371c05f845913590176099872325562e14036805d00fe26b415784591b99017603c80bf1b9a36ec22d8221052d016625a82ff1b1635a46c88d811af600c40d78d8d001712ac2ff82dd018211fc040870524221e84232846700160054256818b053500be338867d02f205841df851b0de212d40f682ff02d61dfc00b807503ca46542c08175027e00a405d802f00ba02b402c80c5014e11fc0638056814f00a47af8ea91f0e06bc22387e50562029a063c7030f4a1bec95580bb005202040d481af042e230475985a3088e129c26740c5817600a47ab8e9f1ea6111c0d7847f0c55016605d80290ce219f428d86f1232a03147ab8f5b1ea6111c253865308fe01649ac84d0818b02ec33e86710a361bc406382f30189031e15782d1017600a40638eb3067a3a72063c0bb005206bc06688dc818b19f4338851b0efe1bc42c083a506d61f5c4d140ad83da005c017805d077e19f40bc867102c2146c25a816b0efe01d40f280b7017600a41df86f1096a0bfc0b0816b027e0e2416782f305d202b47b48f410aaa3d32056c13f1d563d547a281af01f10176338867d02f205841df851b0de212d417f816b0efe01d40f29195027e3c6c7918f170bfe02b4062805d074a0bcc1748f1505b63c62056c161077e19f40bc86710a361dfc78f86f11e4605ac03a81e5232a3c6c05d802908be11fc38180ab0f4a0ba44728f18805f005c05d80290ce219f40bc81610a3612d40f682ff077e1dfc378816b027e00b4063802f08fe128c05582cf05d2015c37d87010e064aac37787a5010206a410b85a3099e111c4b88fd4815719f40bc867102c21c7428d402f805a02ec01483bf0de212d417f877f00ea07948ca8ec31f8a3fd47f782dd088e016437c87010e06484437787a5026a0eac1d286af06d60cdc01780ab04fa02b209acfc505ba02ec17483091fa1031e09f817902d619f433881610a3607b400b802d077e1bc425a82ff0efe01d40f29195018a01741d282f305d23f1c0638ff511aa004a066d2ed00fd031e7fe8fb71fa617fc16d40c58de2085c2ca8fed1f8e3ff41d585ff05e60ba47db82db1fa5017625a82030b4200e61d180b6805f3f144c78fa6805b00a405d8262802f19c433e817902c2146c25a81ed05fe0efc3bf86f102d605d409f802d002e01bc0ef80e3005e12841678039019a031c02e8135018a26b42558f12826b12d425082e91dd5017609f84b509420b3c06382e90266460c37f872b0f4e1ca490d8723244e00ac0ca862f00ba42ec09a90ae818f031c25189ac80bb04fc1f084b509420ba416782ff2102017494f84370439065601584b509420ba417982cf027e04cc59380510de2065483084ab2502031c82f41958266460c37f83f4826b00ac22080fb0a4206a42d18216819b00e4338867d02f205841df851b096a07b417f8017005a077c071813f02661c8c929817b0a9246540b581750efe00bc37084fb09420ba48c186ff244e19dc06683a712c61aec10b81a90d5a18b453b8ee91dfe031409a40cd896a465425082e905e60b3c09f80e303be04cc8c186ff00de0ce419b83a30fee1d8c0138195018a26b43b6862f019a41c20cad0452162031c99540cd818a18bc160805880730efc33e81790ce2058428d84b503da0bfc00b802d03be038c09f81330e46494c0bd8549232a05ac0ba877f005e1b8427d84a105d20bcc16787290f22489c5c28b27019a37346ba8dc71b7a088401c836b07464b9c3fb82ad1b7100e637086710cee0e9c4b186bb042e06a4356862d007237b20bdc195031e0dac0d48963042d033625a84a105d2077c037805102ea2fa425a84a105e60b3c17f83bf0de205d41c39281019a36fc6e48e070bfe05ec70243878de212ac2518e06807300e407d42ff85de02da017c13f01c6077c03786f105fe06a44b2836b074a0b3c17982e9005e0e1a1fac0c500ad0e1e0998723244e385453b8d5e85ff04cc8c186ff0de2085c2ca83ab059e0bcc174802f1c2a39dc73a8d5f0056031c2238058805f04cc8c186ff005e359c6b180cd134100be1fa89b7005618bc02c8e61088e397a00bc02d077e19f40bc867102c2146c0f684b502d605d400b82f3016d005e00b877f005e30120f2c58f042e04be2b881d2805f0cdc19c837706d61dfc37884b5027e19dc25082cf05d20e8c3fb8763004e011c017812f1b2e36546c98221055a0e1c973412f896a1284167813f018a1b7c3d485a3040604bc02b86f90dfe1c0c908874f0f4a079411092e705560ab404f8fa91f5a3eac23d88e483cb3f247e184410a4104be7d78fbd1f6a3e942ff8944805f01447df8d991f623aec7ea8fcf00e2088406f844100ba1be436e83dd0dbe3f4200bc0510efe1bc409f86710cee0e941d38963059e))) (q (ReplayFast.packedGroup 6 0x1ad20f6c60b0d59079e2be849c83cb3b3475e81ad1c2d078e29a84f8832b1aac16441938ae6148c402418d8526116c8448f53069e416a0c5c6ab03a105ee3e085b082eb14cc36383670d3104e63d98788826b01f472240c58b9619fa05fc0c5017e3b3c0d78e4e818b03147cf413384fe0f62098c5950b8504be270856681f306c40d58e44818f1a1429986d30d29031675f81b11c8102fe0d581ad1c3102be98f922b026102b611882330cfd02ae33f82330709029e81081ad1fc5021e2398479010b15bc192408386ae01e6088834c80b711f42418e84802b00fc03540138026086410882e100b6020c00a868911d500564438369009e00541d582f305d20bbc1c281b9032e0d2c127824104920944012808500f21b54333407980f22e7a042c68b0ba217e203ccb3716f6270c5858b790c3e01e2041c369009e0054443859507560bbc1c281b9069601ee1288b7080f30c042fd90c680bb138c28a83ed0cfd016e0098369002a084410c888700ba16541d582ef00b5017629588870aee017405a83ab0d9616fa02ec2ff00b70e140dc81970696093c12084250049016629585be809f15dc291802d89b2472200ac67106620162009c21900231a1400a400b896e1afa002c50907da1afc2f5843480070efc338801300b20cc41b4800500220214037804f077e19f4338805906620da419c80af00ba0cdc1bc837706d601e405880b3017203441d5805b000600b437885950b3608540d4800b1ec2417c860908103be038c04182d904421ccc912871505fa4974313929e8017002c071808312ca48940a5870b0a12465473b90b3005211fc040400b9e9a38b47b48029001646547af402d8d8e01bc28d86bf0a5a149c10a82890352009c0e986ab0afa15c433491590c8a17942188025009a01ec0168f4d1e823d7c7b282d90442128c0f187f4805b020c01687391c2a3b9c7748eef04ca120c1ee84a300ff152c231407b9cea3d840438eea80b70eac363867104de1a4428485f50d7d000e1df836901620eac363802f000500b6070805a80070efc1b480b107561b1c06880b9016602bc02e805906d6146c35f852d0a4e085414481a9004e074c355857d0ae219a48ac86450bca10c4012804d005a000c03d8e35043e016c710407b809e01ec0438f9b1f163d247ac8f8103c61294169807e810f050c4cf407b9e123ac47718f010946077c168807e805b013c03d8087010600b43998ee11db24974168929e810f3d147c88f851eaa3dfc16981e3095201fe15783de805b050c016407b9c62087c70e805b82862592013c0490249000e037804f089202ac03d82d1004e38cc0f184a50f864bf437c925300b6000c0c6402780de013c0ef80e30106259439992250286482438a805b094a009c0928e1e80f701bc7378e2b1cb6078c252808305a6492a008c005077e19f4338801300b20cc41b48339015e017419b837906ee0dac0088219042a02c405c80d103520eac35786c7010e146c35f853100f6029c03f8e391f6e02ac7dd407f809e0b4c03f80ad200239247908fcb03ce1294036938a80ff0b4c7228fc700520abc110807f247e4b9a056c2d3009e112432a80ab1c4a38ec72380710442079c25287f5097a4dec26185e50f2623342c6845b1c8502ae32a84490052016c380878f0bf9029e0278e3d1fa63efc78c8fd91fae3ec403680290892079c25282d926cd021e1d586c7005f14243484011877e19c4009802e800b0efc33e8671002601641988369067202bc02e837900f200140088d5901a2021600a821880bb03641748219075614b42ca851a80b30e944b1801781620862008c06f00f219c41df836b06ee0cc40088219042a02e406881a91aae357c6ae8d6300a2077c04182d1244a1c5425284a71aca1bc46b34011877e005a002c0130ce20efc017801300b201e433883bf0432085405880b901b206a41d583a506d60ddc1988339066e0da405780050022021c02e8d831b96020c01a92250e16020202ec0b9055e0b44042805d25ce263c38282210272020c6be82731afd021e05c81a901620e941b583ab06d200140088031004e01340408705242204e40418d831afa0b444c7408383be038c0c6403187c20092008cd811b82077c071818d244a1c2c042808105560acc0138031006a36d4012825d1ada37142018124800b06a4059818700ea11ec0028dc908fe120c6e38dc507c60094238804b025d001636380b10022001416882d905ba36ec6e8807b8bea09ba008c47b055e0ac46e78db708fe120c6e68dcb0d221b9c1f1804d0a4e106a002c47b017202cc02e92e705320044002807f0e0a04e40c9818d0a92116c0ef84751b15017605c876526124894386807f004e000c01a8025031a077c1f08d8880b301e41df805d00b2086410a80b1017203640d483a506d60ddc1bc8339066e365c6cf8d9908fe120c15782d11b3a366c4d783e326120094386802700fd01e633883bf01aa238410c852d12c60cc41b4405d80b20efc10c8215016202e406c81a9074a0dac1bb83791b2e366415782d1010a48fc4d740598ce20efc017c9630662005e1b480158a5a237a009c6710cfa0efc0ba817902d6058428d84b503da1bc43bf82ff002e01d40f29195005e004c6ce8d6b1b2e368c01882dd0bfe005405582f305d236546cc8221017e0abc4b38082802b) (q (ReplayFast.packedGroup 6 0x197a5f9c28f17e30ef41664bef8b9617742ed825917db0f8c0124beb89d206742b147cd8ce21f325c6cb8d14b112be1f484af08e52fa6259864a92bb257440f4be7849a0b1a3b8c7710d852f8e1898be3048a0b1a5f2c3ab06fd2f8e1898025012a0b225f0c3230cd12f7e34f856f12cd2f7634d86890cfd24de0f981ef126d2f6e18d828705120d840354bd9820e00925ebc19703a52a26012811f15112486490896e8ccb13e427d83e30cc92f5601084788ea315e4209875097a7039c08f4bcf8d8e2b1a55ec19d053e15e455e8025011e2f36209849e9797007c01082a9016a11e23eec7c90fb92f26010801d02492f1e203878e978b1b443564bc389c600925e0c31f05992e1e52d8b87148514863658520977f1b3435f4b9189660bc45c84bb58c0e16342a94b8b87e22e2a5d7c233044a17725c8c2a9004611e25c7c7b307122bda5c6c39113c92e2e1f185da95970e7c5654b898966191a5c3ca370942297a5c2c62f08f12df65158b7d14612e062038ad295a30c6c5684b7d944628b42508a2496b344ec1434b478d0a19fa5a2c9f3072227725a1c61d0c4a2d0a5a0c02506722cee272867e96572cac5ca4b2f86ee1b0a595c58517192c9e34f89669643450c3a44b138daa1712587c32105992b2e3668aca8c1318943044b0586360b322adc55b168d1026204849e96031fe430e8afb8f662bde40d86b495df105412c85e095cb187c35a4ae3882a127a570c04d05992b7e12685e095bb1e1489e4ad3849a178a568c24d059924860f88920836707cc0d948ef83ea23ba566c06902fd2b2e36286c30d0e2982563c6810d852b1618e82cc957b0a7405b4ab78bc6289a559d2dd0d692abe178864695531a1436d40058a1a0012553c4b3010d299e06c8a66953b0ba49cf496581c6259253ac6d50cd11e4e306866883c715cc0f144a38ae229d215ac56d0569118e25184628f1f15f43c943658dae1e3a16ec36505b91d261c886b685ab15c43a440ed81da0b5254dc355101d2a663689160952f01bc34e807324fd2a3e198837e8b0f1b1c2c342638da2098a2a6c6c90a99031e1b280c694ef1b1c8dc48578136011c42b449189220af442a8a7701392a2e23a847309b62a261f184fe95070a0c3154a778036007415180b508e529d60cd856490c7066c2b1867d0709217629281ca90af0074021891b08ed215605880b30546008c23944bb8b1212ec26647718ce20dfa302c5350b7d0fe610484c2856b066c09b405994ee01cc036805910aa1dc443284c709121ebc3d580710c0e218a02cc85f056a1dc443286ab0d4e1844431885707f21fc43da858910ba163c02c43f98ee22194353807300e218141fc87f90c321014434859b0a410ad63b88865056a01cc036807110b629d442b8a890f961eb424486530f662a0a544c6e910b52a0e8a5886294ef215c53ac61110bd1dc6305885e856b01cc03888630c0e1fcc3b8806d00e20ad4424861310bd29c6341846688a31a242284a6f8f4e1072533c3c9042d298e198838094c312cc178864493ab166c19249d18d961b0a4e6c049024d27262b984fa938317ec5cf49b98ab62d1430d8b4a8ab7187c30e8b40819b00a406640f381e6156a1dec0cf0779129e01e80e502b2048209bc4db0ac5030606084a7026d26de33f83e51363174c012446387ba11f423149af845646b2066c0bb019a015a4d6c0f30abe069a0abc0d102ad26ae258855d0b41268e076813c8feb15dc321c6d50fe9088e111826e8c83190405a8642934315f40ea499f8af213fa4c7c1bb013525c6308857505bf1a6c16f49678d921ab24b1c3bb0b6625163e0879c925b14e410847d78af61f5a472c3010775238613e85dc91bf19e427f47e58fca151a009c3bf00252376305845e87970f2c35648d5852644f2460c61f0bd1221e30f883587221ad2406d2ad0df91fde16c929e8feb183c35647e58af21f5e26c84fe8f87172c2ee47a98dae15523d3c57910091e9626c857910691e4e30a8097093d05ce0b984f50a8d1e4630585da8f1f0c8c1ec477f8c2646223bec6130d591db634284668ecb376c0a48d848ec705046c247598eb2051c0a68ea28eb33b340a18f288e9f36340a08d768e571adc406881c8e530e4435b872587661c8e3cf881e8e3b15c40cd81ce8e1b051c0a68eaa8e170e7c1eb47038ae21ab2380c68123491bfe30982570df325041a241e183be07843be46f18cf219f411a46ef81e203a40e746e18ae2075236fc57b09f11b7601d80cf00d5199e00e8023227e13f2331c4b7086908ee364823a8ab7156c0d3462f89c60fc433f462d87c6012c012462b8cc61a9c33346278ade11ac1cc45fd882e01242f0423189660fc423941318d96148c0c98131073608c22f5c725098516363d987ca8b0f1a0434845558d3e1ab22a6c6330a431a1c35f44d18db21ab2267c53b23c1130e2bb85c4897b13844668560895b486435944a191520ff2233c363052d119635581d1039e010c04e445f8b96176a22cc33502120d2a1fec5850a990fe630d860087eb185404b82c887bf0ff42078024870f0e441da433d808e0282186c683052d0c2612482c485c309241a642dd8da614fc34a42db8d0e1d62168c2b31cc90b06369829b8d0a1a4a14cc4c70cad0a5e369869284c714b434c423189b21654344851a843f08341ec421da286) (ReplayFast.packedGroup 6 0x11ec667833118aa33040cb8b7b16ce2ddc198869f16aa161422d8c4916ea172c345867f09c633a23eeca17144628ac22d8b7c88f70ad423d8ae3099e10043ee8a250eda11ec571857d0d3e31c426784010fba0ad44c98a2b141228b45188a2313ea132c30e83010b0a213432d47dd8c2232b41988385032e45443dc447b856a11ec6738a1688f70ad423d87dd19cf0cc462a82b51982065c6588ce719d3106c8a985de99cf138c34f8685196219fa62ac11704b60d2a606c35d0d251f765128a2314562824518845b098a2df462a8c0d0fb9201e239801d024a32fa3e0c7c1100d339665f8ce3808e074a66fc3670d25337630e8834899f2b8c30884ce99b70c0432c4cd9881e177a605c60b181632d2615c61f0cb11f9e3088c2b082a1f9a426c84d0ffd335e35383d899a712c42394cd18522180a667c2b5145d32063058cb518560cdc19c83de8f9b1f346404ccd8d4e178a665c60b0f85332630585e2998f0d840c24cc583ea0eea661c68918fd1f762c287dd07f90cb60de832c998332bc3ef88570036008c20d85de997f073c0e980d1013932ee3058cb49973006c011841a996f116c5da4cb5995e1f7c2ee4cb384a6178a64cc59b05a91f9e65786110bb61774200919f1931133e26787e719312b8e2be861101262b8a658c5cf0b9a3262657c67b0b9e215a656cbaf193131ce89590350b5244d25c3cc9106fd2af60cb87de856b2af415a8403082e13643428c72856b2af420b8403056a0cc408d834b048e326215acabd056a105c2018b8709b21a24639cc7b19310ad62bd84db056a066c2b384b118f92e1e55e841118e62e1a503c4c90996281a639cabd082e100c20884d9195a31cc5214cad8c161a7c3e1868b04523262639ca2114ae297c51b8a530b0a31ca55ecc67157932ae23a8ca5896212cc5fb4abd957a0cc408d8c8384a20d2a55ecca519061a7c2bd8ca512ce2af426c91c109f2290c655836914b628842648d0299571a242848c7e9953186c3014abda3562af41f74ca58af6329426d82b50a1213e2653c5fb14a5205630e8814994b319c2bd84d909fe046c6528b870c2231ac2ed4ca58f2231ae2bd84d909fe04646354b8794ae28dc510845b170d328e2938586993f32441c04c9b89b22f7264ccc91004a16ae0cb88568b4b169488085ab205116962d385a52049325681390ff0b52441a648c33706720092646c5cf0469322e3e68c7e9913073c0e980d10431321e18083b2990b0b941514c838b360ad2640c6cd073e46cc1c181f985e21b0207dc0fb245207e263fc6cd073e1b0a4b3c60b12cd31f620883e308e531ee34f83370b9e19fa63bc45b094131d62e585f898e7116c6244c718c1625b2637c64121d531ae2bd86790b9e31a62e68bd909fd30ae2ed8c2b0bc5319e2bd8c0f89b2303a632c61118992af633c8abc98c714cc8b8476b87021dac1c24c618f621e5a609c5cb0bbd26de34f8025066e26da607c52709f130161f1847697ef1b1c6094acb95961b346074abd8af2104427f86110cf6173c42b80e7157a06825efc41107df18442ed41b383662fdc1f7847718b229221f7cbf703662f7c1f78a5697ef30143678c6103662fdc5244c61980a2f7c2b6869f180f18344b64c058366295a5ffc60f0aa92fde3058bf69513192c31544cf8b9e176a0d9c1b323290fbe367860d0af231345ff84790046008400e83ef07c62a2429f84f8836712bc5ef81b3099e2fbe2938736899f2f7c0d984db099e23320d9c1b323292e2e2e9867e964f010c0698098957b15e43a8802507c6127c0df84fe90af0e148cd838083672f7c2b681b30f52182c5264665809610720d9cbdf09b615b42b1818717d60ad422b8a4d0c1606cc3328a0312ae290c42b855517de1b246308a5314be301c39e485792ae280c52181f31442182c5c5899908e601f40598857042e30220d9ca4d0c162f7c26d856d0ac6061c5f582b508ae11b4235841109fe237407b8a0312ae294c55e8c63148606cc39e87b3180a2c9c52f4be38b9e090c2ee4abd8c162af45f14c6396264b048b14bef8c161f0c1228bee98c3182c0d980f709fe105c1f1802518bf173c12285dc925b1a2c33f4665925a11cc011801d151214e4332492d8daa02cc589892d0b7d317639f91cc98b7013402484fe98b3182c5c54afb8c4a2bec6024bdf97be465262aca231462289451485851893301490c8c4898a715dc0d0838498a315f48eb4c4f83860b2a626c69f229d312e026841e989318943594c47875646ca622c01f0545310e151837e985f034404c4be9985e2fa2620c5750b7d30f62c2903897bf2f7c3058a26981f0e7c3b84c03865218aa5efcc0317be303a61cc51d0b0d30d619586689807300c16a89529807303c2b78a2717d61a7c517846b035211b43dc86cf0ade300c3348c2f2442192c24f8683082a0094270822898671b3c60186690c320bec1dd87970fd618023dcc5e30bba10543dc4c3186520f4a617d2fb0cd130b63928834985719ec3ef4c298a6645ea613c68523a13086178837e983f0cac6594c1583e607bc4824c138d021afa5fbcb8b17ed303e5138b8b08e612cc6018a2e981b147439b4c0b8ce2119a431c57110c5301e3d98c04818b1a2c0624c058c4a1802601c6cf0cbd2ffe3678bf497fb011404d4bfb85f60b1a5fcc31f17cd2fde2398bf58966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41f4168903e9acf34243154d65832e04140e94d639ac6420c73b82b1208d358e6b182ad056639b26b1ce57055e410a4cdc391071a266a6acc10d043127a60cc89e89aaf0b941524c5998b211ca6aac04d0bb5354619883469a9f1f1c3bd4d4d83a24acc0ea4d4988ee17341f185e09a8f4f1403b4d4387222a4a69fc2f70c9534f625a84349a47348c4eb4d3995fe0e2c55c4d35834e073a699c38d076934c623684969a5f198c3154d298ae234a2696c13b02fd34a627481991a5234ae66985669a5315c42b18d27833200920b1ccf5020e065c07a81cf02c6322255dcabb1df933fe8a98d131a4d33b66768cfe9a4f04141a34d2587c2344a11ec23d02f9348e5dd829315fd33e667c90e69a3f177433d83449a3b177433d85cd1a37173c1a58d17820a0092689c333066a0092680c4031a01343e0d3813b02f9342605880b30c9532be2708cae9a03046c57c4cff95920e545424a179266285c5b54cfb871a1adc96e837295f311641a5833300492bce57c862515e533e687586b1219933de08d834c975f182c1788baf055133d62bd913f004a041c27d480b8aee202a679c09703cd33c6086834c99d320d467486b495772aec7bd4cefa19e42a41d8901a923f0e2c48f4abb8286379a53ccabb072a29e2676c39119d30e345394ccf8aee2f1265dc0e901d619fa65ac0b3043107fe0ff80b699631aa40e74caf8ae21582656c08b03a127a6274856293b7276c1ca89e8943f287c2628a1099070e7405b4c6586c6098a630c68b0bf1311e0dc876a986702c41d54c31851a00541434c2d86aa1d9a605c2e907552df6523834496e716542a640378d9600da5b4c2030025292e39186b48b570e444ae883483f30e8c0fc837e85ab15ec27d42b5856a16ac16a8b928f4310b42a345ab856a0b5452682d5056a0cc43d0811b06961f7c0cd8b83030e0d1c2d58bad14960d5458d4a4b95461f262c287490a9f20643e4854e8b570cc43d0811b069616ac2bd8a4a8b1b18042c6855096cf1a2c33f89b18ba226c25b2c3ff09fd292e34f8a4a96a71b5c6184b0983361daa527c5251009292e1278241148e44fc27f868907c9291e120824f0049286e306849e93f7138c2e8892c8f430b5415a8b708e0b1e843824829849e0d2a3ffc32b0c550b5616a82b516d220a451d421d843a1ffa498c3910c3a30b2421c6e71415202618087248b57007c2d542d58eda0b52394c52710090ff642186b686b315f460342d586b20ad416a880916120ff45278a1b1492161422d8c771892291c5138bef14950ff64fd8b09238a1d7c5a98b730e522db45b7893108b6339c0fa83fd166a1f2426287db22d92c26519875f16c927ee4fd875f16112a4634285270d21202615a869f0afa301c4048a4b0ebe2dba404c2b510122a448e08a2695230b5440482b506b215f43428a2709b2149c4028107027a1192404c2b506b20b543af8b0916ca1ca64df8b73060216143948a908fcf1f9c4044a8f8a621a5a4cbc5330d0a21561b386968fcf1e7c472446986021ca216ac19b0ae211a427082d488d315c40cd83590d0a1384234846d015632440498c470fce005c0e840ab8d3e02ac42b47e78216024c0e94359856a1f9c1ac8a270d8e0d8c3ad47e782ea128c3f386c7189a183415a8855149627ec5068997120e132c180851f03ea258a396c72d0fc1215642a88298662046c4144855856a11ec51348078036007c0924359873e0cc41ac8a8f16ce08941a247e7856a11ec524847b09460ad45068a270fce326451947e79436152422d8cab0fce470448347e78a3e149c69644a38d8e1b9a23dc35d0e01119628d83c1896a1682196c1cf03a2010c09242b5865a066c3f383c1065a15c40cd89d5033615c415a876b0cfa0b562578566856b0ad416a8ccf033632bc2b8869f0d0a031c27085990cfe159c19c880687832df4196819b0ae22754198819b0fbe298c1c282ef23020eac2b8819b0d3e0f041df855508ca02cc42a830309450cb623d832d18ca1b1c5be8cce942f147c59b44858de61e6a196c47b0d3e1214364896718c2333c3408a1718160e7c63f8a7709720cb250bcc61056a289463082b514563184667847b090a161c30582b5144627d450b845b0a66240c0fa8c3298c31a7c23d848512ce0cc465d81c119052d9e1cf8a8f16ce0a8a242c2b508f612146678a25145632ac5118a17145a116c2648d2896cf0bc42284485890a0cc415a8cb516d5121624282b5195a2d9a242c485056a32b45bb4485866247b419882b5090a32d44e1448599d20cc415a8485195a2c2c4998b550602043422d834b0fbe061c5da8291151e0e241d987970f924512242cce90662315415a8cb516162d5418081f508b632c412885df07e60eec630848499d30cc415a8cb516f132062718bdc8fbb0d6c3ae447b88f61f7415a8b768fbb32b415a8a2a88f711ec15a8b67056a32b4511447b88f61f7415a8b6a8fbb0ad46568a24899f0d5c3ae447b88f61f7420384ce8fbb0ad43ee8b7b056a32b451847dd88f60ad43ee8ccf16aa116c2508c8116f11f7623d82b5195a1f74673c6cf0dcd32b61988cb499030cc462a8cb10c1632043c88cad0bb933062588474996b0d743834cad832e4bda426c2510bbd11ee23d8ccf109a2df61988611196a065c62a8cb10bb617742009152909b11ec15a8b6b056a) (ReplayFast.packedGroup 6 0x2c3600d826e957f33b469c4a7d94fa0e5455f491392260ac41568e2c9227389c1578f38824f012c09345578aae068a488c911122529a61c6839114d12b6e078819e952b2a5456d838b16193b363678a909d9307bc2d54ec789b224b268fc60b04a2347a761c57d03a13b061498ebf86022ba275ec25119953aee2bb82de95a3184c5684e379c6e1d2275cc40b10b915162a288549d6f18548a74db78d9e0a6a246c07d0919357e80981471ed535760a18ef29ab735746db8d5b055a357a6dbc2af056236da6e0c2810bb936d627a841e9abb35746da82b31b813ad627085689d671a1434b47b98c221ee2758c02300420cea757c24919e13ab6307896c9d57040c09d85290301237e2bc841111be1ff25c5c69b0d0e2e2a611c2cb18460b32754cea9053e2e1a754c025033a327a753c2cb1d47034c04d4ea18b9e09143fe4e9f84920b1a525c38d149634ca74ec0d50029170e10485c29d370364166423b8b3e08ea663c201198d18ee31d86609cef362c32f458d88b6163273ad0671ee60d3c8684add95ba1e5a5fdc38b227a0ecc1488bfa9cdb32ec0124e6b873e0f4a732c29f0709135e00d84d69cc7010c0504e618c26095c3e14e5f8c260b3272dc24d1caf184c2ee4e5581aa084a017c6c7005e2fda727c579082213e26c5c4b91b153936143828900d20da2724c385067e0ce40924e458046006c5c340fb8d3a15b435640df81be076407d4de38ad615dc0d0465d8af6378a01dc03b0cb938fe6a383e300ed056e26c880509f2012c0ad4e3d832615cc2918e33809613e2718c39506dd368e30e8602964b184c6d141b1836238c47194af78c22178a561c57b09fd06c60d88e3295032c94561839515011916320864509721b0a300caf70f661802574d13d07162ba271cc6cd1b061b0a71bc723070d38d636885370d2138ce72681ab1c7d38c60d78f9c9c530d0c1ec4e2585ee191a3b2c76502a6051c7b84e23803e047a70fccbb023d038e071818e82b703940ad4dc78db215cc7114d6f8032387a5eccdc717b235ba711c5230b913886038806f1c75387e010841c9c3b008c010833b07c9325630985da8b4b169464a4983807a049249dc0d5043123de47b8b19125207c44ba48f791ee260c0f7893a91ef07d40f988f687e30fc42b385630bbe0f8c6694e1b8d4e0b1a70cc56b0b22158a70bc11506992a3e3428a8e9c2b0d7412883450ce219ec34986a70bb9383e1ad8e0e9c27344c0128101068d18162b986d50c09384608a853d09f9383e305825117c645542ee834907ce012c080802487e319e42b1856707e2334a6ffc69d0ae225b26fdc6890d7e166c25884709bf319f4338851a9bc744fc27c4ddb865235fa6ebca7106c62d626e8c04d17d9373e2cd8cae8f53183c3d441c983921ab26e6c5150a2602b26e5c0e103ae063a6e3c14d028e3a8209bc56d026d3716832834f219d36f62b6856086a30e2c1a84dbb8816117a6dcc4750c1a118262fc60b1965259e34d896687f31b641fc4aef8c2a2bba569c61315a51ff630887fc958f1b1c56347638ad61d8a4f4c57113d115063098c5e893715b42a041e183ae0782017c683005d126624d86ab09310c461908311016d35ee365856b1af536b602591a102412b1e34086bf05ee2b1a6d1c24d0f85367601e806a9b331a1c31f86c09b2f176c5f183de9b2b012c20d4d93866a0d1a6c6c6c105e207e41c180f103411d0e29c89c88c7318e43a14d8b85d64e7a6c1c3a1016d35ee2c885c4826315cc0984d758b0a1ada587c08b161d359e023804b0399346e05880b30c8d09c6305827104a231a62ee867b0b9a315468d427184e2202c2be860b17c628bc2088c68997f233424b4c59862e18dc3154baf8cde19c407a480b8c16105465942718c162f8c138824d063e2fe42f185dd059a19cc33d866d0b9a011c6bf880b03ee058c5d7862a8cbb033c04e44eb8b9a100c2ed439984121d9a17cc571073109c630582f9145e2374201865d17c633d451782f911ba100c32e860b17c609c4694802484e335d417c8d670c6a316431b88dd145e13d4275860b04e235fc32e85cb0af632fc1d48077034e03c44964d6784e218aa17cc2710c1629d417c4bd9829a05046c142f98c162f8c3058a2f0af609c433486a10cba44fc5ec85e30bb613fc33d866d020e0be25ecca2f0cba100c67a8271145e182c2bd8d7f0cba13d48e08d6703aa35ec0588d928cbb182c20b8cb284e3182c5ec87c304fe09f410d8271145e172c2bd86ad0cba31826c0d24500ed2f666c6827f04fa086c305880b1b1a090c1298a2f0af6182c5ec8c698bb619e46344bd99b1a0ca413e827f0486094c18b832b145e100c6c58bd9013a360465a80b69b27027410c81d49b1b0c5c1958329145e182c2f185dd082e173c1378d8b06d201ac1454d8ba38228ba6b3cd6701391bee92986fa9b0307344d18d809b1317cc33f4d8584120f3a6c0c759121d24461c689109aff1b5c3344399873202da6bac60b1aea0ad20b1cc9102c5340620b8d0082c715ec89f8163004935f60ea81d101ce009a6bdccb5151135e602581249a7334e45984d718a1a00ca066c025032e327a060c0cd1ba500d601a80c099ff096c67f47638b1e0c923acc7591b521d8c6b846fda5761bf26bac69f101535b62018d6b89ba13fa59dc68b167535a630585dc85a3)) (q (ReplayFast.packedGroup 6 0x372a708d13f1c21372e33f84e789d2139c01249cd8ad61b442c785be824f273409385e08df7124c95b402b9b961bec0154f89829640da7c3c14b200d35766ae8dd298a7314c2e24f85833a13a407a496ba2ea31824adc37915b5248e491895b12d517fe88d90930bfe443a7c1cd3d22e939b601e8e6c9f03138428d4f2d938243b274ad0a31d2a0abc85f46e1a25a194485d40c3874e32443b540578dc20732015c02b0186053402b46e18dc2480a5d8cbb11e591c2e366870a892f1b542ba8669093a034c24b49598c2625642a083de92bb19f426e84df148e1c822abc95d15c903ce07981290aae13ea24bc49d26c6125a7bfc1891eb93df64818a250a3e28227bbc5271c9d3db68da877a9ebb0e2c3c18f5c9ed31a241f08f5708693d9e05682c498bb31748ea4f65863e2282752c6890b2a1da26b9cd7302963a927b1c2f7075125d61de82c492b3176c3a682590bc5248e4ad895891c7238c4914961847e092c012495b92c2256c4ba4f61845e0cec540495b872a256a260c4d9098127661c8838d13b13d7e33d8c609ebb0e2c1b84961871a0e2c4b04d3383e634ca525c62514950e4e270859b13aa1a241c9851a9eb735bc27f4f59846215824d3c24d199126764ce89a69eaf167c0054f558cf619c433b867d015a0bb49c185f89ea7067c2b34f51872a1ada7a6c10302260092694c01f1a513d1e29e8f468b871b642e14b818c2a2e0277ac6d71de9318e1b38c6296cb15e45b24eaf86b63aba0afc15f12753d162598aae9b9706ac6e548138a4a204a2cbc6cb0b2d1d2e2b6874a9ddb07147764f3783723bba11dc689047538860368e209c7b136471e4dbd8d3612dc34e91951c4a01da6c6c3a31b1934a600c8d2896d3081c5b44b0999322c22629c56b18a534c62b78d3097f3184c5fc4d6b87c235aa48bc9170519352e06892b6988313648e08dbd0341263e068898e984f01248e743c5878a1ab252cc55d22f9295e08c81071361295636a8c4094a30454768490b9216295a4b1c1f312c529262cd8a3f8ada12bc3a54a1d8a4e3c6a485ca49184e1b1c52c86cf14aa242c50e8a510c82187c7a68d4a943b309c353845f1456309c367890b0822149c79b8a3f143a29542648d3a989b183c05249ff93fe0ad261cc41115a5309e3428f4d0d21242e28e8c27121527fe30a8c4c92172954342851d18721a5c7a2890b13fd362e3668d8a9e9b149c5154f4b8dae0ca44504b8d844a4e0a4f2c5850e55242e4f28a591e6e28fc5c68f4b121607d41da87990f2a29243c091430d6a221c30c8a510b96468c12f8c609e970d9c52b43bb8ca60eea7a4c1f31c6d3d1e089840d09f930a63678c289e8b1db452b4f4387f613e27a0c4b90c8d3cfe2e587fc9afb35f416645c38aee170a79ec6830d213cee37187bd11053ce625988829e6f004452b4f358486378a5f3c61306362f9a5d9cf1d22760dfa5d8cbb1176618945dc4bb18c3a187c5d84f2d976e2ef430d8bba9abf357c6e94ddfa03e3dd40a38dde9cef174c154421d843a195a715ce770cd136d627a82b29227012c6da407580ea244c715429589b6064c291858f052a0f8c3f7839b0631036606c82189e533ac40194f23809613d48d081249e4314cc34b4f1f850a3c76179826e8be306240f7838b23aa17c41b84d8b9b161b0a78dc4d9100a13e478cc04b1e2f0f8420e4f15873e362c63f4e6b8d9a39aa256c61d09591af635e84b91a7d165e34385970c7a1afa203c40715ed362e36683d507a6362c3604f1389624d7a159c04b1792107a03ac07512263cdc1598f4c9e17006c00f81209e13007c0118cb90f72107a783c117020a26c2782c04b03f93c0e068809e9e031a1c36147698ed21b0a03fc4a900fd3bfe0e88043039d3bf60b28216978703ac5e14ef98b260c621b7c60302720dba171c2e31a7e0dfa77ac60f01f53bce094812e9de3095c57c4eef81ce0682776c0d11c5b010c04d49418d5638b44a0834a91ef23dc10a901a9dd7344c6a3867e8def1a2436486c0876f0e2c89e86f7076d270659f89c117513ba61ad8cf09bc71d342ef42df9bc60b7a773c60d0daa451a2c1c6d50b05095608b82549783183c1258bc09b2f045c560463b8d920c5c31d4cb39b2e2f8c3a683df19652f8636b860f17c13b96689834a9dc7177c76fc67b0695267e209899e99b3172c66c4edb863a0a2276cc6150599095612a8ac09daf008400e811e9dab1a9c1e94d399ede3bdc0a18dd89153116c45485508ecb1d9469c4e4f89b2393a768c529100938b6201841709ee2be244cc335020a2262713c6130bc13626336866f0f7533ce1498e30963b009489f83ff15852bd630a82b4923f1aa435384969233185467949119222247c1c8839512312bb635481d495830cc41a542e785ce09ba556c47908e615bc2b14aa587020aa2540c5ef0bee19fa53fc5ed1b1118c636a86310b91192e05682a88c631aac334455987ca18c2178c2f10966192c530847308ea1b24011855905522ffc1514a6d81160752535cd6916e10796307831f1d3d06c60d881e493672a0457a838b1559269e5528b1d07162bb24cec99d14fe0e54560499d87220e34535499b95020e441c68a6c92531434282867e8a2b26744cd89a7071626ca289c5130a2a08ba48fc911123e24a248bc223051d244648889169a73406c6d4814b1e51) (q (ReplayFast.packedGroup 6 0x3f5e14f8fd6a16f3dac0a58dd2a16b14944084f43881633225f8c53d09f614f47a18f4c94b329643b5492d9e0e24b2015c54b00552f060488bc088431154213842093670c7c30781e5227609245f8499b933626ca859c44d0a3542c662a82511a393e1619c825110ae039c560466186723e12111c329051e0a3411182f505e61982857c129068d42b620683fb1a25428e853824f0482428a854c581195d429e1a2834d022e344a851cd171a260d1a84fc293201142761d583312302162c1bf4fcd86663f3284dc60f03ca092418f913b059a0a24143835b0db9425e09d90548cdf15ac337505da0ba0b1a337c66d0cdd424e4b38270a123034416450899de62492843c6150855256e2c8895a93a3105c2018af91a2614041358235229a31824adc95b13a12f7e2e58bde9a03094468090709dd30944774508388060ccc28050819e9a3b42260c43109813e761288f9c80770d6c3ee810d0cee00ea752c6cb19323a9283fca47158141f64d885f89eb310c4689466f8cf216447ac866e865f02cc1974bf197e20a221f7c40107dd41d665d812086570cac45050738b3615b425e47b98c221ee21cbc59b072d078e20581e2a0e3094483241e38a6a078c83384dd09be094a837c61309a1094e1298243004941ae3e18be304a60092834d13f0e853ec63098fb0a0cf177c2f18679234d41962ef8ee320c717342e785009de3140477847439e9a1d0a818d05b09d6176c33c86730cda40c2830c74d0bb5417e072811f0092416a82ecbfd0591416e2f185dd20b3105c3a647b98bc610043dc50578a52393a82ac5cd1f05085e0598216a0a746c465d503d863e183c3344be98d3e3b9a24bc6d5207a18345f48496a0a3307c144463f8a7a249431f849aa09f017469e504b87f633d2824c0ad058d411e09b84b11de5198636b8ed50cc13bce2b68ef2a08b35e44c18454a08744fc33f502f9c660092280c11d205d104e2bc841309f613e41ff8f4c882715e426e913f1e9a104c28050418ba619e42e88f4d09f540fe7b781471bb140f636a860d0cbd29be53784fc898338f42604e339c6613ea81cc6ab0d521982260c41d098140c661384fe9f973f2c05b502f8212009231fc3fb1e9918f631f863d016d3b6e0338edaa0470d546a88331232609041278b130d3e2f0c4968b671e0e04240809022925b2f0c496502d89c62d9a814c20f23b1408e198919306aa408612787df1aa2405e0738120a017024420e4b1386620d5437240df8282037a3fac19b06621daa01dc33500751cbe2c0825e879f148c260425f8ae61cba11ec25f0c323182016c57b0059080e19284e1201632ba01dc57704060f3c3fa8ee7007608f458950118ae20c92805c54713461fbe3f7843111993b0e04b8ec2a00f1b649714c8b86aa0b8210fc6d9043d2c3e1aa8eaf05c2092418d8c8b022e0a3c3538b0f00d540164e090d09bcf3dec6f38147204d400e05682a6a00307cc7ffc07d181115961c585649fef1b245484ff5989a0ad23dbc1a719c9191632286c08b8f171c3db4ff389b22d9a7f8c1ef11c90ede18083b69fdf166c25e4af1861e2bc27f5c0b105ea01ac1444e7b8162085a240c0b3042111fe2cf80b688fb12047f5847f08fa39ea7f5d0d5090639f2240ce7f21b6120486b4b85a2fa3ac45c24fe3834e074a7efc11b1aa13f6e59f8ca316693f6670e841c9faf09ac3784fd585160a1c7e8c0d700d53f3e4d18c88982f0a1c60b828a9f9b3c2c1a546f784761bda670c32719c13f2e10785c885bf164416f40d381a6027a7e4c52d006d3f0e198835b0dc93efe3448fbd8b361da22b2c29306dd076e0ed85649f7718548c44fb985524e0c17786c099170d5418d824919153ede30a809705953c063658ea499170b84147918507b131fe88c910f0a963faa565c0a1067a010c27f48eb86b646023b8c3390662047a362c10116f919be2c888ea85e323942428cda85bf31fc33786cd073e3c043628771191606742b5856105be2b2c30682f090c7166c5e746f58dea16ca3eac8630faa0a7c2734fb587fe477a075ceed038a047c09180eb23c1345e08b8d169f67007c14f81a687ab0d5c36c820d07a93ec612b82cc9f5f18342154fad8db24a6a7d5c6cd07593ea67d4834a9ac7046c390867d09f5272633e89c89ab7046c561491b8ada246a03acd5b1ac6052c03a4fa98cfa13fa7d3c61301493dc6124872097f7184c5fd4945812e3b621dcc945077137166e28f709c23046c5618d8b8cfa0d1a142c251050916fe2b985be99c7182c8aa4cad840a32b2435c04b19c504d629481348f6f360c6c545c786c2476a16ecbb1221504d608a886b0b8e19f427e804d09f615e41ab91bd237e0cd449287431f4e19c416e87b71c220094201835705c20cf419a81a517262d7459f89851706271c262818902693e9e2e3867d022a3e9c08a886b009a171c19a87b7004a171c33882dd06ae46f42018aea9f4f14a427e4e119e8e384c1fd8e108f6f0ccc2e3453b881614ec34886a70d521eda666cccd0d2219b42ef47bb8cda19bc29d87ba9f4b1a7c63d8b409ca732ec2778c268def18e46c186f6835f394c0d781ad1da5394e60081ab1ca53e8632786552189106e20f841b1f3b18443e14e4380da01cc72146018c3a18027cdd13f09fd3e365c98bad17522e942508b829f173d3427e4dcb8d3a) (ReplayFast.packedGroup 6 0x362a8c5d0c302020c548c1c35522cf0d14145833304dd430e1aa843116ce430c1288241049e106459f8e132269430e1aa834d068a36546898c13022244d459f4b6796d63b1c19a833321bd04061aa918302022d9c54d8b3f083237525b3c355231a094420c8917051a0bcc1e88b3f22ce10fa080d18306aa462c8c68049068209441208bc316ce04042a38a17218546361aa828ea3070d5409a9183069a09044dc918b869a093c7ac8346a307460c1aa8341051d460e084811d026a0d541a28ff3048226e28bfd0f71a49364e1cd8d9302791c660168a170e3145e660a91358a8e10fa70cc105022e0cfc3a6867e947f142451f417382e6151c70c834a9bfb45e42ee4df587c2461a6f7c54b1bf910fe6fa83d3089610fc2228deea22b0d3c83c50c3883244d259dcb3b205a0092629c39d18a537d61e98df5088210e47024df59bea111c88a4c538db2430c42b82a30b1e039c62951798cf641543bc834aa2eb008420f4d6d928235b289bc4f90d56178289ac3d3166d37c674e8df0a22f46041d64ddf8ab6377a5bec11b16f94446173828e9c13177c77185cf0b9a345a663c10d198d0f4e1e99111087610f470451119c02110c8954b3d969a2ccc2648b3ca1870cc483dceef10ad3a661d68ed493730a3489089171e3a1b6489b83d08ab726e42ad4ad79a262b5a6c5cdd5167d31ce6c584fc890743a486c84831d01129689a8c731d32430c895907b206a0774252806d05a6014c8ba4f97a2722de26f8d185069918e681a8e09028e3e5a1e9d117222211246f843578096107a099c3570dae09fc09983d300ca354431582f70c720eb28bbc34506663c7a12dc25b203145d605e923c890f0d5c8b9829702e2121a5a1c613168545be24f8474a2db008400e8120a2d70b0c1a6514f86622b0442b804b202d44de05882128df3184420086f89b970cc46e54fb19762190489b4b43869a04448c08aef1f620b1c04dc09b0162192a4dcc9b9168544861468f1d07a53c7e78f83d29bab44848a78449087637528a7cddd087a4362853c01500d604741a650298db240a264ec4f516fb0ffc8a744df8af2137c8ef84fb07fe0424370d0a716f910ae308842a8ca71b8489b90c30ca644aa5a5c3311aa22d2c5b5c67b0ba2174c56bc501068d26fe56b8293137d24ce4bd893316d607c464e4b4f92962e640f8898c96872d0c5a750638526270a5b0c4c516c136ee05a83ac84b710f480a42478816096c6dd8c130d560d0c12341699762418a099c1690265244e025891300420482890d0e91bb2110c86b4b4b89da19fa37fc6ff04ae1cb6890834c82ab1cb40aa455b8ab62d2a606c6831819454626d8d2b07c6159a172c9451f6e0b943254d27872e27542368d269f3732647df42f585ea1b02577caef04ae1bfc1a2811122a1091e1238f9a91bf237c2088ea104b23e6a8b4c56f072d2bbe12b861506962bbc33d935295df095c1a58ee50cf62bba857c30b215d45962bc8a50a24b098414ac295079d06166a5818491d709444754fa9819a44940124d6d9ada3ea420b8af8a2c702c4552410f821e45847a645218b221482707ce0f04a219ec6b45161866e0a7c8abceef070945462008d12a29f429c1a34d2b89b634ac09b46438d3a15ac321514b8c2210046984bc78afa2f1c84951458b963b1a423c8d1099a211a894ce11080625ba893c4031a251ff646f87fd0232041c3a65125832e030a891c78f17da24625accb25049a184c5ac82c6a1df46c45ee4d1d84a235a42e6860b17c645545f48d1d1b2a2b0286ed0530241418e32090ee878f1b2434d83c69f0b109468944c18a461302634c61318d1356e12884069a3b3e146594c558c16256662a8d1c913322644ac4c1592ba356a477cc1511dd3bc634d86c918992c562088af692ab1ff483188de926f184c27585410bc6105c778492192aa24dc4908b14800b390c00250a78cfa4372362c3310d8941562e590549feb1a7c7fa4f098d3e1c0a4e6c52d1399256e338895a8b8315c42e04d638af6358a721c6891ead34a60108d289a9b1a946a643ef8b9a0fba67fc06f1c852d9626e8b6482db05b40e384f302452d0634f8b4092ff006c784496f99fe429a4aac96f11e607d44bf48ef91de25525ffc6d517fd448602582c28b07183c2c14ac58c2a023c562511d8f4245d288dc0950096127a88cc12101ce1daa887c11d1fe50e1e0f78386a21709ac11a5107859a411c16550e39f6e2514823c30f0551386633e833f21c511ce77984730252411a4adc67d12b63862821c6870d36410a03cc24f00f1300e3198c02905313640c98e3d02122d9a0fecf05105207f262ccd57050d0b6e16d8c590749410e4d89042a1fb174464050fb8d3a13845b350f99a4a2d9a87bc24f00960d32875c67d21c72d9486e50e1a1460ffc70850df8a02291c1a650dd866614044cf8d12a04340848c0489786b6344c44b44df86aa19f426f90d589ba2df2863c6db01f53e86228859f1b051b867d086e0a18309ac86050c58af63ae244bce13003e2df22e3c6cd0d12171a295c25107be0d6c1a243df8cf60ccc19a83df10990afe15f8896806f14ac01b4cd9881641c2362c35b0d8a354212dc25b19b1020e1278082a1830a7c11a4fd79fae44fa3bac6d923f514f629e8774a17707c42d947558dc61d544414ba18c3a2e8285cc40b15a5)))) (q (q (ReplayFast.packedGroup 6 0x11402e869f066246046a8909d0482094412781090a0202c489f8099050a06947da849b0c2e156455480fa834b13d40d2862f08da185c07d868d0db5069624c86170a4e431a04ec69f0d162d2a02ec045074e0afc1208251049e44fc56b802100ba005436e82750166346c13381a51f6a02747af8ff2813b3acc04e41a580ba005415f8241049e2b5c68d82750dba094402281a5068e2d947af85270139069605983410a1a0e9c133803280bb0afc120824f15ae0174120824f227e0944022821507a61d941818685127d017615f8241049e2b5c010913f04a2011410a83d500ba2d943ac80a1034a15b448d8bed1ea5017602282bf04a2090412783d500ba1a2c21c405d857e0d0402282510482093c1ea913f00ba10e62938215010724fc4e0808280bb2dac02e43d595ae0f4e010813c86ab19ec33e9083226d0c0e49f86950d520be61f084f8857f0d14199845921be0d3408e82bf05f20052086c2150a2a33b408642f9866610c4058826f1fa90afe1a2833308b20afc86f42c1816209ba15fc34d068a0ccc08e821f8862087a14bcd3d1bf1015e00a86dd01ae02c402b42879b6e151a12dc25b1b510a160d0876a834b24441d38215034a02fc4794279a01e1954812421fa2223f52106cbad0c3a2e92100c8eb16e107ee23e8b54838f2a645b8417d82362dc20b8c2930c4a0dba099c61b174104364c68b4f1ffe2d8a063c42521bd020e6ee901d028e3dca022c04501060d541288241049e2b5c06387fb16e1031e022808306aa0944120824f15ae00fc2988b708107109401f405d843619fa022c355007e0174031804480bb0d541478355062a459c216803e808b0d147c2803f80ba00fc02283552052005410f852f041a09fc13c83151df2305a00ac01500d600f41a6405d8cee1a84022835523260d1c13f91851c5100fe1aa803e80af192c162403f80ae00fc022805d026a121c032cee916e10176851801d008a37c403580b1064e0f641e886cd222e0eb412482b480af30b402291851be204cc1a6403f807e47b4128867b22fe177a01fc03f008a092418d8b13191646141ec83d10d4e1b345f98e9f1b762b1417f403f80ae0b0402e8d51007e04d45b8403f808a09fc01f8df100d60f641e880b11f55017602280570582090413a827f007e4ad41d7918506822f0c1ec83d10d521b34041868b13822cfc063813f026a01940b88e13085e233402e89a9190607ec252928d13863a545bb84390bfd031e345806b0166143421a802107c213e4090409d967e2704874913916c22e4a041c04500ae00fc1208341010600cc7094083808a015c01f834104fe46141e883d90d9a01ac05880b3075a408c019843480af01141a68345007a19c433d80570da6031c3ad907480af01141a691852302015c1ec828707a21b3492d4057967e0d14022834d007a344c95a80d700d610c409a89c122fe233424c8f9721d101160418355008a3eb43f482e9205202dc2c983f8808b0d5404180450cee133c1a3811b0582151c38c4045808a2c3c0414045808a38540418355008a25bc011912900ae08046c985470862027412891ed15363c7c37c8df9038e06e436684b5095e0c0a04ec08306aa011489482010a8e364c102831523da02dc25a8df880af020c1aa804512de015c1e8802308623c74142405781060d54022896f06aa10c418a825122cd01160418355008a0d1c08b811b099e0b042a38b3f135210fa022c05701060d541988297040204346788cc702fa0f441ec8aed0a161aa43668045039e0eb46898d0f016232bc236809c852f020c1aa82c1167e45fc8bc405786520f4c17c805701060d541a38117020a133c851902d0582285c2a38f2c80af0f4c17c805683fb35747b5405786820cc419a867101060d5418a8327049e0a5c0fe820102fa015c05b82bf0c4e15f469a42f981060d542bd811b1c223f7c1a390f716fa10741f18315064e0cd415f82f91fc50f4e1aa8083068a19c467b8cf1052e07f659f8a170a8e45fc1e9408381060404954808389be092426f808306aa07f41ea8347066a0ccc36c8355148e10c489043d5810607f426f83550db209042f7912083fb07f41aa8083068e40a418a84df066a291c1e1c42f016d07f626f83410106094412083d50786371c38781fd0d12314c986470f86aa020c26f825104c6362a1eac31501060d54814825100921b6413183d5016e164c12f81210042107c6c544df81060d5426f834d0db217bc8bb46fd84c62dc226fc31506aa020c81480b70866459a041c3550436020a133c6a50d3a1a8c03b8e3f22dd040603b870f04ce1bf2041c3550582137c08087e5010623341aa918d04a2090412789a9123e4482041c3550862020c1a68347066a291a2f7c28f00920d041208b3b0bde0a323f2c10106aa1f941a6834724420cd48bf849907d2291a3f2c10109be020c466831b164e1f94128824f13521262041c68b09be04041aa8f9d167e020c1a28f050482093c8cd843e810704047ce8b3f0862137c1aa917f1a26020c89a47e586aa430c8c644df8202136409a835509be327428687e502122d9c4dc8c27068200ca4dcc13506aa0d1419989b921870c548b34b6788622d9a080c3550582040418a90c3231601ec8c1519b8a8e24a41f68e12a33334f48cbc7790a35462e1aa918b0482093c56b83e104a2) (q (ReplayFast.packedGroup 6 0x2b5200ac05704c60054128805b0077013c5b8401580b6015c00a8345069a045c01d8f85068a0ccc1a6811707aa0b0200ac4872302094402d8fdf00ae071c00a4083a1da40740a48f72802b0fac24383312302354402d875d0ef2011402b8c4704a21b9484e80b1002a098c041448780ae098c1f58641008a06361d3818c8583087c7ea82c1002910e605a8e2518410fae02d83d58862428a02bc0570662016c37282b487a702d41d5431789c62d1a02bc05b00ae428a181cb07151a26f446a8b5e85f32bcc57f427996ee418c56c42018492438a02bc42508620fb41f0884d00b6384402283a7040201dc1f5802305f209e437282491d5e015a13cc3a7054e09e217cc0451339015e3388057043d0b9e34e870285bb069c7f18d5903a108061f490a280f72b9c58c838b1541016e02d807b013b14cc759407b80f6016c8de820080f701ec372867b1cb6027215fc07904922bbc30982970dca0ccc33886770cfa411c5a1409d80b601ec37286711e42027214bcea7058d0a1e4e082dc813b016c03d82491c2e2dc203dc05b00f602742a18d1f050d027602d8079013a0a5c12886f9112d027602d807b013a01141d382970a563854128834d157e0afc161c6411762348215fcc1305630f846ca429780f6016c2a1828780b601ec5b8809d8a7202720d2ca9514f20e341c88a64813b045404e407b80f60694759427999aa26fc5b6421f851e0b9c14541a580f614cc02d407b834a01ec10f427597622edc59188351555087e02d821f034a14ac5b8421f868a19ec0d28a6b068a0ccc02d834d0222069402283a7157e2dc45bc82a7166e087c37c8e12843f028489c904d1d0e422c15889c283f744e459e41a580b6045470b8347049e14a46928c72821b42dc867405d928e24744a488fd1102252a02dc05b151e0172030c5630ad21aac5fa8aac80bb0184128805d16e1031e0f881ef162d018602e805b068a1cb433d8a8f109a2dc202ec05b00c20174086834702120904063410d868242b46394099927207cc493406180b60d141a6811d1f090176292805b808a016c08680151be2035c0308c3300ba02648b582510c62463c10f81fa80bb043400a804500c201748b58251016630cc36e826700b6098c10f8b3f03f63b9c20c81a4843f0cc488c8d5083f72cfc0d2841f08622afc80241a5957e4334868843b2191043608683311aa246041278045223204348c0824f048244fc0d28d510a02016c2b982f8834b04341988d512302093c372805d0242039c3ef410d834a016c08683470ce207ec368869483f704341a6824f04a202644d4810d069a0694128843f167d069604c805b034a1bfc37e41a58132011402d821f034a0d341a38251049e098c61785b70b7619f419a819f0ac616f433b86ad0902349413c93b50c2e36e40fd41a5834a011410f8481013209d412882c30e5a0074609843484eb016c10f823901321d8c9608275122609e68ca849884eb016c10f823901321d8c02284812582106423a81fa843f016c131810d068e0cd41a68251027a1d6449f410d821a0696131805a821b026402283a7021a0944161872d18be304c320818d957e2ec4869410d81322dc2080c47d057e25e204cc05b00ba026404ec9c9068d026602e805b0ae6042408e809d09f2026478b90830e0d027633e90d481330ffc370405d8a46016e02d824901321b9433b867d066219c402b86ff0e5a017204cc05b05c21b941998501023a19dc124867d066219c402b86e50666092410f405b80b6026419890208133016c04c809d068e19c402286970201027602283a7042a027400a803d094e035c1618275021a205c50b8cef1b8a2a12086cd1b1d66285c3298b788203285c1d390cf19da23da04ec045074e08543bc87651222027422e8e1522e20404127812123621a1465d4101868a0b0c00e8296813b285c68c409980b601142a382871c2a02741a683470202093c6898335008a2b6c0c68099244202c4086418d842a063409e8758831b0e9c10a8911017e23c2086c431122d027602d82870a8e3854022809d0203005406b83a7042a24845b7899d04f240aa04ec05b0ef201142a38e15074e085404e8911014f08544908c92813b0e9c4ce8d5e80bb375459a405b808a085402e805b2302354484e82510ef202c4853809d102e1d9449f409d808a0cc484e91810162429c18b8241013a2ecc146405b80b6029c1a6834718e6093c69240a780ba016c40b8045074e0854084811d014e4ad404c80b1027a0a943b2891111fa23d448e8939124e251c14981f32011029e08e8109008a017402d8817074e0854053824104a20d0489f893f027a1d9400a827f016618ac13381911a11029e08e805b068a344c084813d0ce219f423283e91de5016e02e805b048209441278ad7014e0d1c33891d3127e011408082150a1e1d62053c05b0482093c56b805d014e040600a827f0c5610c468440a786820fa41f681011251016e02283a700ba08541a6834508b203dc08e84ed09ea13cc33b86710666344c664900323a6069400a86dd0162286c09e90af021a3d64137893f219a0fa451f805b131225a44be895f129a06344bc405b857e016c05342bf95aa2a345ab85f1160d029e0538e82834b0d1433891d3069a13d466484f3008a0694593828e834b0e9c10a8a1b021a143c6af893e80bb) (ReplayFast.packedGroup 6 0x26e12884070c2622645698e5b0a82103c33c866d220e026c14b405f957e017c4e1821d06020ac63928ae484eb10b402bc04500ba00541ae805717620e9c55f86411a41015e01682b11a02011400a835d00ba2afc7ce8b250872017c13a8b7713860c041d987970f361e543c286f32286015c32d8cdd098e2a1a158c045002a0d7402e8abf074e0b0c02e802d04a200541ad835d008a172c6098b2513a22afc1d38fcd054e09e466a42758c3a2dda02fcb290a861874559405d802a0d74016825100ba017c6808275080e22642168bb116f60cc45ba8d430d6a206440f87eb0f3e321c4e789bd19522bec148845b070a066c4e24275805a094402f8e0904a22b040828d010f720ac2123cb491666116c59c421d955609d44e583911011018e0168251158204146808d9706621a7c30b8c1280bf00b4128805f043a018c00a835d16f5087602e801506b60d7402f894b131a07bc5dd830b16a22ec45db85fb05e2275c2f882910c061fb43e285e880bf00b4128821d00be018e205906480bf0874031802d00ba09445608331002a0d6c1ae8fcd0c622ecc207805e80c700b41288ac1066200541ad8045164a091c0e38062843b0174016825115820cc4022801506b60d741858bb10bfe012c31884030822116429786550c9608741c88a8712be17ec2f7421d8d6a087440f85fb0f3e0e1a325c2750e46192a32ac29f0be10e1e4958a87070e25da325c94315560e1c4c34631a02e0e041c2838905222dd45728819103e1fac3cf8ca91562251c1c389888bff00b483885fe843b2b9410e881b0de6336c4dd84c7137917fe00a830b066200b4128835b1f9a2ecc02fc01506b600b41288fcd15820cc4022884d22aa19e433686130156405c01e805e861700b41288ac1066200541ad80451f3a172c6098b251b5a071c22c830b18c101760228015005a0d7402e8d0116150176022801506ba2ca42ff8b31005a0944560833106b60174581863119b23f345d980628c6318741288ac10662184c2f88cb30522039c6d18b8f07010176022801506ba2ca42ff8b23166218740168251066217ec02e838906fe0a446d187ed0f8a23022ffc02d04a22b041988c13009617fc6808105085a1a7c30bd02d083517fe022801506ba00b459289b50662071c1288c131f3a2b041ad8e630bfe102c03145ff960e25cc03e8b311652187456083311b5a11641858c2480bb08742638b0712aa2c2a016c045002a0d740168641176201741d38abf1a41017600a835d175200541ae8bad008a00541ae805d0be20a4458d8ba51546337490c8da28be309245608331008a2f941c280b1061e1cd416281bf1c5917be2f889150bde26922f8c391110e155c40d81ef0de6336c47e45ef83de0bc22e2cac10662011452385bd832e1daa2dbc9a30ed515de14189748ab3174c860402d885a00b22a1cb29150a26d46798ac88983162c5f2443993ae2bfc5de8b311572348c75f405d80ba150c5d489c715462eb458d88091069018e7858857202e018c02fc289190a017c1bf430b88722e247a083098e960a12136c26d02a605246c3426d9b56052c79541c784da26bc5f2405f9866017a016c01506ba00b44e086411762354a0bec1ef0aad00b6016801506b60d740be86dd04f6071c2bb830903aa081c03580410ab10c2601e806b1a3608467838c60838f011400a835d06b605f4140827b038e2b0455f83a70dba0d2c7af8d1b0616084405f8984838f011400a835d06b600b40be828305021b7401e9185067e01ac0598c3304ce071c16686a70d562f442e241c7838e1dac414901682fb00b40be85b7061209242de8ac1069619f433b867105ca130420c45bd8b6e05f408d843106ad16de00a835d02fa156660a8b708a872c6c551839117591176578828882fb0054016852b061205f40c982490ae60d6c022833f023a13d41f0841d158a121c3508828861300b4295817d0612064a197c0b507a6310a184c01506ba01141a1833f023a04242778309074e2afc22e882886130f84022869f136e14bc54089b1230e08d4150832f051108361358288838f271c55f83a717522c6c1808cea82fb00b41e7852a80bb08345d4402d802a0d740168045038e00541ae802d008a1b6c02e835b02fa046c60a89ff1582135c12783e102c505f64e08a170a8e3ec202ec045002a0d6c1ae802d00b9026604c88f480bb08544e086411762248481d402d802a0d74016828100ba2dc4390817d18290176022801506ba0d6c016828100ba16da0bec0411a4901761988ac1007a1dac0be80e721f60682016c01506ba011436d835b0a56150c1d38559023630542bd895d005a3f3c55f845d0d5a01746b786171ee23d542de81d5061232d457845bd812243e202ec57b06ba011436d845d0d5a0d6c60a811b02e6457c24a92d91342086468d805d174a2bac4e382931dba3d3c0a18dc28ab301142a183a7002a0d741ad85588b6f0e9c2accabf014d150e198869f0a5600541ae80451d8e174c2e885010a5e2b0412487df030e067429ccb9317062c6c55187c9175914be280907e8a570054276c35d16e1137e1288d690cf60d22267cbe3186a01ac10f44a7808201aa252c041186a01aa229c453043d121e10885c8838f19041d381c687d7105c893434d95d60a4c4e343038c82071e55f828680b7175449440578606))) (q (ReplayFast.packedGroup 6 0x11433d83331cb60a14069405b805a1a2434d835b06ba011403083310422166c2708b0917ba19bc05589a31f0228fc25780330a8e0e5c10f844d0d563c2c8aa805a84230184198802d06b6084411e82e3838e326c171423d847a0ad2171cf0b20f50846108806115820944276421180c22b041288331005a04c415a87df013e0682082c4d9149e3d6a04fc4e521dd01861ae809f16e20184022802d04a208440828117067e1a2434d874d1c3225646b48bc30d4e08cc378826904390846771834b0cf60cd42ee86a70d563e6c3db409f80c200b408d857b182a3404027ca4f19ca35bc02781a680c30d74030809f16e1031e01d80d2813f0d74016803b00c20b0c022835b01a50186161835b005a094404f86c90c1635a4664863b0cf2173406382110096259c80b832b0afe11fc0304211813e094476f8d68818f0944664802d0d923d0c7b4409f86ba0114161835b042a027c10882e31616031c60489c316aa01f44bd42e3805a1364171833f021204743a68bdc85c709446b642c3805a0abe37180450d96238a156c70d0e9d08c619f8249005a1a6c1ad86130a82396c49b9155176619e433685cd009607dc76d90171d520a5c1f882ff0d5216742b482310d7d0a8e1248613126e026c6d69154850b1b2c7dc857704de0a24187821c84df09bc78e82f484eb249c47e892f11ea400449c421f9582198452340d39636248410f40a1842a2484650409fa76a034c95a809f01420a240588b0c847b1b2c371859516d2130a119d14d241e1b0210fcb83130a2bac7bf8aa2843b0e943224211923a252447e8915124e3b044a341e5804a2f0c072851a83c300f410f418f97b23b2c6d381431e4d05c62018500825b0fac64d40a78d361b247d7405b884a016a02fc59b0d120e4c3548768809f15ec0cc8fef182a046c1fd90ad148e0d2a01dc56d072614947f74037806e12f2016c05f007609440168d690ce63af4027809b2135017e022801506ba013c016803b04a22afc6b4867b0c162f8c75e8cc9074e0d6c15390b100be1b5424b833d014e04b44eb898d1a462d8c03e8e66825b04b40f0817112be2ac455581ef149505c60f2818f131205c44c341e5934a063c4a641e194e625a417c8ec8825b247447e894705263352053cabf136a2c8c5948b3102e22b2202fc01506ba0114016803b0c162f8c02782a7157e0e9c1ad8215014e017c64980c783ea07bc4c0405f842a26d45948ac900be427a053c91d11fa252c4938939018e0a4c4a3403b802a0d745d68015014e04b41ae803a825b00541ae8aa3047a087400a804f025a029a0c7c1ef076a38dc3cb85810f0a38c412f8278825b0d74575898503de3d7471b8187031216045c1856b0649029e022801506ba013c55f802d06b608740538b9904220a440f28d22814f00541ae8b9304660874022801506ba013c55f83a706b6029c11e8aa303ea0ed43ca91430f321e043cb878503523d7471b8e3106a235d441a8353030e07842c0812d031e1ccc92e87f70c4a4044595423d802a0d741ad893e846700541ae804f15d50876022801506ba2c6a108caff12962ae40fa87832279031e47a891515ba34ca03dc07b14d229f202ec0c700be07d44c0404f808a013c01682490c1e0c7c1668ac1066201740df876a80bb013c016805d13660844130804f005a017484d4211809e0924560802d0c1e0c7c1668043066200541ad80452231013e198802d0422013c1288c54809f084415a804f0a55084602e801506b60114108833105c602d419784b30972130400f83091f990846016801506b6084410e825119923d0c7e6914e843b00b410887ff00ba00541ad835d008a14ac10e86d50a6a15cc243421d974a24845cf8aa3175a2c6c31285aa84230054016821104fa18aa108c015008a00b4541805d06620d6c1088fcd003e1a7c031828484232ecc1979050838f455c119907a80c72334827874a80bf249c063897280bb0cc434f802d00ba017c1248bc10caa24b4560405f80ba00b402283310d3e0ad436a805f0c6e18d45f285eb1b9a0a8a02fc0450662071c02e801500be0d0c21885c480bf0844560405d885a00b4198869f002a0d6c02e805f04920c7c30782cd15821b7402182890be629fc2f68fd720e9017e0228331005a017431b8be5002a0d6c34f858b054646bc7638fcc80bb00b402e831f0c550176198869f00ba20a4016805d002a0d7468e8b7080bb011419881c700ba018c00a835d008a00b419881c706b616dc34f868b09b2451402f80ab0a12061c3a5853880c7011400a835b06ba00b419881c70b6e151c02fc3310d1610cc2188c6112d619e42e980ab183e16840ce8a47004a2b0401e828880bb00b4022801506b60cc42db835d095e465463083e917d215bc2e98a59223a2fac297405783ea1bd2016c01506ba0114016825100ae2ee45968ab5177a017457e805f176220d440c881f0f0a1e7c6798bfb13a5017e57e8ab50b962c944e98cf30f0e1e343c0881f06a208f4674405d80be10b402e405f805a09445608331002a0d740228057165a2ef455a835b12922ee43208bb1106a20643f5805f19a217c202fc835103e1e7c40c87eb07222ee44e986030b560a441d981ef070a0ab4157898b037e396202ec0630615015e022802d002a0d7402e8abf00ae09d43208bb10dd6336404d805f0871) (q (ReplayFast.packedGroup 6 0x2143548dfa809f00b4030803b066213845ee859b002a1a1c34f89a3033a017c027910f2239011600a803b066200b487e804500ca092459285590a022dc2032c03b06620184171404580760cc401680611582092412887df134601145b8404f8322220a022c03b158209241288d51008a09f4140806102620854032803b1aa20054560833121fa291c128827d0c66013c81c810480cb2ea44e3893f16360c040c74061802a1a1c01d833106b63f0c36287dd00f2354401185d11b9641ea02fc03b1582093c12080151b96174410f403b802a00ec60686c7005900ee01d805f2382019202fc05f002a00ec016806102223d62030c015022243f444b405f80760d6c170880f008a005401682c305b6018201dc02d002a011404d803b1e02028402f87a1005a1a6c5b3801481430f5400a403b813600541ea803b0142026c8b68b71002a09443838f9d07be3654609403b808a0b0c050809b023600ec06940a18136203c5b8809b101e0b8401680450262034c8708c150af604143db409b805a1a6c00a868b008a026c270859b1e02028419f90fd0cfe2e2c280877922390286022802d01363c042cd80150142029c2b8842d0405029e04d8015005a011478080a10f42017a050c045005a026c780859b002a15b4492891b085a1d2c050824902e610cc54540a1802a00b404d859b124a10cc48d80450a9a1d2c216856d0262031c0b98a8a81370054053833f0156026c0558015005a011416d80a0815700b400a84d9021204745c59042814f02ac0228015005a0b6c053809a8157011400a802d05b6029c050c0450141029e055824908b2029c2bd8fe30122045a053c01501562c9402280a701a5045e124801508623b92055c0450156031e1288ba9138e08f458d8aeb1d7e2a8a055c0a7005a005402280ab085a034c60a857b1ac611640b987b6815700542e5812d1825029e0168045002a04c45b980a101372c945b84061930a2ea44e3823d17262c6c5758aa303e60eda01dc01504a21c1c1f58c12802b00b423d8015005a00ec364823b183e1e4a027c60d0d923544560827d0cd100ee016803b06621a7c00a8689009e15f4030824904aa025c7db8d65053e00cc0124061809e00b401d80ab0569013e0168689009e00ec198869f002a01841248fc30c2a2b14560809b21ba025402582cd05960c3c88d847f0d521afc530849881371a2434f826109b241cc5ee916100661752030c02d0d1200ec198869f002a01841ad86c5068e32043179169038d01860278b71005a026c027c02d0076005412888eb1ab6184402789710a8e37f201dc02d002a00ec2be80450d361a24030824904022b1404b82e51e02007c27082dc80c3011400a803b078e0184050cad915262c2c4e18b7904f23afa030c0150076046c4ae8d01005a2d94875899f15f2027c523403b807600b2027c25112a900ee01d80a1009e383c5b8404f809e00ec36480a701421a2434d806102e1029e01d804f09be2dc4050c03b014e0052030c0150c1a09446ad880b099d00ee01d801522ca013c5b882510e0e1be4030403b814200ec5b840a18076026e022801504c204c4050403b808a00541288d5b12aa00ea030c6110cf6344c20a85e0809f0d6c022804f04a23c040638b70809f013c5b8804f008a0d6c09880c680b71294144404f802a25546ad835b008a00ee01d8f01042a285c499403b9e02151a00ac05b002a00ec02d804f0662428c34f86890065013e02d801508f600ec02d804f049233dc34d806101362dc2030c03b00b6013c17081170dca09247578060809f016c380818904a22dc40c482510076016c08d8e110af6013a0c4c03b00b633dc5b8804500b600ec1a2867b1ad233dc13a403b80b6005402d803b2302093c120818909ce09441988bdd07da17520c4c05b007646041208d5106621b9483d403b80b600ec00a41018816419a01dc47b00b600ec0808b71057e1bfa080c2e10dca092470b811d1f0a018201dc689008a00ec3648fbd020105c686e8f0b049e0782080c03b08f6062436486890d36016c12884df19c6182c6b4804b07ce30d431d8be30cf611fc0b881f708a6079201dc05b0e0200ec022827480770abc01d805b031213640228251050a042408e874d025a045473180f7232a0404118428592820d241f584fe84eb2a4c5bb8b7516162b6413c8b790c360e2c1b7418996ba2e945758985170608f40c48cb6847b0d345d24231842a09d2030c3330581016e016869b0d12016c124806106622b04118823d0066345a11ec689053e0e141bf81bf07460b14165831d15e21a9c005c47f001508c6030835b00b60cc41248ac10ef200b4344869b047a166c2708f8104622f7451f80331f9a175211ec05b00c20d6c198824915821de4016835d22c2455c5d9829d047a2dc412486890c26396c8aa86791b5a3b6c23f90b2847b016c124806115820cc48b0802d0d121a6c08480330a5d02864e080a081571b2c721875480c300b403080ab042312bc6e740ab80c2016c016869b06b60d74022803b00be3c042a3809b01560cd404f40ab89c23efc35484af1ea501861ae805b0492018463480ab067e2dc419a8c150af63f8c0488d24815701841ae805b049231a43908b7080c30d7402d8249005a1a6c1ad804500c20d2c1518f0101a501861ae805b13660924016868906b6) (ReplayFast.packedGroup 6 0x76e26d856d0ace123c14c403789c200dc29081db12b6029a0edc1db1d4900de2c8856b006d076e0ed8d7b041e3cea0edcd7b0b220b7c2b582091e72076a2d5c01509a9153636e918503a1135648784d51212240c54889070d4e1a84354914509d641ac074872889ab16fc48085bd121a171448284cb121e240c2f285fb0a4e1a148dd890711fe153426a827d0b5642fa2e2c011121d16fe487890304aa241a2dec9031d9a243a2ddce1d0cc916ae180824d11f1091e5a4824715f62d42040c011002a16ac04086d50b6e28ba2dcc98912fa116c4bc409b8136251a2dbc5730e4d16d600a8a128b5b35542ee45ab8daa22842c98c1e89db242c3128a5e81031b5430584ed0cd202042dd827d04fe086c0f644ed8c161b5471584ec822317342f04081802a182c36a81110b7616d404045978d0a29322c5c275205d15fe1668e1b012a0a7c0124559897e0b222a6c5271d65151e36e843889d3100c12944c1827a03bc04f44938086039c0df811e890f005451244859f0e3692230cfa1090d100655f901287df0dec94643b38f461c7a1b7c54908f10d6e450827f1ad10486091812100924602175cb251a7904a602581b901ce26dc09442db8a46048a0abc043038a055c01f919085871b1c4ff42b187220ac2134c26904dd0a461d984850cb5081e10382eb0585081e4a28b8d07e905763098407049a2bdc58a8b811eca2c94356815d09260bec1658015145228b41488a2b0c3632a43f58801098219620aec6ad09260b3207fc0ff1d862184073824d0f7103fe0ae8207012e15f4309824d0a820d6c88380ff17ad081e20085cd192905760ae802300420074891415d802a0934103801f012e184c0ae8ae31d760dbc8838c910b79081e04b861303ce0574571857d040e11ac3c78411048a009416d8fb71f66074a103c2070c26118417385b913d20914611415d86de025c2be8cb5123213a434d815d07de11e42a0835b033227a40e986bb01b20864074916307e913a62a3836f196a246427486db1d6e0fbc9e244e992320fbc1ad836f196a11e49e2836f012e15f40cc84e903a603a4342878f01b219fc2eb89448a8f15f45e384071d590c2e13a857907020c2c64f454382f2085229dc45b0c0114e635486a701163a6c53640938c2a024c891452f8b0a2052295c01514a5145660986408a2329ec21f44ed802a020205dcb451429020636a85bf22f628ba03fc015121500a601480bb00fe1c1404044e789ea35e226fc45b1a6d1376134822d17c901d603a826c89ab149c548847b20ce1a9c35484030bba056c7c144cf802a289a261c0151419130651685fb141112f600a8a2e8973085415a83a4894b27e452083011329126e4fe890903ea28f224cc01b1c45125e00a8a4c890f1a245df447b89b2149c3428c6705aa11ce201919888e30054508445999e60e54559425996a22c0c1c68ace848b0964122802488a719fc11480f11ba111360688bfc887307540e880e7130510ce15a82a4884b05240a58db0881f198c32f44078ce6396a1f8c4d90806105c7d243eb874e01da1f3c37906750f7e25a8d3d230e31d21eac37909a909b61368de680eb01d428a43cd957635cc0a881451b0d0f1e06c81d4877f1b448a443b7803245d21d0c62f08e10e4e3089146870f3b4c6d781431e5d0dfe96c8c5886df0c6c1268944835f1d8497482c880cb01947c640f9835e3e8c0d780f91d890d76309910686b7150401282590f710d4e76b866686a3424482e434d84520caa1a5c96105890d261488ca885bb0b743c743478d361b1c75b433f8a46393a19ad05918d505762be815c865f187c5d343098a4a0cbc18443338af604644358ac2865f04642068ac282c71d440b1432d899616b43e0865683f707ec5cb8b6116990cae056829684bb012412e430f853e39120b8c09102e10c2e33e8e328613412c32e42f9a27e2fc216ec0970afa218416e81d0812715f4049840885eb065c1c2400b8d12002a171cbd5034d0b864d1851a85bb039c6bc42db9af2127a161cb8912310b06072832c857f268c09e833907010abe01081a0815702ac88342a3865218ac3028a750d7a3b52150c4fb1c6613e46b7811e853315b48a842858ada34aa13cc01b1e69095e12b8c6884eb13747da42558f7614ea128c69d232a360434d84b50b421a843528bd0807700ec7b0424f802a3932124c3610b8d090682f8122846b0bac7f54231802a144210fc5cb212d03ae02180ea84073c0c6e342018c3e0a620fbc6d71fe90796758862e83c3167c57840ab808602aa0e3c4d90a523e2a0c8c6730bc1062682a8d6882e74224492849b07c611ca0b8c57b003204647f1412d879a0efc03b8fa6822f10c401241118bba19cc356410586362d62004c31b001103762cd8cc281af035c16640d39a5a0092063c4c7140e282a055c2971c5a02c415440a78d360642050c67f046a44fa04dc93508b624ba042c529102101e61de898f02fd01965ae8b8308b62e92030cb071652116c588405f84520372027c69b015a3ee2022c6cd07423662016cb93130a07cc58d4015805a11ec016803b0662005487e804f008a017c12485591a2e2b0202fc01500760cc401690fd009e011402f8ac11e0e345c15a910b054216542cb86cb0bd5017e01d8331157a291a027c01500760cc401690fd0b36013c4ea8eb5154e))))) (q (q (q (ReplayFast.packedGroup 6 0x13e2015c4d90d12059436680d10056006c00a80190676013c053869b0d9a421c26c8173008e022427f86ab063641720b9c4d906360b140ca8c5a814f2f7434486cd009e007400d804900860d7416285d50642029c23040d180560594366868909b2330c2cd859f0496363405b8089160a1aac2848e3280570594098801509b20c6c015870b19860e7c10980d10b36114456880b902e6327c1f0850906a505ce34481a106fa008405385e081732e1c157838280570594004817306361a6c3669087075e04c434480150d5e1364155804f149212945f381a3232a284c7ec824923120a5c112905d04e602cc05c8be1087e07ec79484350a12143c27985e50542077401582d9060e063c2d5402ba14240347708fc71b9200ac84a41dd8eee1dcc92e87d10fee42848068fc7212a07742549340854341e483684431b7d0926004869b002a1a240b286cd210e13640278be71fb21aac15b8f1a82e71a6c0b286cd210e04c434480150012136478a804f1492068c8ca817304924f3410980d1044a065430982a11fb20ade27f80051c3d09260fd83d91d463f8486d80790b7239fa112d3cd06a105ce307832306a20d920b2c131026b0da410a805d191d01e60fd9018801310b40044069a60a0b3202fc3a70801002600480790816125a004c01500f210341fd840b00d20024292826109b21fec34286e70d4e1aa43638a4f089e017c00f8499047e02b41658eed037e113426a813d074e2674136405f80f20fec20685250dce1aa4527868509b21a9c205800904c233d401280e900be32ea07ac5e70909027e3b285aa80f3217435486e715a6125a034c53d0816149403487fb026a2932034c09f07f613647a38069022a3b92034c40b0b2e13648e0826100d2027c2058f47001202b414b86a715222932034c3fb09b21d0c1fd9081013e01a41fd84d91e8e470429282610d5613dc14b8397027603d403c8217159903d63559107055202c437d4079827613647a391c104c2149464f807915e20b3204fc06907f6102c26c8f472382098407a8b8719223aa411282b7053a0e1421690690bc2027c34284291512019207ac00907f613647a391c10a4a05cc07a822920d200947a682f902761aac354842d089e146c0bf81811c560d842328e7b043903d68e0852502e603d409d810303462eba07ac3fb12c101a607a8165081613643448009045201a409883fb238214944b08f4d02763aac216817f06c2178477e4165a382098407a8a4907f6102c26c8f47085210b422e82e904920592174d2b7016e0ba417782c488bb1a242f081a1089b00946488e64870b17cc01240f5870a113c21483fb047e13647a391c10a4a0984834863f05f23d3401285a102763aac6fc817f01ea113453383ef03290e1613091c1085217fc1fd84d91e8e32441c282f91e9a0094355813b01ea0fbc14b43858852098426c8f4707f6324422784af0012007c14f83851882144c22e45ff90064c3495b82ff0589002634d869f04c21a74352885d180a01dc1d38dbb085a34fc004438f9a160a041c745fd84fa0b221cbd0b5081a0092195d00b1585026e1cb809b21b5017e2ea805f00360caa2dcc1ad0b7117de276852a8b1713642bc858a8be31aac27f40d78dba035c03540998eb216aa02ec05d0131109631c84250be1067e0d38dcf033d0c3e18782b48be706848cf436d86da38cc5e984fa8be3363c0a98f308bdf147c26590ba8bdb106420f80471db117ae27091408bd33b5c0918d3d09b2465a2f0c01f003246c45a043b7876e35ba176c2c505da0a2212cc01500b5091e12c82468243039c11c81b9024112162428f248ba736cc7c48f328ba3013411845c78d9e40f22e2c01513e5170e34f8ead036615c466045bf8d56313a2dec01514510ede00f8413076d16de20983bc86d300541b4417389b647840b945778a5a161a215c407085511ee12a847a80f71b4403d4515999214521f3c0f107cd077e2e58e5681c7077c0714279803e09e2143c641050d159636c8fca807717dc01d44a5850215da1aac34106a9018e34e806288cf15bc69344378e520cc63548a9085e314dc3fd420189b21b640c985230b6e38f42e191910a35016e52182f11476016c18d8be7049a375a0aec1431f25031e66e890a80b728ec02d8a3d164a0bc202dca4300b6031c36382f114763d9452085fb1085031e02d89f91476290c52282f1121618941078a410bf6282c5c080c680b7290c243805b148a057452089f913c6221c1008a0b04aa28ea100c81b0de60bc41008a3b187228620aececd090d016e521815d148216f451d843714861a040ae8a410d920bc430785e50a8209bc12689a7063e337c02d415d94860bc451d833114321b1c0ae43318662282c2638d408663128c52142f18662290452182f114e227e4252890b13c624c452286c71522121a178ca43066228f4342899708ce27e425283311482242c30d8a43132a278c2b282b10b22291415a84a311de282c2fd82f086630cc424345bd99ce282a198cecd14850c2626c8308818f121c26c8a19075e19345218a3b0d0a149c12a80c71a8a19042e591a915220fc435c807b1a29049e19880e90cf619c433e86a90d4e049c1f885fd09f214a43b84591802a27ba290c6c9086a3da42e68790891f15e446f42df815a0b2a107c6cf1ec901ee36386d300f5) (ReplayFast.packedGroup 6 0x6a42878509232a1d1c37687d301c61ce4388826508c5013634e866b232a01dc8f887791b3a146c128808d101900d601a86a1152100d663391c10af61ca426c868507c2041c3af802b06660024012844d184e02b47db85bb03be11ea015c57b09b200ac08c8107037e06e401a868518ce35341f08029004a309c35382de806b00ac08d81bf020e04648e0800909b2013c01a868b136201347e8821b1d8e018419d8227015a0b2c3098a4c809b002c01581bf0372013c08c8107006a26c4026805100c61a7c55f8cfc80c700ac08c810713621a2c08d81bf09b23b1c030833b044e3d9a030c11908623242028d2b3074e0de4763404d87a2335c2ac4035809e013401581b9037e04648e089a300160024155864100c2018c7e88b59138243c47b98e812156407486c848321d201440ec82d70069018e027804d005606e48e089a3001600240318061009e3752031c6411bbe16aa030c04f009a00ac0dc91c11346002427a80611382020c2d540618056041c3098403048a416a027d1c106d200ac0df831b023606e4083804f06960b2401186a30d4e0f5c1f383e109b235c436f404fa3820da401581bf0636046c0dc8107001612fc1eb86a7160a01a44b082810862013c14e806101b602da030c02b23820da40df8b05020e10bc4b0404f80120cec03181a6809b0c7c0158107009a183c08d81bf0232470400580690592009445a804f0d421b54367836900ca26ac0d9806080cb00ac30781bf020e01a4164804d009e002400582ab23821b3c1b486d50d4222d408c8107004a046c0dc81bf134601841be89fb176632f40328d09186101961b4864d00ca02247ba901f069e01e2044c52b06d2179c80e83691cea01e6542891503ea2a7a032c0531ed639e486590a52026434c0ec806d017a0b4c25591fe80c33ac49c18abf13f617dc869404fa3d60292026c57b1dea1ea40d3402b89b22b0c1f0802a80671cc403580cf03a900ae004802b09b22b0c2bd872903264704026831b00661074849824d0c26268c72f80d7037607ec2d58041855a0e1a019c02b00660c6c26c8ac30af6024462d804105d90136015831b09b21d4404b8615006601a4012819907ea2f2c48c4033805615ec26c869f032e00cc30a8751012e218458e80cb00d100ce0cb869f0056064c2bd800909b200cc048832b004a184c122829f061e0f14163403380560c6c0cb803312c20b32019c57b00161ca40c9802b03ee066c309806480571364561857b0e52064c8e089a3001600241b4802b00661a7c0cd804d00c210741958c5b078e075416282cd196a005c45a860f0b4207ec323804f19f2252a030c193238215ec26c8615012e058c1e38068806715ec39491c106d2064c00583a7157e33f402680330c2a025c43083c7002e493c1fa404d8af61ca40c9800b00123e9c84986da8067002c1d3857b0e5247041b484d9158606a400482ab083a0cac0208e7903fa0302015c4d907c22b0a005cca3001500a684380090efa2872005c6890d361364015800b042232643a882e50452119a005c02b1de247042bd81a90262002426c800b06d200cc65a804d03f6465404d90db00c21b7c56190d71e6e3bb48c283dd1fc239fc23e8dd9005214248734061809e0e6c8c284f51ede37640a590e4809f15ec16a8fcf0e6234e2026c615012e079c3c783ff08f100ce01591c100160da4778857b0262002401981fb232a01e404d90db00c207d45ca8b7f08b62d6a019c615012e46540f3400b805600cc18d857b1f761dfc3668689002a1a6c00484d90e160f5c0b88fd91586041c0d38cad0016360a019c689005647042bd8fbb0262002477881fb0efe1b3410284610c7a13044e08f93001602dc6c1803304d2440c88a8ab4801702d4005403380123bc42bd877f08c218f44e0861902623eec0fd8fdb0d9a1a2405b8d831c723c6c13491030b02147483c832d069e2a7a015c02b009a14a40278413149200cc18e804f0a521a2426c808901a238cc3548d8d1eae02da044c5290d1213640f0851a806700ac294804d009e104c52480890d12136400e803301a2146c053847e81a304ec01283c3014f0e8c14e80b8806700ac044804d0066125c027801d0276009434486130e9a100c1648c9b010a145c0938b2e806700ac044804d009e007429484130d121a6c00484d900660f846488b41083a03147c1403389b200ac2948689009a013c05980b101121a6c00484f91f161aa40ca803308620ddc3228521092d007629484d9003a38cc0e386ab15c102260158529009a013c0688689001202240538021043e2d02053c613009e0344012874d08062b7a044c02b009a013c0688009014e0222068c01d008e071a053c52900420edc0e34089805614a4026804f00123f6c2db802507c210fa027c5290d121a6c00484d90036007c0118c7b066e29bc0878ff320e5013601585290d12005434d84d90112013400d834d20ae2932026c529009e013434480150d3613640538f291f15029e29484130b6e1a2400a869b1c3a011c6a58f4d01a5013e2948689002a1a6c26c80ad009e1aa427c8e1d2101013629480890d12005434d800905960b2405380850f4e01341268fd88113185404440a78206044c2948689002a1a6c00484d9045209fc2c5824d1fb63f6421f40898d12005434d800909b21aac3098e331fb2)) (q (ReplayFast.packedGroup 6 0x2642b8809b11da22740378071017a222447d878d103e0c942c08f5110ed02f603b8099012e026c476809100e61f5469488e70b02113462484270809023e045809100de01cc0388fed1f8e3f9c177808f0faa12c405b409b8122025c03780710136027c05e80cb1f8e1d847f340cb80de01cc03884c9115e21f447d87890f661fe445540bd812e02f426480c1915e0e3443e40bd80de01cc0388fed1f8e0ae47a28fd31ffa19447fd409f802a214a04dc7d50b021fd404d888d1136013c44f409b90d201cc038809b115621c41c88b008137162402787af164221d203bc06f00e601c403b86c70d9e026c04f819b017a224c46788d111a616443fc813911f502f60cd80970112023444e8889012e01bc03880bd11da22bc2c487af163e0dd205ec06f00e223ec3c4878d0f5a207c05e8589195e160405fc74910ed02f604b8088813f026c03b86cf0d8e06ec0df8097035201bc039806d00e2027c90180bd017e1ebc06584d3111a22bc43e80c11149032e037807300e222744768889118e03067b688fa817f01bc0388b1f017e224446488fb10fd02fe3e386e8817b028c0008073192e315c06f8c3a813f01dc36786c7012e027c2c08035014e022445d88b9015b01bc039806d09a6013c3d78d4f1189029e03788a7119e234446988a91179027e04d80770d9e1b1c350809f014b00d4243409f812e022434280351176027c462804f118d027e0cb809100de01cc038877b0b0a1f2c84c87ad05760df41bd829f0b122364066874d07ca389a04dc097095d026603980711126233c46888d30ff21ecc40d8cdd10e5023e037807300da01c4046889d11da222447d84890f6a1e2a046c06f00e601b403884d30f5e2c7c0468885113623ec474408d80e601b426987af0f5601c4303408980de01cc038888d115a22bc45587f909421fcc452878d033623ec43e4077838601dc02886ac80f32f2c0d3407780e601b4038869f0d3a2a5c03b8c1100f2306a03bca9725aa1a7434f809724da0fbc1548077016a11d203ccbcb23d5019e91d8a9680cb131424440638eda0132030c1390ff1014600a8058809f01cc03680710fc6134a026c01510cd011e02c82e680370ca409f80471cd61d9c00d8be10c560ad41098e551a1217d4146401b808e04fc02690290ece0ca4186917323a62a641118671186205dc00d8bb2809b04fc0238a2f0dae0ca433486ab0c562d4c1ce804d054614d431a8564809b0ca45f09029073202040c984991b3a09741474047865218ac0238c0306521b5c31b8e990cd1011e111804700ce1bdc19486d70cd218ac76a80671b761ef2023c13f008e3a743b34047827e1b745f080471b6e0ca436b88a1138e08f41684047935e0dfa018c4cd105d007600e8081079e100c2918e4f032600ac005800909b20a540188319230a0e6c28d80630d1612041e984b7021e2ec42958abf048e37ac8828447221100c600e83cf0012100c175401d879e148c2b9801d224a011c52a8f130061011e00e9125232a0024015801d224a064c023804d1dde148c71e800b04ea030c1858b3f0b26023c01686150ae62afc143804f20820da46ce8050809f1a2c71e819309b232ec7758af100c1013600e83cf0a4609d401591250326002c00484d90632055c28d80630d1612041e9810f0605011e00e86150ae61272016c69f07d5007600e80091e320074016802b079e011c10a402d805a013400e402d803a002478c802c8063002c2c18bff07d500b6647802b079e00b200ec02b032600742948134803b064c018802b0016002426c8811124a35bc02781a1003a0194031401d801220446b7802b124a00c40c9804f0342002c00e806587a6085c0328abf14c62932032c0bf0b4a260200ec009102235bc018813d09ae0f8420e8af10039018e6fa851a809f064c0058925078100c601583bd001200c4776804d00c61de403283cf009d019627a809e80c7011c018404d86d2011e08a8a4c8063002402683690a5202141db84d7008e00c2026c19300560ef4004804d0a520614042404d877a0854026804f80ba096c59f404d842a0ef46b7813d013100ae015857b009a074c04b800909b22b0c0e78299180a013c032812d00c5019602781050af6013426c80090056074c04b80639ad60caa027c04d005615ec8e0819319110136031804d001215ec8e0802b09b20ccc0278035001601941b485ab074e2afc8678dd3021a054c1cd805e80cb136402686df07c213640158333020e013401286df001201e41cd8ec300c901e626c802b0666041c02680250dbe01e4142862703b6025c188806880f313640158333020e013401286df001202243f78078811313640158333020e013401286df001245f403cc91900cb150426b406389b20134083802b0666113426c83e10dbd01468678dd308964342026c11b009a00d42bd800921262932026c4f50f1e013408384d900560ccc22680350012148c0fd84f50af6041c00584310c822ec489989c10c2640c2026c00b00a201341d3405180a20136004804d0af600ac65684d90666046c083850d1e520094613822f17b5018626c868b1d8e0cec113904880a313d4004857b238200ac26c8333009e046c01a800b06d22afc8648dd3142610f4866404fa30a01ac06781d0809b00ac8e0857b0012136402684f5009a153438486210d3a) (q (ReplayFast.packedGroup 6 0x1340318011003d008e00a8858803f008c00f82b48047008c0138073074e00d401c888b10da0e446884039803e009c0118035074e00b4037807300da01c401c884f10f20e2c1b88fe51d0a1e240e181e90e2e23b436781ed11b500e60138023006a0e9c039838d1a2100d6037807310f6227c449886f072a4b0c3c5878d0f7e207c3bd86b721522242011c06f0046160401a803910f621bc96192dd1ea100e600a803500461604037807119f6214201ac01f006a009c01189ab11a6222c427889f152e01bc0368071074e21e41c583711c821e2424881e90e2e23b436781c91f3e07d4416806f06ce3f7201ac027004626ac0378071006a227c44583a710f20e2c7e04035804e008c4d5803510f601bc03883a710de0e547e04035804e008c4d5806f00e200d41d3886d07223f0201ac06f00e20e341d38fc0804701c401a8023004e00e402383a7211d00e603880350046009c01c887b074e21b41c8908e807301c40118035004e00e41d3886f072a423a01cc02300e201bc67d4023806a008c01e8079004602240e181bf006a06ec9368027003e01c41d390091dba022c01c89a31e9e05042d5403980e214cc1af908d00b2169c4b6803881170e9c03890848113008c01a803d004e01b40388079074e399a03cc07707220e5443d407790de0e34436403d804e01b40388079007a0e9c03b8e6680f3009c0e181bf0e5222ea01ec88b113e01b40388e711ec600f473340358046007c96b80790abe1a148014023803e00d421982a7016a008c043403980de01b4038889311a6164442588d111f61c4c38b403580e201bc63640278d3600543408027194a00d401c81e5010d00e60138ca50d02005434d859b170900d60138ca5006a15741714035979e2b1c1d24027803e1b1c340806f00e601c401382331f89009e00f80270d8e005434d81c300b21ab2013c6c70d0201cc0368071046639a200fc073003e01b401c8c18803f00d4013801f016a329425983a90112022a00fc01f006a009c01c806d00e202346088e210116023c3408347179e0f541d0408f80da01c4608915906b2081a045c01f006a2fdc1d38039003e2fdc013808b22b203fc46d408d803e00d40138b9117ee1d84044c079003e2fdc01a803900de01b47238e4b1c8201de3588047913e222c01ec38b10f1007e0138035007200f4660868500e601b40388e6919fe069c00f84b50b421b1c7dc403d868e18542d084b103cd00d601c8027006a465457a81e6806b00e40368073008e01c4734829f19fe0fbc742803d004e01dc2c08c2902ea029c01a80891d1622ec26480cb113901de01a804700e601b401c8e8f00e239a414f8cff07de2f3c742869f004e0234756807711761ac425b8e92811b011c039806d00723a3c67f8027037a0244728403d804e456401e408b80da01c47388e6f0d62399a01ec03900da00f4600869f004e01cc0388e6919fe0dec046808f196a0754728857b01223a3c0458822812301bc039806d00e23a2c2d488bd176a233a047c03900da01cc67f80711cd20dec742869f004e168403b8e8f0d9e31347568313117606f47398e51076222442c28892811b33fc037807300da00543638bcf14ee160430c80590d5a06f4728808b104a20842c6882a811701cc0368141029e38bc2858e8c80ef01b403980711cd22abc2d08e931d1e1ac404d403d808e1a7c01c8cff038201cc03680271e6e39440388e6906f63a1414f837d0146003405480771a2e033408c803d0096358474480590d5a35f473e868f01da09dc7468e911c5e39740a4834f015d01de1f68316808f4564013c03900de01b40388571008e066c2e08cff03a238ec14f829d00ee34a40458cb5006a066c67f806f00e201b471d829f053a01dc00a85c1033633fc2b881d100de01c40368e3b053e0a74694808b00b22f246698026811707fc085846f004901de2e08af501fe11ac2368035016e1a14628862d06ae10b42f040278ae2066c0e885c113d2158c013867d059a2a741c04047802a011c1a380ff11b6011c1a380390c2a1a742b88ead035e01cc03682071216022c74280771d25022e34e85711d5a011c07f83470072022c2af846d068e1a742b88ead01fe022c0cc868512c20b92045c06f00da01c467f8e3b1e8a1d847258e4111b61ac404580778c3a01dc44e408b80de01c44428cfb1135011e04580150d8e011a045c0350d3a15c4756803900de01b4038809f090e022c71d87611c8201dc04680c081171a742b88ead006a027c243803900e601b403884af1cd21d847428089011a01de476838d111100e604780150d8e011c00a885f0072023c03b80970a821b1c340806f00e601c46558fb91f8900e604786c700ee025c0378073007232ac63c40398116024478487d5057a167401c8382811f01dc54b808f0d9e313405288b30d9e183c04b806f00e601c412b85c31f8a0ae433440a5811e01dc54b86cf189a22ec047860f1bfe01dc54b86cf189a121c458806f00e61dec2c287bf103a029443d8f5110dd029603780730ef61efc40e87cf0f1a161403888fb0e9221b2047c08f013700d445d408f811e026c04b80a500e602b445284a11155026e037807311a2227447688c70ef616143df881d017d02660ef8404811f01dc04b80990136227445688ed017a11c4262808f01970e4443b40bd80ee) (ReplayFast.packedGroup 6 0x333c048c03d1a89023e03b80ff098501e603c85b4811b00544ee408980fa005450a40778b6a130c033847100ee0224180807d002a27741588a1481171a7c66782b4811300544c8407780ee171203ec07d194616d203ec015141100be2da802f08e201e603384c2805f005448589dd00f227cc35586a70d4616d4261877d0c2226441808931142a01f430c861b005e283a03ec07913e62644180864d00fa022415a803d00b6254432d81f30fcd022650a86ab1f9216d203ec07d0c26130a03ec4c30d5616d43518c7108e201e400a89f313d62644485829306022ba44ee40798b6a0d8c353829b0b6901de3b685b4807b00f402d4073964a2f9c1a4852a80e307e43224029801600a2037c15d1c0901b662585ec80cf019c367860b00da14c414d827d11c2332c2e6840e80db24f413e869880cf1b3c450406597c22c941078bf9063e396c126913b0b9a093c6974063802a27d2030c6c90c1618ec61a823b016d01662758f4d0b9e01462ed8e530bb9013e2ba840720dd013611485d104ba13f2014c6cd0d121f341cf80dd056a36340d08c45005100060008714808f02cc8f78266807b281c50f4039802a28da01bc30f019900d600a8a388063059c4d140298346068400c80b8804f28844ab807d1331007e14083431dae188c024800f0246126489f91a908aa007a011c5d30292054c6c8401f8b963e0a007c00f068612640248123227e188c27a801f0d3619ac34e8464803f0d0c09184f70bae13d40078049023e32ec14085d90d160da41e58d7f0816296c50985110ca6016c28f84d4801f0204140801f0bb2003c011401f8686048c2b98499009244fc00f84f8801f09cc00740238686048c2b984d106d1007e1a182da801f1a6c33586731b7a17e45d8871a801b12540c581d501ce139a000c063013e0004006801510910036006806d00e20054007801f0e2e1dbc39f84cd00b5007e00f8015009a30a4432401f802a008c26a800f002a013400f805900b6219401886cf0e7e1e7466282fb0cd1008e007800d00da01c438b876f03d21cfc3cd84cd1fe2209a007c0110099003600f8026800301340008ca30045000600088bb009a003c00088d30da2007c03380288003003c006806f00e6000445e80350e761f1c2a94035801e000401a8487009a01bc03681b701ee10da000c04d0da20034037807300e200dc3f887bf007a00045da800d117d00060068035009a1b4401b87f10f6a1fcc3a0801f00ce018c04080391122231c0008393114900e601b87f10f7e1ba201bc04d0da200340398071006e00f43fc8609007210140408f3d0a6e22e201ec06f00e623142a8872f116d00e60398071007100de026807300e200dc46b80398c1210143418e35099d00de3e7878d009a1b44031806f00e2184c01b889b11f622142aa8573116d00de03980710c122c942024035803e003c41f804d0da2007c033883d005315cc014400f803e003c013c015105d003e00a8869002a00340378073001e133439d87c70ef6216a007c06310a50036006800f009a007c0318015006e20bc429805b099a07cc39f879d0c92218a007c01510d10036026806300de01c40068027001e221444d88fb0f161cfc2668011119d003e006800f004e018c0378071006a00f401c804710f60dcc7188076807b01bc038888911f6227201cc06f00e200e447d8643112500e63218590806b0034007802700e601c43c4878b0f661cfc3048405006a018c730889511b2133432188ca806b007c031885310ca00c442f808100b5009e00f807300e2211401c87890f66182442084051cc220ba007c00d003e01cc038800f004e21140308038804f01bc0398071004e133439e873b0f662c7c3fc88fb1109009e031807310f6226c300839500ed003e006807300e2003c3fc87f30fe21d043c687b5004e00e400080348073007c031806f00e220cc47d8836804f009c026801f00ce018c44683bf1125009e03980710ff21ecc40d87f30f1a01bc47d8cdd10d9003e02689cd119d0036026801f00ce009c01c803d009e0034467856b00a22f12006c01f00e601c43fc87f30fe21ecc3a087b51036337443888310003003c006800100de01cc036848b091206dc0da84c703de0fdc1d980fc809f019402780471075019642284bb115500f601c8027009a007c033803d11ce3ab42b688b6807b00f40268065003e019c03c8ead0ad615b4243407980ce23442b5877d11b1019636786d111a1011e0398071099a1cf43d98606807b01cc0388607003e168c026807300da1fcc3f887410f6a211c2668ce71076019441c4039804e0134031889b111a00d444e86cf0c1e03ec447403580c6013402789cd1125009e031809f09c21abc0138063067206743b54027804e1604026856f003e019c30a8bc5180e007c01c80352296236201cc07300e200e425687f88073211446781f3099a1cec3a0873f22861f843ce86b3077616c2013c56f003e019c0268c070c2a2f145f5856108da009c01ac01f00e601c447388470e7a1ecc46c8609048a0262013c56f0ac2013400f80670c2a2f140138845119e133439d874122861f8401a88a30bde20ac45b887514a2031a01ac42d080a221c43a402788d611b42b7861500e601c458083891d52025401384090c2a025424f841518962bc42f64027812a18542b78bcc803f)))) (q (q (ReplayFast.packedGroup 6 0x7e03f89e71332297c4f884ed08b1002601c8525001209840118015009a431475c86750202398c35580cd1b1201fc2578a21004e016422d801f1cf9013601184968073008c4098496804710dc02885270046013478c8587007101361988c0e807313642938685009a465c293827509b215e47198685009a47440118051096a34f434886a100ee00ac67a8a57007209ac63082350c8d01de293827500ee15e4026802309b238cc00a80510ff60db40618c9f133a085449090272056043c81240778d0a38d2032c0ed019a019203acdf70a96380a026c68501f9008e342854519ce002400a80510d0a149c3fd84d90dce004421686a10d521b1c214804d10ba113c03a8309045e0a248ad80d90ef2135403b802280eb149c3fd80150d0a1b9c354885d1d66113c26c8e3300a20024350804d08521b1c216801104c2339c09b811f02b6398c24c82150cf6039c03a82771816456c3b584d50d8e1094011826d00f6266c49181f101e901d610a828922763c745d9807480a310dc0288f770d0a149c3fd84d9023a0424016874d06aa19fa028c051132e0954342852709b210dc2f484730dbd014634285271e7a172c21886a70d42014421b40f98d460642075c07f1c0e37243128d228177288405d805a81c707ec73f40d38d520c0447280d30f3a16040bd40d38d7e1b0c30c8389052102de0758cd3019e00d2059c5070069024e36c809304be03e2057c3f90127319400a80af012628ba057cc65016e16546328015016602bc52f80e3200e0e2403f8a5b01a62882071cc65002a038c0598a2f0406078c04a80c081a714ec06940b3802a319409a8a2e815f02cc63280af002a1a2c1008a2e815f02bc09880f998ca12f2057cc65015e00540718a2f0a560ca400a81e301ab027c52d40af98ca14ac071832905f6319400a80d510021ec4517801506520c6c4cc83270db215cc0f183cf07e6104494a809514421234057895681c7319424b40d594be30ac52d40b38b26338204aca5b012a2882050ce0d1bde3682049c2f10ae604ba023c40b094e024c3518dc1008d024e05980a1012502ce20584a701aa1b742bd8d4d014207542058403082e13bc7298e6d015b08bc7ea40a19cb6102c25380d5016602c420b8fd10dba09ec1408dc10d4e1aac63e82a501422a441b483d7075a02b40c586ef033d02b62058281082e09ec72d84a701620a940508dc10d4e2a4406a86dd0822005470f8adb032607ec07c89568127105c00a8137082e387c20584a7016631f406a86dd082201fc04980e3036225e44c5845b012a436a049c5ab0816129c06a86dd0822024c066867f09f62b6c0d880ad12f2262c28580951dee04e67b78141203104de21b8a910d42387a016c4af005901d603a84d481fb14fc42a408d84860832011c0230ba63e640a38e0a810743a40418ddd01fa0232041c5ab094e035429183190a2e020a09ac33f092d04ce0658034825f013c34d906f092d00be21e802e825b11240174127888200ba087c445005d043621d802e8217110c0174105899600ba07ec447005d03ee225802e81db15242d040eb8a9211da071c5490345037e2a481a6806b158c01a40dd8ace00d206dc5690069035e2cc803481a7163c01a40d1833600d2067c571006903362b680348197138401a40c784561372014c131005102fe2bb893a808f033c023401b802a006a009c161002501ce2bb82c2805b1a6c0164065825e168202fc0170971013e24b806514b62c940278a5f0c9a1904126807f0a56187c3268a210c26017c51790b9052a024202fc0351a92137a027ca5f00ca296c02f804f140601fc4f383910c0228bc22b91aa80bf019452d807f01fe255c3098a5f00b6031c01a856f145e0984750848f017e00bc7a685ab0bde017c03987da80c3018413840c780fe031c51740738fd601ca063cc771442098401784cb0a5e329c5ef84968183009c60e40bf8c2a0ffc69840bd802a1a6c05e4061817e018403384ce817f3fdc03040bd9c3a107a030c061092d02ee262802e81730ce417a40b78102125a05ac61512c22bc42bf40af8412361427a85c880fb166c01a407780ee01f2049c4db006901a60cb80970c2a01a404940ad826e00d2054c71d0069029e29481ca814b05bc4c140a39b36152c6f640798c26172c22f85ad00f20c1202fc3690db6017410a855500bd023e32083690319023629190ec8073316c1184035811a023c00a8039014600d42c385271445028e01c89970072135400880a3005e00e402d851f1466019c51a84cb13c20e4402b40a3946600e412a8a22813f17ec017409b8a3e00ba04cc6a90a8d0256263802e811f00544fb408d802a1db451b408982d603aa03bc0770c4a186c5d5407d973604cc5ce4077865e2e8a017c02f002216d2017c5b5005e29c403b40798b961a0c1f840778b8a005403e8a1504b2023403b85ab03ea0e4401783b50f2a450c03c847119ba01fa03cc5b500ce2fbc59a4077805e318c2da402f805e0054507402f805e00fc5068079005e00fc2da86d300ee10ac5044079811201e4312802f007e16d43fd807d0bca130c0338641141214dc0484079805e00fc485402f80f211c403e85e50ab6190401780890b6a343400a8367017627cc4a8817d0b5500be03f807d0bca16d403b85c70c820054044802f0c4a023c2618e5b0ce6) (q (ReplayFast.packedGroup 6 0x244c140398016098c011813f1275004600a89df002200a4019c015120500a64cb800a8023133c01580230016018c0f780290722155c2de8011090e10b404d810500ad00a601680230016121c342806303de193400a80290d8e161c251851d020a258c37a830107120e2c4c989ed049a396c0ef867b00e100b6008800a8057002c2678067002a28b2014c0151461009e4bf827880471db4005401d803a008c0138029021601d46cf4029a21a152c7f44027825a04340514023804604b40868df28047380c0859112803b028463f802f0039007e0dc821480371604099400f846e1f0c20c400b802a28bc004c023092e0024005801b0a523b4404286ab082e003c2ee821f0e9900767fd912f0a96447a007c00b003602148e087a5049a0cf4011800f0012064c0fd80150181006e26c800b0036002400e82810052008c1b486dd15a2003c3d28193004e007a014c5f10bc5009e01f86dd03f6105c27880330181007e004802300360da400e86dd15a200fc00581930f4a003c0fd84d905aa030200ec0090046006c1b4803f0b56002c0c987a5001e07ec388801d1022201420b84030d562f8c00f8a5b00b6026c8958e01013e050c012852b1f1e03bc8a2401f9aee3c3407d8f10803b002400581930f4a003c01181fb187e008c00d83690012002c0c987a5001e07ec2d5850f00820f24388803f003a14ac8a2808d164a007c2bd87d719ca105c0788116803f3c0c060401d8012002c0c987a5001e008c0fd85ab0a1e01bc00d8369007e035200dc0090046002c0c987a5009e003e305800b00121364275800f11ba13fc354840e801f0024011800b0f4a064c007852900c23d2c01380150175003e00588050d5200240c9860b09d6008c007801b0bae0d6c030801d02fe06045338668803b002400581930c1613ac40286a90046003c00d813b0c1613ac129401b8c16332c207400f80c23d2c1b4802a80170024011800b003a16ac00f8061010200a427a800f003600ae10a805d203a406c08780268053182c04080611bb60da410a805d202a40740868026803f0124004801f0c2210445ef8cbe803f008c00580490012007c014811b020e00ac1e7802d20620cd435182b500720354295402d80560f3c02484d909f200a4083811b003e002c13c838f056a0cec19a850d0cfd00ae014810709d2002a014c023003a16ac005800909b21d5c015840309ea003c2eb85d90052326c0168059021e341c0628168805b03948a982408057002c00f93b5003a008c00483cf03f6009c01f807a8053003c04181fb21d1007e126800a803b012405384030206094c005c00b003e002400e84f503110076664800b80920024005861108223cfc65f400b8052008c005802b003e012407b8009003a07ec0138529022a044c0538df908061604011805b13ce255c5018c911e9207cc4f88a5f0716317403e401d8052008c005801f0a4600740988df90b0200544f3899914be280c2348a5a805300a40118009002a0252014c0290a46002c00f8009004600b42d5836900b100b6011802900160f3c015801d067a04540604029801600ac00f8009004607ec013852920aa326c011800b001200a400a8bb10c820242014c02d2289009e1b4821500ba4062005c00b0b560d840248023001616ac0538403022614a4004803f0056007c3ba80271bf200a48c283bd192203cc0264029803e002c2d58529004e37e425a84d90012012405384030ce2479c3ba8183041604a4014804508fd00a62018cd300c9009e00f800b0b560124004852900461dd40fd80090a52415464d802309b2341406280468017024c004803f0056008c02484d903f600a46828027018a011c0058acb00f5009e0118009003e00a402884f5007e00ac09f84991dae1364338867b01d20cec7d28e270086009c0714029804600240fd813f007e00ac03584f51826023c01480770a2a2ec433d87711c4e010c0138e96811f002409f802303f600fc015849900f6398c30980aa80f72b440604077804601ac27a8009027e304c07c81fb007e00ac24c8049005214545d8807709263a5c568802680ef215c1c08613025501ae0118009007e07ec02d809b1a7501460fd80588057008c8e0800900a200ac1b480610ffa013e0fd8d028057041c08c802b09ea378a023cbb118dd00ae011800900c201440838119009e00ac3fe81fb0e9a47042d5801f0092136427c8403004a0164023806b004608ac116826b193614ac5d8864101d63e540a5912c80d70a2419383151aae32346fc847f1e820f7a023c06b04f602c402384330ce2323202ccf6f21ca052c0a48dd9230a4062028c0930232041c1e78403004600248e08061004a04c402784d9074e0da40478abf0d1633f4056404f80560ad401183cf080604c400491c1004a02bc1b480c71fa9007e024801f0ef21364027851918f5013e0538403210101360fd80e312ae3f840d69018803f008c028804d082e1d141a280e50e9a326c027804d00a21d141a2877902b20a2c011841701ca1d3464d8403004a09ac00f852a80a3013420b840301ca1de40ac8745004a08b4145404d8092029c3bc404980121364355857b09ee13cc0249137022219b42e785cb1e9a14042f44049809a039427b86ab00924182026c4f309ee1aac00490550bb500e626c868b228a32ec11483410675) (ReplayFast.packedGroup 6 0x1cc00e405f80ee0194058402f80ee019403e80d1013d00360468005002a1a6c03b800d003b0024002800b0d3601dc03284192342037c15a877d00f2396c12685bf0cf6021c038400d8afa003435640058012001400e80210dba02e400a800f03162ada007c00900ad0016033808d003a1b7401780b900ee001434d80650cfe003c8db8503019617ac06f808f03aa0dec355819500bd019e0048015003a008433d85df144d003e00480150d36019465d800e80bf1a6c03281cd011646dc06f401d811a1a6c03b8e430a0a1424002892900be00741f48aac803b007406d405f811e01dc0328379013d01360fa83b90ea5012e312807e80771614054400f814a003a01bc089001d00be141800e804709f400740218502003a00dc01b001d007e00f8021021a00bc6f440219bca042c881401fa1e6378409690f48007005400180198012289a001c00f0006006c009800f164a000c0bc80190016017c284808e8033000c040800f000605e40118017012a02640078009164a172c033806b056a191c28284310bf2351c139803b1826006420d4003801e000c004800f014e0054035807b00ea01240468099012a005c35086a7010a00840e2801f100e2f2432380370cf6018455285fd220d00de007806b197617e44b0827705990086035807b00ea005c04a8049014e023404c8037004214e40264021801e2c9400a806b00f601d4042808d050209cc125823f0842012c05580210c8e41f2025c419007a027201bcb2500ea005c02486a90d4201ac04b878f12320f8c01b80bb03a625141fa806d00d226b473b8452806f005403a86a1009603247db8bc900ea1a84035803702490326007806b04fa092c4b083f5006f00dc73b8cba814f002421680a6818301d402486a90181029e0428015145a003c042806b00f601d40018017014e00547be808d00d601ec03a8095002e0214323865280830254076403f8d520b04658400f8082032401f801500b6041400740c98192019c06340cd8012018a064c009099d031e00a80c5801228b2061c043146103061cd80a28133026402640278486009a05ec41900e602f204ec0510182027487940c180a2027487f81271bc902fe0fa8062801715dc005407980f2002a011c0230a85022e045800a80cf019c00540178046005a05dc023078d02e601180bf001501ce039800a8167008c24d405f8046017a058c023043902be01180d8815b008c46140ab80463ea2053c02322b9028e0118fce81433334005409f80461da204ec023034902660118c32812b008c65a409380463222048cbf70015023e5e7800a811b161c0054087804622d2042c7370015020e298800a810314b4005407b8d22002a03bc6c7001501d6368800a80df1a14005406b8d06002a032c6810015018e011806280a7008c4a7405180460e9a024c0230429011e0118a008063008c502401b8d1e002a009c6e70015000e1b3800a80030054021800b0006000400d80150092003c77d8f7900a2008c2d1813f028605046f2893b2049000e01180010036005402485a3001e000c0b0815f09aa0afc0238efb1bca054428790fe8007015c000801b002a012400180430a2e4402001c00f0b02161406780a9008e00c42d240018016006c024800f000600041b389a28003008c00786af1866004c1d3836b07560bdc17982cf07a60bfc60580010a2e014a030c0230ed5014e06580db07d2021a000c5a30d5e16140768ff920663c3c85e9077214244c40eb80c903560f6c070805304420bf491286290001000e024800300ae0176011818707121abc1d380d10b0a153c6ba4057802a0042001c0150022008c00d80150092168c357800309aa016402b80cf1911015e2d186af0b0a03b402b405980460f4a02bc0231e1e3e440a08143206624ec7014003804606a400d80150092168c357800f027e0e9c1e9836b000616140768f9112ca3fe2001c0230d5e0e9c06781cf0ed6000c4ef401b8016003c00a80510046006c00a80490b461abc007813f0246015c02c83a718660f4c06780d1009a3bfc17f8e4880af04fc357851d0136008c09183a718660f4c82282ff0171006e0058023002a012402b801b0136018c0fa8ce7145a010c21685571451006e00a8057027e048c024800f00b2033c02e804721fe00c47bc801b0472124c8128439028e379200dc01500ba011c02b813f0246012402c80cf00361caa02ec01500ae04fc091804900b2033c06883810cfa00d4021850921fd016602189e480af002c00a800f00a30d9c26a404f82aa16ca00fc023003d0136011821880930054016805a808f008c4ec89da8087008c031839113bd00c6018850b016500460088952801f002c04e800e807f098c005400f802a003c26a403989ce36d407480c4801f008c0058039008e34e400a80432032098c004803f038a04fc65a8bc90242010402c816d1bb243a414d810b0a12141421a86a721ae00d4007836f03cd011e00580410012098c28790e5008b026c2434043807237640a9903f0a1e4392020ca8f001500fe01180150072376409f8215024640640a68ef68073002c00a8039007e04e477b8041027e0024298812301320a6a01fc0230016010400a8039203204fc01f86850a5a14c402d86dd03e207d44a78aed0d25010600a8039203204fc8728149029e3dbc77b803f81ca))) (q (ReplayFast.packedGroup 4 0x3409f8025186e2f2400b809b004e007c003801b21fd009e004803d0f1e03fc159401f8012005402d809b017e013a003c00900aa001c75b8d95003d005e041801680471944327804c802f005461b8025001a000c0048015027e004c35386a1002e008c4d1803e804700240378015027e09b44c1842d20a6113c5694017801200544038017006e06e41cd8027220e0aa401182c8804f002c1c080411bf10096004805b027e048c0248ecf003b07d40f88052801b0054063801d004a00b402d80cd001207d409f8993001223943ca89df2286010c71b8d750019009600480031461007606380cd005a002402d8045020a07d43a987e10f3e23944c9400d8b020012005c00900261aa4065800501a2035c04980dd00c22f2419c80b5016d0016065808300261aa403782e10069000e03b80130052002402b808d0a120024002800d0006359c03280bd004e0074005857d0609007627184e50049002e002800d011a000c34d8091002a073c0048bc90072198a001c009001607ac04680150a3a01dc0328003013e160403184870b5e1f843cf83b513be0e2c4f640038012001403b8003001602bc05c81eb001a023400a806500e6106465c8f2304de024c144824d0012002c00a806500c6121c516803d01a6264a006c00b005e0034001801700be) (q (ReplayFast.packedGroup 3 0xb402d8083000e000c002842d001a297401881f5206a409c01180ad206d003609f80f70d52028c02d800d028202cc7bd804b015a3e62006d02707fa00ec0284005801204fc518801d07fa16042c28004800300b4004805b000600340fa804700620414000400d801228b400480450006016c08285b30fb2450c00686f500610036211890a800f00b400a8003000e002e00480c2800f002400a805b017e002400780170006001c02c8e25027e026400a805b12160034062800b01da28c430e8c3c8017002c0284017801204fc001800701320054006801705ba004200bc009002a000c01e80011461001e004801500b6) (ReplayFast.packedGroup 2 0x90002193401540018052002401980150006002c0028001027e000c00380f7005a020c009809901820f34227802101420062002c009000204fc00380f7000600b4009805b0d5200140a78145002228c465880a300ba3caa002c0010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38676 : (runProg 6 (evenMask 217) (s38676,get4 s38676 0) p38676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h79 h84 h91 h94 h99 h104 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s38676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7395 u116 116),(R u1 Z4 1)⟩,⟨Z796,(R Z5349 u26 26),Z796,Z796⟩,⟨Z1744,(R u58 Z6029 58),Z1744,Z1744⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z6874 u104 104),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4403,(R Z7638 u104 104),Z269⟩,⟨(R u84 Z1010 84),(R Z5438 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,(R Z6288 u116 116),Z1931,Z1931⟩,⟨(R u121 Z3045 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z469,(R Z4787 u26 26),(R Z7788 u104 104),Z469⟩,⟨Z1197,(R Z5594 u117 117),Z1197,Z1197⟩,⟨(R Z2188 u122 122),(R Z6548 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3357,(R Z7150 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z596,(R Z5040 u60 60),Z596,Z596⟩,⟨(R Z1496 u94 94),Z5822,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z6752,Z2401,Z2401⟩,⟨Z3575,(R Z7270 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4007,Z7453,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5371 u26 26) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,⟨Z2831,(R Z6899 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z298 u69 69),Z4495,(R Z7679 u104 104),(R Z298 u69 69)⟩,⟨Z1060,(R Z5493 u91 91),Z1060,Z1060⟩,⟨Z1977,(R (R u58 Z6341 58) u116 116),Z1977,Z1977⟩,⟨(R u126 Z3195 126),Z7042,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z488,(R Z4832 u50 50),(R Z7836 u104 104),Z488⟩,⟨Z1222,Z5644,Z1222,Z1222⟩,⟨(R (R Z2264 u42 42) u43 43),(R u58 Z6597 58),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3422,(R Z7186 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5216 u50 50) u91 91),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1588,(R Z5856 u50 50),Z1588,Z1588⟩,⟨(R Z2451 u79 79),(R Z6777 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3620,Z7301,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4099 u50 50),Z7506,(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z5400 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,(R Z6152 u104 104),Z1833,Z1833⟩,⟨(R Z2872 u117 117),Z6923,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4631,(R Z7726 u104 104),(R u7 Z338 7)⟩,⟨Z1118,(R Z5515 u50 50),Z1118,Z1118⟩,⟨Z2036,Z6416,Z2036,Z2036⟩,⟨Z3259,Z7060,Z3259,Z3259⟩⟩,⟨⟨Z547,Z4895,Z547,Z547⟩,⟨Z1322,(R Z5698 u117 117),Z1322,Z1322⟩,⟨Z2285,(R (R (R u58 Z6681 58) u104 104) u116 116),Z2285,Z2285⟩,⟨Z3458,Z7216,Z3458,Z3458⟩⟩,⟨⟨Z685,(R Z5274 u42 42),Z685,Z685⟩,⟨Z1639,(R u58 Z5878 58),Z1639,Z1639⟩,⟨(R Z2502 u104 104),Z6818,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3696,Z7334,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4295 u26 26),Z7587,(R u84 Z179 84)⟩,⟨(R Z938 u20 20),(R Z5418 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z6228 u116 116),Z1888,Z1888⟩,⟨(R Z2926 u116 116),Z6967,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4703 u60 60),(R (R Z7757 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5563,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6480,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R Z7113 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z578,(R Z4965 u91 91),Z578,Z578⟩,⟨(R u84 Z1437 84),(R Z5750 u60 60),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2342,Z6725,Z2342,Z2342⟩,⟨Z3519,(R Z7243 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5319 u26 26) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5972,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2611 u122 122),Z6848,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3764,(R (R Z7357 u28 28) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3832,Z7425,(R u1 Z10 1)⟩,⟨Z800,(R (R Z5353 u26 26) u42 42),Z800,Z800⟩,⟨Z1751,(R u58 Z6041 58),Z1751,Z1751⟩,⟨(R (R Z2745 u49 49) u61 61),(R Z6879 u116 116),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩⟩,⟨⟨Z285,Z4411,Z7654,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5456 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6300,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7010,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z476,(R Z4794 u26 26),Z7793,Z476⟩,⟨(R Z1205 u20 20),(R (R Z5611 u42 42) u50 50),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6560 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3375,(R Z7161 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z609,(R (R Z5052 u60 60) u117 117),Z609,Z609⟩,⟨Z1553,Z5831,Z1553,Z1553⟩,⟨Z2425,Z6756,Z2425,Z2425⟩,⟨Z3594,Z7280,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4031,Z7458,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R Z5377 u26 26) u42 42),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z6104,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2839,Z6904,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z308 7),Z4535,(R Z7693 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5500 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),Z6360,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),Z7047,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z492,Z4837,(R Z7842 u116 116),Z492⟩,⟨(R u84 Z1226 84),(R (R Z5648 u60 60) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2272 107),(R (R u58 Z6653 58) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z652,Z5222,Z652,Z652⟩,⟨(R Z1603 u79 79),(R (R Z5860 u50 50) u60 60),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2463,(R Z6783 u28 28),Z2463,Z2463⟩,⟨Z3661,(R Z7315 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u26 26),(R Z7525 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5404 u26 26) u50 50) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,Z6176,Z1837,Z1837⟩,⟨Z2876,(R Z6930 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z342 7),Z4647,(R Z7733 u28 28),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R Z5519 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z6436,Z2044,Z2044⟩,⟨(R u126 Z3292 126),Z7067,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z553,(R Z4901 u60 60),Z553,Z553⟩,⟨(R Z1338 u122 122),(R (R Z5703 u60 60) u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,Z6692,Z2295,Z2295⟩,⟨Z3472,(R Z7225 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z693,Z5304,Z693,Z693⟩,⟨Z1649,(R u58 Z5898 58),Z1649,Z1649⟩,⟨(R Z2506 u104 104),(R Z6824 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3735,Z7339,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4311 u26 26),Z7599,(R u84 Z187 84)⟩,⟨(R u84 Z944 84),(R Z5424 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1897,Z6240,Z1897,Z1897⟩,⟨(R (R Z2930 u104 104) u116 116),Z6976,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4719 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R Z5573 u50 50) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6496 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7122,Z3323,Z3323⟩⟩,⟨⟨Z583,(R Z4977 u60 60),Z583,Z583⟩,⟨(R Z1443 u91 91),(R (R Z5768 u42 42) u50 50),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2347,Z6731,Z2347,Z2347⟩,⟨Z3525,Z7247,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R Z5327 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R u58 Z5985 58),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2634 u35 35) u49 49) u59 59),(R Z6854 u116 116),(R (R (R Z2634 u35 35) u49 49) u59 59),(R (R (R Z2634 u35 35) u49 49) u59 59)⟩,⟨Z3801,(R Z7372 u104 104),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z7438,(R u1 Z15 1)⟩,⟨(R Z805 u79 79),(R Z5360 u26 26),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1755,Z6056,Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,Z4439,Z7659,Z290⟩,⟨Z1023,(R (R (R Z5467 u42 42) u50 50) u91 91),Z1023,Z1023⟩,⟨Z1960,(R Z6312 u28 28),Z1960,Z1960⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7025 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z480,(R Z4799 u91 91),(R Z7808 u104 104),Z480⟩,⟨Z1210,(R Z5630 u60 60),Z1210,Z1210⟩,⟨(R u107 Z2225 107),(R u58 Z6577 58),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3384,(R (R Z7165 u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z5196 u26 26),Z623,Z623⟩,⟨Z1560,Z5836,Z1560,Z1560⟩,⟨Z2430,Z6763,Z2430,Z2430⟩,⟨Z3610,(R Z7284 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4063 u91 91),(R Z7477 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z5381 u26 26) u42 42),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6124,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2851,(R Z6912 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z321 71),(R Z4559 u42 42),(R Z7718 u104 104),(R u71 Z321 71)⟩,⟨Z1082,(R (R (R Z5504 u60 60) u91 91) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6380,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R Z7051 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z514,(R (R Z4862 u42 42) u50 50),(R Z7847 u104 104),Z514⟩,⟨(R u121 Z1268 121),(R Z5652 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2276 107),Z6664,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3443,(R Z7200 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z5231 u117 117),Z663,Z663⟩,⟨Z1614,(R (R Z5864 u60 60) u117 117),Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6791 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3672,Z7321,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4259 u26 26),(R Z7552 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5408 u26 26) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1853 99),Z6192,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2885,Z6940,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),Z4663,(R (R Z7739 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5534,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z6452,Z2053,Z2053⟩,⟨(R u126 Z3302 126),Z7076,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z561,(R Z4940 u26 26),Z561,Z561⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5707 u60 60),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6708,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,Z7230,Z3491,Z3491⟩⟩,⟨⟨(R Z702 u94 94),(R Z5309 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1653 u94 94),(R u58 Z5930 58),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2547 121),Z6838,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3750,Z7347,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4327 u91 91),Z7619,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R Z5428 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1919 u69 69),Z6252,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2957 121),Z6981,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4741 u42 42),(R (R Z7768 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5578,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z6512,Z2173,Z2173⟩,⟨Z3328,Z7127,Z3328,Z3328⟩⟩,⟨⟨Z587,(R Z4987 u117 117),Z587,Z587⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z5777 u42 42) u50 50) u60 60),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z6738 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,(R Z7253 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z771,(R (R Z5338 u26 26) u60 60),Z771,Z771⟩,⟨(R u65 Z1704 65),Z6000,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2656 99),Z6859,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3808,Z7385,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R (R Z7448 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R Z809 u79 79),(R Z5366 u26 26),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1759,(R u58 Z6077 58),Z1759,Z1759⟩,⟨Z2825,Z6892,Z2825,Z2825⟩⟩,⟨⟨(R Z294 u69 69),(R Z4453 u117 117),Z7675,(R Z294 u69 69)⟩,⟨Z1047,(R Z5483 u91 91),Z1047,Z1047⟩,⟨(R Z1972 u104 104),Z6328,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7032 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z484,Z4813,(R Z7815 u116 116),Z484⟩,⟨Z1217,Z5637,Z1217,Z1217⟩,⟨(R u107 (R u99 Z2235 99) 107),(R u58 Z6585 58),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3390,Z7177,Z3390,Z3390⟩⟩,⟨⟨Z632,(R (R Z5206 u26 26) u60 60),Z632,Z632⟩,⟨Z1574,(R Z5852 u60 60),Z1574,Z1574⟩,⟨(R u107 Z2438 107),Z6768,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3616,Z7289,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4075,Z7487,(R u1 Z44 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5396 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1829,Z6136,Z1829,Z1829⟩,⟨Z2859,Z6919,Z2859,Z2859⟩⟩,⟨⟨Z334,(R Z4579 u42 42),Z7722,Z334⟩,⟨Z1105,(R (R Z5508 u60 60) u91 91),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6404,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3246,Z7056,Z3246,Z3246⟩⟩,⟨⟨(R Z519 u43 43),(R Z4887 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1280 121),(R Z5685 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2281,Z6672,Z2281,Z2281⟩,⟨Z3449,Z7204,Z3449,Z3449⟩⟩,⟨⟨Z679,Z5255,Z679,Z679⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5869 u60 60) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2490,Z6800,Z2490,Z2490⟩,⟨Z3689,Z7328,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4275 u26 26) u42 42),Z7556,Z163⟩,⟨Z909,(R (R Z5414 u26 26) u117 117),Z909,Z909⟩,⟨Z1873,Z6212,Z1873,Z1873⟩,⟨(R (R Z2900 u54 54) u64 64),Z6958,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4683 u50 50),(R (R Z7746 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R Z5549 u42 42) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6464,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7102 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z574,(R Z4952 u91 91),Z574,Z574⟩,⟨Z1433,Z5731,Z1433,Z1433⟩,⟨Z2330,Z6715,Z2330,Z2330⟩,⟨Z3503,(R Z7236 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5313 u26 26) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),Z5960,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2605,(R (R Z6843 u28 28) u104 104),Z2605,Z2605⟩,⟨Z3758,(R Z7351 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z263,(R Z4367 u91 91),(R (R Z7625 u104 104) u116 116),Z263⟩,⟨(R u84 Z1002 84),(R (R Z5433 u42 42) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R u58 Z6269 58),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4768 u26 26),Z7783,(R Z461 u26 26)⟩,⟨Z1177,(R (R Z5582 u60 60) u117 117),Z1177,Z1177⟩,⟨(R Z2183 u122 122),(R Z6528 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨Z591,(R Z5010 u60 60),Z591,Z591⟩,⟨Z1485,(R (R Z5786 u42 42) u60 60),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6747,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,(R Z7260 u104 104),Z3548,Z3548⟩⟩,⟨⟨Z780,(R Z5345 u26 26),Z780,Z780⟩,⟨Z1739,Z6016,Z1739,Z1739⟩,⟨(R Z2661 u116 116),Z6870,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3821,(R Z7389 u104 104),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7405,(R u1 Z5 1)⟩,⟨Z797,(R (R Z5350 u26 26) u60 60),Z797,Z797⟩,⟨Z1746,Z6036,Z1746,Z1746⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z6875 u104 104),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4405 u117 117),Z7639,Z270⟩,⟨(R u84 Z1013 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1937,(R u58 Z6289 58),Z1937,Z1937⟩,⟨(R u121 Z3046 121),Z7001,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z470,(R (R Z4789 u26 26) u42 42),(R (R Z7789 u104 104) u116 116),Z470⟩,⟨Z1198,(R Z5596 u60 60),Z1198,Z1198⟩,⟨(R u107 Z2216 107),(R (R u58 (R Z6549 u28 28) 58) u104 104),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3359,(R Z7158 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z597,Z5041,Z597,Z597⟩,⟨(R Z1497 u94 94),(R (R Z5826 u50 50) u60 60),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2403,Z6753,Z2403,Z2403⟩,⟨Z3589,Z7271,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4011 u42 42),Z7455,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z5374 u26 26) u42 42),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R Z6096 u116 116),Z1764,Z1764⟩,⟨Z2833,Z6900,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z302 7),(R Z4499 u117 117),(R (R Z7680 u104 104) u116 116),(R u7 Z302 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5497 u50 50) u60 60) u91 91),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1981 7),(R Z6344 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3197 126),(R Z7043 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z489,(R Z4834 u117 117),(R Z7838 u116 116),Z489⟩,⟨Z1223,(R Z5645 u60 60),Z1223,Z1223⟩,⟨(R u107 Z2269 107),Z6600,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3424,Z7187,Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5218 u91 91) u117 117),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1594,(R (R Z5857 u50 50) u117 117),Z1594,Z1594⟩,⟨Z2454,Z6778,Z2454,Z2454⟩,⟨Z3623,(R Z7302 u104 104),Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,Z7508,(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R (R Z5401 u26 26) u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,Z6160,Z1834,Z1834⟩,⟨(R Z2873 u117 117),Z6926,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4633 u117 117),(R Z7728 u116 116),(R u7 Z339 7)⟩,⟨Z1121,Z5516,Z1121,Z1121⟩,⟨Z2038,(R u58 Z6425 58),Z2038,Z2038⟩,⟨Z3260,Z7062,Z3260,Z3260⟩⟩,⟨⟨Z548,(R Z4896 u60 60),Z548,Z548⟩,⟨Z1328,Z5699,Z1328,Z1328⟩,⟨Z2287,(R (R Z6684 u104 104) u116 116),Z2287,Z2287⟩,⟨Z3469,Z7221,Z3469,Z3469⟩⟩,⟨⟨Z687,(R (R Z5275 u42 42) u60 60),Z687,Z687⟩,⟨Z1640,(R u58 Z5886 58),Z1640,Z1640⟩,⟨Z2503,Z6820,Z2503,Z2503⟩,⟨Z3729,Z7335,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4299 u26 26) u117 117),(R Z7591 u28 28),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),(R Z5420 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R u58 Z6229 58),Z1893,Z1893⟩,⟨(R (R Z2927 u104 104) u116 116),Z6971,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4707,(R Z7758 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5565,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6484,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R Z7116 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z579,Z4966,Z579,Z579⟩,⟨(R u84 Z1438 84),(R Z5752 u60 60),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2344,(R Z6726 u104 104),Z2344,Z2344⟩,⟨Z3521,Z7244,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5320 u26 26) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5976,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6850,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3786,Z7362,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,Z7428,(R u1 Z11 1)⟩,⟨Z801,(R Z5356 u26 26),Z801,Z801⟩,⟨Z1752,Z6044,Z1752,Z1752⟩,⟨(R u126 Z2809 126),Z6880,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,Z4419,(R Z7655 u104 104),Z287⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5459 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6304,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7022 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z477,(R (R Z4795 u26 26) u117 117),(R Z7796 u116 116),Z477⟩,⟨Z1206,(R (R Z5615 u42 42) u60 60),Z1206,Z1206⟩,⟨(R u107 Z2222 107),(R (R Z6564 u28 28) u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3376,Z7162,Z3376,Z3376⟩⟩,⟨⟨Z615,(R Z5054 u60 60),Z615,Z615⟩,⟨Z1554,(R Z5832 u117 117),Z1554,Z1554⟩,⟨(R Z2426 u43 43),Z6758,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3595,(R Z7281 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4035 u117 117),(R Z7459 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5378 u26 26) u42 42) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1797 99),Z6112,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2848,Z6905,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4539 u117 117),(R (R Z7695 u28 28) u116 116),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5501 u60 60) u91 91),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6364 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),(R Z7048 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R Z4847 u60 60),(R (R Z7844 u104 104) u116 116),Z493⟩,⟨(R u84 Z1227 84),(R Z5649 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2273 107),(R Z6656 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3430,Z7193,Z3430,Z3430⟩⟩,⟨⟨Z653,Z5223,Z653,Z653⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5861 u50 50),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2472,Z6784,Z2472,Z2472⟩,⟨Z3663,Z7316,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,Z7533,(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R (R Z5405 u26 26) u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1838,Z6180,Z1838,Z1838⟩,⟨(R Z2877 u117 117),Z6931,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4651 u50 50),(R Z7735 u28 28),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z5520,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,Z6440,Z2047,Z2047⟩,⟨(R u126 Z3293 126),Z7071,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z555,(R Z4903 u60 60),Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5704 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2310,(R u58 Z6697 58),Z2310,Z2310⟩,⟨Z3473,Z7226,Z3473,Z3473⟩⟩,⟨⟨Z696,(R Z5305 u60 60),Z696,Z696⟩,⟨Z1650,(R u58 Z5910 58),Z1650,Z1650⟩,⟨(R u121 Z2535 121),Z6831,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z7341 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4313 u91 91),Z7606,(R Z189 u67 67)⟩,⟨(R u84 Z947 84),(R (R Z5425 u50 50) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z6244,Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R Z6977 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4725,(R (R Z7762 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z5575 u50 50) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R u58 Z6497 58),Z2164,Z2164⟩,⟨Z3324,(R Z7123 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z584,Z4978,Z584,Z584⟩,⟨Z1447,(R (R Z5772 u42 42) u60 60),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3527,(R Z7248 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z758,(R Z5328 u26 26),Z758,Z758⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5988,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2651 99),Z6855,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3803,(R Z7375 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R Z7444 u28 28),(R u1 Z16 1)⟩,⟨(R Z806 u79 79),(R (R Z5361 u26 26) u60 60),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6889,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4443,(R Z7665 u116 116),Z291⟩,⟨Z1032,(R (R (R Z5471 u42 42) u60 60) u91 91),Z1032,Z1032⟩,⟨Z1968,(R u58 Z6313 58),Z1968,Z1968⟩,⟨(R (R Z3119 u116 116) u122 122),Z7026,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z481,(R Z4800 u91 91),(R Z7809 u104 104),Z481⟩,⟨Z1212,Z5631,Z1212,Z1212⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6580,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3385,(R Z7166 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z624,(R (R Z5198 u26 26) u42 42),Z624,Z624⟩,⟨Z1565,(R (R Z5841 u50 50) u60 60),Z1565,Z1565⟩,⟨(R u107 Z2432 107),Z6765,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,(R (R Z7285 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R Z7480 u104 104),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5391 u26 26) u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6128,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2856,Z6914,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4567 u42 42) u50 50),Z7719,(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5505 u91 91) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z6384 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7052,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4866 u42 42) u60 60),(R (R Z7848 u104 104) u116 116),(R Z515 u43 43)⟩,⟨(R u121 Z1270 121),(R Z5661 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2278 107),(R (R u58 Z6665 58) u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3445,Z7201,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5234,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5866 u60 60),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6792,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3675,Z7324,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4263 u26 26),Z7553,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5410 u26 26) u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,(R Z6196 u28 28),Z1859,Z1859⟩,⟨Z2888,(R Z6941 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4671,(R Z7740 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5538 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,(R Z6456 u28 28),Z2054,Z2054⟩,⟨(R u126 Z3303 126),(R Z7077 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z564,(R (R Z4942 u26 26) u42 42),Z564,Z564⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5711 u42 42) u50 50),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R u58 Z6709 58) u116 116),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),(R Z5310 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1654 u94 94),(R (R u58 Z5934 58) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,(R Z7348 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4343 u91 91),Z7620,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5429 u60 60) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6256 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),Z6986,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4745 u50 50),(R Z7771 u104 104),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5579 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,(R Z6516 u104 104),Z2175,Z2175⟩,⟨Z3335,(R Z7128 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z588,(R Z4989 u60 60),Z588,Z588⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5778 u42 42) u50 50),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6739,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R (R Z7255 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z774,(R Z5340 u26 26),Z774,Z774⟩,⟨Z1712,(R u58 Z6005 58),Z1712,Z1712⟩,⟨Z2657,Z6860,Z2657,Z2657⟩,⟨Z3809,(R Z7386 u116 116),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7449 u28 28),(R u65 Z22 65)⟩,⟨Z811,(R (R Z5367 u26 26) u50 50),Z811,Z811⟩,⟨Z1760,Z6080,Z1760,Z1760⟩,⟨Z2826,Z6895,Z2826,Z2826⟩⟩,⟨⟨(R Z295 u69 69),(R Z4455 u117 117),(R Z7676 u116 116),(R Z295 u69 69)⟩,⟨Z1049,(R (R Z5484 u91 91) u117 117),Z1049,Z1049⟩,⟨(R Z1973 u104 104),(R Z6332 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7039,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z485,(R Z4822 u117 117),(R Z7817 u116 116),Z485⟩,⟨(R u84 Z1219 84),(R (R Z5641 u50 50) u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2238 107),Z6588,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3413,Z7182,Z3413,Z3413⟩⟩,⟨⟨Z635,(R Z5208 u91 91),Z635,Z635⟩,⟨Z1577,(R (R Z5853 u50 50) u117 117),Z1577,Z1577⟩,⟨(R u107 Z2439 107),Z6771,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3617,(R Z7290 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,(R Z7488 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5397 u26 26) u50 50),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1830,(R u58 Z6145 58),Z1830,Z1830⟩,⟨Z2860,Z6920,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z335 7),(R Z4587 u42 42),(R Z7723 u104 104),(R u7 Z335 7)⟩,⟨Z1108,(R Z5511 u42 42),Z1108,Z1108⟩,⟨Z2031,Z6408,Z2031,Z2031⟩,⟨Z3247,Z7057,Z3247,Z3247⟩⟩,⟨⟨(R u107 Z523 107),Z4888,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1282 u91 91),Z5686,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2282,(R (R u58 Z6673 58) u104 104),Z2282,Z2282⟩,⟨Z3451,Z7209,Z3451,Z3451⟩⟩,⟨⟨Z680,(R Z5256 u60 60),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5871 u60 60) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z6807,Z2493,Z2493⟩,⟨Z3690,(R Z7330 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4283 u26 26),Z7572,(R Z164 u20 20)⟩,⟨Z910,(R (R Z5415 u26 26) u60 60),Z910,Z910⟩,⟨Z1879,(R Z6216 u104 104),Z1879,Z1879⟩,⟨(R (R Z2902 u54 54) u64 64),Z6959,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4691 u50 50),(R (R Z7754 u28 28) u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1143 7),(R Z5550 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R u58 Z6469 58),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3315,Z7107,Z3315,Z3315⟩⟩,⟨⟨Z575,(R Z4953 u91 91),Z575,Z575⟩,⟨(R u84 Z1434 84),(R Z5736 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2334,Z6717,Z2334,Z2334⟩,⟨Z3505,Z7237,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5314 u26 26) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R u58 Z5961 58),Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6844 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3759,Z7352,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z266,Z4371,(R Z7628 u116 116),Z266⟩,⟨(R u84 Z1004 84),(R Z5435 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6993 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4780 u117 117),Z7784,(R Z462 u42 42)⟩,⟨Z1182,(R Z5583 u117 117),Z1182,Z1182⟩,⟨(R Z2185 u122 122),Z6532,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3352,(R Z7140 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z592,(R (R Z5019 u42 42) u60 60),Z592,Z592⟩,⟨Z1487,(R (R Z5788 u42 42) u60 60),Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z6748,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩,⟨⟨Z782,(R (R Z5346 u26 26) u50 50),Z782,Z782⟩,⟨Z1740,Z6020,Z1740,Z1740⟩,⟨Z2672,Z6871,Z2672,Z2672⟩,⟨Z3823,(R (R Z7390 u104 104) u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7417,(R u1 Z6 1)⟩,⟨Z798,(R Z5351 u26 26),Z798,Z798⟩,⟨Z1749,(R u58 Z6037 58),Z1749,Z1749⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6876 u104 104) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4407 u117 117),(R Z7643 u28 28),Z271⟩,⟨(R u84 Z1017 84),(R (R Z5441 u60 60) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6292,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7003,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z472,(R Z4792 u26 26),(R Z7790 u104 104),Z472⟩,⟨Z1202,Z5601,Z1202,Z1202⟩,⟨(R u107 (R u99 Z2217 99) 107),(R (R Z6552 u28 28) u104 104),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3372,Z7159,Z3372,Z3372⟩⟩,⟨⟨Z598,(R (R Z5045 u50 50) u60 60),Z598,Z598⟩,⟨(R Z1498 u94 94),(R Z5828 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,(R Z6754 u28 28),Z2404,Z2404⟩,⟨Z3591,(R Z7278 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4019,(R Z7456 u104 104),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z843 65),(R (R Z5375 u26 26) u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R u58 Z6097 58),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2836,Z6901,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),Z4523,(R Z7688 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5498 u50 50) u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1986 7),Z6348,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3198 126),Z7044,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z490,Z4835,Z7839,Z490⟩,⟨Z1224,Z5646,Z1224,Z1224⟩,⟨(R u107 Z2270 107),Z6608,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3425,Z7189,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5220 u60 60) u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R (R Z5858 u50 50) u60 60) u117 117),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2459,Z6780,Z2459,Z2459⟩,⟨Z3635,Z7307,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),Z7516,(R u65 Z67 65)⟩,⟨Z897,(R Z5402 u26 26),Z897,Z897⟩,⟨Z1835,Z6168,Z1835,Z1835⟩,⟨(R Z2874 u117 117),(R Z6927 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4635 u117 117),Z7729,(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z5517 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,⟨Z3261,(R Z7063 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z550,(R Z4898 u117 117),Z550,Z550⟩,⟨(R (R Z1336 u94 94) u122 122),Z5701,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2288,(R (R u58 Z6685 58) u104 104),Z2288,Z2288⟩,⟨Z3470,(R Z7222 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z689,(R Z5290 u60 60),Z689,Z689⟩,⟨Z1641,(R u58 Z5890 58),Z1641,Z1641⟩,⟨(R Z2504 u104 104),Z6821,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3732,Z7337,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4303 u26 26),(R Z7593 u28 28),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R (R Z5421 u42 42) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,Z6232,Z1894,Z1894⟩,⟨(R Z2928 u104 104),(R Z6972 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4709 u117 117),(R (R Z7759 u28 28) u104 104),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5568 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6488 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7117,Z3321,Z3321⟩⟩,⟨⟨Z580,Z4968,Z580,Z580⟩,⟨Z1439,(R (R Z5762 u42 42) u50 50),Z1439,Z1439⟩,⟨Z2345,Z6728,Z2345,Z2345⟩,⟨Z3522,Z7245,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5323 u26 26) u91 91) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6851 u104 104),Z2613,Z2613⟩,⟨Z3787,Z7364,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R Z7429 u104 104),(R u1 Z12 1)⟩,⟨Z803,(R (R Z5357 u26 26) u50 50),Z803,Z803⟩,⟨Z1753,Z6048,Z1753,Z1753⟩,⟨(R u126 Z2812 126),(R Z6881 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,Z4427,Z7656,Z288⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5462 u60 60) u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6308,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3103,Z7023,Z3103,Z3103⟩⟩,⟨⟨Z478,(R Z4796 u26 26),(R Z7803 u104 104),Z478⟩,⟨(R Z1207 u20 20),(R Z5616 u42 42),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R u58 (R Z6565 u28 28) 58),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3378,(R Z7163 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z5056 u60 60),Z620,Z620⟩,⟨Z1557,(R (R Z5833 u60 60) u117 117),Z1557,Z1557⟩,⟨(R Z2427 u43 43),(R Z6759 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3596,Z7282,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4047,(R Z7474 u104 104),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5379 u26 26) u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6116,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2849,Z6906,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z315 7),Z4543,Z7699,(R u7 Z315 7)⟩,⟨Z1077,(R Z5502 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6368,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7049,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z496,Z4856,(R Z7845 u104 104),Z496⟩,⟨Z1228,(R Z5650 u60 60),Z1228,Z1228⟩,⟨(R u107 Z2274 107),(R u58 Z6657 58),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3439,Z7196,Z3439,Z3439⟩⟩,⟨⟨Z654,Z5224,Z654,Z654⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5862 u50 50) u60 60),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6787,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3670,Z7319,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,(R Z7534 u104 104),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1846 99),Z6184,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2878,(R Z6936 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),Z4655,(R (R Z7736 u28 28) u104 104),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),Z5524,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2051,(R Z6444 u116 116),Z2051,Z2051⟩,⟨(R u126 Z3294 126),(R Z7072 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z557,(R Z4935 u60 60),Z557,Z557⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5705 u60 60),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6700,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3488,Z7227,Z3488,Z3488⟩⟩,⟨⟨(R Z699 u94 94),(R Z5307 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1651,(R u58 (R Z5914 u28 28) 58),Z1651,Z1651⟩,⟨(R u121 Z2541 121),Z6833,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,Z7342,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4315 u91 91),(R Z7607 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z5426 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R u58 Z6245 58),Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6978,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4727,(R (R Z7764 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5576 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,⟨Z3325,Z7124,Z3325,Z3325⟩⟩,⟨⟨Z585,Z4983,Z585,Z585⟩,⟨Z1461,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R Z7251 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z765,(R (R Z5330 u26 26) u42 42),Z765,Z765⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5992 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2652,Z6857,Z2652,Z2652⟩,⟨Z3805,(R Z7383 u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R Z7445 u28 28),(R u1 Z17 1)⟩,⟨(R Z807 u79 79),(R Z5362 u26 26),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1757,(R Z6064 u28 28),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6890,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R Z4447 u50 50),(R Z7673 u104 104),Z292⟩,⟨Z1044,(R (R Z5472 u42 42) u91 91),Z1044,Z1044⟩,⟨Z1969,Z6316,Z1969,Z1969⟩,⟨(R Z3120 u122 122),(R (R Z7029 u104 104) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z482,(R (R Z4811 u60 60) u91 91),(R (R Z7810 u104 104) u116 116),Z482⟩,⟨(R u84 Z1213 84),(R Z5632 u50 50),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R u58 Z6581 58) u104 104),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3386,Z7175,Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z5201 u26 26),Z625,Z625⟩,⟨Z1566,(R (R Z5848 u60 60) u117 117),Z1566,Z1566⟩,⟨(R u107 Z2433 107),Z6766,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3614,(R Z7286 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,(R Z7484 u116 116),(R u1 Z42 1)⟩,⟨Z859,(R Z5394 u26 26),Z859,Z859⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6132 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2857,(R Z6915 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z332 71),(R Z4571 u42 42),Z7720,(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5506 u60 60) u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6392,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7054,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4881 u60 60),(R Z7849 u116 116),(R Z517 u43 43)⟩,⟨(R u121 Z1271 121),(R (R Z5666 u42 42) u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2279,(R Z6668 u116 116),Z2279,Z2279⟩,⟨Z3446,Z7202,Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5245 u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5867,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2484,Z6794,Z2484,Z2484⟩,⟨Z3677,Z7326,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4267 u26 26),Z7554,Z141⟩,⟨Z907,(R (R Z5412 u26 26) u117 117),Z907,Z907⟩,⟨(R (R Z1870 u104 104) u116 116),Z6200,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2897,Z6953,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z365 71),(R Z4675 u50 50),(R Z7742 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5540 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R u58 Z6457 58),Z2055,Z2055⟩,⟨(R u126 Z3304 126),Z7089,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4945 u26 26),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1431 84),(R (R Z5715 u42 42) u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2323,(R Z6712 u116 116),Z2323,Z2323⟩,⟨Z3500,(R Z7233 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z704 u94 94),Z5311,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1655 u94 94),(R u58 Z5942 58),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2556 u117 117),(R Z6840 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,Z7349,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4355 u91 91) u117 117),(R Z7621 u116 116),Z247⟩,⟨(R u84 Z999 84),(R Z5430 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6260,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6987 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R Z4749 u60 60),(R Z7774 u116 116),Z436⟩,⟨(R u71 Z1174 71),Z5580,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z6520,Z2177,Z2177⟩,⟨Z3337,(R Z7131 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z589,Z4990,Z589,Z589⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5781 u42 42) u60 60),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6742,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,(R Z7256 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z777,(R (R Z5342 u26 26) u42 42),Z777,Z777⟩,⟨(R Z1735 u50 50),Z6008,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u99 Z2658 99),(R Z6861 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3818,Z7387,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R (R Z7451 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R Z5369 u26 26) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R (R u58 Z6081 58) u104 104),Z1761,Z1761⟩,⟨Z2827,(R Z6896 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R Z296 u69 69),Z4459,Z7677,(R Z296 u69 69)⟩,⟨Z1051,(R Z5487 u91 91),Z1051,Z1051⟩,⟨(R Z1974 u104 104),(R u58 Z6333 58),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7040,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,(R Z4824 u60 60),(R Z7833 u104 104),Z486⟩,⟨(R u84 Z1220 84),(R Z5642 u50 50),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3417,(R Z7183 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z644,(R Z5209 u91 91),Z644,Z644⟩,⟨Z1581,(R Z5854 u50 50),Z1581,Z1581⟩,⟨Z2441,Z6773,Z2441,Z2441⟩,⟨Z3618,(R Z7297 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4083 u42 42),Z7495,(R u65 Z63 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z5398 u26 26),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨Z2868,Z6921,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),Z4623,(R Z7724 u104 104),(R u7 Z336 7)⟩,⟨Z1112,Z5513,Z1112,Z1112⟩,⟨Z2032,(R u58 (R Z6409 u28 28) 58),Z2032,Z2032⟩,⟨Z3257,(R Z7058 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z4890 u50 50) u117 117),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1316,(R Z5691 u60 60),Z1316,Z1316⟩,⟨Z2283,(R Z6676 u104 104),Z2283,Z2283⟩,⟨Z3455,(R Z7210 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z682,(R Z5266 u60 60),Z682,Z682⟩,⟨Z1637,(R Z5872 u60 60),Z1637,Z1637⟩,⟨Z2499,Z6812,Z2499,Z2499⟩,⟨Z3691,Z7331,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4287 u26 26),Z7582,(R Z165 u20 20)⟩,⟨Z915,(R Z5416 u26 26),Z915,Z915⟩,⟨Z1883,Z6220,Z1883,Z1883⟩,⟨Z2913,Z6965,Z2913,Z2913⟩⟩,⟨⟨Z387,(R Z4695 u117 117),(R Z7755 u28 28),Z387⟩,⟨(R u7 Z1145 7),Z5559,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6472,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7109,Z3317,Z3317⟩⟩,⟨⟨Z576,(R Z4955 u91 91),Z576,Z576⟩,⟨(R u84 Z1435 84),(R (R Z5741 u50 50) u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,Z6719,Z2336,Z2336⟩,⟨Z3506,Z7240,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5315 u26 26) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6846 u28 28) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3762,(R Z7353 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z267,Z4379,(R Z7633 u28 28),Z267⟩,⟨(R u84 Z1007 84),(R Z5436 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1925,(R Z6276 u104 104),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6995 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4782 u60 60),(R Z7785 u116 116),(R (R Z464 u26 26) u42 42)⟩,⟨Z1184,(R Z5584 u60 60),Z1184,Z1184⟩,⟨(R Z2186 u122 122),(R Z6536 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3353,Z7141,Z3353,Z3353⟩⟩,⟨⟨Z593,(R Z5034 u60 60),Z593,Z593⟩,⟨Z1490,(R Z5819 u117 117),Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6750,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,Z7266,Z3572,Z3572⟩⟩,⟨⟨Z783,(R Z5347 u26 26),Z783,Z783⟩,⟨Z1741,(R Z6024 u116 116),Z1741,Z1741⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z6872 u116 116),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,⟨Z3824,(R Z7391 u104 104),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,Z7419,(R u1 Z7 1)⟩,⟨Z799,(R Z5352 u26 26),Z799,Z799⟩,⟨Z1750,Z6040,Z1750,Z1750⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z6877 u104 104),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4409,(R Z7646 u28 28),Z272⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5452 u60 60) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1946 u46 46),Z6296,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z3055 121),(R Z7004 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z473,(R (R Z4793 u26 26) u50 50),Z7791,Z473⟩,⟨(R Z1203 u20 20),(R Z5606 u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2219 107),(R Z6556 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3373,Z7160,Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z5049 u60 60),Z599,Z599⟩,⟨Z1499,Z5829,Z1499,Z1499⟩,⟨Z2409,Z6755,Z2409,Z2409⟩,⟨Z3593,Z7279,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z4023,Z7457,Z35⟩,⟨(R u65 Z845 65),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1794 99),Z6100,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2837,Z6903,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z305 7),Z4527,(R Z7691 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5499 u91 91) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),Z6356,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z7045,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z491,(R Z4836 u60 60),(R Z7840 u116 116),Z491⟩,⟨(R u84 Z1225 84),(R Z5647 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2271 107),Z6628,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5221 u91 91),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5859 u50 50) u117 117),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2461,Z6782,Z2461,Z2461⟩,⟨Z3641,Z7314,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4111,Z7518,(R u65 Z68 65)⟩,⟨Z899,(R (R Z5403 u26 26) u50 50),Z899,Z899⟩,⟨Z1836,Z6172,Z1836,Z1836⟩,⟨(R Z2875 u117 117),Z6929,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4639,(R Z7732 u116 116),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5518,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2042,(R Z6432 u104 104),Z2042,Z2042⟩,⟨(R u126 Z3291 126),Z7064,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z551,(R (R Z4899 u60 60) u117 117),Z551,Z551⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5702 u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2294,(R Z6688 u104 104),Z2294,Z2294⟩,⟨Z3471,Z7223,Z3471,Z3471⟩⟩,⟨⟨Z691,(R (R Z5301 u50 50) u60 60),Z691,Z691⟩,⟨Z1642,(R u58 Z5894 58),Z1642,Z1642⟩,⟨(R Z2505 u104 104),Z6823,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3733,(R Z7338 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4307 u26 26) u60 60),(R (R Z7595 u28 28) u116 116),(R u84 Z186 84)⟩,⟨Z943,(R Z5423 u91 91),Z943,Z943⟩,⟨Z1895,Z6236,Z1895,Z1895⟩,⟨(R (R Z2929 u104 104) u116 116),Z6973,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4711 u117 117),(R (R Z7760 u28 28) u104 104),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5571,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6492,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7120,Z3322,Z3322⟩⟩,⟨⟨Z582,Z4971,Z582,Z582⟩,⟨(R u84 Z1440 84),(R (R Z5766 u42 42) u60 60),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2346,Z6730,Z2346,Z2346⟩,⟨Z3524,(R Z7246 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5325 u26 26) u60 60) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5984,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6852,Z2620,Z2620⟩,⟨Z3799,(R Z7365 u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,Z7435,(R u1 Z14 1)⟩,⟨Z804,(R Z5358 u26 26),Z804,Z804⟩,⟨Z1754,Z6052,Z1754,Z1754⟩,⟨(R u126 Z2813 126),Z6884,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,(R Z4431 u42 42),Z7657,Z289⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5463 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1956,(R u58 (R Z6309 u28 28) 58),Z1956,Z1956⟩,⟨Z3116,Z7024,Z3116,Z3116⟩⟩,⟨⟨Z479,(R (R Z4797 u26 26) u60 60),(R Z7806 u116 116),Z479⟩,⟨(R u84 Z1209 84),Z5625,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z6568 u28 28),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3382,(R Z7164 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z5194 u26 26),Z621,Z621⟩,⟨Z1559,(R Z5834 u117 117),Z1559,Z1559⟩,⟨(R u107 Z2428 107),(R Z6762 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3608,(R Z7283 u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4059 u26 26),Z7476,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u99 Z1802 99) 107),Z6120,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2850,Z6911,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z317 7),Z4551,(R Z7707 u104 104),(R u7 Z317 7)⟩,⟨Z1079,(R (R Z5503 u91 91) u117 117),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2016 71) 99),(R u58 Z6377 58),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3211,Z7050,Z3211,Z3211⟩⟩,⟨⟨Z505,(R Z4857 u60 60),(R (R Z7846 u104 104) u116 116),Z505⟩,⟨Z1232,Z5651,Z1232,Z1232⟩,⟨(R u107 Z2275 107),Z6660,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3441,(R Z7197 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z657,Z5227,Z657,Z657⟩,⟨Z1606,(R Z5863 u117 117),Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6788 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3671,Z7320,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4251,Z7540,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5407 u26 26) u50 50),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1848 99),Z6188,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2884,Z6937,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),(R Z4659 u117 117),(R Z7737 u28 28),(R u71 Z361 71)⟩,⟨Z1129,(R Z5530 u60 60),Z1129,Z1129⟩,⟨Z2052,Z6448,Z2052,Z2052⟩,⟨(R u126 Z3301 126),Z7073,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z559,(R Z4939 u26 26),Z559,Z559⟩,⟨Z1358,Z5706,Z1358,Z1358⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z6704 u116 116),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3489,Z7229,Z3489,Z3489⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5308 u60 60) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1652,(R u58 Z5918 58),Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z6834 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,Z7345,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4319 u91 91),(R Z7618 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5427 u91 91) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1908,Z6248,Z1908,Z1908⟩,⟨(R u121 Z2956 121),Z6979,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4735 u26 26),(R Z7765 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5577 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R u58 Z6509 58),Z2171,Z2171⟩,⟨Z3326,Z7125,Z3326,Z3326⟩⟩,⟨⟨Z586,(R Z4985 u50 50),Z586,Z586⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5776 u42 42) u50 50),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6737,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,(R (R Z7252 u28 28) u104 104),Z3533,Z3533⟩⟩,⟨⟨Z770,(R Z5333 u26 26),Z770,Z770⟩,⟨(R u65 Z1703 65),Z5996,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2655 99),(R Z6858 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3806,Z7384,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7447 u28 28),(R u1 Z18 1)⟩,⟨(R Z808 u79 79),(R (R Z5363 u26 26) u42 42),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1758,Z6068,Z1758,Z1758⟩,⟨(R Z2821 u117 117),(R Z6891 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z293,Z4451,Z7674,Z293⟩,⟨Z1046,(R (R Z5482 u50 50) u91 91),Z1046,Z1046⟩,⟨(R Z1971 u104 104),(R u58 Z6325 58),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7030 u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z483,(R Z4812 u91 91),(R Z7813 u116 116),Z483⟩,⟨(R u84 Z1215 84),(R Z5636 u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6584 u104 104),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨Z631,(R (R Z5202 u26 26) u50 50),Z631,Z631⟩,⟨Z1569,(R Z5850 u60 60),Z1569,Z1569⟩,⟨Z2435,Z6767,Z2435,Z2435⟩,⟨Z3615,(R Z7288 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,Z7485,(R u1 Z43 1)⟩,⟨Z864,(R (R Z5395 u26 26) u60 60),Z864,Z864⟩,⟨Z1818,(R u58 Z6133 58),Z1818,Z1818⟩,⟨Z2858,Z6916,Z2858,Z2858⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z4575 u42 42) u117 117),(R Z7721 u116 116),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1103,(R Z5507 u91 91),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6400,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7055,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4883 u50 50),(R Z7851 u116 116),(R Z518 u43 43)⟩,⟨(R u121 Z1279 121),(R (R Z5670 u42 42) u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R u58 Z6669 58),Z2280,Z2280⟩,⟨Z3447,Z7203,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5246,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5868 u60 60),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2487,Z6795,Z2487,Z2487⟩,⟨Z3679,(R Z7327 u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4271 u26 26),(R Z7555 u116 116),(R Z162 u20 20)⟩,⟨Z908,(R (R (R Z5413 u26 26) u60 60) u117 117),Z908,Z908⟩,⟨Z1871,(R u58 Z6209 58),Z1871,Z1871⟩,⟨(R (R Z2899 u54 54) u64 64),Z6955,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4679 u50 50) u117 117),(R (R Z7743 u28 28) u104 104),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5545 u42 42) u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2056,Z6460,Z2056,Z2056⟩,⟨(R u126 Z3305 126),Z7101,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z573,(R (R Z4950 u26 26) u60 60),Z573,Z573⟩,⟨Z1432,(R Z5730 u60 60),Z1432,Z1432⟩,⟨Z2325,Z6714,Z2325,Z2325⟩,⟨Z3501,Z7234,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z5312 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),Z5956,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2596,(R Z6842 u28 28),Z2596,Z2596⟩,⟨Z3757,Z7350,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z259,(R Z4359 u91 91),(R Z7624 u104 104),Z259⟩,⟨(R u84 Z1001 84),(R Z5432 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6264,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2960 121),Z6988,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,Z4750,(R Z7782 u104 104),Z440⟩,⟨(R u71 Z1175 71),(R Z5581 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z6524,Z2180,Z2180⟩,⟨Z3341,(R (R Z7132 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z590,(R Z5000 u60 60),Z590,Z590⟩,⟨Z1484,(R (R (R Z5784 u42 42) u60 60) u117 117),Z1484,Z1484⟩,⟨(R u126 Z2390 126),(R Z6743 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z7259,Z3547,Z3547⟩⟩,⟨⟨Z779,(R Z5344 u26 26),Z779,Z779⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z6012 u104 104),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u99 Z2659 99),(R Z6869 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3820,(R Z7388 u104 104),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R Z7452 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z5370 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R Z6084 u104 104),Z1762,Z1762⟩,⟨Z2830,Z6898,Z2830,Z2830⟩⟩,⟨⟨(R Z297 u69 69),Z4467,(R Z7678 u104 104),(R Z297 u69 69)⟩,⟨Z1054,(R (R Z5492 u60 60) u91 91),Z1054,Z1054⟩,⟨(R Z1976 u104 104),Z6340,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7041,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z487,Z4825,(R (R Z7835 u104 104) u116 116),Z487⟩,⟨(R u84 Z1221 84),(R Z5643 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2260,(R Z6596 u116 116),Z2260,Z2260⟩,⟨Z3420,Z7184,Z3420,Z3420⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5214 u91 91),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1583,(R (R Z5855 u50 50) u60 60),Z1583,Z1583⟩,⟨(R u107 Z2444 107),(R Z6774 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3619,Z7298,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R Z7502 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R (R Z5399 u26 26) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R (R u58 Z6149 58) u104 104),Z1832,Z1832⟩,⟨Z2869,(R Z6922 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4627 u50 50),(R (R Z7725 u104 104) u116 116),(R u7 Z337 7)⟩,⟨Z1114,Z5514,Z1114,Z1114⟩,⟨Z2033,(R Z6412 u28 28),Z2033,Z2033⟩,⟨Z3258,Z7059,Z3258,Z3258⟩⟩,⟨⟨Z546,(R (R Z4892 u50 50) u60 60),Z546,Z546⟩,⟨Z1317,(R (R Z5696 u50 50) u60 60),Z1317,Z1317⟩,⟨Z2284,(R Z6680 u104 104),Z2284,Z2284⟩,⟨Z3456,Z7215,Z3456,Z3456⟩⟩,⟨⟨Z683,(R (R Z5271 u42 42) u50 50),Z683,Z683⟩,⟨Z1638,(R u58 Z5874 58),Z1638,Z1638⟩,⟨(R Z2501 u104 104),(R Z6813 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3694,Z7332,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4291 u26 26) u50 50),(R Z7583 u104 104),(R Z166 u20 20)⟩,⟨Z917,(R (R Z5417 u26 26) u60 60),Z917,Z917⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6966 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4699,(R Z7756 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5562 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z6476 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨Z577,(R (R Z4964 u60 60) u91 91),Z577,Z577⟩,⟨Z1436,(R (R Z5748 u60 60) u117 117),Z1436,Z1436⟩,⟨Z2339,Z6720,Z2339,Z2339⟩,⟨Z3517,Z7242,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5317 u26 26) u42 42) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1680 u35 35) u41 41) u49 49),Z5968,(R (R (R Z1680 u35 35) u41 41) u49 49),(R (R (R Z1680 u35 35) u41 41) u49 49)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6847 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3763,(R Z7356 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z268,Z4391,Z7637,Z268⟩,⟨(R u84 Z1008 84),(R (R Z5437 u50 50) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z6284,Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6996 u28 28) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z467,(R Z4786 u26 26),(R Z7787 u104 104),Z467⟩,⟨Z1196,(R Z5586 u60 60),Z1196,Z1196⟩,⟨(R Z2187 u122 122),(R u58 (R Z6545 u28 28) 58),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3355,Z7146,Z3355,Z3355⟩⟩,⟨⟨Z594,(R Z5036 u50 50),Z594,Z594⟩,⟨(R Z1495 u94 94),(R Z5821 u60 60),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2396,Z6751,Z2396,Z2396⟩,⟨Z3574,(R Z7267 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z795,(R (R Z5348 u26 26) u117 117),Z795,Z795⟩,⟨Z1743,Z6028,Z1743,Z1743⟩,⟨Z2735,Z6873,Z2735,Z2735⟩,⟨Z3826,Z7394,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38676 ok38676)
