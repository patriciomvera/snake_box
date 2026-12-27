import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28896 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963864887586111532) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 9150395794262824747036) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 9150566950839874437184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 114359276273686) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 105562445430848) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 119853881704524) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 111062083518506) (lf 3260681) (lf 3260681))) (node (node (lf 10182728842672787832836) (lf 131950455947360) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 819754094670823476) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244874) (lf 1080990361923141728) (lf 122060489244874) (lf 122060489244874)) (node (lf 3440961) (lf 122059750096976) (lf 3440961) (lf 3440961))) (node (node (lf 2214830101) (lf 864774698452910104) (lf 2214830101) (lf 2214830101)) (node (lf 175926223028256) (lf 900819989488533558) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 7674566187574735667212) (lf 131407143526567) (lf 131407143526567)) (lf 3441023))) (node (node (node (lf 1335435) (lf 98962489376775) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 8412580074508629049372) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 963880277192048712) (lf 13490512009) (lf 13490512009)) (node (lf 8523800631) (lf 7010528444612839030810) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 117656804573260) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8043645201829859950636) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 1117019159478976588) (lf 5839151123) (lf 5839151123)) (node (lf 3293463) (lf 130853695766576) (lf 3293463) (lf 3293463))) (node (node (lf 47832447000599) (lf 1117024658043895920) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 900818889976905780) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451415) (lf 1080989263351119972) (lf 69825364451415) (lf 69825364451415)) (lf 3195211)) (node (node (lf 4228128799) (lf 1080947480969445400) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 981884780768084022) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 1146892) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83567984181259))) (node (node (node (lf 11074084997) (lf 963870384875814966) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1035913683047907356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 8486484168583169130568) (lf 5436448843) (lf 5436448843)) (node (lf 17249018103) (lf 104464342564896) (lf 17249018103) (lf 17249018103))) (node (node (lf 5435957257) (lf 136348770959436) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8043744281021662281772) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 1080981565830070358) (lf 52232641470535) (lf 52232641470535)) (node (lf 3309863) (lf 111063962566726) (lf 3309863) (lf 3309863))) (node (node (lf 18143619768329) (lf 8486204919017992585240) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 981883681256456244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 7674566185375712411656) (lf 7181475939) (lf 7181475939)) (lf 3506533)) (node (node (lf 53330676293661) (lf 83569998037016) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 8855473083357955145782) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826438324271) (lf 6272613642368306118676) (lf 69826438324271) (lf 69826438324271)) (lf 819740903416971292))) (node (node (node (lf 1368199) (lf 105562176585792) (lf 1368199) (lf 1368199)) (node (lf 7181000739) (lf 1080949679992864796) (lf 7181000739) (lf 7181000739)) (node (lf 7449862223) (lf 1080973869248757832) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 130852890460196) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 117656200593419) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 9150611975841031946284) (lf 12953460909) (lf 12953460909)) (node (lf 1761433) (lf 119855223930970) (lf 1761433) (lf 1761433)) (node (lf 3424565) (lf 108864402407486) (lf 3424565) (lf 3424565))) (node (node (lf 1946378259) (lf 810731500911099928) (lf 1946378259) (lf 1946378259)) (node (lf 8523358271) (lf 7379562420672666271798) (lf 8523358271) (lf 8523358271)) (node (lf 1603336999258325028) (lf 122054918258696) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 105559559340096) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723467824) (lf 6272613643467817746454) (lf 202317723467824) (lf 202317723467824)) (lf 85771235967004)))) (node (node (node (node (lf 548883) (lf 1080958477897957420) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 819740899189112860) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 1080969471202164800) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 24740957888517) (lf 981894678989979720) (lf 24740957888517) (lf 24740957888517)) (node (lf 103915460010125) (lf 7379517379178834346028) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 125351037239372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 130853293113386) (lf 3195149) (lf 3195149))) (node (node (lf 99516339658901) (lf 136347495694347) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 136347495776352) (lf 794715) (lf 794715)) (lf 3178821)) (node (node (lf 103914654638235) (lf 8043681219631762702360) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421857) (lf 1026920777310109750) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 8191102043237306908684) (lf 131407143297191) (lf 131407143297191)) (lf 119856096296967))) (node (node (node (lf 1597603) (lf 1026919677798285319) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 864776898818342940) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399305) (lf 1035937872303718472) (lf 14027399305) (lf 14027399305)) (node (lf 16712130791) (lf 8781415875692177211418) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 6443073547) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 8456585292) (lf 1728659) (lf 1728659)) (node (lf 3195163) (lf 108864402407486) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279848181766) (lf 136348502573176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 1026919677798481972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 1117019159881777254) (lf 122610245099727) (lf 122610245099727)) (lf 3342673)) (node (node (lf 6375596059) (lf 963853889584152600) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8855419040162426601526) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 8781505939988143390732) (lf 15906676909) (lf 15906676909)) (lf 83569326358539))) (node (node (node (lf 13221601413) (lf 100064887046198) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 85770363306012) (lf 11879620745) (lf 11879620745)) (node (lf 5436448837) (lf 1026930672914923592) (lf 5436448837) (lf 5436448837)) (node (lf 1941693) (lf 1310752) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 981902375839809622) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 9150548925446248644652) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 1026938369899003990) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244331) (lf 130855172161606) (lf 3244331) (lf 3244331))) (node (node (lf 1261025489527685128) (lf 6641602569237720039448) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 172627486654490) (lf 1026919677798645812) (lf 172627486654490) (lf 172627486654490)) (node (lf 7181459523) (lf 108860778528776) (lf 7181459523) (lf 7181459523)) (lf 3457383)) (node (node (lf 87045020344130017658339344) (lf 8486529178191163850776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940559313576148996) (lf 9150666024534118629430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192058031) (lf 96766955749396) (lf 132507192058031) (lf 132507192058031)) (lf 900805696709787676))) (node (node (node (lf 79791760533807327459983364) (lf 963875879145439243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 1026906484061798428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 1117002667207360584) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 111061815083046) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1026940571136852058) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 9150620983040286703660) (lf 12953460881) (lf 12953460881)) (node (lf 2040009) (lf 8855473103149164445786) (lf 2040009) (lf 2040009)) (node (lf 3408183) (lf 122058542137406) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 810731504266543128) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 8412580088802280210486) (lf 8523341879) (lf 8523341879)) (node (lf 129757741859012) (lf 81373255860236) (lf 129757741859012) (lf 129757741859012)) (lf 3408249)) (node (node (lf 15235063971) (lf 8412490002516081475612) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1080969471202000960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057660081) (lf 7674566193072293806102) (lf 132507057660081) (lf 132507057660081)) (lf 1116978478555529244)))) (node (node (node (node (lf 1138821) (lf 819754091852234763) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 8855256896282189807644) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1026926275271098432) (lf 44535120437257) (lf 44535120437257)) (node (lf 135255098540210) (lf 8191246163922941165590) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81000834017446539126980612) (lf 109960491696200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 819749696624312364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912791167120) (lf 136347495694412) (lf 114912791167120) (lf 114912791167120)) (node (lf 3244303) (lf 108863060230186) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 9329164384) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347742228) (lf 8412580087702768582708) (lf 169328347742228) (lf 169328347742228)) (node (lf 794653) (lf 136347898544224) (lf 794653) (lf 794653)) (lf 3342661)) (node (node (lf 103914654638221) (lf 9150485864056349065240) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557105825) (lf 1116992771199696950) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071983720075411622) (lf 96766418878476) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 774702701744422923))) (node (node (node (lf 2483101701) (lf 98964502642695) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 900805693824106524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 109959619117128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 111061009776666) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 125353654517836) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 900814489917128748) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 981902372954128470) (lf 14698569923) (lf 14698569923)) (node (lf 3440925) (lf 1556542) (lf 3440925) (lf 3440925))) (node (node (lf 819738705199775878) (lf 6715317487938654404632) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 1116991671688069172) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967029966) (lf 81372987424776) (lf 14967029966) (lf 14967029966)) (lf 3277151)) (node (node (lf 1318945) (lf 8855401009271242670104) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 100062672453686) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 8781541968785162420236) (lf 69826572574827) (lf 69826572574827)) (lf 1080947482513244184))) (node (node (node (lf 7231862348606289805445) (lf 1080963975187660854) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11141415048) (lf 981870487116922908) (lf 11141415048) (lf 11141415048)) (node (lf 5436465227) (lf 1117002666804510792) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 8191246169420499304480) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805715081) (lf 1026938371845161046) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 981879285223211052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577716439) (lf 1080981565830152278) (lf 16577716439) (lf 16577716439)) (node (lf 3440941) (lf 122059750096976) (lf 3440941) (lf 3440941))) (node (node (lf 10268893333) (lf 8043555118842196099096) (lf 10268893333) (lf 10268893333)) (node (lf 12953559197) (lf 1116991671688233012) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1114120) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 106113677893777) (lf 1026904286380720152) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576645) (lf 8043681241621995257920) (lf 15369576645) (lf 15369576645)) (node (lf 131957436039342) (lf 122055723565076) (lf 131957436039342) (lf 131957436039342)) (lf 981870490002604060))) (node (node (node (lf 13490135177) (lf 105562445185088) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 1080949680932519964) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1035945568885194828) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 119855828156506) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 9150666019036560490540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136353804779672) (lf 1080983765792981082) (lf 136353804779672) (lf 136353804779672)) (node (lf 3359035) (lf 114362363281476) (lf 3359035) (lf 3359035))) (node (node (lf 119857170497674) (lf 819738701508034584) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 864791192469504054) (lf 105565935550638) (lf 105565935550638)) (node (lf 129757741613220) (lf 8781325796003048243212) (lf 129757741613220) (lf 129757741613220)) (lf 3506553)) (node (node (lf 12013887651) (lf 6715425576528734748700) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 963875879816708160) (lf 127007083520195) (lf 127007083520195)) (node (lf 1085498367919390896) (lf 91269531746326) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 819749693805658123)))) (node (node (node (node (lf 1204359) (lf 98961147199495) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 864776895462899740) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614661) (lf 1035933475868033088) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 1117002667811340360) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 131955422724240) (lf 1117018059967332428) (lf 131955422724240) (lf 131955422724240)) (node (lf 3277077) (lf 108863462883376) (lf 3277077) (lf 3277077))) (node (node (lf 6641530511650192507012) (lf 125353654730852) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517749035156) (lf 900818887963639860) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690034775) (lf 1035953267077333092) (lf 53332690034775) (lf 53332690034775)) (lf 3293511)) (node (node (lf 846763051944411276) (lf 83569326784536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151776) (lf 963870382929657910) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 61030076604459) (lf 108861046964236) (lf 61030076604459) (lf 61030076604459)) (lf 864774700399067160))) (node (node (node (lf 2483200005) (lf 864791193341919286) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 963856087936237596) (lf 12282355879) (lf 12282355879)) (node (lf 119860593516682) (lf 8855401035659521736776) (lf 119860593516682) (lf 119860593516682)) (node (lf 25233924214) (lf 91270202834976) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473613) (lf 131948912148491) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 94564443062316) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 9150566962934502342742) (lf 14161584277) (lf 14161584277)) (node (lf 3260709) (lf 114362363281476) (lf 3260709) (lf 3260709))) (node (node (lf 963870385950048390) (lf 7895909108658213191704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1107989974220161190) (lf 8412679166894570913844) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510223393) (lf 7674521149379438624776) (lf 6510223393) (lf 6510223393)) (lf 3375461)) (node (node (lf 53330676293663) (lf 9150566928849641881624) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 1026920777712959542) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574767) (lf 7674521155976508391444) (lf 69826572574767) (lf 69826572574767)) (lf 83571339624459))) (node (node (node (lf 319495) (lf 100064014286859) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 981870489130188828) (lf 3154485291) (lf 3154485291)) (node (lf 5302214727) (lf 1035937872572366920) (lf 5302214727) (lf 5302214727)) (node (lf 17249018097) (lf 104464611000356) (lf 17249018097) (lf 17249018097))) (node (node (lf 14027071633) (lf 1080981565829988363) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 1080958476085887020) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 1035947767908532314) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244337) (lf 130856782774366) (lf 3244337) (lf 3244337))) (node (node (lf 10268876937) (lf 9150359763266782461976) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 1035926878798266420) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 107761266884616) (lf 55531981545509) (lf 55531981545509)) (lf 3441009)) (node (node (lf 105563922071696) (lf 1116976278525526040) (lf 105563922071696) (lf 105563922071696)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856716849) (lf 7674737328758622568468) (lf 62129856716849) (lf 62129856716849)) (lf 1026906486007955484))) (node (node (node (lf 221195) (lf 1080969471201902603) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 810742496027377708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 117656200593484) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 114360350015526) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 125351037239307) (lf 1220629) (lf 1220629)) (node (lf 450611) (lf 7379517383576880857140) (lf 450611) (lf 450611)) (node (lf 6376087579) (lf 1080989262411497568) (lf 6376087579) (lf 6376087579)) (node (lf 3522875) (lf 122059079008326) (lf 3522875) (lf 3522875))) (node (node (lf 2214830107) (lf 7896071238244798824472) (lf 2214830107) (lf 2214830107)) (node (lf 12819284142) (lf 8412616117599299239990) (lf 12819284142) (lf 12819284142)) (node (lf 13208400242012121219142) (lf 7674539165976971395084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479)) (node (node (lf 55528357404707) (lf 8043591149838238384156) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007486173379) (lf 981890278326222912) (lf 127007486173379) (lf 127007486173379)) (node (lf 974947) (lf 96767089967126) (lf 974947) (lf 974947)) (lf 900814492802809900))))) (node (node (node (node (node (lf 286725) (lf 981879286095626284) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 810733703289798684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 1026926274868412480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1666396739890462770) (lf 122055857782806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 109960223096904) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 9150395803058917769260) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 1080983764853276748) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 114360618450986) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626131) (lf 131948912312331) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 1117019159478976608) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473729) (lf 130855843250256) (lf 3473729) (lf 3473729))) (node (node (lf 10477894764999764770828) (lf 9150449835259330035736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047604256) (lf 963870381587398710) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127008828350631) (lf 90169349013516) (lf 127008828350631) (lf 127008828350631)) (lf 3473791))) (node (node (node (lf 1597579) (lf 98965106982964) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 8486367050803601473564) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 981894675969966152) (lf 14027399365) (lf 14027399365)) (node (lf 7986798679) (lf 7674611231267590848538) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 117653516156939) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 864785692898099244) (lf 4228243499) (lf 4228243499)) (node (lf 1761491) (lf 126452293746764) (lf 1761491) (lf 1761491)) (node (lf 3408153) (lf 108863462883376) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 1117024658312331376) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 963869282075770932) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 1117018060370149476) (lf 69825364418639) (lf 69825364418639)) (lf 3244363)) (node (node (lf 6375612447) (lf 1116976278525280280) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164155175485482) (lf 130851279847436) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 963853892201398296))) (node (node (node (lf 13221568645) (lf 981884783653765174) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 85769021128732) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 981894677043822664) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181909238) (lf 108862389141536) (lf 17181909238) (lf 17181909238))) (node (node (lf 3288604689) (lf 9060728908) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 8412679162496524402732) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641470487) (lf 1117010363385905238) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326247) (lf 114362497499206) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 702645111867277336) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228210715) (lf 8412697181293080428596) (lf 4228210715) (lf 4228210715)) (node (lf 6778806339) (lf 8191075019440519381000) (lf 6778806339) (lf 6778806339)) (lf 3539301)) (node (node (lf 35736342700049) (lf 1080947480969609240) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505183301) (lf 1035927978309894198) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291535) (lf 87970862596116) (lf 69826438291535) (lf 69826438291535)) (lf 864776894657298443))) (node (node (node (lf 1630343) (lf 105558217064459) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1116978477548699676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 109959619362888) (lf 14027448523) (lf 14027448523)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 117657073336406) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 1026915281496997932) (lf 11879686289) (lf 11879686289)) (node (lf 16711868617) (lf 1026940568922259546) (lf 16711868617) (lf 16711868617)) (node (lf 3473717) (lf 8781541996272953114686) (lf 3473717) (lf 3473717))) (node (node (lf 6107144219) (lf 810731502253277208) (lf 6107144219) (lf 6107144219)) (node (lf 35738356211743) (lf 864791189114060854) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848296484) (lf 130851011411976) (lf 195719848296484) (lf 195719848296484)) (lf 3424627)) (node (node (lf 11208532131) (lf 774704902915325980) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1026926274868248640) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192107185) (lf 87970996813846) (lf 132507192107185) (lf 132507192107185)) (lf 1080949681536499740)))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 7896026204447548293148) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1116998268757999680) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 104463671476246) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 981894679258415176) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 819749695282135084) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595529) (lf 126450683084876) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244301) (lf 7305766430581369323562) (lf 3244301) (lf 3244301))) (node (node (lf 10537345173) (lf 136348770959456) (lf 10537345173) (lf 10537345173)) (node (lf 169328347856932) (lf 864790089602433076) (lf 169328347856932) (lf 169328347856932)) (node (lf 745549) (lf 8456585312) (lf 745549) (lf 745549)) (lf 3195205)) (node (node (lf 86322065875085) (lf 900803494800850968) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1035927976699068470) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 93467883945996) (lf 135805189808295) (lf 135805189808295)) (lf 9060483083))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 900805692481929244) (lf 56628540203047) (lf 56628540203047)) (node (lf 936859236700815496) (lf 109958276939848) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130775) (lf 104463939911706) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695883) (lf 9328918604) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 864785694911365164) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1117024657037197388) (lf 14698602707) (lf 14698602707)) (node (lf 3244315) (lf 111063425695806) (lf 3244315) (lf 3244315))) (node (node (lf 100615582834835) (lf 136348771008632) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 1035926877187440692) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177982670) (lf 1117024657037197418) (lf 122610177982670) (lf 122610177982670)) (lf 3359063)) (node (node (lf 4228112407) (lf 8412679151501408124952) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 131957302001836) (lf 7674737324360576057356) (lf 131957302001836) (lf 131957302001836)) (lf 83572212629528))) (node (node (node (lf 11074183301) (lf 1026920777309929483) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 963856088607408156) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 1035937872303882312) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181802684) (lf 130852622024736) (lf 17181802684) (lf 17181802684))) (node (node (lf 10805715085) (lf 117656804655190) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 963864886713696300) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134471) (lf 1026938371241181270) (lf 14430134471) (lf 14430134471)) (node (lf 3260715) (lf 114362765934666) (lf 3260715) (lf 3260715))) (node (node (lf 1261025489527668744) (lf 6715389545532692463640) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 172626681348122) (lf 1035926877187604532) (lf 172626681348122) (lf 172626681348122)) (node (lf 15504023779) (lf 111059801817096) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 87046200935750735069642768) (lf 1026904285038542872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490495683) (lf 1080963974583681078) (lf 13490495683) (lf 13490495683)) (node (lf 131957436235982) (lf 104463537258516) (lf 131957436235982) (lf 131957436235982)) (lf 85767007469575))) (node (node (node (lf 9740205138888510980100) (lf 981890281211904064) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95669055742090) (lf 8855464061865049227292) (lf 95669055742090) (lf 95669055742090)) (node (lf 13893198023) (lf 981902372551442508) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 114360350015526) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 119856096428122) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 1035922480751755308) (lf 16174817457) (lf 16174817457)) (node (lf 1646745) (lf 9150621008329054142554) (lf 1646745) (lf 1646745)) (node (lf 3424567) (lf 130854635290686) (lf 3424567) (lf 3424567))) (node (node (lf 85772310036618) (lf 7084369463003828371480) (lf 85772310036618) (lf 85772310036618)) (node (lf 8523341871) (lf 8486367065097252634678) (lf 8523341871) (lf 8523341871)) (node (lf 129757741858980) (lf 5903633720499123699724) (lf 129757741858980) (lf 129757741858980)) (lf 3424633)) (node (node (lf 11476983971) (lf 774704904928591900) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1116998268757835840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419117745) (lf 8191075027137100775446) (lf 141303419117745) (lf 141303419117745)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204357) (lf 900818886352863239) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 9150404801462079504412) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142154308) (lf 8855464081656258527296) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023543) (lf 108861718052886) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 1035937874786959432) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 8486322023603420708908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080978823360086160) (lf 8456503372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3260687) (lf 114360618450986) (lf 3260687) (lf 3260687))) (node (node (lf 10537312389) (lf 1080989264223535204) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 864790092957876276) (lf 99517816152213) (lf 99517816152213)) (node (lf 630813) (lf 1035953265735155812) (lf 630813) (lf 630813)) (lf 3162439)) (node (node (lf 720662262378037388) (lf 900803496814116888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 100064014467126) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108012517094375590) (lf 96766418878476) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 774702708119928856))) (node (node (node (lf 4630585349) (lf 98965107228724) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 8412616103305648078876) (lf 11745419427) (lf 11745419427)) (node (lf 99740291179273090748661770) (lf 8043744296414825070664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577650871) (lf 114359544709146) (lf 16577650871) (lf 16577650871))) (node (node (lf 927837190414745734) (lf 126450682920971) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 8412697199984778100822) (lf 14698569875) (lf 14698569875)) (node (lf 3178785) (lf 130854635290686) (lf 3178785) (lf 3178785))) (node (node (lf 963853893275631750) (lf 7084252369413516525592) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322663) (lf 98964502839348) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338129) (lf 7674512142180183867400) (lf 6510338129) (lf 6510338129)) (lf 3318163)) (node (node (lf 18144022470681) (lf 963853891597418520) (lf 18144022470681) (lf 18144022470681)) (node (lf 13624729795) (lf 1080963973644025910) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929871) (lf 8781650055176219508748) (lf 62129856929871) (lf 62129856929871)) (lf 1080947480969019403))) (node (node (node (lf 1105927) (lf 1116992771199516679) (lf 1105927) (lf 1105927)) (node (lf 11812520072) (lf 8412697168098940895260) (lf 11812520072) (lf 11812520072)) (node (lf 5436465223) (lf 109959619280968) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563509310) (lf 108862389141536) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 1026938372113596502) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 1026915279752134700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038103) (lf 1080981566769725526) (lf 14967038103) (lf 14967038103)) (node (lf 3457325) (lf 1704016) (lf 3457325) (lf 3457325))) (node (node (lf 10805780631) (lf 774702705234247704) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 98964503003188) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 130851011411976) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 864779649611399312) (lf 1035911484293300248) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13490495621) (lf 900825485033406528) (lf 13490495621) (lf 13490495621)) (node (lf 1080995317645164718) (lf 1212436) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85768349646855))) (node (node (node (lf 7379382255801213173892) (lf 1026926274868150283) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 1116978477951549468) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 117654858416204) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 104464745218086) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 119856096591962) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1080958477025542188) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1117012562812010586) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 130855037943876) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 8412535036313332006936) (lf 1286173) (lf 1286173)) (node (lf 12886466742) (lf 900819986133090358) (lf 12886466742) (lf 12886466742)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 15235113123) (lf 7084360458003596869660) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 8412679173491640680512) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445818464107209818288) (lf 91269531746326) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819749699509993516)))) (node (node (node (node (lf 1335431) (lf 98961147199499) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 7896071240443822080028) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 1116998268758081600) (lf 13490512069) (lf 13490512069)) (node (lf 8121147447) (lf 7010483408616565243930) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 109960223506504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 819749698637578284) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 125352782102604) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 114361021104176) (lf 3162391) (lf 3162391))) (node (node (lf 47830433718291) (lf 1117019160485757030) (lf 47830433718291) (lf 47830433718291)) (node (lf 846776247694688404) (lf 8412616116499787612212) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825498701915) (lf 1080989262411546724) (lf 69825498701915) (lf 69825498701915)) (lf 3424585)) (node (node (lf 846764701413179532) (lf 1026904284635693080) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595480224) (lf 8855401025763917086774) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630363545429098570) (lf 111060070252556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 864774695634010123))) (node (node (node (lf 4630814725) (lf 900819990092513334) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 981870486714155036) (lf 15503581351) (lf 15503581351)) (node (lf 119860392116362) (lf 963880279876485192) (lf 119860392116362) (lf 119860392116362)) (node (lf 25233924214) (lf 8191102054232423186464) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 131950724382796) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1026915279751970860) (lf 12819226791) (lf 12819226791)) (node (lf 1613973) (lf 1026938369496318038) (lf 1613973) (lf 1613973)) (node (lf 3162407) (lf 122058944790596) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161174) (lf 8486466143189543338036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457250336) (lf 82472499068936) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391845)) (node (node (lf 18143888220177) (lf 981868290106933272) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235375299) (lf 8855464076158700388406) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 6272586620770541846548) (lf 69826438324327) (lf 69826438324327)) (lf 83572212875288))) (node (node (node (lf 581639) (lf 100064887291958) (lf 581639) (lf 581639)) (node (lf 3020251171) (lf 1026906483659112476) (lf 3020251171) (lf 3020251171)) (node (lf 7449731147) (lf 8855473093253559795784) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 114360215797796) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 1117010363385823239) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 1116987273641721900) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 119853881753690) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309873) (lf 1949806) (lf 3309873) (lf 3309873))) (node (node (lf 10805780617) (lf 774702707247513624) (lf 10805780617) (lf 10805780617)) (node (lf 4362592311) (lf 1116991671688314932) (lf 4362592311) (lf 4362592311)) (node (lf 195719848542276) (lf 8191246156226359771144) (lf 195719848542276) (lf 195719848542276)) (lf 3457393)) (node (node (lf 105563922038928) (lf 83571340296216) (lf 105563922038928) (lf 105563922038928)) (node (lf 1630279) (lf 900825487046672448) (lf 1630279) (lf 1630279)) (node (lf 202317723713616) (lf 108861583835156) (lf 202317723713616) (lf 202317723713616)) (lf 1026906483658555403))) (node (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 7896017206044386557996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843434569) (lf 119853210615884) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761))) (node (node (lf 15944596496403) (lf 126452897726560) (lf 15944596496403) (lf 15944596496403)) (node (lf 417811) (lf 819754093328646196) (lf 417811) (lf 417811)) (node (lf 52232909840411) (lf 1117018059967332448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 864774697781821464) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8486403093894271664182) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 6272613637970259607564) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359103)) (node (node (lf 55528894275619) (lf 810733701276532764) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 8412697187890150195264) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 104463671476246) (lf 974899) (lf 974899)) (lf 94563100622859))))) (node (node (node (node (node (lf 548869) (lf 94564442800135) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 7084369465202851627036) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 1035933474257371200) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023651) (lf 1228822) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 109960491532360) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 810742499382820908) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 1117012562409111628) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326217) (lf 122057199960106) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 136347495694343) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 9150404814656219037748) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 126452293746784) (lf 122060489179290) (lf 122060489179290)) (lf 3522881)) (node (node (lf 88521223397525) (lf 864774699795087384) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 981884780365316150) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 91268860657676) (lf 135805726941383) (lf 135805726941383)) (lf 3539327))) (node (node (node (lf 1335443) (lf 98962489376779) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 864776897476165660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 109957605851208) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798647) (lf 8191120065332397817882) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 119856096297036) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 8412580083304722071596) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 131948912394316) (lf 1794259) (lf 1794259)) (node (lf 3490073) (lf 130853695766576) (lf 3490073) (lf 3490073))) (node (node (lf 84022336846697872777953286) (lf 131949851967499) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 981883680853688372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418591) (lf 1117019159479009382) (lf 69825364418591) (lf 69825364418591)) (lf 3211601)) (node (node (lf 2080595991) (lf 83571340050456) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 16175177957) (lf 7305766414088694906892) (lf 16175177957) (lf 16175177957)) (lf 981868290979348504))) (node (node (node (lf 10000375941) (lf 100064618610742) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 1080949679992700956) (lf 11208532105) (lf 11208532105)) (node (lf 5167996997) (lf 8855419050058031251528) (lf 5167996997) (lf 5167996997)) (node (lf 2105581) (lf 114359947362336) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 8456339467) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 8486466138791496826924) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 117656200675414) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162411) (lf 122059079008326) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527685140) (lf 9150287705672744402968) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 172627486720042) (lf 9150566944242804670516) (lf 172627486720042) (lf 172627486720042)) (node (lf 6778806307) (lf 91268592222216) (lf 6778806307) (lf 6778806307)) (lf 3359079)) (node (node (lf 53328528744465) (lf 1116976278525444120) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953832472922519257092) (lf 1080963973644107830) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826438291503) (lf 7010483405318030360596) (lf 69826438291503) (lf 69826438291503)) (lf 864776899690758172))) (node (node (node (lf 1122313) (lf 105562445021248) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 85770363469852) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448519) (lf 9150666034429723279432) (lf 14027448519) (lf 14027448519)) (node (lf 3195139) (lf 104464745218086) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 119853210615815) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1035922479409578028) (lf 16174686381) (lf 16174686381)) (node (lf 14430052505) (lf 8855464095949909688410) (lf 14430052505) (lf 14430052505)) (node (lf 3522869) (lf 8191291221909447508030) (lf 3522869) (lf 3522869))) (node (node (lf 6107127827) (lf 8412526029114077249560) (lf 6107127827) (lf 6107127827)) (node (lf 69823350956087) (lf 7896071254737473241142) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497681061) (lf 6272559594774731063308) (lf 130307497681061) (lf 130307497681061)) (lf 3252619)) (node (node (lf 11476967587) (lf 7895981168451274506268) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1035933474257207360) (lf 56630687883331) (lf 56630687883331)) (node (lf 141303419363505) (lf 7305631311597431685142) (lf 141303419363505) (lf 141303419363505)) (lf 1080949679992307723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 819740900531290140) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 105561572769856) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 107762206408726) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 109957605818375) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 7896026213243641315372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178546321) (lf 7114326092) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162383) (lf 104465013653546) (lf 3162383) (lf 3162383))) (node (node (lf 99516071190661) (lf 9060728928) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 7896071253637961613364) (lf 169328347856916) (lf 169328347856916)) (node (lf 745501) (lf 1117024657037197408) (lf 745501) (lf 745501)) (lf 3227973)) (node (node (lf 103914386186381) (lf 900803495471939608) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 100062672289846) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846534) (lf 7305676342096147333132) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 702645113813434392))) (node (node (node (lf 872488965) (lf 1026919680415924276) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 7896107269240841109532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1080973869248512072) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 107762474844186) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 125351037075463) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 900814488574951468) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 131949851967564) (lf 14430134467) (lf 14430134467)) (node (lf 3277083) (lf 114361960628286) (lf 3277083) (lf 3277083))) (node (node (lf 118209782161559) (lf 6346382606463792283672) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 98963160662068) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967062742) (lf 136347898544234) (lf 14967062742) (lf 14967062742)) (lf 3178845)) (node (node (lf 6375596055) (lf 8486466127796380549144) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1026920777310273590) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999)) (lf 1026904287253135384))) (node (node (node (lf 13221666949) (lf 1035927978913873974) (lf 13221666949) (lf 13221666949)) (node (lf 11812520100) (lf 8486466129995403804700) (lf 11812520100) (lf 11812520100)) (node (lf 5167947789) (lf 109958277103688) (lf 5167947789) (lf 5167947789)) (node (lf 69826438225983) (lf 7305766425083811184672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 117654187327499) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 981879283209945132) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134423) (lf 1035945569153761366) (lf 14430134423) (lf 14430134423)) (node (lf 3309867) (lf 122059347443786) (lf 3309867) (lf 3309867))) (node (node (lf 88520954929301) (lf 7084324427007554584600) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559221) (lf 98963160825908) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 114358336749576) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 88521223381137) (lf 8855464059666025971736) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571876035) (lf 1116992771602710582) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957436235950) (lf 108861583835156) (lf 131957436235950) (lf 131957436235950)) (lf 85767007469579))) (node (node (node (lf 13490004101) (lf 105562176749632) (lf 13490004101) (lf 13490004101)) (node (lf 94569476931722) (lf 1026906485403975708) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 117654187327564) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 122056931524646) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 1080983766665396314) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 1080958476085968940) (lf 16174686353) (lf 16174686353)) (node (lf 2039961) (lf 1035947769519194202) (lf 2039961) (lf 2039961)) (node (lf 3473719) (lf 108864805060676) (lf 3473719) (lf 3473719))) (node (node (lf 119857237680266) (lf 7379517368183718068248) (lf 119857237680266) (lf 119857237680266)) (node (lf 8523341855) (lf 864791191127326774) (lf 8523341855) (lf 8523341855)) (node (lf 125909249589412) (lf 6272568601973985820684) (lf 125909249589412) (lf 125909249589412)) (lf 3449251)) (node (node (lf 12013854883) (lf 8855211860285916020764) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 105561572606016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011731837136) (lf 87970996813846) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 85770362912779)))) (node (node (node (node (lf 1335429) (lf 900818890580885556) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 819740902544556060) (lf 15369347237) (lf 15369347237)) (node (lf 12101424440460528091144) (lf 1026926276613275712) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8523817079) (lf 8781541974282720559126) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 109960491778120) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 819749697295401004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422773392) (lf 125351439925324) (lf 131955422773392) (lf 131955422773392)) (node (lf 3293455) (lf 130853293113386) (lf 3293455) (lf 3293455))) (node (node (lf 12147990677) (lf 1117018061242564708) (lf 12147990677) (lf 12147990677)) (node (lf 103366241173668) (lf 900818886621462580) (lf 103366241173668) (lf 103366241173668)) (node (lf 1567305452923486236) (lf 8855473108646722584676) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3211591)) (node (node (lf 846764701413228692) (lf 963853888912982040) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869299194305052832) (lf 963870382258569270) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720617126) (lf 104463000387596) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 810731504870522904))) (node (node (node (lf 2483134469) (lf 98964502642699) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 8855337961075482624028) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 963880277863219272) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117028512710705334) (lf 122056126218266) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187857) (lf 7114162187) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 900814491930394668) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 8486484176279750525014) (lf 1728709) (lf 1728709)) (node (lf 3244321) (lf 108864805060676) (lf 3244321) (lf 3244321))) (node (node (lf 7896026202252887867526) (lf 7379400274593406222360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 8043744285419708792884) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338081) (lf 81372987424776) (lf 6510338081) (lf 6510338081)) (lf 3490145)) (node (node (lf 35736342749209) (lf 981868288093667352) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161600707) (lf 1116992771199860790) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929839) (lf 130851279847436) (lf 62129856929839) (lf 62129856929839)) (lf 1116976279532273688))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 11812503688) (lf 981870487788011548) (lf 11812503688) (lf 11812503688)) (node (lf 6376005711) (lf 1026930673317609544) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884026638398) (lf 93469494558756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14026940553) (lf 1035945571099918422) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 1035922479141093420) (lf 11879702701) (lf 11879702701)) (node (lf 16577650887) (lf 1117010363788755030) (lf 16577650887) (lf 16577650887)) (node (lf 3178801) (lf 130855843250256) (lf 3178801) (lf 3178801))) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058205) (lf 8486529193584326639668) (lf 12685058205) (lf 12685058205)) (node (lf 1035953273856082082) (lf 8191210127429340741640) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375473)) (node (node (lf 88521156264080) (lf 9150620972045170425880) (lf 88521156264080) (lf 88521156264080)) (node (lf 125907571875973) (lf 8486403099391829803072) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407076245678) (lf 130851816718356) (lf 131407076245678) (lf 131407076245678)) (lf 85768349646859))) (node (node (node (lf 1138699) (lf 1035933474257108999) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 7084360466799689891884) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1080981565829988428) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 107763280150566) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 125351037239303) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1116987274044571692) (lf 3691421747) (lf 3691421747)) (node (lf 6376087635) (lf 1035953265466703968) (lf 6376087635) (lf 6376087635)) (node (lf 3440955) (lf 111063962566726) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 819738702179123224) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466734) (lf 7896107283534492270646) (lf 12886466734) (lf 12886466734)) (node (lf 56631493189671) (lf 84671790792716) (lf 56631493189671) (lf 56631493189671)) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 7379508363183486566428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 963875880487796800) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153054011731607728) (lf 93468555034646) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 864785690750451723)))) (node (node (node (node (lf 1597575) (lf 98965375254580) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 8043645193033766928412) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 105561572851776) (lf 14027399367) (lf 14027399367)) (node (lf 8523800679) (lf 7674566195271317061658) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907278172292) (lf 109959619084299) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 7379562415175108132908) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 126450951569484) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 122057602613296) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 131950724382826) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366241058964) (lf 8855337974269622157364) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332690001999) (lf 1117018059967381604) (lf 53332690001999) (lf 53332690001999)) (lf 3457353)) (node (node (lf 2214846491) (lf 1035911484024651800) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 9150548930943806783542) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1630363545429098538) (lf 114358605185036) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 900803497418096664))) (node (node (node (lf 9463472261) (lf 100064618446902) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 85768350040092) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 981894676372734024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924214) (lf 7010528447911373914144) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731785) (lf 136348502523980) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1116987273641558060) (lf 16040452263) (lf 16040452263)) (node (lf 14094467220) (lf 1035945568885276758) (lf 14094467220) (lf 14094467220)) (node (lf 3211559) (lf 1605700) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 702645111196188696) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986125593821334) (lf 8855401024664405458996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859683) (lf 84671522357256) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 35736342732825) (lf 1026904284635856920) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 9150611981338590085174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076833871) (lf 7010456383720266088468) (lf 61030076833871) (lf 61030076833871)) (lf 810733698323546123))) (node (node (node (lf 1122439) (lf 900825487650652224) (lf 1122439) (lf 1122439)) (node (lf 7181017131) (lf 1035913683048071196) (lf 7181017131) (lf 7181017131)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 122056797306916) (lf 17248952513) (lf 17248952513))) (node (node (lf 1543675923) (lf 1117010364392734806) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 94566456492076) (lf 16174686383) (lf 16174686383)) (node (lf 1761481) (lf 1080983764853325914) (lf 1761481) (lf 1761481)) (node (lf 3375413) (lf 8191237178713918963774) (lf 3375413) (lf 3375413))) (node (node (lf 720660063086346376) (lf 6715425574329711493144) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592303) (lf 98964503085108) (lf 4362592303) (lf 4362592303)) (node (lf 195719848542244) (lf 108860778528776) (lf 195719848542244) (lf 195719848542244)) (lf 3482023)) (node (node (lf 2617548835) (lf 9150666008041444212760) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 963875879145537600) (lf 47833655337027) (lf 47833655337027)) (node (lf 202317723713584) (lf 114359142055956) (lf 202317723713584) (lf 202317723713584)) (lf 1035913685262712860))) (node (node (node (lf 614411) (lf 105562176995392) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 810742497369554988) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750395977) (lf 1026940568519524428) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211529) (lf 96768432144426) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 126450683084811) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 7896026217641687826484) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 125352782102624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375425) (lf 114362765934666) (lf 3375425) (lf 3375425))) (node (node (lf 1946378261) (lf 8412580072309605793816) (lf 1946378261) (lf 1946378261)) (node (lf 35738356162593) (lf 8855337975369133785142) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563297027211302) (lf 87970325725196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3383707)) (node (node (lf 55528894341157) (lf 8412526031313100505116) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 8486484164185122619456) (lf 127008023109831) (lf 127008023109831)) (node (lf 811091) (lf 108861718052886) (lf 811091) (lf 811091)) (lf 963864884028997639))))) (node (node (node (node (node (lf 286739) (lf 94564442800139) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 7379517370382741323804) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489704943750) (lf 105560230592576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023635) (lf 130851950936086) (lf 2023635) (lf 2023635))) (node (node (lf 24740957921293) (lf 963880280480464968) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 7084369473998944649260) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 119855223881804) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 1392682) (lf 3178765) (lf 3178765))) (node (node (lf 12147925139) (lf 136348502524000) (lf 12147925139) (lf 12147925139)) (node (lf 819754100241744018) (lf 819754096684089396) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 120410617757850) (lf 131948912394336) (lf 120410617757850) (lf 120410617757850)) (lf 3547567)) (node (node (lf 88521223397517) (lf 900803493458673688) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 100062001201206) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726941351) (lf 7010510422517748121612) (lf 135805726941351) (lf 135805726941351)) (lf 100064618266635))) (node (node (node (lf 1597587) (lf 98965375418420) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1026930672914759752) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 93468823470106) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 6443073543) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 864785693569187884) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 136347495776332) (lf 1728707) (lf 1728707)) (node (lf 3162395) (lf 107764890763326) (lf 3162395) (lf 3162395))) (node (node (lf 84023517438318590189256710) (lf 136347898544135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 98962489573428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 9150666050922397696102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244369)) (node (node (lf 4228112411) (lf 8043744270026546003992) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 981884781439172662) (lf 5570601027) (lf 5570601027)) (node (lf 16175177901) (lf 8191210129628363997196) (lf 16175177901) (lf 16175177901)) (lf 83571944194072))) (node (node (node (lf 11074117765) (lf 100062001020939) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1116978477548535836) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 981894678385999944) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105533) (lf 122056528871456) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 981902375571374166) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 963864885371519020) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 8486529212276024311894) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 1622086) (lf 3195179) (lf 3195179))) (node (node (lf 1261021641035644936) (lf 702645113209454616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 172627486720026) (lf 981883683269722164) (lf 172627486720026) (lf 172627486720026)) (node (lf 7181492323) (lf 104462731952136) (lf 7181492323) (lf 7181492323)) (lf 3424615)) (node (node (lf 53330676293657) (lf 83571340214296) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 100064014712886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192058063) (lf 7674566191972782178324) (lf 132507192058063) (lf 132507192058063)) (lf 900805696441352220))) (node (node (node (lf 9739988966106397196292) (lf 963875882433953856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 8486529180390187106332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 1080973870188331080) (lf 14966989007) (lf 14966989007)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 119856096346202) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8855473077860397006892) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 1026940570264436826) (lf 16711868569) (lf 16711868569)) (node (lf 3359031) (lf 114361960628286) (lf 3359031) (lf 3359031))) (node (node (lf 85232590831888008332066826) (lf 9150395792063801491480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 864791190456238134) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 7010429357724455305228) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 12013838499) (lf 774704904257503260) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 105560230428736) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507191877809) (lf 7453205264187376533526) (lf 132507191877809) (lf 132507191877809)) (lf 1080949681804935196)))) (node (node (node (node (lf 1106053) (lf 94566456066059) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 819740901202378780) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 109960223260744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 8043600165833586163756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131955422773448) (lf 131948912312396) (lf 131955422773448) (lf 131955422773448)) (node (lf 3211535) (lf 7674728333653995716650) (lf 3211535) (lf 3211535))) (node (node (lf 12147957909) (lf 8456503307) (lf 12147957909) (lf 12147957909)) (node (lf 1387137825643986964) (lf 864790090944610356) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794701) (lf 131949851967584) (lf 794701) (lf 794701)) (lf 3293509)) (node (node (lf 88521223348365) (lf 8855337958876459368472) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 1080963973643862070) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720846502) (lf 93467883945996) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 702645114081869848))) (node (node (node (lf 1409359877) (lf 1116991672695062580) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8043681221830785957916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 1117002666804346952) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781975) (lf 108861986488346) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695879) (lf 125351037075467) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 8043681230626878980140) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 136347898544204) (lf 14430134419) (lf 14430134419)) (node (lf 3293467) (lf 122058542137406) (lf 3293467) (lf 3293467))) (node (node (lf 118209782145171) (lf 6641530511643681980440) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 1080962874132234292) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062734) (lf 1117024657439916144) (lf 14967062734) (lf 14967062734)) (lf 3211615)) (node (node (lf 6375858207) (lf 963853890255241240) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1035927976699232310) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 108861046964236) (lf 62129856929895) (lf 62129856929895)) (lf 1035911486239457304))) (node (node (node (lf 13221798021) (lf 100064887128118) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 8855401011470265925660) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1080973869248675912) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640414) (lf 7674737335355692335136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 117657073090646) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 9150566939844758159404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967038151) (lf 1035945570495938646) (lf 14967038151) (lf 14967038151)) (node (lf 3375405) (lf 1654858) (lf 3375405) (lf 3375405))) (node (node (lf 84122774184073) (lf 7379472332187444281368) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 1080962874132398132) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 122054918258696) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 106113677893785) (lf 9150611964845915668504) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369543875) (lf 900825483691229248) (lf 15369543875) (lf 15369543875)) (node (lf 1080995317645164718) (lf 114359142055956) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963856091493089308))) (node (node (node (lf 13490069641) (lf 105559559241739) (lf 13490069641) (lf 13490069641)) (node (lf 95668988559498) (lf 1080949679992946716) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714443) (lf 1026938369496236108) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 1359910) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 94566456573996) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711753881) (lf 1080983764853407834) (lf 16711753881) (lf 16711753881)) (node (lf 3522871) (lf 111063828348996) (lf 3522871) (lf 3522871))) (node (node (lf 981870491076804746) (lf 819738700165857304) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 1062975421309026468) (lf 82472767504396) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473785)) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 8043744292016778559552) (lf 113812943986883) (lf 113812943986883)) (node (lf 1153054011731837104) (lf 90170020102166) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 810742494416699403)))) (node (node (node (node (lf 1597573) (lf 900818890849321012) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 7379562406379015110684) (lf 12148056197) (lf 12148056197)) (node (lf 1477224663142137864) (lf 1035933474525855808) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8121147495) (lf 114359276273686) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 1080973870792310856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 8855256905078282829868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823360086160) (lf 1080989262411497548) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195157) (lf 104465416306736) (lf 3195157) (lf 3195157))) (node (node (lf 12147925125) (lf 125352782102539) (lf 12147925125) (lf 12147925125)) (node (lf 103366241173652) (lf 8043681235024925491252) (lf 103366241173652) (lf 103366241173652)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 846764701413228684) (lf 981868287690899480) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231151792) (lf 8486466144289054965814) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 819738704125280280))) (node (node (node (lf 4630618117) (lf 864791188308672523) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 900805695837372444) (lf 15503515811) (lf 15503515811)) (node (lf 113263322349706) (lf 8412679177889687191624) (lf 113263322349706) (lf 113263322349706)) (node (lf 2039929) (lf 1261594) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 9329000524) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 981879282807177260) (lf 12819226795) (lf 12819226795)) (node (lf 1728661) (lf 8855419057754612645974) (lf 1728661) (lf 1728661)) (node (lf 3227941) (lf 111063828348996) (lf 3227941) (lf 3227941))) (node (node (lf 963870386017198214) (lf 702645109854011416) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855784546461073558) (lf 963869282746941492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332689952801) (lf 82472499068936) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 53328528793625) (lf 8855419023669752184856) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235342531) (lf 100064014630966) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574823) (lf 82473304375316) (lf 69826572574823) (lf 69826572574823)) (lf 83571944439832))) (node (node (node (lf 188423) (lf 100064618856502) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1026930674659786824) (lf 7449747535) (lf 7449747535)) (node (lf 14093884494345342271550) (lf 96768029491236) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11879587985) (lf 1080981567373705302) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 94565114314796) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430036119) (lf 1026940568519573594) (lf 14430036119) (lf 14430036119)) (node (lf 3211569) (lf 1818718) (lf 3211569) (lf 3211569))) (node (node (lf 10805780629) (lf 774702705905336344) (lf 10805780629) (lf 10805780629)) (node (lf 12684992669) (lf 1026919679543509044) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 104462731952136) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 105563922071704) (lf 1035911485635477528) (lf 105563922071704) (lf 105563922071704)) (node (lf 15369543813) (lf 900825485704495168) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 7305766418486741418004) (lf 1974385) (lf 1974385)) (lf 85771235885084))) (node (node (node (lf 106507) (lf 105562445267008) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1117010363385823308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 125353386082400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 7084369478396991160372) (lf 434227) (lf 434227)) (node (lf 6376087627) (lf 125351439925344) (lf 6376087627) (lf 6376087627)) (node (lf 3473723) (lf 114362497499206) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 819738703521300504) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550638) (lf 900819987475267638) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 1351717) (lf 810733699934355484) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 963875881829974080) (lf 118211393151171) (lf 118211393151171)) (node (lf 1153054011597390000) (lf 8191120063133374562326) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 864785695783780396)))) (node (node (node (node (lf 1204363) (lf 981883684142137396) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 864776896805077020) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 1116998269160849472) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800663) (lf 87971265249306) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 109960491941960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 864785691555921964) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 1080990361923141708) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 1441840) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 136348770959466) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 125352782151780) (lf 69825498701911) (lf 69825498701911)) (lf 3490121)) (node (node (lf 2214846487) (lf 83569997873176) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096835744) (lf 963870384271835190) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1630363545428901930) (lf 122055186694156) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83571944030232))) (node (node (node (lf 10000343173) (lf 100060658843659) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 1026906483658948636) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 8412697192288196706376) (lf 44535388921925) (lf 44535388921925)) (node (lf 3080313) (lf 8781415878990712094752) (lf 3080313) (lf 3080313))) (node (node (lf 3288473609) (lf 136347495530507) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 94566456328236) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 117654858498134) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 130855037943876) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 8412417942723020161048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220062870) (lf 963869284760207412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6913040483) (lf 87970057289736) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 53328528777241) (lf 1035911484024815640) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1026920779055136822) (lf 1613893) (lf 1613893)) (node (lf 61030076833839) (lf 7674539170375017906196) (lf 61030076833839) (lf 61030076833839)) (lf 819740903148535836))) (node (node (node (lf 1237127) (lf 900825487919087680) (lf 1237127) (lf 1237127)) (node (lf 7181033515) (lf 85769021292572) (lf 7181033515) (lf 7181033515)) (node (lf 7449731143) (lf 1035937873914544200) (lf 7449731143) (lf 7449731143)) (node (lf 141303889133760) (lf 1343524) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1812111379) (lf 117656804900950) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 1026915280154820652) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040023) (lf 1117012562409160794) (lf 2040023) (lf 2040023)) (node (lf 3391797) (lf 8191246185913173721150) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 7084360455804573614104) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1116991672091082804) (lf 4362592287) (lf 4362592287)) (node (lf 1603336999258325028) (lf 114358336749576) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 2885984291) (lf 1116976278928293912) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 981890277923455040) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657386792661942320) (lf 84672461881366) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85769020735499))) (node (node (node (lf 1155211) (lf 105561572507659) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 8412526040109193527340) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 1035947767908483148) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227913) (lf 108863060230186) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 7114326027) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 126450951569504) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408193) (lf 130855440597066) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 8486367048604578218008) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 7010483400919983849484) (lf 131407143526599) (lf 131407143526599)) (lf 3408255)) (node (node (lf 55528357404677) (lf 8486313007608072929308) (lf 55528357404677) (lf 55528357404677)) (node (lf 7896134315035445444742) (lf 8855419045659984740416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811059) (lf 111060741341206) (lf 811059) (lf 811059)) (lf 963864884028997643))))))
set_option maxRecDepth 524288 in
private def p28896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1992334c7770e15180e3af86028a2b1cb428a400d8cd20032332c66500191986330800c839302f402a81c89ffb01647fe4f4981063d22133c08304cd027603f809c886f021421b443b810a10ea120c061048109be041826e84d3020c134426b810609aa136c08304d910060318400826f017c09b413980be04e2039c05d00e5025e03f8096826b017c09a413380be04ca0b5c08102d505be040816e8807018c201440580c610121ffc06307fd3cc61d98f309e5b010c7964f0980c23c2204cc18f01311b1636282628d2f19f43bb8697020107260e48066a0170394098c05f02611b4e3ae86d2a01301147d44fc7817e3f1a7dec34f051d3e5e01e80c91f51026603f80cb013139a603f8fbc880f018c20346cb8a5e14c4356c4ab0a0d0e7636586ac872b0e7432383949bff39a41918dfe8d4f1dd43534f3d9f2e097479e46c180ee02e413c8035011919b6006866d0d813c760418f1c884b010c212500785721752349c0d103b508be02c822e813f1a4c04f5005807a03247d646878d0e0242801c2db0165400616e80b28d331d4c34c4fff8e2619ea7fec2a11f2d1c863bb87209ff7035c0ea478f82c61e3a7fcc33106f110f6042843c8873021423684389fef00b4048468d813e1a343ba867b00d53ee602a8141024d1de6346809e8d2b1a5411747618ef21d84301473380aa1cca7d0c67f0db11cce0188066800f050405e829b000d1a8602a8f92800f015435087330d8208b400380031f411a8602a86830d423ee2355c2b106f11a7634e86aa9f47003404f8fa30cc91b3639986cc9feb0acc2ea4ff38162125a386c7650e193fc60f282928d0f1a1c04f468f8d1e027a7f7c2b30bd93d8e0418f629fdb3f8c1c241c98d6a0722345c67f0d153fae15883749fd30d841bf4fe7897610aa7f2c77f0de71de437946cb8ea61b2a7f1c76b0e013d8e0f582b504dd19b6399866c8de33d8c378476b8eda1daa79dc2f706191b163628f3b059d3da61bf8f690de13f867bf830a9fbf187c28f86529fbb0bdc1854fdb8dca1c1c3b98f109fb318547e44fd785f23f561b483469f1f032c7c7477b8efa1dec7c24f7d85ee0d1c7be86f09fa711a40594fd188ea14ba337c0c90cdd3f3e17b8fce8d8f098c04f8fa30d8d1afe3b286be8d6b1ad433fc7650cfd3f1e02c8fc69f9f0c2c0f783469f9b1df43784fcb856e0dd27e4cf7f0c753ed63638fb505a13cde01f8f369f8f00bc03346898eee1a2236ac6d505a1026e03f809a8cf319e43bd86529f8b3c5439c4fbf80f601640f08fbf04c63f0e35e87770d8d3ebe03f80470137033c04d4719810a10e2343c68d0eea1a1a35dc0b1092119be03f803d012d198e35d86c10cc619bc33d87191f5d1a46348809e9f5f3ebc0354fc18d821ccc38c4fbf83c208ba7dec27101353eee06c81da9f73019c00081249f6f023416786891f6b1ddc36b4fb3810a118c0594fb19f62027a34ec7650d393ec6349869f02491b6e33786da9f5f00141f54fad80fe026a7d5c5bb15013e3e03f818f1f1d1a6e3ba869a8ccf015c3334f9380ce027c7c9867a9e7b3cf41674fa980fe02627d3c7750d751aa63bb86a89f4b0a4c14b8083056e079413747138eea1c4a7d1c7770d1d1ace35981ca82db02040b6466b86f20ac41cf466781c2027c346868f0d22198c333866b0d661aa434e81cb02ce14640934fa1824a019c34d87750cf53e7e3bb86969f33020c7cc4f9d8cde1b027cdc77f0e971de43a546958d82027c33786949f330adc1354171810205c27cbc1e1045905c607681709f2b0b3c36ac09f0daa3e4e3ba868c9f230eb42b44f8f808a025a3adc0a506f119ce339875a9f1b08647a14f59810205c278bc6151e2d1bbe15f83748cef19dc37741ef9eb21bc20f6c1ed03de18427c5cf671f133df43bd412d825a0cf27c3c6170c713e1630a86529ea33d443784f8385ee3e0631e830d1eff1da436fc7790dbd19c63b586710e020dfa7bec6790ece18f27bdc2c106fd3de617e83169eef0dd47bac0b10a613dce181802a9ee303e41864f6f8cb2190a7b6c6150c793dae799802a9ed319e437e4f678c42194a7b2c1c707013d8e33c86fd07013d861c083271ebf1bf4373c77d0dcd3d760e6810b03291b8637083810ce21c027adc77b1eb31df436e4f5785ea0c327aac121064d2aee569850f157527a628889e88ec71d8c3014f5381ea1a9607986108ceb19d43524f518efa1d9a7a7c6710dd60c9a395c77d0e553d363b686e085bf0bbc16f80b29e97009401385548993189c09084c884cf0adc1334f49856a09a27a3c3c5001a1c243ba86608933193c2ed877b0efa1d52247c48f014e12627a2c62106ca0c927a1c34d06293d060a68f3f81ca046279ec6bb1e771dd436a4f39814e075279bc05d01a20554039469f8ea61a7a79ac0ab015e00aa799c1e703d21842798c06308d60ffa797c5ed0bee0acc23a80b29e5b034402e815b084e01ca795c0d705e13ca615985d29e4f08642b84f2588ca018c20c83ab0801109602e80d5084a01ca791c223041e00aa790c3570c953c7e1a8864a9e3b0ae41354f1b8c76157478cc7690e771de439d4f178c7619443b38f158efa1dea789c6190c793c4630d863c9e1f129c254802a9e1b0b242f04f0b85f20d6c1a24f0983d60ad41204f0588fa3c12783c47f09063242782c3e30825) (ReplayFast.packedGroup 6 0x20c0408e351d5e0da41a187bb024237da044c08911ce147c47940898a3214844884087897e02ac817852b21ee37140508023010213a427683ff03aa1e3c88581211bbe021c3eb85190fa1021e0d4808500fe01d4041816302c2200c3c488e70a3a06fc6f08d6b1bce379412c825b010e02241d48fa2a2171e9428c87aa8f1f020471a91090f1e1e92884c1211c05441e0b18e349093196c321484390862124883902f2205441e81790dfa1be1f427c1cf150ca12126424861b06a201fc040819901f204547c1882690871444421902f220e14243e85107a05e01fc0408351033203e408a850921e2207a882c7690dbe3cea881c5130a1a2292880c55d21ff1cb437150fd869e01fc04182e721c943ee17a80ff061943e603f8081033143de4248843a05e142442150f59e9a3f72879c0a103a93f6e7ed8fdca1e33f6c79d50ef86d23c5a6e0c7691af71b7c7ee4d6584ba216e041885b1aca05dc0bd8dc09acb216c03f80831aca05d46bd50ed84ba1672875c6271ea940be0428081205d43a604280811216142481788ee9b7b0d4c6de50e78ce6176a872c5a7052536ee12e834b0b3a220639f86f690b701fc04180811ae638640bf8dba9073220442d8361107122061ad836911013d3e2a0855c9b7b084414a4d679ace36f26e2c01f027213840984d7f8c3643926b3cd671b8a05ec6bf4e1b9e9e1e026decdbd1c354396193863d0cee1dca871c249073d438628690df8a121f5a86ec08501021ab286dc07f0102065a6bcc17f02ea35e284fc34f213d36f66de817f1aed359e0ba81771acd43660f881f30c21435e06d84948cc301640ee866088b7116c1d4857707d9435615381af0d21434e30e8650a1a311cc20250cf808201ca866c5b718c91dee3bd8766a197150478d50c98ac6431e78c863aa18b15042b050c38bba4306339876ea07f4164788468ba07e0fa2158c2b106e10236345808ca17f03cc7ac50bd8cca19f285dc04f005542e6068815b00e542de2a890b58c621842859c29903be09cc13142d38bb20b4a858c0ed027142be26790ad88e21012847c46b211d42ae17e8355062d42a615b8370a14f03347d650a59e9a1c027c5c3691f153ca623a8f28a14714fc2ae50a18af61ca439c509f85c20e7a84ec109062d426e1088314a133043c18b50978cb6192a84ac4ab0a05424e073816aa12316c4328508f87661002846c55b0e6e1d32845c6590c9542262d285f6a10f1b9418550858c1a15ba841c7691ed9420625284bca0ff0d841a4507d84320c6283dc63309b541e6319833aa0ef197417585eea0eb0d3410c831ca0e70bd41b28326a0e30d34325506f85fa0c62836c34d062d41ae37a8f4d1e7541a628b8502a0cf16c42cf50658c92191c2f650638cba0bac1cf4725878e19a439250618cba192a82fc113097941762a7854d005523f62528500916722cc47e505b8c7a41667f18380a0af045418d427d859209f282ac6d30ded414e17b834aa0a30794134504f80fa01ec82448b38a1e22ca826c76b0e99412e1708396a09315042d050478756106c1ff5045819e410e0248fa8a0831a2438a43eb87d63ffe7ff806aa07f3ffc03445298a5212ac280503d81da05aa81dc0a7014a174281cc0f302d513362668500a06f1844799802b0a9a08920d0c37d03420722092c1ab0646049281ac0e7030a05aa819c0bb006e112c04850318cf601aa2c2c0491f5915fe2bf85850c2140be2528506a05b1554308502b876e0ed43084dff86aa0c521c9cdff1d550e461c983910c9540a62328400a03f063c80f50278c0a190a812c2fd0629408e2108072a043003c7d4501f829a074a2f5c05f016517a62f585e90c9540760668047050a3eb280dc3570b4e0a5235bc1df04c61adc101501987460fa235ac4751f7d0cd619a832d0c21072e35a81caa02f0bdc1a250158896023a809c46507fd40462328490a01f02941ba428985160a24325500d80520f62359c7070d653fde01282249f7f0afc2e9469d824e1a740b34fb99e66089233fc67f00d50e9e0b9810085230e9c2ad428d852219241464fb585323ed41314fb78196076a7bec0cb1f593cf601280ef062e0892734c2bf01651df60ce8175005e07223bcc02f0d2f1a5c03346c580f609cc0ef86c48eef03640ea47758e0a0e023b6c3b1075e18423b2c04705163eb2364c6e70db91ade35b86c88ea702e401a82790ea51d8e06c8490867f0cfc0994099808a026219fc63306710cde19b8609067d1d7e73482d08ebb016479e46678352199a362c2990d891d4e03b8fb68d0f01dc343469580b21a52331c61b1ef9016e02d86628e9f067c7dc4007833e001a3a4c0771fed1d1e1508fbe80d70154035406780aa019a034c05500d108b602c822c812301dc048426380f6098a0b3c07902cd0fae02d83ea811b01dc046443380fa10ca1f4c05b07d10fb602d83ec84630164118412780ae049a094c0570251049602b8124886301f4218408f80ee023a3a2c76d0ec51cf63b687468e371db438d46eb8eda1baa39bc76d0e7900363b2800c8d6f1d9435b47078eea1de2330c7750cc11c1638387048df31c1c37c46e58e0e1b9239ac7370e691c7e39b871e8e7f1d743a747318eba1d2238ec75d0e391cb63ae873e8c071df430147298efa1d1237dc6fb0e511c4637d87108e171d4c39846658eee)) (q (ReplayFast.packedGroup 6 0x173234bc53f214616dc85045958c2e14fc885863a824f140c21e41259f12193a00dcdeb0036103c20480af0146124476940dd9db23b342cc8e84811f06b426381268037377403184090b2a017c6fe813f227a3b0c06080dd00c2399c02e80530036023c76281ad08aa1e1c0928e9905363f1c33d870700f601dc73f8d9904960a0413341259bba165402f80631bfa04fc06e8409005e049489e8ec30182023c76281ad08aa1e1c051838b03b205cc34b478780be018c6fe80611cce014c19b8ea9054e0c8c3c38fb0a0433f8c31f408f9bba165402f80631bfa04fc204913d1d86023c3d380af09c214c2729c4f902cd072e164838483230644325412580c6394c092808f1bba40842ca80bd005e072c707c06300be384a3bcc19f0391049681081251bba165402f80631c1e03740a180bd0ef140862ca817302fe018c8108dae8397067c0e55179877e42028bbc60b097945d625184bca2e7018c030862f0b2545c686085da839705040e58066812309e4048516f8b4a37da8b6c76f0c7d45ae0ee822ca2d3061c7d4516784ba3c2a8afc5b70af1455625d8dd29f9334c46e6840f1b9d3e7e307860909b53bb60f086949bb707f418890ff0ac51dee3bd8f6c9a6b3f247ab475f9c8a103c72145959a6a1d7c2ca840900ba12ec6ac840b1f3d165620785948ebf37746ed840900c63bb4208875e9bbb018c02e8d5c9bb712ec69acddb081202bc0518d35081e12446ee511b8c72180c3b34f9fa27a357a3cfc54b0ad51d2628887e88b2b102425d8749081a16523afd13d1ded1d2605780a300c6124477b4595a27a3bc22c8c6df062112162ca86050b210e9e0168f92824b102489e408f80c601748af8d4922a64554031915f00ba352402f8dfd00c2399c23e8485090603e409f802f01ba459c33d867d0d061a6c3448f9f0db60494754808f1b321d243af815d074e446a3afd15f00ba018c6a4805f1bfa04fc3cf474980c6018473380a3001e3a6414d875e811f01740318d49005e006c047874902e605fc1388e4304ce446c73f82751d31459e02e80631a9200bc02f8dfd027e019a810c0a32041459609f8e129bb7018c6ed5163a21618fa8b0c6150c9d457e2078deaa2bb0d847c2515b815e007421b435d86ba0d128a1c6df061544e629f855aa20b441431f513783fa158a89ac0a30276076c6db51338dc23cea1f5c4df07d537ae02e8d509a6b017469a43eba26e44d41f58deb024213a4899883a9bd744d48ad43eba26a44e405191370276076c8a180af00be14c46f5400b8016000c1f5515b89d2221a8a1c4e9225144d689a80af0a62450a8a5c05f00ba34ea89cd14b0cb613b427491390f3945662d28568a2af0f1c334867c8f3f11f43cf4db780be01746db5155897637328a9c40f08223ad28a8c67b0e260fa28a5d14d09d2452a8a6c62d1091452e32d91392295450e031805d1ac23be289cd13500ba190c8a191391ac3103c6b0514b9076452c8a6514f8b52192a8a6c05f1092450c701514b8242221c3158848a2931e9c24187b0a28f200c8515143815e18ac2985135815e44d48a14db79a7236dc698805f00ba451609e8d369b6f017c69c805d1a7d34e669c8141028636da69ccdc3027e378a699cd39027a34ca8a1c4e9227a3b428a0c1411c8d44fe0ed835103a944f605780a3092144ee6a78e03027e374289bc4ed226d44e60318ec4a26f02bc05687b722661e5c89b88490c5614c41bc83691d5d44de3cb87b7015e02b43cc837706ca3abc89ac4df0a6144ce056806100be0cdc316884906e944c61b28f67225f0dfc896c7050f0944ae36f830ca253223c3ce81c710b936e60a081431b71449e031805f00ba37f46a481411c8542162d4821f210a0c52892c06100be0bf419e471780be01747008d4d02823912340c06300c201a62a58592800b1a0438b840f07d200140344f6183d60b94134405b80b608ba0d3c1a5034e3d82393cf5f07011c8e0ee82a9045d19fe243867f0e4d00f601e80c900e51c363868722a2473cd4200512188e610027fcc2bb1ff1447e05380a50ba944761d6843ca237035c1c581d8a23312b488bc3bb0c2117d605180a1075a0134015414d829a04ca2f8c5f10c8a17d288ac18b21251a760d280e102ea04f434e5113838e416682c863ea22311bc1dd8436a21f017c099801f016544364a5808b1261442e3b4873b0ab5441e25190f78c661842874c5ff061d423e2a0855aa11b12ac280908f09b5421e1e1855a8bf717ec396855d0bf217fc31d8f7f061d17ee371876f061e17ec31d4df78a9615a26f3c541211a166a6f2c301020e0c6a1eac5af0a8e166a1e6c3cd07aa00aa6f0c365070135ae024809c91e70e5c16085dc91c73afc6a9840d1d91233e39b8758919318a442448438a821574401d0870e851f463dd80868f9f01fc04185a9043e0a523ddc07f01060b843c7c211051914ae108831c8a3b3a1c6d082751d3d021e42190e9010e14743c78351015601fc0418081205e137c0cb88010a56367c71a8e85068609d4757838b1d391e3e28e8087205e137c3e780ab0102232429591068a3b021404085170a0a196c043851d0c851e2623f85da8a3b18ac12dc8c9119e146c4714087810e145c0448161810a02042824087810e43dc1a884bf0cb6371405580a906f214c41cc81cf02c10966314864282c3) (ReplayFast.packedGroup 6 0x4b1e0538584a58b153c0fa4c019802142c5f552c389063c32960c50f0a12265a7dbc1951f6e066295fc50f0a122e1295ec2ad04d14aee10d856ca573142c66e52b7877a00aa95ac50f195d4ace2878caaa563143c65352af875a10da956cf5b06194aae2d89160937326e42708cb8a553143c6354c838a1e320a91cc10b24713dc6318823d0a96163a300c49b0c023dc2953c51f17dd4a962d2908aa42f18c490b512fa25e1942873c76f08fe439a861d0c31ed94a8e2db85daa5433db43b38f1509ee48ca94fc5930b1e11cc1ff5171a2e23db294ec24509093dc67b884bca5372b3494cc50b15714a5e5d0850b170d4a561dd8568a52716545724499890618742db851f09314a460fe861522854a3e1d6843a978f185430d8bc69eff3dfc18851439eda3c6c3b485ff22854a36022809699034a34287850919014a3666d850b19192956946851114a94a3666d850d14bd4a1e9438a5ea50b4a24942528b8a1e30aa944c511250f143c5215285991a144c52f51e78a36479a941c50f0a1231f2940c3651fbd49fe2888ab0a38b03fc0de91c4990b321428585091921321666f850f190949f608584f0a4f718c42a98610a4f3148428d8cc294af295c66f850d14c5295e284851114ad49de593850b16812d0e5a18509169127e64fc89fb0a1a2d024fcc5090a2227e293ad2750a12321e2878c86a4eb324c2858ce097bf2f7c5f0850b17f12f7e284850f17bd49ce644850b19ad49c650e8509143d49be2908cbaa4db0efc25e526b877e431a934c04d07b147068e09208a4cf302c932c511144d498e2a782090ad549862878a5ca4bf071c4a2525d8c5e184292dc0f9097949668808310a4af2d4492ac511140127ce4f98511161d494e9298a47948e143c53152538a261444648525186ca3c448f087670a6a3c547b35249a492143c2888a3ea49f492c926cbe10a26287a925c50f0a222862924cc890a26296a923d2471926144c53252478a1e1444524524599fa143c64d49f793ee2c9c28989fa93ef143c28889f6a4871294920c04f247f012c25e523d85d6093291dc5bb24123e6c869520f8b4a483a338c6710c7548d62d29234a18f431c8475239839e066a91bca5f14ab142452a52359f2210ea919c5bb0c3a193a88dc2f5223548c654d8acb0242256a917c2eb0be148b628f864e8e531ca43b3522b8a7e185c78d462585ea189430152298a8e16ec8d5522785d60e5a7f7cfef0bed489689791d69feb3fd42fb52238c620cf2910c54b23ff18c48ff521f83fa3f6a90ec659243140061769000a43707040de8962a43318b43214fab9f562a1290bc23d06714856023809ca42707f4908c2f506150ee61dc9116a41f19642f6520d8f3e121412185f0a41707dc3cf52098a8e16ec2cd5207808e3ea2902c2f523ed480e172828ea4030b0414751ff847a164a8fec2e523d947161b291c4a3f73c647b651f9877615528fbc1f7061547d612a91f39f2e0a5a2f9c43708c611bc2f951f188c610da8f7c3b308d610da3bac7750f0947b610a828ea3d707040de89bca3d30b8412651a7869e469a519c16314653dfe7bf863ea30f02140158119230d46568ca8a20928707044a151e78a3e32ca8d0d1a10de947961ad903ea3c7006c44c485d803621728f0c365207d477e012802704de02c421e51dd85ea0c3a8edcfed0c7947661728296a3af18841b28650a3ab08f424251d381b2065a8e8c5470c2e446a0f7c1ef202d473e1b08f6d1ea2405a7eccfd91e753e461dd8f9083e707cc0f2856aa2f7185c8bd83d4a39b46f48e5d1a10f0147262db8f16a38f036424b4fe19fc218fa8e2c6e11ead470e23785d0a38318548bd51bf8eae176a8cbc2e1232d46f630e85b70c9d46ee0ad81d4a37318a42c64c5b8b6216ec62d51b78242381a680c5b10b763402810d021070946d62c88768a36712bc30851b18a4232f283dc4af025e41ea8d7c5bb1e2d46b682981ef1fb946ae1f185788b47151c2dd85a2a35316c409251a785c20a5a7c4cf8918c146962d88f16a3471cfc3c18650a3431dac7b6519f8b6e434a8cec3611f9d205600d8814a33708542b851998c2a3c6a8cbc215052d46560df897c8f8f006c3e35193838e24ba8c8c41d0909463e2d890eea31b0da47eb915f9fca194233fc0c10cfd3e2e3108f8a9e7b039479e50d58c3a457a002c0c100090b4e06382d29ec3016486a409188ce14c201ac03501210ad615a8f60a02b02ec80a477d82861df284ec355213942661a69098a30b0d947b347cf86a61f3a8c0c10921550a0e1419181230a3eb28c5c0470449462638c8437094a461e1d684bca30b005400b8269016210da005c5770015460e03c807b20a5460605280a704d200a421b517f8ed21bcc1a4517d9036143c412517ba09a18f2885c631067a42863068592a10b1784860863ea03f02fc00541a18c1e0cf202dc143005e0682005c00b00b5404e7678edb0b323a1a7e3c6230c32187c6944c9da14615742a08c9c9f633e2462f85af18c53e262db85b118b13d26318854b0b190236016808c9d9b158c46785dc9d330774153822c9ccf129428146878176115c3434deb8aa600aa092c6150249377674c8e9b0756404a0f5c1eb1e91023605b808d00cd03d607a84ff1eb11e1e065901e89fb11b427e852e8e0f0d4c84245cd83c609022e5c5cb0162))) (q (q (ReplayFast.packedGroup 6 0x502605281daa80f4e643b193b899bf0c147ac4cb9a4f232e466f5405a77617b423a85d4a7ab4f5460f5385892217c2986c4ad077902360468d468d0f00dc34351458c664c327e3cfc727090b6614a829705b209ba69fc2fd216d34e612e907e84f7097413d4d319a7234fc8a28d30968f18f43b48d7b168d500e139837ea8030f3c25384bca7ff09cc80b538da71a4a9c29d53fd953e143c55153fb8c8e066a9fccea71d76193475f53f7a23e17c29edc08527b54fd632385eea7e70d841a350f7a71643da9f8d00f0d760dd25aec6f30dbe3f5c7ee8af68b432d645ae8a850a8e09742d053ef86b62c1a9f6c48526f23cc27f6cfed1ed94e1e0b49386855b0ab413550f7895643da972d37925c94fae07c8f7ea7d309741a253e78eea19529f2d3bf223e17ba9f1c3591e2d4f860278568a02b00dc80a41e583ca09b29efc0ed0261259e4ec896712b24f7612e91aca7b70eb401553c1857e0de25d5c36917553c0615b826e96b73c045414b45968a2d449e08b5a983704cc19e49b9a4f226e428f8cde81bb0d8493c80dd18351b86370830aa7b34b9c28353d7857e175277ccef915e941ce3109072a7ab0d6c5e653d386c20e029e8c2fd21ed0cfe19f83368ebf1d7c69f51219e6a00ac24880ad277140a681491210be14f3e259816927964f3697f8506a7971404281843702d23cd2364d2110d9241ca9dfc5f7277e17ba02dc05b1c9507be12e81eea74318f43b38f1524ea4e845ef53c98c624e2c3084b6f86c22dba1c9cbcd1a5a32bc679842f07254f1e1d593bca78b0cf49e1c0f10c213c0612e8b5a9df309746964d619df2358478051b38c6646ca9e0c51b01b9040e081802aa77b0bfc180802a9d3b0d541e78e9ca7170c0c9de507b80c202b49c54f73a0f63dcc8834ad195ba2b4428c8acaa77f11a424853bd860a00aa9ddc46709214ee62ea85f0a76f3a1471a83431d5d4ed6298847508ce17c274ec115275507ce0f993b50be1001e7368d4f1d3a380c0038e4696df0da45b74cb98a3e32e29dac6bb04dd4ec601580b3276211da9d9c37506714ec629681690a0d4ebe5f6850f18194eb61b086531fca0d229d5cde506360bfc01553a9822a0c729d3c5a5057207cc13748f1921a23c428c88de99d718cc25783050c21195632a90d319d6146c681412d8c6604b29d2d1ad16bd4e8e084831ca2bf0d848af8348a7430d8432849a7934e26d429089a8937726ec28c89b2a54f4a9c9c6539f98ce11f4656539d8dd61e029cdc62d272d03a607480eb0c214d4e30a9352a733029c0ed5397860a0ce29cac1cd016507be7ee836103dd4e4e0ed8192a72337047b6538f86c2467a9c6cbd317f230145f8852107c63b129c5c05f27130dd419b53878966140a9c2c617199d4ba631d8f6d25d14e0e1b08f16a7032cbc23e8b1ca6ff0d64848525983fa49629bec5b126f70d9478b53798c5e163a9bbcb6d130204845fa53758a82421a9b9ccad0a1633c29b8c6150c32334a9b7c6150c362f2a8a1c1fd22854db629092aa968f2d1c2858b32819f033c2c2536b885a16829b4c58509794d9e11a833ca6cb0eac20153638a82166a9b0c253219e09329afd2e30c714d7630d90c6a6b707f47f0cfe10bfe45b29acd34306294d5e1b2837ea6ab02947d651ab8b5e46aa8dfc73b237d4d4e30f862117394d4689686508cf3145c33c534f8a1e2ca255bc509156d4d362878b84a6973eb40cb53498c5e18446f5c5511bd54bee2a992faa68f49ec015516da2da15729a2c29d018e3e52913c65d244d49ae8e58fdea18b49ac25e48039006431239bc7371e9a0c4418580f90bfe15862b084bca687081c10b802aa68318c411e855107e2164a99fc2bf0576121299ec4ad0aa2497299dc4ad216d45b6396916c9e333c6431f5225818e176414f86d4a237186c88d4f8385da12342f84f199e323d3a3aacf830ea91c2e1b285b12449027e04f870b0a4d4ce62858c6ca66f13a458c53358a4231b2980cba106ca3382680cd012602343a98cc1fd26314cce0af8194a6631c7c3a04f9ba6563e6c32a532f822a0c5a55bc50f156d15861df8560a65b146c28f8cb69eb746147ad9210934f146c28f89a6a54f146c95351a3a3464cae2a0859ca65318043b0532783fa210a992c2c91e1a4c8e988837ea6433d9498fd0a506191a8e36f86a2a63b143c613531b83fa428a98cc2f5228d4c5e8158406a62b16ac3255313814e14c2988c6730e0525460e38950a61f08642b6530d895a1842950c5b12185470695091c0a617109c12853098a3e46f2983cf7d099301240cc449d893a146426453058b62475a981c2c90bb94c062d78d04a5ff11b421b52fd8ede1cc42bd52fb846e164a97cc54b0ad94bde2d2879ea5eb16942b84385838e0e12979c5a524153df60ca8f7d03314bc62d885daa5df010c12750b58a9642d2976c21b0ae14bae17a861b06494ba630b8b58a5cf11b429852e587fe1212971c6150c36185c5e152e182660cda96fc54f041215ba96ec01b25b7220c287888ea5b311b495752d78902120c58a4f5d82163d742c28198a5ab151c2d7859ca5a7186c30c8afca4fb49f425e52d18b26163411d85d0a59f143c5994b2d8a1e2cb2966c50f165d2cd659a8b470a322cfa59ac51f0a362cd2965cb4f163216c48738f6ca4ef49dc287850916494b2605081db21b5) (ReplayFast.packedGroup 6 0x18402f805d04a60cdc16083590abe19c4436466180c2017c2bac60d0c0a0cf22afc06100be0cdc1ac805d04a64de448382eb121a472448043e585ee180a114c6df05ee18043014149805e031609087a7003613ac447405380c6018402f910a805f006c44784eb241a0be49c488fb1c1e0f946f98575241a08a49bc87a7120e186431c87710cea1da436f873b0036223c02f8761093612848a580c5005e02f40a280f9097a108c70b402f80361e2c02f8053029242f40178033061e157c41188f7043237ba062c01b111e1e2c031805d00a611e40628149217a00cc2af88f707a210aa0a4c0310cc240c2062c0c1018a05229c4d20d26f2241c0318061090a16b4877890ca41b4de44839389241a23ea9c4c84526f2241c6f9890d00c6018402f8dfd066e15dc9f1513d8ed20efc89e4df380be01846f950bda17a01aa9bcc01b09d2223a000c4c700014c7e17c835b06494aee99581f704ae0a3a953c5a70cba0b9c2f7523587a24562906c06300c212142d6890d1e2e0d6490690ef10894836031806100be18c4a09860d068146ce3189124a2ef16a48bb856ea32f16947e0c3d11bed3a6686c826e8cdb07743368e988ebb0d3c8cb46978c3a1a5a169c29f05a51d3e1aa93a28d3f0d34831468b8b52466a01ac0b90069199e2d4940c829b03940a641a7833a069a22dc25f0eb908c603c8666800b15dc22d8fc1046100060a08005081e1a7c3a7800900021a2a8cec2e5042209528b9c03f00e544f639d8562a1370d4c84d51218ad2498c1e64fd381b23f4a83cc1f70ac5415e2d2856a87070b241c1503785ee3fd607f8f809fdb4c7c9e94e9d9fea17b2340c305060618c4340854b26820f3495d938a85af0a5c14a82d704dd307e28d8f66811316940448355043215ac306905698030d848974b5d810202142834b458c8e17da4edd38b236526e6040896780fe02849c9412b82560cf2352c2f706c21b820f9c2dd0b9217c2044c5a501120d5c10a82e523fa0a5c04993a703e50e4e318823d253d096e2a683cf0ad103762ea93848113096c8b783cf0a96054c04485a524c612d406e902f279e4f2c01591732769037612d80dd0b8e16b48b784bb096a16940449061079e152c0a992630d4a191c2fb93bf227a026c3b180a100560e4c0c946a58a963df47ac839381e6184430993a11909037612d916f097612d42d2808920c2498c136879f03ee0f3c2a581530bde17c4323913d0136503c7be819b0056057c9f881b101b21d8c7dd93cf01e64eec23184e10d4a42d4309839301ba307a1c9d2750c7a1dcc382876927a62d7212dc0890b4a498c12d864727c9096e2d29061281e4b740a98f0f04b615c42b484bd0c1a1814082903684b702241e790290b4a4184a07826d02a64e9425d8f7d0336057c0d88f2d04b613840e6825304aa448403081f70ace4f3c35292350c260e4c2d689671802276c1b093e692cf14b431e92750ee6049438293d3254d0e4e29685f108f20e4c60089db233a2d121c9c52d24ea18f43b987050ee21cd49e9938c84b74e940cd9407014a3fb20a9c5a507ae4bb2044c9b922de12ec25a83930b4a1e7c1218249041207dc176858507ae0f3c2a582ad05d6259c94f84f10c1218c41b98e9d20f206240a980f71e6a00ac298902f276e022412d5079832642c40ae496785d626e48b784bb0b4a1e7c121824903ee0bb42c2854b05ba0b04270862f0b26135c0ed938912cd0e4e2d289b90f3e090c10481f705da45bc2c283d7079e152c15682eb0582192c2f2920d26f2163c97293ed08e2184c3188f3511fa04147be819b02be03b40d8907906e60e4c06eccb901ba3aba83cc63d23b61da45ae93ae9373169417582dd137241e42b8856904864eca83cc9b9055a0b741769079283612ec9d8507987ae0f3c16e82eb0b4a02ac057938b06ea501405783cf07ae02ac9c58f35283213c40979078a83304aca0c541b8baa12448325419866e090c2b594178c1a181419d53b187ae0f3c15682dd05da0baca078fed09c2100c83d938b276250162a78209046a07d29d8c3d71fda1384a0783cf0b4a00ac78793cf246a192c2f485e5276123be28588ee9373505c104821b03ee0b7417682eb0b4a3a744dc85690c16153425e810502163cd401585d50922419496449b9a82e07dc175824904360bb416089b909763eb40ed89669fdb3eb45a3c1db033526e625a85a505da0b741759417043608240fb8e9d079e159c27086350d4a191ca028403021604ec7d6824306e60ab4160861127960c1c07980ef246a064c9db81b113722d1c1c949b9a54e3fb44dc46a5a81e3d740158f0f0d49505e16e82ed0b4a15c42b583d70a9e0904a0b807304a1505e17582dd0b4a15ac2a782410c160bb42b8858507ae0f3c16094170c8e50149e59275190a3db43b987051fd22f7a5a3d2e3168d505e085819b27bb3cb412853a59f5a026c9fb4ef98d5219f24b3c19327be259a4edcef9274925a62c3861092cf064c698815f12ce505c4ed895b27ba25a2a0bcf6d0ed21dcc5ae87051fd141861a89060a82b14a405954138c62164a74ec81523c6006c7ed883a97570f5c74e40dd81ba2eaaa08c4a509523d6260fcbcd183e2d7c17b835b0dc1503e87c810b259150362a7820d0ad5502e7b1940b0b1d4ece30686052765502e2e4826ea41b16942f485e52419)) (q (ReplayFast.packedGroup 6 0x28f2161c2c314b6287c53180cf0ed21b7c1658f1706d6195c486436b83ee086448342cb8586296c50f80cf0ed21b7c1b48a0d0fae27ec7ee81f70cae298447d8a1f0586296c06787690dbe0da450687d713f63f740fb865714c20bdc5318fd906d60db43b38f150ede19cc3ea87d322c20b2c2ed886d21850b2e37985db2186115416582730d1e0d2c35480df1ca51f5e1a6854584324092161ca1f14c6185406787671e2a1dbc33987690e761f543e987d714c222644f3914313f60d3449485db22c219442ee8455035e0d6416082c305960e54347868921de28348128f7903ee3e3c2ae90a32192151452e8695202a08f46c249298fae243653088fb8b62297a44cca1f0fae2984067876f069e0b8444c8a5e913708f412648998b62219a3ebc2eb0cba298c30a80cf0ece3c542f785ad0ca20d6444c89e722861f5c4fd489985d619741a78396819f226c4f380cf1132212430486051e8615ac4fd8a5b03fa397a450c9e703fa09e413989fb069a3d0c18e8397073e0bfc7c782671b151f5e1a683968dcb10a412a465785d6197497b85f70bde11a42ea82bd0499033e44d88a10dca298444c82eb0cba29740fb89e7243a21242fb85ef141a181431584790b5a292c32b8a5b043215a44fd83bf0846033c79282f514620c2c1f186e31bba366438e8275082a39fc0328f0904a5195e30e853f0fae0d344fd82f706d2130e7ee86dd1e2a1b9c301865709860c9a372c8a114ba07dc2db8f6d14c6196c47d8a5b2146230c3a1873b06b21b943ab85dd05820e5c1a689079fba27ea47dc1f7043227ec8a68d7b141a1dfc47bc369233d2286464889891370d3c17088a114b6226c0fb88990faf1f5c01788c90cb629741cb839f06b2230c53085f70bde231e15f8fd29187467c7e290a291370b841a7889a91430b841a7821511370a3c44388999eda298a443c8c9229a21f6784824c90f7073c1ca486d818e11547ca48678a821cb439f92bb0ab921767e68346909b013c9ed46c98c421b22346c5771d8d11663108e1b1ecd0fa602a868c875311641d483e8871f0e3c1c4864a908b383c37f482f80be01746f9455f817e01aa272c0f9210103162af84e50189208e1e885a91bed1e660318061090913960178f130ece3c5405785310f3213944834799805e02bc29889071e261d9c78a806300c2017c28f8fdf024a3b1473683590b5a23ec19b848510991396030851f09ca3f7a2afc8a1005d031606288dd07d6211401740c5805e006c4368799018a00bc4178928818b1e640578531018a00bc02f885d0abe208c701805d027e353a42ec0af0a6200bc1f588c70292018402f833d0c1e456c280482f905e0bd442bc12106d220f630f8e1b1fbd208e02f882322122152411c82f1252018402f8337067a0d6417992ad1fbd1e663cc8823005e0fac27788988f3300bc3da888f07d5139647b8e6c855744b49e940c585561e641f591e309d603141558799107a02bc25f853107d6139401780a30f6a076c443483d85561e641f5883c8f330aac0178799107a18ac422c01b108920f646e84dd23c51e66155802f097e1e642af482389d6478a3ccc02f097e031415584e50036208c277862d005e147c42b84bf0146017c0ed888f038e04846f144e5805e21ec1f5862b10fa147c43342ab818a139442e82ab09ba219a155c0c509ca0aac017851f10f9139601782ab0a6a00bc309863d0ee61c141c0850f09ca1e6441e836112191e6601782ab0a3e230a272c6130c7a1dcc382835b07010aae01780c5015e139425f82ab0a621e64430c50f10c11e6618f86130c7a1dcc382806100be01743cc838106fe06c416080068f33018402f8359066d0aae00d82ab0f3213ac41d47998f32184c31e87671e2a006c155918509d6226a419c22b0af51e6615580c509d62172272c2ab018a37bc3cc84e510b91e663cc82ab1bde184c31e87671e2a006c41984e5107520ce8c284e511351e660628633121a40c443342ab805e031430980af0146018c030805d03b620cc3cc801b203e42f431988670a620aaa85ed01f106603143bd801b0146076c85e90c109ba44a2860c4d11c8d42f643383651081407e06287990146076c057805f00ba12fc71dc5311a87380c8a08d4e85571dec09282ab038e38ec7288d4323b6117c47d901e8f3320cc062879920630d843bd4833818a20cc89a87b6906703e4309863d0ed21b7c79d8832921b18cc46f4887838e391a3d3c01b110d031601789070f4e40c448681250b5a01843d38637018a18d40318484a06324343d3806100be0cdc1ac877a9c1f1bcc48d4df3839e042c0ae4def803613ac443492185ea3fd248dc2f7068d243601780c5121a228628788a0921b00bc28f89078a1e230a428c851090220f23dfc5110f7d240629985da91f715dc09248f780be0c8c70148f182be3f5a465c40d1de1231e01788f10a3e146c46348998036208a447c7b70a3e1e8a3d3c0c5005e006c3d3886d87d621162748823910e147c44d47a78036226406288dd005e02bc056805f0f16248429889290abe380c27587b502422154318891b0ba616dc76c478b80c2017417582528abf24a428f88dc8293210428f8856818b006c26e92da805f006c447802f09ba232a029c5dd218218ea017c02f11f605240298844805f00bc2af80c51089157e9bc89070c32) (ReplayFast.packedGroup 6 0xd844b5541f96022a440fe8baca83b03548b94bf7973e0d6c5fb4a0b9706144c505541b98a6143c61854199e762c6292ecd3121cb261c287898aa1bf2dcc2898a069ab3103c2058d589ea3128c92e487786c2227a3fbc23d04a51f163e287f690b7042487c480980220084112940521c91f9e03f808103261f9c404885a90cb3c447a88f0a8f8b1f1443b886b1ae621926dec07f0106169c6de4d7384ba01fc04180810116058c6b948e9a206437a473c8b10a1623a2455d02f11491d762d4875c914b239c45585091149239e285850f11cd207e40f850b1039406e03f8083203550160088021280943961ab90e4a81b0d5408a90f8a80f04540ea53af81524eba6becd7d230950161728224a7e3191c96453ed80fe020c3228647052923be81788eea7cf0b942f753e38c1218342c64f6984ba3da2872c07f01064392720ce41028237ea6e5c13f1b953fb617b8feca75f0de49d746578b4a195a9dbc4270ae10dc6054808706e1428630490a0a76b02a41ba53b3815202ac2ea53b1804600441ec491d8c6224729d7c07f0106021c1a782e120961914149504b869e412a48ec23d0b26183419c48099012097448e48f38c0a182447945fd8052009c1834561893617f42b053a784221d3a9d2c5a721154e8e0b5850694b329642888ce0a4e349c4288850d17f14e8614a8fa9819a3ea29c9c35304220a3a9a8c36126a24f4a422c361108a4f4a9c6c0d1219d4e2687e8086a6ff17fc18540cf819e2992243c453090d1c26389870882af055c67e537985ba08e41295345819a066a4ddc5c91fa5269e4d389bb138d4bee17b92db84ba0d2a95dce6f1c0a0c8c758520186b63c2c1bf825724014ab62a0863b0ed21d9c863925b877e08a291ec33d278a441c099520d897a03e48825205a126141a806c015201947ee4cc8513127947de022802b020a02728ddc5a9043e1e7a8b0c3d1261d0c3e92d830ea2af16a42b54fa181a207524edc47f0bc11cce4ed802a8e1b3e843994433874a10cc38683c69c3f0da417c83449aeb455c70f8d7481d7039c0758502a2af05fc6ba514b9186277a713c07b00f2389a8a1c62f25f622840154b6b98320da45b5400b88be002a8a0c033074a111c8ab9135816e01aa15cc2b904dd119623284049ed33c2c1ad8f689afb44b46f04d759afa05d46ba4e1f82f6387a894c2bf0ba1442e0128118a1830d440cb4269a1b209a2167c27505320b3a7d0cfa1059d42f623192aea04f10b4280501f82d63e560098f94868f0be41a35015809e00ac1e789e69f8b0cc41ca4fbd80f601e46b94f95804e0f627c7c3d90052009c183876c9e7f16a42b44f2594ba25040e38a229c3728dc518851b145d383e076813292f300fc79f446b88d60ecc20349398a3e25e40e381c1127125e64bc81bf1435251e4a38c0d130a06fc5144947928e29940de89c6928f071c0e089469be71aa4283850325b215b26f7c5a520ed377602b8059065136be01e824a9b33169c7de4d8581ca04d26bdc10f063912260e7835120c51146228848893cf013c11249298c8a37da486c219121a0c543248647204e15aa486c6090c1a190c322856a920f121420f825291f708642a588f3862a233e324856a914315441fd8592913316941e885708faf0454855472f8c2e16ec32746a98c16140c28383bb25fd149e29381670d521cba3e9c5b721dd177e2d891bf1e9d130e23f83c30587176c467855a82af0da45d640cf943e033c324815709861f4c53185df058629822efc2eb20c6095406891ba858728f452f86450c92297416182c10b6e453450685df06d2434a2efc77f0f061d2c33983d50882177a161c397073e0d648cf87830586296c42482550c0a3cb42b647d38986297406787d314c2297c51e8f6d0ed21dbc3a5867307aa110495147d38b4e16944f38a5b14be16ec3e990828987033c0ab8649143e130c1759227049a08ec11e83788987287c067815709851f4e3a586e584ba4caa2bec5b1218e4d8c21f85da8987298446484c314b628f427a8a31091e11fc76944f58a960f442b644c394c6185432486451eda1d9c78a84c313ce0b841cb937f14bd130e5318f6d0ed21bcc30a914313f63d0c1b5860f141a0da47eb877b02be13e428b857c82af287c0fb84f514b6055c52e88c914c618548658a5e82af1924322861d0a7e159453082eb14be16ec372839714c60d640ab921d13f62124506862b05ea130c52545658b6e428c461873b06b21d5c47944f58c92191410c85a50aca297c4fd8a610fa6297417b85470c3a08644fd91f70dc61b7439f8f150c060f548de849b09ea10b428b850114a11f4e10c89fb03ee232453187d31fb628323e9c23d0c62504c2c784730ba20acc1b7839682af232432482eb0d3e489c4248609062e055c79c81d527ae03642f846e5a3f6428a347cee11d4636bc13382751d2115f62818a5088ab16b478b436d88aa06bc9a2436b869a4092161c5b70a7e1874398857b044e0932067ca1f019e1da43b787670e761b7c39886731e2a0b0c464865b14ba18741b58a5b0a7e0db42be8a610b6e467c85185dd06b20b041cb834f114115f64648a5d0cb60bac91e85f70bde212411386e50b5a18ac2be8a3107c6292a1b6c0cf0ed21b7c1b58a5b1192297439d81f721450dae8a68849141a18243028f8d0ad648144fd42cb88fe)))) (q (q (q (ReplayFast.packedGroup 6 0x491a530c50f0a262982a5fc35b068d40f6255850106ae40f48f784da942b0d841ad8a14a97b0d847b24e979e2a434a2eccead1d2e176475951a18b764d4284ad1a1296923c631083690ef618f428b8769212a1bcc478469d86b60be434e9184a9773e549d14a5f8c362e4a4a1c943180e297c0de89c0a97305d49e954b7961e45745a9542789a640f484a5425a84a509aa5ac361123552ce304860f1d3152c630686090c1e43647b182b90b1d03ce079816ea95f0da47ef54ad86d23d9aa55c61b0c2a2e7aa54d3530c4e2f32679ccb919e5514e2419452a8d7335c1e18c7aa8af071c7f1522d8c3e48b2167c0b9059d394e0d48e52a4f7009493d46a38cba1a8aa18c453286150d631794569caf056472b4d9986a650d22f3c0db0bcd25e60a7897885cf0b9c6cc5135805a44d2450c62f11413f1e31b8fc6a79f10a4a354fbd80ee3ef29e2c30527890b5e1a782d685b3169c16c522588ae4892002c2a9000949ee00993ce9e7b004c79e4fc78c2a3f1a8fec5a923f9311e181927a8d730eac35c4c339866311c28f8c3ca7ab4f541295169819645a27b5c04b1ed5529e02483ad07b152961c3838d0c95068630381a09303044c0828dea9287250c0df81c71449250e4a189809fc74f4c7f18f6ca94716b47b85331a3de23f2782d3311e0952861b98eb0a93f169c790549d86b6451aa4dc12128b152661a8949785d207441cf54958242524e1b482f9107947b61ab93a4969b08fc7d14b2d965a2d328a3c2f921d544b630f83611fd244b43294fa388ea1742720c0f9266534962058d249a5b08f419b4d2b8b6e18743aa4d29823e046c7d14d278a7e421a692c53f0af11c4e2d4834f05c247b234dc6170b2a0efc7c3876904521d9a1f6c1fd228d09d67448da304ea3a821d3c3a71a4e16ec69543a78b6216dc692422b9a5234bc2d78d2c825339046a3408f9c96381c0a08d5280cf01dc02a80b7074d002605b802d00ce19ec34d871300ee01540d6845d011e131c7c98009025208ac1f6549185720a32803c5a7042a4bdc80391fca37f16c48df908e8eab1d542ed548f8b6e0b0a363c07b0d8d035e06b81daa91b17f48154e39844e0b041264d459c7237c40a08d44a4ff0aec12049e1a4fe2782a45c5171ccd5226802815c9ebf3d7c192548785f21d82874c1fd21d14dfe0fe873b0dbe4dfc2ae548586c252067b6877b0ee614d4a40548386c251fc3bd54818e0a4f4a34ec4590efe1e1436f86f30e0a1a7479d547f8a2e14d484a815f10891a769e9869d27e551f621688fca6d717fc9b54e7d86c23f7a16fc2df0cba39f295bc11309764ada3bcc47527ad17960a087788bc717942f1864aa8f7364c2aa8f4b002a04629f3c65927cd51e632d834d07314f1e03193c687ff40ac1ff532b8b624caa8a8c35b06d22f6a7ffc40d0751157e2af845322a10ea67ff83a8a8ef02840ec547584ba4b529a3c59d11020d1269fc2fd1a7e4d1a351c34f0b4e192a10fc353043e4eaa0a2c0ff028a1a8c7ab5473a056100aa38d21d176d2d961b08b64a8df2d9c2878b62a8db32e4688546b82b25072a34d05d0ad9519e24085daa1d31cec36f90e90ab947662d3821323b151961ad81bd207d4bb625184a707254486890926320ba0f3497654638cba169c17385f6a8c315b42b8860d0c920c6aa2fc34d063951761a6836b00963de2086c2fd021a0c6282cc1bd20b1516e1ab819487eb0fd48ea54598c7e051433a8770a8af15441fd858c825b0bf409643439d623a1c1a18e36a6474c8c2ee545586a60844812545388fe31ea72aca510a2631ea1c1c2c907064c442ee4d93804e005c08c4d8f810a11b40594d839caa364c6c182731b1d51463228649072d373e7008dcf027e3532a27c51919a532d665a851f19b133c666e932d19e15136284850d019d268e4e2850f134526264c485091315512e79c8530a893181c307833a9cff09741f18e7e8dab01dc14c82750da90b0e29f82c283c701840f14eed85423bb2862c4a50c2a4312a23c15f0686141c216923aa88b16bc2ed54438b5215baa20c5b10f1150fe06186d4873b387c7eb8263073a059aa1ecfd706d2057c834877aa877097470f5079877e41e2a1cc423097950de39d908f1a1550d610e811706351d263a4802e8c9f32e432754218c1a181419c50238b5208543cf422d818608b26e4cdc906d2508273ec3510735395e01f90229cab395473e82771cad395613c82751ca9179e15985e705e1026e04d801723e150b61a68f78800302f400041e383c642ea348c3ab07fd162e26b813285a30a64168455f881e50b2116c29f0d21000e2af80030459160e2c1858b0c2125a62c089688cff00cc33f5433802e01caa18c40b20314f0e06083e881df03bc9e150bb8eda42eaa17c4d31c1d50b6060806a85a309cc1684eed80f63bb27dac5d91f6941ae835891aa8570d5c049819aa853042c8494c7d8a1a31f232ac6510c2a1952673ca6d0a1a339a9c9c5a705ca4e4a5b5cb6b06b62f0aa13cbbf06b63052a12c36106d22da2555c36116d5132e26a84cb0c212a1ea118a8706d22aaaa11c36106b62a6a7dac0c71f6950866e4835b13094f562e682549b9350844bb4b6f96de4f526e1cf11177d35d66e48d751b8537261be8d751b911ae61da84bc886710fc21946998d321ae2228c43f08a15016a028294a843) (ReplayFast.packedGroup 6 0x66447e90be8033002c1f58517003205ac00d8e671111003e2a391aa8017002c6ac912502920b8400780a31f5a022c1a882eb015e017c02e8115285a066c1c5802f21ae014c6e787d910a1014e3ca87d90f2d002e8f1912502920bac3ca82c100161ec43ce91490bc21d643b58f6d0f6d002e00d9125015e052417583a7005e225c005838b012e1c5a005d1e30116018402f805d066e20ec30d800b1bf639946a38dcb064204fc08a8f811029002e8f1805f00c20cdc41d861b224a05241758897015e0e9c160806300ba02b46fe8df11a6e380415380c10016014a056c02f00be018419b883b224a05241758897015e0e9c1918e6b012f1204441408b811600bc26e87c6811703140a4912505d602bc056808b2366174c76d808b0292018402f8337224a0e2c1ac91b3001e028c892814905c2025c17587950f5e01743c6801b224e368405b8d508f1b018402f805d1a8902de15480b681171e54007814901464494170809700be1e343da880b0fd2237442a81211ade022c45e479987460f123c6c8410c7a1dbc33987950f1a1e54051806100be017401781d51a8a449c288912502920bac16087e30bba16b42bb87990fb944f632e9088a24b018402e82528f5f1ed43d887b723921eba785cf0b0635413608a904ca1330de4a28507b8b76468a82dc5af26050b161628660a09b37fc785c60f0979379e2d48f209b6f08446ff47bf8882379a3d1c35b28063c2a3a4c357051d198630b85af00a5052696e84dd0f2a028c0ed802f0f7e05243da87490f46031478983090ed2198437987971b6e04541aa903f832a38ee0af94be9b6f1efc3ca878d805e14443c6479589d64b72330c05f00c20cdc1ac866103421e549e887a324d61eda3dfc7bf1abb4b746acc4dd01891efe09d80a303b64b740a48749015e017c02e8db7224e137408a802f038e378c3df88dd098e38ea3dfc05f005e071c6f1805d00c235146ac87bf066e44941ac861320b53566191903e8f8f14443e34a0b822a0d54447c4bd0c1e0c5a430c4e30189052683d8749015a028c030805f00ba0ddc43084e3005e0fac0a484ef111e076c0e38d4502520c8c6f14861815a0ddc00d87d9107520be29f92fc8fb3018402f92ba8e93218401744c9809a132200ec34d2132517c6ae8f790c1e0c040fb84ed09c200749a1882f005e1d24420863914161f62420c6190c362102505c7690e7649b42b147d98a221f6200ec52b28be085c96a84ed24a6517c10b852b25aa13841a68f79003a186430d8a0a803b517c10b852b25aa00740fb8d5d209a492431c913d1bd9232e6ac8d5f11963bda6aec34d021e3de43e842b7856e52ca6acd1531ab2357296ac34d021e3de42708f7d039e066c8a2d0b12911413617f90989d370be417b8b009b030484364447b8b6611ec2ed4d698b5e05ee82685da80033b5c763845d1d8e39247698e05000235420bbc25d19ed05d60ba817b02ee371a0bacd6902ea3602705ca51149614845324d919ec60a3a5a0cb3525aa2d0205dc0bb1b3a031c6c840bb817202ec74d4df98c3252aa6f6cf0f09791cce8a2873286fb37b4705837d1bf152de30884b1896612c401554918c761da43a5805304e61672a41c73b0e96423c22283d4a8ff143c28980ce84c7078415082629f6b07847da486d835a21b26e5cdcb1a8d14ae1a9852aa08334046834067827e019a530c1eb1f320ce2522ca61148a1444647503388de10da7c9c4b301ed117ea1890412065015605f8055053e117c7c940b7816e002a96acb530a422cda937d26f19f930ee28d85191875413621f859a9b83370431c4af19f0e413496a409f914e027a574cedb0d1a39ba24bcae115e22bd44618ae8874f036c24b422b874e08aa6c6c07b00ee3632500c5a91402199c1e652678c1e129c25493431bfd1dd63ba919ea4cb1824306858ea4bf07dc7ee5257846a0942539c6470c9229ca7afcf5f070129ce17285ef06ae191c324821514e6466a34ec69d29851bc61ad86f1297d40f61ad8f648d3b1a7481e9104a49b14449264ff58a1a3fd292ad0d905191a7634e835706a627e28e5c469092d40f634e835306ae27e4270903d23961a741ab924d8a12143c51d524b8a1e29028e5c511207b1a741ab903d136a143449e503d86ae1a7407f8a511feb142c51e4a738cce42248229490942b01fc1464a01940215a2509c12f01ed280682e82210ae124be1028213005523c650a8a2906d2281234ec34f06ae137c1a9892f0c661a74a6088f1290a40f4478d4c1069e0d4c1ab84df125e18cc34e88f114024932478d4c1069e0d4c1ab84df125e18cc34e88f11601280650082f706c2284c79d8fed0dba05e442e4a13830205f4422469d94e61a745a88a6318162ed48e284e113891a7692a926509e612fc288947f0d3928064788a0c925f530449794c28d3b280434e8a12925f3fd4497903d869e0d5c9254ff5925e18541a7835706a6287c7fa8b0e925f12ac49785031433145c818492f82be40f428b9257298218541a7835706a624bc28891cb14323fd617b84e11fea25ea8e5c34f06a6472ca5b492f925e27ec50f8a19a2ba3f94a5a492f8a1e2864a41945709c224ba92bc35709be29cc1ab815f09be0d3c1a984e124ce495c1b0891b108a1bd47a68f3b0302497c53154c389be0d5c9294a7394e6144468854c186ae)) (q (ReplayFast.packedGroup 6 0x30fe21384bc987b04140154c37a4863ee260fc10500152f46287899a96f3143c6374b758a1e2f8a58ec2fd285a28dc072833c962f4f1460d410d842e0432557c51f024928de28a836a946712b44264a2fa51631324c9c09507b1237e6b1803d1b6915862d89466868f028c6b7423185d61d8c2f841638eb60752051c0a3046215847b687690de6237c1b48f8b068e145c288816291bf3db43b38f8b03c2386a2b0c0a3146d0b9e1a692268463028c86f416382be058c7338c3c814708c405189931eda1d9c78a8e6906d2237c5178c1f0ac207841b48f6d0ed21bcc58b9391243e405c0fb82e7155d15861b48f6d0ece3c5460f82f90dce185419282271e2e1da40f085ad0e76185462185410b76521c2b08c40945f0be47b687670dce18541b48325044e3c5c2d687690e7631342a085bb290e312c2b08a331631158608a856103ee49946ff499398ae2e04631861b0a8218f43b4873b290e264c590921f0d462ad24c9c351022a41c42b048df86d228ba173c25705cd08c680a88df132608c45e98f6d1f161d9c28d81e117a12c6e619851b0a4230d251ad40d11a908c617c81731e223f8c1188d7f0ed206c409e94570dbe1bcca0c93f306aa0454999499398ae2f6c6298f1123ca1da40d881c70de6264c1a3810b02be0654a2d8355156a487c5904a338dbe1bcc9098fdd1c3e2ac40fb82570b4e0d5c901423185f23c447c5937b1fc635fc3b4877308c21bcc3828e1f27e63fa414c823091bf40545c08b6116ee515c935896d09c22dd2051c0a31add07861b48f151f9a07847b3483d824220f20f0c51703c20d1a378c1210a421162331cd7d0de2145c0f0c15f1ccd028e46f80a30cc6437c51b836920921dec3b485170de60d1c0af8e67146a0da43bd851720921da4379834702be399c36f82f903c214340be830d162d198e62b8b7916360da4331877b02be522c5194a2f989249ac61b84a31eda1da428486f3287a30fa46fc1730146237c734941b06d21dec0f08517163a198c0af8e671e4507861b482f90c364124877877b0ed21d9c2dc85170de63c543738e1f1fae0c9c192815f035203840f08e67145d237e62b8b7916360da4331877b02be145c73388de8463030c1184a2f8ef60d1c30d909109f22c5c948839c888f06c4a2d40a3a176111c0518369146d028e51b861b0c721dec3b485170de60d1c0af84f91cce028c5174a37946e14446294a35946a058c62250bba1be111e73490bb0c3604541aa86390ed21bcca0d8fd702be06640ca852b088d42ee734811506aa405430d86390ed21bcc1a3815f032a06c48f28bdb0ef6145c73384f917a141c60fb831ca0bb1d1c9754eed86d20be430a937b1e2247943b487670ee63e2c0d186f30dce1c142308e1f064a3fa40618eec946728cc61f50498c763db430d8b80a02b40548a88b60a02b0d6c1b08b80a00743641364145837a0512800c51318413f4e2888b189457028c515469b8a7e1a6a49ac9350a22262a7d9c1371c093e060908e04803b043c00e4f73894621327b5c1bd039528ae517850b1455367612e90489b2f365c28985111849365e518850f145508761a984bd1e1612a4253821d041600aa50bca170a262f3a02ecec71b423b5c7698e0500ba3af2223c1d1039e0264278858522e9110e2238d9d088610fc6cb4d9d9d6e112c6cd44479b3a3b2c2238eb89e5f3d640cc4f23988a142c6164f19877e3c3e300911a9cd7143c5e74e6996ee143c5b94e65979e143c5e9472786b6071c39391469be31a9c19e4ded8d7242826f5c8a124f9363e616850f189d018e0318c4a9adf30bc2878c50962b2c642878b149abb4c746244d599e322cb269fc2511846093269bc251049a010c611c0d300e52eae4dd84db09e10d061a08a019c1e3eda4ddd3df1f6d260630592ec925f00f4143824e91bf31242848c3e8fb30ba43ec400b801637b246ec00b296d12c600584b08e67002c39948d780163daa46ac00b24cd2346005892e918f002c50048bd8016260244bc00b118d222600590009107002c95b421f8016087a430c00b28d121560058d8e90a3002c6f5484d80164d22420c00b1a7d0b7e00582de9077002c7d94815801642ea405c00b10991fa60058e688fc7002c9e447dd801641723ecc00b20051f1e00591f68f6f002c80a47b58016450a3d8c00b13751ebe0058fd28f4f002c890479d80164e523cbc00b28291e5600593da8f1b002c87b478b80163dca3b5c00b27791d960058baa8e2f002c9d546a780164e2a28ac00b2685138e0059186879b002c1e6445f80163cba1f5c00b1e4502ce00580b28057002c01543a780163c3a190c50b1879052624290110be1040e0de80ff226503be17c94bf06b635fc0d3838101c205e40b386a70a2903160fb8fce816f487454440ad869a0b8410880ac815f169c9f340ad8a56095479b839e8147144c2868c22812f02746b580450979022e31784f080c7143c614406180164d6202fc1cb26224c0a02ec4c708bd014e0058111020500be873863880370394099401981de04ca005c00b25ba218400580190292196c1a683150c12190a00cc01b0032002c26f87a68037006400584e303ee218446f8149069a002c32d84e3119223543c5890d11ae15944684019801600bc1f585190a2e05246ae834d09d2196c0518019022a41b4838876522b6) (ReplayFast.packedGroup 6 0x1f842b98637068e28fca60801d033a4d746fc86390ece3c54a5b8bb116da39f45cc419d803a37e45df86390ede19cc60e810f033930765db8a9b25862dc20cec6390ee61c140ce9081077e431c60e54c3837a23c2a60ca3f0fc24bb2512ca250a22301aa5bceed180e52bc5fa535d9eda1da43a591a50b6250943728a86983b2bbc9ae8c1c947f18bc51f8355281a04545058053062e0eb42a883fb260e42fc29492d0978f418486485f91b762f1a52cca590a121434532526d8a7a15442a9855b14a649b2a55c10f20de081c08683a71081522e1aa92c900a5522610b804d06394c7e2878c0293d714444f5419d97be186c31c87690de606741aa8a0b0d2b38ec983419d8c3618e43b987050ece1b9c3b786730ed21bcc52a886523ca0d6ca5f931f08f601ec12f826106fe06741668694a8cb294c28a831c87eb0bf4318823d06724d041fa9129057e02ac58e8374a6bb0b241ad837ea50f0d848d2518f86d2451a3f0c7e122075034a0147e18fc2007451f863105fa08f49a0942d06720cf458e810706de02ac2e883f502653b361a6860f0952129c0304a3f9412186c31d92470ece07848c78a5493cb28fc8478a5491cf0efc50492490c36431c94247e189d627921bec12106f91f0647391030fc24d743e049e5a50e18c417e823d067a137400c81330c16041c83784bd03ee0efc213841b04a6475416085ad1d9a49220bcd1e1297e0d6c8f2817913ca451c49652879412493c943937d248d4a1e944928728ca2702a3ec21505c20952791c10b28b536de6db904d1bca0bfc1e98f22a8d326f4a4e8c02a5072ebc2878b8aa4e74a0c93948f58c0622b65e889bc8c07186c31e876711ea143c6378c95165222bc456860291eb186c31e8767169223d447c8cf71976180e17a8fdb21e200e4194c0fd03b90a9e2d8922c83bb1b9c09090eb06520774153822f0d7a19942a4849f0c054b6e17c92daa8cf1914323828ea8bf143c4d053dba7b62eca111d0f11fb603e40fb84bd0c1615b2107c115209a12f4111820ea87f2f1412e8a96879b183417f8301079a4c3a853c285214d31f61a6821105c2426ca58828e947f28fc2898c7ca87b0be41a5529d8a1228f2527c511149d479e1e8868aa3b3045410e83d30796084438b51aba3ce46aa8d8c24d1e120a3a6c8c41f253932d61ab809523b12dae6c8824e95572aac5b54a7b965a2c3453d916715f92e5e30b8b968a3732d428d91b0a83310a42f8515ba77a28227c1d11f1f052efe9a78bbe8b9b0bac12a82530b9a0af415d915aa82b40e48498316a80704541aa8a0b062e4e561e983cb0ed5418655f850f15b904462d2906080a7044410b820700a5443659681fd1fb9312624291ef189104461aa8dff063a04443b5405386aa014c3b58316920f0bac91383790b9208ec48381f2989314043038c4885bf029405381d106f20b7a504d395141125be886896ea7ff06f44b853f7a8762f9a504ca090a1e28329bdd1210be14aee5f18513144149862dd937a90fb4e4c10882e510f9466e2899260972f186430d8b9699b3142c2878cd8819b169c1728a7323360854066829692834aec4a05207a40e0a3a9fac0cb0525083e10783a6a7e7387c93a505fa556417c83340a38c6e028a972c23703ea3c74972826aa7cf08643a753db8a1e2e3a9e8c2191af545161a884e10216073c0cd914503294f2601e8254a72b14449ca53bd9fb627da9d5c4a30a0e40e48a153958a262e1a9c5cc15154a50ec6084b6996d22eb45df945712e54d665d68b898a1e2e22534ccf70a2229a29abcd0718122ecc8f08ad8a5cb02c497245c186ca4dec2e0877aa69f305468f8ae323c3097443245c18b823c443b9870526f611848f093570347068ca1f534986f24d0e052823b26c14cce1b9869f06f202c42e482308f631ec41ca531d90a2163a988c5c707fa121297ec24506794bbe587850f16154bb631b84f0a5d7029c17851f3a3e6093a8feca7323f94b762a5806907564a7a96acb4b0a1e2caa65ecc710a1e32f2966cc710a26293295dc511137d1e9e08287a6896312c428052b784360824015528ba412409e28b9026a4df02940588494a24b44942b651cba076472a822cf63049d033682280cca0870d8458740cda08603349fb51f788e610aa11fc6310b9208fc2c74f259e4a06f40e089be94bb47dc52e5207a40e0a4a933c3d70fb944f6175913ca497288c2898be4a4073db43b987050ed21bcc1b0939127fe3fa2675cf4b19d527f628889fc94bb480c52e52398a1e2672901c513191547de288924aa3c70af49b051c986a248e28d9c4a309b546ae9378cd6a347399c2369150a30f053419b515b8cba51442f7515389221d8c06d8394a03f420480f8e66a2a312949025149a1be0cf28a1c4a50c212d163248b44a2672ccc893c50f16a5382e07f8e0aa24b0914215512189161234059496992d217c288dc64927e943de307832f09b5439e34e8294a1bf0bf409980e5062d294e08b8a52a177135c85044d98c161364a0950a5886e23f2838c04f25dd417e28b947c934b143c4d25049884e002a7c9cb75180530de2528c369f174d3c5a44f23879600aa70dc60f0d4e35fe1e9905e98af4b345a74a53820e00aa51fca530a1628fa420c631047a04ac08688409893182c2c7412b860a04aa621cfdd214a3fa2620c1691f25))) (q (q (ReplayFast.packedGroup 6 0x18fc3b487670296059e30c822882972e0c2878b94823702b440092ed0c06047c2048b6d12ea2ee45cc89311762071c7f0850903ee046c4b5411f88122cb49698af715fa257458081c70a122bfc252811b097a0efc1e890c71605046e724863f0ee219d40b980f9031e0614a2c814b1b4238dc08d811f226a3be40b34603a5da02b431f87690de6180c811919707a2088c3c78a7a8c07186c97680ad0c7e1da4379873b0ece1dbc40085730c0627cc4f2886721e23f6c3e083f510e5219e4f280ad100218fc3b787690e764bb4301857306ae219c47a49e5815a200431f876f0ed21cec37992ed0c0627944f9cb2d13e629ec1b98eb11b925094090908f1c0a0efc6c28135095212f24f9c35712923814433896502422ce2433c2e50b4e3d3c43381f70b5a506412a46038c0602b42b989e50f8223d24f2cfdb03ee43c407c92ed0c7e1dcc38287690de620044b588f315be1e8c60848f38c7e1d9c373935b11e62a9a4b5c357281e320484083cb07a6109c93d802b046e09424a4cd851375180e056896b0c0524fe8b389488f1f2cb493b90811b0a1e3c702850f127d180e05685730c0625924b5cb2d0c7e1da439d908f077e49dc8408d850f1e38142878b37127f04844b1493197724d6c54a491386c23ac2483c1211f6521ce439897d17e60ca601c86e705ea377419448f392ae2a54a4e8ac691d340fc0d891e491ab288449f81c714b5200605692ed03ae392431f87690dbe20041e892f903ee27dc9088a089003250c40088a5a4921f04452896b140a06fc5b348a5914a14449ff48a5941a071c498480193e61fce90d919313f51f9e23f8f0c8f8b2c0c9ba8afa8f8318fc3b486df0e76150478c908e8f773af4763840b1da51e3e5978b0b15f64df4599401da7a20072132cd85026a0c0483641f58a56045c17081f51ec609923b2d40d0ec91c5e11d82d5049517ae1a982111af512e6317860d21ba1daa22ac297052a0b5413741f5a1360844125803d00e61e3c05294b283e732048479272833b454421b9093234502b60ce81f303ea31f432280ac879b2dac1bec03d052d07d60ce821103ea067425d852a84cb08449e4878e83e7067410881f30f763d0c170940304aa52c47cb878e83e70674108835303e6169c9c98dbd05ca3d8c6db91f283e7067410881f303eb4134a2a891283e706748119455077e07cc1e983cb077e0674811835304223794a2a8db7272a1c5c0158851097208dc26e81f51bf2099431d87690e7627949d192ff238631220f9d02f281a1f020cec19d04321e7c3248d7b033a08643cf86490a8a152c98781f320ea3e343e888f301d201341e683cf08a90dc6178825483e707cc0ce82190f3e19242a292f70a964c3c6f283cf07ae0df422a80210106028405482f106e111563b592e500550df60ce854b261e0f5c1e78f5109461dac5ae88a486e337941e783d7026a00ac03f80a106e240bca068d8303a61f143f9879306fa20020f9c19d0a9645820cec19d03e61a7c22a942d05d61fdc11e82fd0c620cf40a6931106720dbc06885eb010a1f5c8a888e883e711540ce814f05fa18c411e8339047a0dd47f585c903e64de49a18d91049911560ce8455069a489c48393328a2b183c25484a70a2a0c6222ac7e706e62354a06845491ab2844504445589c237e431b86390ed21cec275810f213a1d3c46a927d00a607dc1df86b90ac64f8c922942508a92846927924706ca3ac23f3c19d0fce0d344f6496983aa034406c896904a527b691382eb120e4d224e6c513132926de9fb8a9e908328a42898bec8fcf1f9c2b986370ef62102489c5731083491c5048eed249d1f9e26e8637094618bc3f38355022a12f41df859729160c5c0fb86b9286a0bcc5d593070b5a145c0af8125178e2efa3f3d24f03ae0dcc7588e4929863722156c2ad04990fd67768bbe833b0fd400e884107ea06748c0810f295651dc3f348eba0f2282a1fac19d108218c417e823d067a0fd41a6836b1e7a0bf4318823d06720cf41a690df28ba12ac3eb836b03ee0d6452c8a550c2a3c5c86585ad12262c721fac84105fa18c411e8339067a0d640ce83f521be04cc58b8355003e03c49b886390ed21cec9368c13139a416453543f587ea28fa420c19d26de18e43b486f31082143c28888eb1416165c1df81f72192325a475ca6f142227b4a1d8a70909b0d8482c484195b2341c5d9943b1a1d1f864db850913851deea06940309e1165e1aa93a8833b06743bd801d029f0bf4318823d06720cf42cb906f1fd6053c12545978c6208f417e8339276a0bf4318823d067204ac08688410a2a21441da86ef0b2d1dee0ce82fd0c6208f419c833d06b21f844268ce3069a0daca2e90df1e7a3c5c8d2877b0b5a12ac58e808511d613dc7674b1da8ba08f43188b1d10a243761fd859699c7213417e8631047a0ce419e8359147e006470781330c1614f42a880e506ea41bc05881f71eda46943bd87690a2e1cec28181270aba3b3c27b8ce2947f0bf4318823d06723fac8078375147e02a460e484d85fa18c411e833d26760d349ae90de89574374255884ca6bb0bf4318823d067a1f5c52cd42714b14cee17e8631047a0ce419e83591fd6403c1ba80a9147e07dc60e801921be14f41aa916d13a2305482c8a6c983b0bf4318823d067a04bc99d8514947f41bc8b9824a833b) (ReplayFast.packedGroup 6 0xd4e1578f110ed21cec1a98a0b077e423c1fa9261269d0d4e1a9924906a6186c31c87670ed21cec50583bf03e6078492243538c3618e43b786730e621da439d80fb015a423c1df8a0b09ba0d4c0518a4510e629721a9c2af0c3618e43b487730e0a1bcc10883530b4e4802157c61b1f2618e43b4873b211e0efc505924e836706cc07d82af0c3618e43b987050ed21bcc1e683d522ce25521ead1e106b63d9456943cd8c3618e43b486f30f8224fc1e6916714f90f36889925127dd0abe30d86390ed21bcc9c5861b0c721da439d908f077e128c37986df097a03e47ab8a7504ba387c58941b3855e0f341ea88ad01f60abc1e683d507ce06cc67c937d19f90f9e34e831b03ee3f6c7c543d58c3618e43b486df0e76423c2ac80a326ea25840d98b26879b137407d4329a83a10346a842af8c3618e43b4873b065207dc7a782af17c50ca607d84dd0d3a186c31c831b01460ca458587c117c50ca63b786730ed21cec9ba8c130f1216c460a431b85ca169c1e642af8c36432c98f42239e12092a0a3c7cf028d05e6811821506ae1a2c2d48667261646c408fc2af0481046e89085f681f703ec976811b172e18e43b9870502f20f44345811f109e25d45b68bb1152a071c28481cb174e2f1428890810b4a1e9c507411f81f6282408d80fb02f24bb4508811f172e4a0c31c876907a21d9c2a3822882f303ec0bc81dd9762143c5c6417982f203ec504417982f203ec08d8b970c721da439d8a0b077e070e847935882f305e407d81c313e2144458041c383ae229472441b78b5e0f5422085da82f303ec9ac80fb02364a0c34d80fb023e4bb207dd2ed02362e5c31c87670dce1da437980fb02f20f44508868b04462cb453d8a21120e257a0bcc0fb02362e5c31c87690e7605e40db81dd0386282a0eec179036e06ec7c941c3877e423c7c941bb8f824bba0dbc17901f6046c5cb86390ece1b9c3b486df1822305c5fa81b7154e0f9c505910c836f4ddc1ab89491c0905e607d92ed02362e5c31c87690de61cec0db817903761a5451481dd077e070c09a880103e507762a387690de62794483893e837728ec8478a3f077e282a0bcc1b701f64bb408d8b9706ae2524a0781bb03ba05e40e1c6390ed21cec1df908f0ece0ca42a38f8b0c4a106c70284c51d8d05e60ee84090c721dc433a876f0e621da43a5873b093a151c0bc831b13ca070c4b28b43169242040e3892083873d3c847904f007649dc84080f9038616fe4b1850f12c1127631c876706521f0496a41dd8c721da439d81dd077e423c637850f1975077631c8a050a8e279459b850f164506de07d811b172e18e43b987050ece1b9c3b486f30dbe07744f981b707ce282c59688f324221e8c56f43e7877e165464a850f28d1077607d92ed02362e5c31c87690dbe0d5c4a4940f036e06ec5968e050242274c4e585590b2906ee1ab91d8836f26bc65f81b3838e479207dd2ed023603ec24e924f172e18e43b7873103ba06cc18d83e70a8e075c1e887710cea1dbc33987690e9627940db87f31c9106de090854707a2102410c9461113203e46c28a452936051c70685af0bb635a40e3867e8367075c7928e4881f74bb408d8b9701f612742df878f257618e43b78731063605e420487710cea1d9c39587690e961cec7a7908f209e00ec1df81b7037618e43b78731063605e43b88675036603e48409270836f06dc499478f9436144c5ee45bf823607745cb86390ece1b9ca4e83e787ce16f649e850f126d15e62bc85130a1a265a2bcc93b0a1624da0eec1dd1496143c51c449d944a07164a191e4837714444bd41b38242526c0a381b303760fa20dbc121143e127450e908101f2526c0a381c5036e0fa21f3c5130a2226620e1c1212936051c0da81c307d10c6e2a385bd07ce15e20eec5130a2231b20bcc5470b7e20ca07dc11b172e18e43b386e712d6077407d8179249507765cb86390ece077419488f50f8214445a541dd949a2cec3c789ac81f7046c5cb86390ed21cec3b386e712d622cc1a98211259a2504511897f10ea303c7a7908f007627fc07c80fb06360bcc0ee49ffa93606fc602494182362e5c31c87690e761d9c373896b259a08441a989ff211e0efc78580f91e4a526c4a047c58e761f1252dc5a9042a510c8bb92df0a9a044c61e4a59844e34da51fc7c114f528ee8b38ac2945318e43b386e70ed21bcc50283290f822886a4e893e865322cc4e4832916a91a5651a811506aa1a5425e4a118432083a502cb3b0f82331a4ffc9c9293a331a4fdc28f052e3c246d749f3999a52744e949e58ed21b7c3b386010c490ca67ed832921e103be289850d01dd25ae66689d3293a305a498d29d147505e631c87690ece1b9c3798178924303e4a4d48f593fe1f04533421f879e0f5c25d821e91ab0f8c76345599fb60efc2ac8f0e910723548f59195180521ce2d78d252889219e30490f68ecb1864a54401d869a0072107c765281a083a400c02724f51f3e02b8d288d1f12dc441466d84e21a3a02cc0590cd91b565399006817302e436a45278352149a2afc40f0abd1f1e0198ffe843f1f3c10f478f8c362482001c29b00051c3605f870c8c0701fc3e3400f8c46003a08dd2ed015a18fc3b486df1002180c08f811b07a2497c97c411b815a20049768603023e046c9ac863f0ed21cec2a0908f077e)) (q (ReplayFast.packedGroup 6 0x15640fa467f9aa23b4c2078ec68ab323242e5801d229a0994464834d0ab251e479c84051092182418a8317271a12ec33f45599192196c00e834d04ca0fd420288490c120c5418b8217097619fc85c90e2888f111c2ac41f583ea293c66041f5803a196c1a681f528f21a567fd839683eb00740fa88c9229a3e641a69415003a099422083f51cce101434a87e08e5311fc2418b868e1b18341de47078c1a15442a9869994a60c5a34ac699024237d46fe83e30d291a665e08e7f152d1a5612e8ae68cff238c70285af0b62333c4eb81211785198662d8c668c4b04845da45eb88ea14c22e0c47d195516d62478ed48ab33304687852119e1111e996944f19e1110629883f581620de21f5c0d9092905560aa90e2843f087c38343e79f12318a1e6c7dd0d4e441a1b1c3d7022642021aec7290c750c6e66c8c7f0a12322a110c841142e08842898a1b2452288a14ac0ef1262097e288850d18f5003e24e800f18d908865f68bdd179e48a45f2420f8c2a16c4a48420d894a0db41d68506840742dc42887e283bf482481392328377097c1ae4055a96a52e479d402f805e01545c68055005e143c5d8414b83ee3f82017c055005e052c50482af1156042c400940106da057c10781bb16ce2c0484a8bb68377143c5b18afb212a2e4a0a5c055005e2824270810b029618641579081077e431c9ac41b381f245e202ac02f09c2186c0d9863b0ece3c5402a81bb1902143c0f08d0a83773234654928118e506ce02a8c0700aa06ca0d3c08300fe0a52080c5a7010601fca02829280ab00bc27080550202284402a81bb015a0f32080c1bb00aa00bc0878101034e17ac8f089e915a5069e30d863b0ed2150486383bf07ce12f2080c61b0376015408083f5005e4e9c02a4101a18e088486540ef8a26142c2878a50819b408c066405581de01540dd802f13ee186c31d87690de6042ca0092771c760db2077c1bb00aa00bc09d861b0c761da43b987050de6040428880ee8203155c7ed861b0c761da436f8f5700720bd43b386e70de647841ad94bf10ca0c9c07081df04061a64080417984ae2bc202ac02f041a3e2c0dd802f02f2083402a412386c6048c19340559fb6186c31d87690dbe3d5c01c80f905ea1dbc339871d0de604ec93984eb2102028c1df831b19f2322447c878908fe4214209841700aa069ca5f431b8c3618ec3b486df1eae03e484083bf1fb600e43b786730e3a143c64b88af0906421420985db082e01540dc91e4841b186c31d87690dbe431c2ac89f7021608320e1cfd313e905e60e1861b0c761da4473924913ee15040bc41c38376070c18d83eb07eb478455d43eb8c3618ec3b486370a82431c1df927d07cf126ca43431b8bae09c418d81f707cd0c6e30d831a87cf169c1ab861b0c761dcc38287690de6480218dcfdb219620ac41485c116ad083630d87c1218e45e493b41c389d600ba0ddd24f005e13ac0dd861b0c72042c18d8bd30c6e2f8443894010ede19cc3b486f30a162fe4400908106da0f5c0af802b05f20d2c12b825d15460d5c2d481c3041a0a3c60482c113b50c6e085813b280239ac5ef902f10020c6c107c3eb041d0c6ea00902f21020efc1b6815f0c3618e43b486f30dbe1dbc31b92ef0a1e484418d92fb153d0db625293cd1ccd0c6e339871d04e2070c5f48483082e176c2f085b50e1906ee30d86390ed21cec01784eb03762f4c601937517c106ee5ba861b2196431c0dd822183ee0efc82641dda00228b20e5c8eb0b2d071608981050fb9070e0448899118e0f443338221183d05e636f82f5265103ee81182150b5246c2017c02f03ba00bc504802f01f6282c1df8a110c7e1da439d81c281f707140bc802f01f651bc26e863f0ee61c143b7867303962c1ca428b0083970c6c0e58a9124062eda0e5c1cb12da4b0c4a541cb838e444c0e59422863750fc8e78bca855f4afc94b41c58c6e03ec1f380fb094605e40e2863f0ed21cec0178b691e9e0abca0f895d28ae2c1a157c63f0ed21cec84783bf241905e607d869d005e0abc31f876f0ce60c6c10a85a9204605e44fd82c127b619842f08b7b175e11f45c5431b81f600bc9ac84a30c7e1da436f873b211e0efc25e84dd01f2028c79d87c4855f1a74157863f0ed21cec26e831b03ee3d3c5b441c5805e51ba0c0c5b125424694955836d0bb500be01783f5038a0fd430d86390ed21bcc220869508820fd4017861b0c721dcc38287690de61b7c5968181242111061fa861b0c721da43798441022a52fc8f2815f088d110607d869d07ea00bc30d86390ed21b7c5968f5701f2186c31c87690de623a21fac02f180e06ce2878be683031e8c56b903d12ad00be01780ad07e900be01780fb0366186c31c87690dbe137424789f71b2e075c5228ed31eae3924241847f030228f20d9c02f03660fd497b81f727790fd601783f503ae39247929261128d0fd6927802f805e0fd4220861b0c721da4379862526fa459c8304625a6ae4944262c50f195912762419444805f0fd4220861b0c721da437980fb09ba128c1b9802f0c5e3ac48018a8707ab0974743402f8c360f542878c091a0200bc5e944418c6e06cc2d483f50cbe3c821fac0fb036618dc1f3c4dd01110abe10a90230d3a0aba1eac9b717d90d4e8218b52855f0b942d391b0836706cc05682af06a60f36923926114b9) (ReplayFast.packedGroup 6 0x21c05a82eb244e18d41a680b520c60bac0aa8211010e0c4c10b8207000a0e9c28d463585be0fd44f687e9283217322efc25d0b764d1a28dc1d50f8225a403793d4816b146c05a4267a7b2140a05ac04704ce00142748635020e0d343e88155040e519418980b50777450c1dd91508b3340d4a258e6684cf23240238267015a0d342cc8395282a11042af4599a06a512c2afce6714ad09d6115827484cf001488182668a7721943cb451ba20600121d4c0bd00660ea2133c1550fa2081c10b834d04ce1a6225ccd511c92050470244958a3633b428c8cce85cf146c682426782aa001426e84e90fa23b34189826707e20edc31a861084cf0f2c12182e9049210ac1338635222e454405a4267890a11a424a4155869a0dac7a182ff02aa0bac173884f0499077665c946d19e6146466a4155800a440c0028f430c1207741a6831d0c1a0bfc1b5815500de1dac72b824d25a220ca0eec00522063d0c304884902b30b0403041558f9209541b582db10823d0c17f83010fa200141a69465272a0fc421593e308d2435a05aca4524a60abc92387d3063501869428a4524a64a84923404789ba0012016ce990519001601681dd097e0d341bd8155008e0c7c1b5942d28ba0bf431981f70492091479b8395025a0cf41ac803d00e65074097854528aa081c05080a7016a018440a8267183a3efc815911902b200142cc8e911cee3bec751866d1f690016002840b07ce12e474a8e7b08b63a92002ce751dde001477941599e0639e477e80051ded055634f802d069a3cdc3e781550639011e023801d005a0924020834d0f9e01cc3ad8394808f00b41a6831d1e6e011c12682bb0729011e016834d063a00fc069815900e500b602387d7005912e662a8c5918c2230c6314047808e00b40b1c2110b2d011e0168a11010e00b41a684b9008e19741cb839f03a20fd43f49384808f00b41a6932f097200b41a68163039e04243a78395073e4fec023935506f1058e17f83010c1a182417984b9010e00b40ee834d09be04545058597110a0d1c1df855f260e07dc247815f27be46cc28b8f590a52094c968927f0b960e540b181b104564b8c9af90c90ed21dc437987350d6a1e3c241853a8973021c2ef84b88f6b372c6fd478f9a423f5c5dd46b5975a3f5467e45df805a07741a6811514160c5ca4483d9075a0b6c1748301214e1e5c79744b98b2e00b20b1cefb0f1e358a016c1dd09be12e40b1802d05fa0774319902b28ba50b41b582070bbe041c89145658b9621ca016c01d0972058c2ef8163091e12e4a16887506d6515490a81070aca3ce43e085d321e6077425f8a3707420f9c6da8efb1e0600b46b14565897250b40b1848f10ea0dac0ee86330aca090c7e2839523661ad40fa89348acb12e4a1682fd03ba0d342a2816328aa123c43a836b242a07dc319833904a60e342b284bb0fe5177ea2a834d0a8a0dac0fb942d03ba307404291510f8a02b4491891f1256245478385de8cc32df44388b72897312e426f81dc89731f44330834d0972081c10b86990756058c10c848f105112e63da84b905b6210243ac4bb1195198625c82db0f6a058c4208219091e1982420cf4304a20bfc12047b58fa207741a687b507f61c1c7a8830105fe51923dac7d1097207741a687071ea20c0417f9465002e210412187b490830d340b1848f063a12ec97c884090e70f9c76d44b982c607741a6801d10e60c74103876b097221d23b5cf3907ea0e5225cc34d063a085c3e883170ed6081c25c823b0ba250d225cc34d062e0c043068609063a00748ba880b27561dac1808131097120ce93f8833048121ce439831304a921ce08381170fa200740ee834d062a3dcc103887482c70bac0b1455fa9124f1a150c2a905423a520b1c01d069a19741cf81dd0f823ce40ea87630142058c17e91070e0e4ee20b1c34d0cba058a016c02d0abd133e26793308fc31f8469d44b98c1212e41fd8fd123651f3e9c687ce83eb0f9c04741dd83ba07d44398a0a914b047c12a489598ca30bc2408c509117263c4c3848113151f8670b84111c19077600e834d03ba1cac17480d10fc213c2442d489010a0eb434c487584a64f5493f8832905720ac4e1847f133121ce1a688490c1212ec18b487189022dda432c43501650aee15d8378909f27b493f47a7847a1e9a420c7bb068d077600e84f103ba08c6464823083bb007427881dd250920ce3e083948cc319fc1a343e78cc20f9a34cc76b0d3120ae23e8483134120a63aa83468ff3111ca29848326691fce7698ebd089636822b2cc31185a30a42b28c268d1b023c3468d4484ef367c72e82771d091f861a6865b073d1f3e79b831c8f930bac12a4231a29a17320aac65d069a09240aa839f072e3de43e88231278217c2118c89707ea08c23e2c895110a1fe43e48d7311150c8e7578e03064639b23e0c0a503a90ffe1ff85928f4f0d3417e863122910ffe8158f3507fd1e8e58d8c331876314a330cfb10cc11a46129927f072d058e1cf8163072d11c623886908f1f103c78145999df63bd42cc8e908eab3b4c6a884111d791cae8678073022e0c722acc5b10ea9099676a8ecb0b323a0a0fac01d09e107760fa88c90b9600748a685591f6207741328e070f1e51e479c944b0e551e3e22083f50e573b6420284c71d9115666278c67131e2df4a4a8c3883eb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365c30a90cb218e07dc1e1906f020e05ac30886a90af2213449844cb803a014c7e386390ece3c543b4874b0fae491c942924f0a1a07dc8378515099616ec18d4515a2a210b49048cbd233639f4645450da492432c94244d18972269a265cfc70c6e18e43b38f1524ea49c41b086548627145400586111e960c4a24bd16d249112569438d1487ff16dc98143fb8a2224b2070c0e10a4d0ef62878bdc87634c045fc416f82de0ec40e38a628763260c0b78a26875b02c41204237846e093a191ccd513be04845e64131826225120b1c16329750c7686884650bd90c664f7850d159d0c5e0178b6e8627205418c41cba2e6047a084c04300e5014e00e805306aa0424a504163a51e4b6480f4109a49e0d84923409da0563cd498b4053813a0074029831302c6042484d9393296221f2084c01d013a058c1918089021200bc5b7837314160eac1d883ad022a0c5c98382f302be3bac0e5831c875f340c2878ca0875b4f8c2c6909d01150c766918d170b7634720e5c1cb10ba1ce218ad3990a61058e04e831502c50c4e881809c82c70274508809d02120074189831d07620eb41d78017004e04542cb852b260e16ac325865f09be13b40b193fb200a161485380a527a90eb600e91b927c623ec32f909b26290d36307870c86270c4c04e4109813a0074084805380a6216c9644109813a042418ac3ab1415042604e8109062a0c8e7b78609265d0c5608484ed013a440c084890d003a0c5404e8a0b29123e5408a8a3509be14ac7be8163033640ec2c2431d9416027217fc0a5014e174a0b1d3991eb214c42804109813a058c19184eb213a4e9c17f810927ce282c9d884e11eba178c858831d04a6057415e82410b8e1e72191c01d0cbe02740b193a727ce4c5218ed00502b6066a159c2b305e1058e00e809d2592014c0b1831d013a007408a8a0b223e16145a3431d863a16b404e85512206007404e802f16de0dcc04584f1011204542cb8a350b2626ec12284db0a2e1ed44ec8959139e277c12e8f9a863b027418e9103013a00742788115146a0c5c4dd860909b611d479485d3014a478a18ec09d2206005c0138023013a13c42478a110b2e3dcc1a390a1048a19fa18ac09d010a014c189c3ad14150c065fb836916c90b9e24a82e684eb355c773840f1dc1087e9d0828e84233e5c111411f84aa047c12841c184ba20320dfcf071129027604e81bf09da494a0dfc09d021e35ec10c81f709c237e444783bf219249220d6c9dd13aa452c4e7416f837e06f46054131938a07044c1409d813a13a418e4129805e2dbc758409d803a027405093b50e5640bc6e281d7026220e409441318f5614243d2409d813a14ac84d82ff14a6045c108860f0c121a5c8ce801d06e60c0410f84bb0262137c09a86b502de1eec1d991510a5a06b44d38dc91dca3b742088d54835b14ac08b821f097604c426f909b003a075c1808135097105be84d82110c1e182434b919d091d04c684d82ff042213c41a3827507f606b204ec01d02de00bc04e83170c123dbc929409d862a085c04e84bb062a0c4c10382170d320e9c10c816f003a075c191941d0bd204c41a684f11ede18a430293d508ca50541de80b104ce1c621a6c02706e600bc26f8a3309a204a44ac89df139e27644ea825d06990c8e18a8313040e085c34c8027074e00740b7802f06461cac12482450be2447c383808b11420ffa191c4bb0626009c103801d06e6075c24b86b50f760ecc1db91510c22132c296808b080a02c412084d10252269c6d3832312dd134625c8dc8892f04d41c1c4df24a50c5618a816e869b187483d4315862a18247b7831d803a0e0a0b7c16f0e56505418e8207042e1a6406a8249007a0e9c00e837303ae0d341c184df04ce16647584383805e494a1a6c0a7005e0c4c25d834d01160e0c20283731d621eec80a438389be13442af434d86e6125c758416f863a081c10b8699004e0e9c00e81d707060d34698809d02de42043ca93a2869b007418e8219040e085c1c185d9069a190498a408b8c52022a2ecc4bb063a0c4c00e8207042e0e0c35a869906e6075c1a684df092e04a481583b90f76454404889a71aaa3b742068ede892f23c42868511077245449809270869b075c25c834c87071a64098c02702610d366e4802f13b225644a289dd13be27144c185b103820e0a18ec31505fe3794a32831d022e18d4395860f0c12400c81d82ff069a029424b434d807a40e400e837301a6035430794352626099c1a685d9088e3aba31ac31505fe3794a32831d003a402c31a86b586e6075c80a8129126918d618e8315003a402c17f81172072123c31a82748d3f02c4975463589760dcc0eb87bb07660fe41fd91510d9612e46e489a70c691a5e395803d01a619b6052802c8c6b20ac772416f9b920dcc0eb816f1ace16f22ccc8f11aea49c224bc2411a7d0d366c18a8684eb229469f41ad891e1eea0aad2bd03d6094a023c22b1db1007600e8046816b09d424b4087835a38d2023c04702aa0844002834d062e50b4043860f272a12f2023c34d000a02d402382eb20c6501c03787f71f05011e08a80468a37461c1ca4047800a13a425b8107016a011c3d3815504320d3428d941504ce0d649298a45248e4694640451b83ee04cc19b822704860e542cc8a45248e492434b831a816b0554108834d000a) (ReplayFast.packedGroup 6 0x56400784e11f8e18ec3b78731011222ac0db8c81013e2f7c9439274836f003c088810b280220041b1802b0d4e1634058826b0abd05460a881df28824a1c5ea41519fb22cb204fd373013e142c6228cb719d248a4677409f98ea32b46528c2d2452327a030c04502a1003e0ac8637044218fc3b78673001e0f4404f9285148a493c9238061235216c416485db0a661a2c55c409f844218fc3b4874b0ede19cc94281b71489003e0ac82210c7e1dbc339873109ea027c6cb8a45250a003c52e409f8c6e18fc3b38f150ede19cc25f8d97148a493c942924700c20b2c52e849d058a46f423d82cd06ce4704454809e89eb088431f876f0ce6365c9238a4528824a12110d247003a056427a8fc70c721dbc39888990442415c31c87690de60a544fb86a902be52d2110cfc70442289227ad2470222056482b8899249e22ac97a83d70c661f740978295143242321ffca79165e0ffc5954223839e0e7a0acc15904460f441fec56d1156071630581c50979056611184f502b20d64111801d07a214ac0ce850c82b3088c44c863702b20ff2295c4eb04450cfe7b194b304de009419f43fd84aa51449db431b87ae0f3c1e6422384460b8431b85790112088c08882e905b614ac1fe863f0ed21d2c93a8c81063616ec2a390ed029d165e00981131e5d14ae40083631f5a47242788363205e14aa2c6c4e1021650042c643fd8c6208f497c92dd0c6208f47b882db00d20ff42e845798af2088c160863700c1163629890a48af30bac11142cb948a4a148d29246833b067484042238222226c1658351044616a4147829704ae3d8c125803d09c2042c43d81cf032a0d640af8fc722fe18e22b7cf6322ae199c262cf012841088e16586370222131432288ab044615bc305854d097a49f408981050799088e11183cf07ae1a9c12a900500e602940e8826b27f60414015855f846a4b12111c3510216073c0cd900504451316165863702220d441cb839f292e0d641b781cf115613142868801094a0d8c93e852b8a761f743c6450d990249d48d7831a898b0f5c28642cb898a007432b863f0ede19cc4fb8a45250a365c92385b10c2a176c2659037059514360398254898b195c1bd84e11f8e18e43b787670e6219cc78a8a45250a365c923947f0b62003c638922d1915088e1258fc502b903ee1ab82e101f5044608882af003a044431b8223005e0d441dd84c50b520b5c9ed902f0a1a0f44106863f02be1da4379905304ae0a3c16090850e521982262c111055e0074088822305ae0d8c01783510c7e1da436f86f31e7603e47be815f098a143c5c692fb151513165d892fb15210b5e57d850f16010446088802f05ae1c4c12b861b0c761da437993f285af04441118801005e0d5c8a793ed05ae510c106815f0c3618ec3b486f30e26095ca1e4111844600bc0888351003a186c93b82f50c7634d43b48c8101f21b7c379814f25f6057c98392f90c02474418d414f956e4a6a088c2230c360074088908101f234d42af8b2c822300bc088820d07a2057c2bc861b0c761da437984c50a1e053c97d8fd71951131630d863b0ed21b7c90886f30ece13140f0852a8af32cb430d863b0ed21bcc2bc850f25b629e22bcd2db14f9157e30d863b0ed21d9c37985510a1e29e4a1d8b328aa307845a9452b95ba098c29544c58c3618ec3b3825f0c3618ec3b486f31fae13122a2cb330fce2c82295d05304e64212286d443038a45da16bc5a90a9e1f7404a82d687772264044438381a60a5a194c5a9052d06766c9819c84bf2ecc0f08d0e844700bc12f85a9234e3e5c170902304461c4a12fc02f0cae2914017837b003a0ca412f8f6d14be18e212fc76f0ce6097c52180cf149246a42d8890084bf1d9c78a87690e961b7c31b89f704be491c5048061250a1444908905f04e62ae2194c02f06f651fa0dbc1b723350afe241826398a611fc64941d3860240541f18aaa80a7014c55c4151843e4024052826e829f2a2c7eb8abe825b024c8e941178eda02b2086cffd1f86098a083c51d00b902b6799902c80a7144428789e2803b043426f8107021a18bc00e805305fa08f419c80ad276a041c17e823d244604bc08b8f72815b0074083810d00a608f40969455015a42ac8378c1d01421fac406891f03a63592086c107021a0964314864700a60bf411e92231ef203940a88c1a821b041c00e814f00a60bf4318823d06724ed41ba82bf06520434095931c86530bf491183138266383c2598266829f041c00e8313029e014a189c77b0a5508660248454842f3b1c75e83290f75041e08387d700a5081e050807282c732642878cfa820f041c274850c821f481497f90930a05041e029810f0c5a041c17e83bb00a6157c7bc410f821e014c319810705fa40bc1dd820700a5043e278810700a60bf4087907d02c5081e17e906f040e086410b8312820f041c0568382820f014c2a8921d0c5a151417e8107021e045c60d82350af20914274809d091e21d4515457980a61544812855f8c8e48622a8c0ad190915160298f790c8e4864286416389d612940b190808597120c16543bb87760672295c0ad14ad149e6dc8d328a2b12f4806876d0aa914360569252899720ac44540ad815a014c2a286491e4e02b410c8053097641ba056c0ad00a6132c27084a30c661f5c17e801d09ba491c9249285249e)) (q (ReplayFast.packedGroup 6 0x14b42e583e70f463b620e4cd4f1d76391c6a181c8895b14b469889a71a9e391c71a877d1ba107060e0891e887312b4986843909b51e5e223847f0ff117ae2f5809e8f1f0f440e2856882eb05d470e81751af236fa34ac69507311e361a7838b0ef74fd4903476b91a20a32257c305095d0ed6856846b08060ed4280464fa54614cc8de447b9a22330c30f8d0d16a22b6c68482f708f61a04681447b8b62151ca3a8dbb0e9a1cfc0af87450f06126c8de90690c9d01c62d2876508f61974175807126f2046a3b2c65d05d60dbc08d447ba44e0d4423d474f8d0208ac64283af0a1e198455e85470c120bdc0af8dba8d0318c4340823d0a9648f23a3c63122de08f496e47358a963dc411e941308e61cac16d85d08e5708f42a586311ee24f14a09847311364adc1d58569225251420e4c03303911ca693381c480d318b432186451bee1e7c2a5823d00d24f141d592b68e3318b426f84e50c821c3611289e7247d1c2631684df186e13942cbc2252316165a383c5b71a3d1ad68d58ce68b4318c42d046a98f0a3f7a34cc01b1401162e11e83372736162c48e447b85d611ec91383950f823ce42ea911a8d2f0ee421d439f8c8a19241cf468f9afe088412644c98226132425e466ba7364b820d0d12908ea11bc280938702660682330d2b11a11195e08992432102010c12a4655a5663432320c62d0c6b182c3078b168c370f0c7828d268bdb08f4318801300da0f4c60d82510c1e48fa2e0c30501ca17b20dfc1bf1a1a1704632421fa1b2087a304c4a504cd180695a8d108bdb08f491145e3a10213c41e983cb084e495c01545d9809608922d0d22301ca306a2ccc25104aa08e41788f2b2689163638487988afb14ac1a7828f052e025401e83a7084e12f40c78f01072912be2578a128a7708f44508d3f0d4e14ec4684205846a0814126457991a237b440a4551812a165a29dc12f244511ee11e863108f514ae0418a1480a30254109806d07a6044c02844e5804a0c0c11a8c1a85af1b7c379814e829300740a4425f8cba527a111c66b073106960ca9411097906061708180810f06940438dde834b06940d48e0283030d44111414f9e76390448d41498292053c5998b930c364ab4654414f8a1e05248938bb70c364ab46854149829e09c40a482d704be143c0c042d78c2a4ab20c0c4e5171905261bd814f04e23db43b7867304be05243b38f150a1e206440d8181165905260a4814f04e20b5c5978b8f09cb3db43b386e70ed21bcc30a8369255a14aa16bc50f04bf05247b687670dce3c543b786730ed21bcc0a7827106f6139412f82d7170e22a445381810a750b5e0a4814f09ca097c16b8f6d0ece1b9c3b486f304e22ec429dc3690a571a6c82e901684bf3db43b38c8f04be4ae2272c1491eda1d9c78a876f0ce6053c138837b169e20844128181169e2c047b687670dce1da4379861506d20be427242d79eda1dbc33987690e9618542be41b38a1e2c920a7c14f03664b3c9ad9060836706cc5a9414f85ae49dc9ad814e85af14ac16b935b1eda1d9c287853a85af3db43b381e105ad14ee0f08a8a8a573db43b3852b26b60784548452b9eda1d9c2a882d68293052c32e949f029214ac30d9133255a14ea295c52b160d052617586151eda1d9c37381490af243bc1b482f90b1a16b419285f1044e46420a4cf6d0ece1b9c30a814b275e0b7c175857921de0da417c85ad064a089c0a4858da1de3db43b486f30c2a163494892ad0d362b922c6cb2d28763eaa2bccf6d0ed21b7c16b8fdd0aae0b5ca0f850f25222a2a2afcee10aee39ca29dd35b15dd14ae9ad8a9a89cb387c3e987470649052e00e814a86c7428c74b87388297052c1b1805503ee13943b4873b09eb3d3c59644e59e222bea258c04b1fee04621b3d00d13cd0d8e28983630297052c02a43639406185402a81f71eda3c6c3b485410e761b7c5968a0f0ac647741df80f9210248da077cb3924d62d2202ac05501a64922030c06108a9015600e805301de491c7b687690ee627dc92786df0de61c141b08055290228f2077c01d13ee03bc94290c70c2a491a077c3bf248e03bc2728fd880a7034c029924882f71da43b7874b0ce605ea0d9d35b15b9014e923849d06f63db43b4876f0ece19cc78a805328fe29140d9827106c614443e687cb03024a221b1c271148a3db43b38f150ede19cc1bd88a71152060494241b386c61cec258851106ce06cc4f144b18e762ae463d81b3a1d206cc89b4053893a0deca3f86a31eda1da439d805314120ffc258851113c64c6c52044b195724c6c6454053a43e014a24ec01d13ed11ee696939702650ffe175889a87fb008c29d436781de24c20efc4e103bd0d8e2848ff4859b12fc3b242cb80ae21b2162c1050d1d0ace145892e844300747dc41df89da49f20acc5b70f11038623080e0822343fc89b40d3801e408c088800f02b2034a0dbd02f094a1f8a069d2f7113608f47b8825101a60aca04fc7950961003e04f83d107fa003a0a8c3cf07ae40bc35388010fba450a04fc00f02b218dc044865f1bce056404f850d17be0d8493a409f803a003c04f86370222056427888010c6e022445583630fba129431f87671e2a1dbc33987690e961b7c883831b05e60c0c84080f9099e1a3c186842d18ae4bbc2d0815107fd027e31b8159001e022432f8de70c6e) (ReplayFast.packedGroup 6 0x3c033805b09761d543be8313076a172c13783e706ea354c7448ec91c0e3b547598ebf0066030403d82a308a606ac1f4405b82e608f4278862d0c86191c2478239046a280404e83b5210219fc7ca837500d6195c04f85eb26260f9c0ed8d531d423acc02d8dd480d7191c50080d724b9019e247800f00ce12ec0384067891e01ac1da806680d7123c03587a500b902d63dd877c813b123c29680511b9e44ec3d184470f2e0afa02ec1d7091e14b4028805d0f46353c6e881431c8d021e123824506f901ae0eb852d1c921e8c6a78dd10286262202ec52d03ae1d7c7e489471ac22d044d389391c15000611e84f10c5a08e411a800f091e190c3238001048e091401e806b00a63cdc08984bb032e01cc70780a72626101402e406b89e218b40358d9312f200fc353833b201e01ca035c4f10c5a123c0359081097a14b430794730f761e8c76b406b89e218b40218f9507b201cc3ca876d262623f419594b301e60d0a000c23d09e218b43218647091e08e411a806b010e176412a8f2b05e21a640539313080a0002043c62d0c86191c384859880d7123c0358d9324d201c63aa8d9680d708f4247806b21021d543be406b891e4d94033c67f1b2d014e34993fa80a314b424784cb134e3b42023c4690ba5003e00980470f3a10241bd831f07a21a0434580710b96012c028800f1cde3b6c7438ffd0d7e3e9c36c867b00a6092474f82d308523b4a029c2531aa244d480e8da0809707941564047802608d411e804b048a1e74036800f229a0f4444c83a70016218402380e71be5012e009804b0f3a51f4204823d046a155c1bd83d102aa01c4028800f1aa23a1c75e824300663a7c05f806b0cfa1a0c33486db07920b3c1d086031b4101468a6847b0b9608ac3a78b5b1d11012e009879d047a08d41e880510096003a028c3d1210208f48a6805105d6011a028c23504aa012e10d800a80271e74009806d00a24d0411e86a70b42012a028c79d0026012c02882e105d6091c02981dd066d014e707814d12f2401486040518f3a004c8a6806f0096014c28d835906de02cc126805106a2019c32e9063293e4dec802903520a216b423a8609190a3b5c28e8f1715a1019e3ce801300de012c028810500a6093428d801b0aea0dbc059837b00ce09c410288d107de10a478085cb058a11b421a8f591cde3b5c74f8e051c4e3b4c15082ca80cf0144029879d00264534043824d03ee012c28d836f06b203e434790510c26019c30481a1031603bc05a40678a5a321431d80f71dad0146029879d0026453412681f70096424c304852d14ae014476b40538f3a004c037804b00da08d411c8245074e014c19583331ff202cc0338351020a109c015809d08520ee47b180e5017615f40168099073d0396831937b013211d402e40bb82e603e48a6837b0b9611dc29690050176039411580ef1d0e3a7c80986c481cb3a847448da31cc20a643a9406780de02cc8a68f3921260e7c3048067069e47d2033c66f1f3201540d64053848a08d4a288395029a014c213857d030a063c21484210c1207ac296810680a73e841ca404b80da412411a8087187d004e3ce80130c6208f43fb84e505c209442f68224802703c400982eb05c2021c033804b071a05b42d58f1e80970ba417083371c1e053418980e500960d44089934a8097453452b81190096014a033c2e905c2019c1a881e307161f12033c2e106f604cc1c3838b04a21e9c033860902d60094386413385c20cdc09984bd004a279c12840f181e2004c121823505d60b843ce81eb035e07240eec5ab2949072608984bb020a00ac16d82e90fb2006c1f79417058a20ec21541af85d20b848a6928d0fb2424c8d18053035b14b40ee8277063103c6009824305d20b848a681ad070e0e2c0f180f0835b004c17081eb04860bac3ce914d081206b43ec81c9089e06ba0f1c195033650449b441af858206ba0e4c60902d2178a0d7c52d190a3ac46a88ed71d0e397c6e981af088e01ec1518039278642120d6c0130486453407840138026094a077cfc70c761da436f873b0c12057c1ac879906223d3c077924481ef46d45a040878c0e18d2028c2e724561ad2009c0131ff20ccc19582350f3a0dec028839f01ee06b40b9835102260414015809d09760ee412a842b0bb202447d288fd0316021c26881c883ab4d6c89941ad81ee05b68498609052903de009879d00a20e7c3b28ff906660cac1ac914d01ee0d440ca9411287212f412a841b03c63104296800081ef34c41bd8067228614f412a81f7092e06b2033c16d09590146009823506b2453402890350c12019c351850d008f172c29681dd008d019e2ec825480a3004c1c48333065608d43ce806701ee01441d3800b0c220f2c2aa40f7846a095461b859680cf3ce40ea931701b2095421584b5079602b2009c2530f3a099c1a7823928a20e540098067031e0cfc14940679e72364c3bb84071fcd004e13383950026512412a8213097a0f2c20d88d10d4e03dc8b48279188214b40334279a896019e7588e9f1aa23b1c76b8da11c0a374c14e845d035e019a133c013289208d4386825481e3015492940139c1e0e5409980f104ce004c0a6823504aa08941a7829503320a041a1405d9d3e397c6d0827900b91f1619b82510f4f3cf409947a5a6ca1d523ced14d09e11e667e78b2c8efb))) (q (q (ReplayFast.packedGroup 6 0x2d4c4128b2724ee0f0484080f901d63fa47f185c30b8a0b1c0da83e9028d09de2d28276858b0d341628b490897023c4fb434d969e0b145a4844f16590b1659682c516a60d345a7882725420b043958242858b2d4c1a68b4f14fa2c045968e9b06d20b121a6d16f165a2d4c31b8b2713ee0f4404492ca82f718dc5a8834d16a63db43b4873b08a205ea1a6cb27165a15042ab8b51104e2d4c30a9199069a07dc1e180551632122426e801282f72d4459b8619164e2cb45a7844b02f5114659384dd16324dd4596444f964e111c225c5b116a5111e2a084c31632111c5a8817b0c32137459b417b8a8218ec0bd834c888f150421dc4c3266d10d69f59080885704fc6a8440789be0002013c121004d0e1e2db90c2868b1894661406780ce2a6219fc4eb09d2268c275833f068a517c1c343c983ee015219fc4eb079222640fb9235003a16fc7bf80f9067d0f2627583c917a20e1a1e4c38709d60f2400e83ef811e16fc287869b13390f2631f87690e7601540fb8f4f07910e1e275834513860e1c4de87ab0b4a1e3c8fd438789d613744d486190c721da439d89c1068a270c7a781f707de0e1c4df43ef89d610aa1a2c4eb080e271c2758407138213744d48f130ece3c543b4874b26da0d1495585b1136a11e428b88fd085a45ec9b1859b137e26f429e83d123de0fbc89294128857007434d85be880f101c27589a4880f13ac30a850f0c721d9c78a8407054e267a203c4dd09d626521f7c4eb12e226f406981f7003a3f6c2df43c98a1e267a1ddc60b0e650ee60028b2c87434f842b5438d965a16ec5af438b8c3a188c66a4389a5ea42242128254870f023c02a437d9c1e50bc266406780ce2ef21aed47516590d368638b2c868b16c48b8433f8c16159c25e433d8c2e0d742bd433b8052005c11243298a8e16ec0aa432586ca44ba0efc4eb03bd055612e82f902a90c6634e83288627196412c42db803a046201bd431006e112c2c642d3808a063c3c380051e810b2e279911c81d303a446b42c584ba0afe2d88345268e1be42fc8785212109ee13d90f50da10ab62d8890125550aae2e58eda8547421429c902085430bdc1b0861d0b76151c86993470efe1bcc3b094b50936511a14ec77f03620b5a14dd28b0e5d087608a821c85030b0412b825084f33f3c48d81f70de60a3c37f8f7a84ef1e3c04442678dd643aa09ac4670165009e09d840904ce001c9b2840308ca009c09a87e084cf04ec09b8e1284a3169c3a442478b762cb2121cb0f169e0b2453e423f9662143c5a842198c2e20bc7c34211802a442a103c4f30a59081601586a726cd078e8a08da081f7408c389875d05c2085407d821083bb07dc71c41c98c420c949ce8f66835f0bd41b29320835b071c0d081ab89be041a0d0c2ab1cf905b68668c5c82bb03cc7ed415586d24d1a0a6c21501a504ce831815b0b99041e610850f186903ce0fb80d281e32be40fe8a8881df004410340ed98d20d845ec40e58b4a3e44072843a81d73c5c1a98361155e2c32072c0e501d617c42d28f91206503ae2d28f9101de13f407880eb048610dc2378c4881d703942d280eb0c8e41947f7846f0ba903ae07882090b4a3e4407880ef086e029c8f7864b0cba422c921824309fe13f4072808500564f2c0ec80eb01da42041e880f3066e00ba07bc51f225903ce124815d1a6219fc4c840f181ca415c0699111241e0eec92940ef8b4a03c4077856a81e316947c8860b25fe140a077c5a51f22021421b846d0a0612cc95b40e58b4a47c485e9294817710fc22883a50e4902d614d916a811f01c4318808e813b013c10c408f80e218dc11e808f0b1e027405a80bb097a044c3f1823d268237aa05dc5ad003a01c42ab84a509462604275801324ea4e0c5ef40b5813a01c411e808f0b1e12d4038823d011e504c2398071011e08f4a0983ab111241c43f1409d80e208f4047858f282608fc00e855710120ffc1ba80b5013a106c9d840b58c1e0ce204ed02f0afe12f417980f90c7e1da4895881e811f007403885570c16023c5ae880907fe027425e80f9220a207a04ec557276213ac04084bb12cd023e30588bd097a0efc29e9162810f22f425e4071829200ba035cd4b1a9e13ec69e406783fa0074582405d85fe076a02dd3990ec501469cc91c68037029435d40099b8e350409f8de8800f101420180a72865000600084f10c5a4874003858b0012168430690a124ca4a7c1fc9128801318b42728641097a34dc38c8f950af1001e00084f1001e001c00d8051007e0022028c03d09e218b402986428037001c278862d0002003c00d8979007e364c6f8401b89e2190425e8043001301cc807866a800f003c00084f100ba18b4272921d063e006c02884bb00e2044c082802b18360d3402d8313086a0cdc24785cb06ea14c480787bb05aa399c1f381db000e062c7388d531d92381c04780091b45016e24780b480a318b42728641097a01441ab8a01066e15d419e93c51f6e3ddc7f58cdf11fa202c12540518e3201aa00dc00f000213c4320805d243a075c033805b097614b424780510f761e8c00d8d4280e318b427285d900d7092c7f5866a80cf18b41898337067a40e47bb850280b7003c00084f100b6017620280b106ea19aa02dd21d00b90006000921d09e1000600084f10c5a190c3228647010e08f42478239046a) (ReplayFast.packedGroup 6 0xe541958252818b04942b2404d89760bf4182804f00fe0c6c02682e500920c0c01583cb09c200f43ca80830c1a18cc06b93ab06ba14a4049837d02be02cc11c80c481db0ebc8d6838c818b0cdc698824b06b203142df40d781061a7466f8195052901360248303060a1e543068633009a013c049804906060c1403f802b09c20f2c34e80d71eb2137c1fe865f04720acc32540d7810612eca2d404f8d3a012404184bb03360c0c18287950c1a18cc026d3ab05290126041830506061a74026804f07a6012416c84df091e066c02a816b037e05d452340838106035c02480ec81af020c27084a3056e191492080ed00860f1408780d6856f0c0c041869d013a03b2092d0a127c62d34433410f802e0044182904b05c20adc3b540ed8106005c25184bd0226043c14a4083824a1384a048125066a169c181808309c213747dd9399060a03b41ba85d106863ac476d8ed707ce193485c9275013e1d521a1c303060a50d401540ed866a16a41818125010613849cc869309be13742d38fbb060a00ac1ba852f1f4603b481a820d0d5a0ecc3dd8d8f0a763ec476d40ed8606145c270830500561ae4269853b0cfe0f9c0764335824a0d0c790832d89c2075a092c343024a3c8427087c129661e34825412581060c0c182802b06860bf434e84a309c20cb4271816b02323ce409286b90d963e7a196c2e101060c0c27081d109ba1a741a183050056183431984a3072e0cd4195836f07fa02cc7ac83f7087212ec159819881071a74041832d0e261a74055832d21fa0fac26f802305fa128c26e83d9097a03e41c1c08500fe0b84295844303ee230445885fb10390d0e322869d09c20e0c1c883430f8252cc3bd43438c8a0e0c1c7839109c21a7426e81d108760cdc7b1829322d20d0a21dc32f26c10e0e27086450d3a075c21d818f070510ee27081d70c8a1a747db91690707076c06b80a508750cb6a079476843300f41c18072824b0cb434a40ed866e19fc11390e51aba1ed407681250432317a225d4a5282d05be172865e826305bc09841599fba0562223c12f063510eea5982928807020c0408342859b4d4c1668cd4851702947f9419185160642088c11124250bbe05280a7091a0bbc9dc43fb959616ec56343ef824243921d6c403080a00a41d643e99e6e12f21eacb6f04e90f16822828c8783186456543a3803a315a1c5c4e504490d4e1a98a5486bb129484094a70a0d0d362878178843b503410e43299a0233fa01bc3e70b963bec7818ef308a640641d187150cd20f1401b803311bd0b7e841834d0e760b7c1ae8f4f03ee0ca480d85410ab60efc10e83ee86bb0d34841873b06a70f247a742dfa1061cec1a68f4f03ee15042ad83bf1eda1d9c03882df0c2a08a42df836b290a25321a6c32921060b7c31b834d0f26255413b908305be0fec1a6c14d17a10ca67b6876f0ece19cc78a82ad28bd0b7e2878511126e3db43b786730ece3c54156850f258240bc16f89a10c6e09dc4cd42dfa6fe431408a85be858f007426f84e900010b16464921906e5051e2a581468547071c0d04037881600da147c3570aa104b61ab812c842f185c1c541618812085a018c0310d41027e0b0809e8247189c091424381420b7a0d6d03106c2097469c851727d2057c9b5850482a33574734824309be13b4a0d92190c8a498c323914d0c5a0b140d6821520461a2c2b78455051e1df41eb81511f5106b613682a307aa2ac454e81ad129d0a8e626898d035a2f5a079c0f31fb9090e6b782c51b1e0b1c0a6824318a62f6c55a82c905450b1e0a682c7065222ac39a43299eda1dbc33987690e96363c1f381250bb614cc6258c4d28ea2ac2163cd8f113e2ad4631873504ba2bc462f42c5a43a02246cb424381a607dc9c841b586a2425a0d1c667015e0ae48fe417ba8c64a9c23486d482f305640bc8b4f0d4600ea0bccb2d02f22d445a985b103462d242a0843b164d05e60d18b4902f205ec0ac41a38076408c5a5817902b200ec389914d04ae2bc45a8417982b200ec0d18b49036a2d44811871302f22d2a0dac03b03462d240ac82e10e26085444341a382b205245a88b53164e15042d8843a82b32cb40138b4f16a616c40ac8b49088e2c9a013c1a3104e009c5a4827713ed009e0d18b51004e112c5a541a393ee47b401d4159804e2d2c811803a804f00ec0ac8573004e2d4497487730e0a1d9c78a8b53161e09c4410882506a63c5c7c285c30b8a4f4c0d18fe882b315cc0138b5125d21d9c78a81b4804f009c5a78b5309d22c6412187830ce605645934243804e2d3c0dacb53271e2c3a013d21d09d2137c58c8b3707c62c042b9802709da258a0a3c62925ba15b201dc147169e2cb401d8b51058a2c040da88c9161e090c3858b52858b00ec5a884e900762d4416284ed104e101a162c03b16a2209c0da82c500d22c02162cb53165a051c5a7803b16a206d446482430e162c3a0dacb4b028e2d3c59685af0555051e0a38b4b00760c4c5a84147965a00ec5a88a7d243a2c041948b5280770b145a5861714fa00ec5a7863b0ed21d2c1ae403b93ee00ec32e80eb1692169478f40eb82f6052201dca7d0c6e0b145a58617104e18ec3b4873b04ee2d2401d8b191a4e2c9a01dc8270c6e09dc5a48b4b245607e42ca803b0c2e18ec26e83bf09d616fc59b84090ee61c143b88675161e)) (q (ReplayFast.packedGroup 6 0x1a74270800900863edc01b80fb00121a7402184dd000a012431784a3099212f401b8f8e8093012401b80fb0086128c26e80090d3a066405e86b90092138426484bd011a097c247867f0ac901262518043097a002410684df006e0182021c4bb0d3a13742708009094613240218115020a137c01b804906e61d6c1fa825f009a124c32285a905c24ebc045862f01063dcc144830703da093a045c34711961354a468400809312ec34e84dd09c2002425184c90086045408284df006e012412f804d0c8a16a4247834705c20e6c0c793af11960f1426a948d11ad020e01b84a30c5e3dcc18385fd21b21daa026c4dd04be12ec004848f0d3a138425184c90086045408284df006e4ebc026860d0c0a1f741a388cb291a024c46b91e8809b00dc9d784bb09be13742b4834709ba097c25d8009091e1a7427084a30992010c08a8105006e232c26a948d0056235c0f691e8809312ec34e84dd09c2002425184c90086045407c84df006e00bc5b78ea71a8e0124208840d1d5a3aa40969010809343945ec8c6918a22dfc0d78b1e80873cdc03980c9032d002626f8009022a062c08281130102137401b84a3008618bc42880491ea20c1c0f390d921ce16a41a38f8f009a1eec17084cf00c300bc6424049808602040048113020a21443178115031600dc2518f51060e079c92a4043808600240c2818b0226138401b93df09ba09c42e58049009a01846118edb1c0a368474f8e491d7a1fcc7698057033e0a7c3434061809a010c004818509c200dc9ef84dd01060182026c0430099020e024875480c3172c0fa90e4809312ec004404385ca00242d3818b0d3a0a5c02482930d4600dc790865903ee42a40898105010200ac08a815f005e095c2fe82b916de4cf40768eb28013018435184a3097a00241e7801709ba018400284e1006e022c04184dd00121a7427084a3097a005c04683ab079e01841df84df006e4f7c0b980430132061c170828d1e1247a204cc48f1f920dec3af8d310996398c6af8e1700721792046cf2d00e603240cd4083894612f400483ab079e005c26e8061000a0efc26f84e1006e023404190cf271a50aa046c4e10117022c7c74083891e19fc021cd5d1b1e028c634816d037e0b0c1d7400989ba018425184bd09be138401b82e100860f640448215091e16a49ef869d0632034c10c8187037e268c29380088087018417084a3097a0254920804307890186270803727be137434e8061006e00bc26f8b6f0106137c26e8de70112197a041c03706e6128c25e817309ba09c41ec80bd008636543da808c80c3137c01784e1094612f49ef8017079e0eac030819b273250243b190b906ee0f541a34061830e00f469889a2809f04c40a58882809b137424740499fe20a5a01bc4dd09c200dc02780490c66128c026808300c202b408b902b097a097c0624061809a138401b81f7009e137c02486330946441c79980ad022e14f48fc83b7097a018404c8f3727321d8c22188cb185e45b46ae4061810600dc02784a30c6601242708f33009a045c88391f9015a0edc675869d097e018401e92fd032e0df47ac40c582c21592041c04d09c200dc02780490c66128c8838117003a51ec25e40619c9235447638ecf01063af2026c0370426128c02490b70c6600dc79984e1009e137c34e83d9097a03e402688d71e6a028424882db281a0e0c964404d8946012485b80e7020a018201bc4e109ba128c01b84bd018a013206bcf0128cd031611e8d36817b264c25e406186da0a52026c037009e012431984a30a2a441a01bc04f009218cc25184bf009a169c8838061017a07b4062855523f21db42478161006e0f9c2e58eff1de610fc78140c5847a02f602685a7009202f40308485207645cc8839111049e0b542e880ab0a5222f414a40bd809e0124883801d28f6044c69f4061894618cc024804f220e0184049d02b03da160c2aa40618092441c26b8574809b0124883804d0aea0124026910709be0182041c0bd0f8d018634e864b1ec6020ca33404d8976024c319869d0946013403040938d3a137c02486330946044c26b84d3012603148838f2101ae439c86c84c5052e0ad48d3865e81af1a7410c82d3097e3b1c0b08ebd1aa23b3c1d48e48818b012431986968127044c097804f009218cc25191430956140473391f9222a4364873404fa3ce0124883854f0b521a742518215009e0f5c25e804508a9013e02491070a9a1a742d48215034e0f3409784e10432137c8a7804f0107112c0b7404f8b5208545b5404d802a087a024c4df09ba13840268083060a0c0c34e804f21b6044c015810f02ea0124052823900e6094a024c083009e01340898303060a1a7486d802b021e05d402494b301ae024c0cb82931eb2169c26781610189035e041804f009a044c18183050d3a436c015810f02ea0124306863300e60ff406b82890fee094c195832f072a197c06e83f70871035e18183050d3a436c01583fd01ad05d634e828505aa0b8c0cb83fd217d043e026804f02260c0c18280830d3a436c0158633094605d40ca82e105aa0b8c1fe810e832b095401e866d00e505d62d382e5024b08645b5410f809e020c087803d0cbe3c841438254821f1a7406bccdf032d013e17e8049033a0a52026d1750093020c18283030092013c03f802b0796138401e804d05c2) (ReplayFast.packedGroup 6 0x18403780ad0106026403c807d00ee01ec6cd8e311d023f2c75583610171020e03c808d0a2e02cc04d8083106e3f5c7f294ac8107007404d80b3011a145c03c807b0116020c408408b8132023428b80b30136022c1b9809309fa01e403b807b275a0d848d6861d0c4235dc0fb81fd11660a0c3cf884a811701e403d808a813702cc0468517013201e400e80ad017a1fbc04d8844815b02b443740bd813202f490e80ca817b02cc04c80c50efe48741b08e7d0179031603c807b0de641fa059c0990126023427e887f101e02cc06286ff0de6460c41a81e506aa4092062c90f00ee01ec90e8925059209f41c286cf0f723f348c09183106902ce43f837310b20d6c03c8e2a8127023427e8e26811b024c03d808d1d09026e03c807b100e1fd440781c7275a1e4430f84e70ffd024e04c8093100e143c3fd40938136024c459809900f201dc03d83490dee1b4c39f80b3019623fc827827f25e623e2059c09b00f201ec1a486f30dfe02ca05ec07900f60d2437986ff0dee1b4c03b827d27a60dfc0e388d909ce0312059c5350a1e0e04431409b811a026c04c84df0166032405e80b9831a062c05c40c98a3e1934064409389be15cc046809b013201dc03d846b0126032406c88e101ba363426383e31ada22742778e0e81bb21fc03d818d0316061c05c80dd0dde14d471f40dd80f638f474581c707c61ee4277889c81b301e403d851f0c3a457c43440b980f201dc03d887f101e0d6c05c88588127023404d809900f201dc03d80bd031a062c04980d90c9a03a443f880f01733de441a9183235a1bdc0fe86d3122e09f495280b881b301ec7464093811a026c05e818b0132403c2c280f50979023604d809900ee07ac78e8fcb011a05a427f90030c5618b4314813908d622cc06c809301ba03a46c385771b4903a6326887f06b6216206ecda91b6235c4263830081b3026413580a5031a062c0c38585034903163c8879b05921eca04dc099013609ac13680b100520312065c07900ee01ec06c409b80f201ec71280cb01350366437890f100e240c83f905504f9026e03d80791c52026c48788ff0c9a16c42dd8e21120622cc32c82c4813701e403d8fbd0132026c2998e22819701e403d8e25013211bc2d68fbd00f201ec04d8e23019214dc70c80cb1f5a005c21b40c980f201f403d886f121e23fc83f88810b3d031609384a5087902f603b807b1b1502e643c8361124902ce434836111c102668f68098815b143c43140a38df21aa204cc0a300f201f403d886f11fe240c04c890e8147143c03c807d00f6218c45c88c5116a026683387510df241fa049cd891b6615dc6d6408da3be3d62045c7f1010718849d6406f80c20074037808302f2243c4238e9b2306137c27683690dea233413387a8810701bc8be82f70a1e137c27688c50f42228c42b883e80eb2204833406f89da137c03a800e80db144428787cc80c3242428788be809f0ef45f84041803a0754027814925223db43b787670ce63c5402087d701d601842ca83bf24ee193c2528c5703be00d42df4061809e052402092910fae03ac7b687671e2a1dbc339850f1656023c62b82ad1659013e00e804f25224bba027c01d252252140bc4041a522127201ac13b0d4600d4027806d008200840089389044a0ffa020c13b006a013c03686a300c201041ff406da27a10948b74041808208f4318833b044a0e2c3538553244613643084061806a013c175865d027601842f785f128a242649a1841f267d018601a82eb009e19742e385c9213217dc06a80b2809f00d4175865d04aa094c3fb823b2712426483b85f70b0e16043d8813b1ff2225c8318d3106a2364c25b80e8806b1a8c175803504aa17341298235009e00449d98def0449013e175803504a617349bc806106620ccc09d804f04aa1a8c32e800f00da37bc2f785f106760e7c06c8135205246ca036c0350b9a04ec00782eb04a64de40308331066617543bc8473236501861759227072a100c5a287af2235013e32e82ef0b9a4de435182eb009e41dc9d9811a809f094c11a937904aa169411289e7002202cc9bd912123ed00d6175865d027600d4036804f049a108421485f70be2514415e877927663fe41bc800f0c6608d419583bb09b5013e1bd82eb009e1a8c0258035200a020c09d824500da1a8c175865d00c217dc89e85f128a20cec112877903d24ecc037806d0fd20fd4239878b001d0186030806f083e122c57493d7227e489a030c2eb20c60e545a2911b09164f5a01ac2eb027600d486780a5014e03549dc4035827600f4351804b009e0bac32e837b07123a7c6d08e870a3a0b3c36b86891cbe018457080350d822a0c55980ff0786374c25d8ebc81070ebc74f8da11d0e147414c82cf15ca1b6436b82610d7e1a241178e6f048a018672f86c102e60152027c2eb027648744648f6f0d4618ac2e6804f026e01847c0813b007a012c041851d1589020e083813b026e00f4003804b01062b2c1fd836901163b249e08ea881171ff42eb83e11d3e36847438e05023a02e2041c03d0a39018601e80070096020c030851d1519020e01e851d1525018601e804b0a3a2354544404f919248742e6938905d6197417784290bee48bca2883f50fd1012e0f5804a809b14443de40499e7605e2021c04300120cb2021ce49001200dc270804e8013)))) (q (q (q (ReplayFast.packedGroup 6 0x3946c781410cee1e1447b4141818a05040a7815b21ca06ac17a831f202a43aa0adc4ed0189053e06281170cb6192c1a88d968283031400e81171612196c3258351038504ce1dc8bd6822f007458a81331cca192408b8d5d0c8a453c0a7850f1562050432481171aba03149528d8f059205443858a2e829f05043248645022e35748a780c5254a363c6158aad05921c2c0a841418c92031408b8d5d254a363c322914f156a318c1648f6902a2045e0a08117156a053c5c092130dba3f340998bdb22ce318a0a7c645029d045e0998117179e045c0a08aad03fa07bc615406d86c201b49c7414fa432031208bc1410266031408b8d8f243a143c27690e509be041c5588bd316ee07f46c04117829e143c0a08ab10592045a0a7c50f02662f4a0a0ca2f2836053c0a08c250c9203149d28d8f09be041c15384ed0f0a439438294bc8283053c2ab850f1122192406293a51b1e0c2426f810709da43940a0800116ed05060908140829f04cc7324141a60a4e7483941338c9205040998d8f018a23247d885cb109218ac73484ed020e05048728137236d04ce00280c5119200d409990e4818f031c22d4141a29a031209cc09302f104d6847812f8a82496a062c0c51aba35bc31f87690dbe03cc096c01d162903166b78071003a28bc6cb8b15018a363c047869b00c503166b7863f0ed21cec84783bf0a82007458a876f0ce61d9c2ab8041018a00dc0b38106818b03145588561155904767f181b102370d840a7411783fa310a087d147197503ee31f87690dbe0f247ee40e581ca19642d284df01d64c4c048845e81cb137c27480fb0b4a043c17580e4821f03ec175921d056213b408b85a50cb24874189831d021e498c07d82dd04820bb417581a302a601cc08d85e7023a04dc6e481270d1a0b9a093cd5b1c220504728411ba43a03ec18982ed0b4a19640a98073063a190c3029159097604dc698811b21c9045e07d82eb05da0c4c2768116823b3b8c76f855f05cd045e32c85a52732124474e410f8b4a498c07d82dd243a0c4c120810f022e4f742b841178b4a196407d810f06260bac321860522b2045c277842327323a7208bc0fb05d6169432c810f0c86181c17681170a0607640c4908a822f03ec12485a524c60b7490e831304820bac0d18373022d043e08780fb05d648741b9411783a6045a08dcd611a62269a08bc3db022e09d42f38eeb0abe0b9c77441178f463ba2087c0fb0cb2190c30290570492456490e82eb09da12ec7588dc9026e34c207dc4e90b4a196412c93e481cb096c32c88fd01ca3fac2f940ed8dbe3f744fb40eb815614c2074cfdd02f102d630e85b70a7e1cb439890a3016a15ea056c5b70a7e0c7c31f833d239a0e1c9158f170ede02d439886730d7e43549518453018e02b2068c60f05e60c3a013c63f0ed21b7c06981f7004e0c2c17990b5094e12a445592b6804f000c00e802718ae034431f876f0ce603ac07680f5161203a458540f585924a8459640ed8a8a2c4a075d023003a009c62b863f0ede19cc53c8a7701d3528c3c440dd950a29e4a208a7681b33c349788b12804f034400e854b0b4a009c12d83a1036e2cd42968ed681a30074068874718ad03462eb80cb8a961cd4011839281930a9c2b08b22818b35740208ab4818333f40208adc817b0da4590404d809a3d1a018c04d006102ee02686b2817301341164059809a0162059c04d244902b60268f6081470134332400d809a0032019cca704ba2af2001c54b23fe18c42a58f710b124f141f8800323de3b3c0198ed30836152c2b492f91d7a191495b843f04b22302019c4090a96155c20f84191aa24be479f8ebd1f5e078a001c0a30b5a48841f983f10b1210747378ed30812155c18f841b08423af46a884370066030476780bb074a10fc31f83c70ede1c3c38886731f3a1a1400185dc8147152c06984090aae18c476d858f1e9209141f983f1083a3544769845708363cfc75e81eb086e00cc80984331d9d026e3b4863e813300dc2784093a5ae4e02046c0a3202d022e12c86450f3d020e5508951159901f60fe9101242101ee00e927680f3123c7004077990e3382030c01d00c101d632d909f00ea01dc1708079110e0a3203cc15b01a213a48674077a29a196c03a815b20960b847d081910576093203ad14d1192196c1a782e127aa1a44119825280df18848c6406d853a4d42026c04d0c7e00743b486f3230645f2030c03700250136037804d011601b2026c04d00ea01b42888806809b0184276806d00f6013428887a8809b0074041804d00da06f4030807900ee03fc0c186b11e9a43ec2888903243a211a03dc06d00ee01ec13e86d30e0614447b587a880db020c036407580ea01f428988c480fb01d404187ec80db01b43ea407580ea023403e851111fd01f603a808d00de01f4288807900f641fc437407d80ea023403e807b0dee1cfc82785a311660264049809a813346ec04c409b8106013602681788127024c04cc51111f1024e03c807b0b521e7c0fb91ac811b020c03c807d00f61f7c3f280930b4e1bdc39f904f0b461f6c459879f237607dc8d687bc80eb020c03e807b011a14443ef80750125023603e807b11fe419c3a886f9011a144c049c08300de01e403d907f0f850236046806f10c5023603e807b20ce1d4437c807920fd022e28988628107) (ReplayFast.packedGroup 6 0x5240f0935880bf3db46e1400d80be00345ef405f80f6137c02f80c5027604bc09b8083000a013403b8ba11962048403c847f006a337203cc0c5025e001401a807880ef01dc29680c5010604bc002804d08fa038c078851f006a123c76840f1825e01ec65980e50259038e041812f009a11f403b80c500f600141e180e3119200d465e948f196d038e041812f009a01ec03b852d00be147c30d80e311922e92071c05f018a04ec09b9108818b01ec276813281731eec026408380f6137c276805f170a31ec4cb8c6b292a01da02fc07b229a00340a78bef00f618b47b78bff00be2ff4097804d17f2126403b405f801a21ac03d805f00d22fea02fc07b0aae007402f80e280c70f3c1eb86a680bf13b4041400d803a49dc00684ed00f5003605c800d00be04cc03181c700ee01ec17a862106ca02cc7af883d03ee089c26f8cb309d2051a05cc00d02464d34031400d8266018c0e3800d00ee07f405992bf0aae0c24071807b06f6020e90c84e927e2101a02fc00d0266017c03181c700ee07f4352405f8266018c0e3807700f6017c17a83651bc220f437e84df1e2a32f48cf80c480bf04cc0918063038e003403b807b01e22e942db805e80c7018c0918ba100ee0034031807b19ae039466e82c90e16336a031c00d03fa01dc0318cdd0592310a031c00d026601dc0fe830900f6038c0b980e905ee1b7478a86e71f9a48740318ba0801b020c071800906f6038c04183572592050403d82c7001902ce17a83650dc1003600692a9001a04cc0e380770a3e35f49a6400d828201dc099837b00f6335c65888e502a22e841d882f5024243ac27486c908b21ba437686770dd601340fd82010a46149436f871d0f0a1c047ab91d707020dfc07e80b928d6050c059800d07ba10520a8c07b06f6038c041835725920504163408380ee0dec5668083029e0684560414f89be01ea0a0c1330aae048c03b807b02822a3c56682f506ca20f40a741418266155c091807b01ca01dc071815105ea0d9400484e9026e01342478141107a4aa20a0c0e3001205046589453024238020a8c123055d053e26f8ac08267265c28789b4824701ec0998123243a3392091c133024601ec0728c83028301ec66e8acd0346335a099c12f009a514c2eb8409025b123c7694123824604b4026812f89d201ea096c12d06b2514c992412d922601da091c12319ca23b403b807b00d233a41b082f719de151c2ef4123a43a01ea08dc1f70501045e4558276820f3db43b987050ece3c543b486f3296a473c7f1915d1fd24e0c0d482a50186118436340b786c202dc8e7407b80f649cc00e810702f200740d9410780f6321431f87690e761d9c03b8615190204bc0f940e190f6018203dcc8500ee034c0fb939100f5018e3108369295a018c7eb865101c20c9a081c47f009903c65d180e51751038e9268e54818b32cc0728cb6817b00745ab40b78c2a3c5c7ec93910ce216e401c82730d6d02d667a804115a902be05785bb0b5e3482057c7071a35018e30f83691ea90136096804d016a02bc062806317aa137c2768893001f007400740b580c602d405780c5229a13b442f82c6816b02d40574063815e0c7c062806303ee05442ab80b709da08f469f8011058d018e0268fdd0dbe1bfc03180af018a02f427680b521ca3d9443b82c6817b02bc0268c4b022e02f46ae8df70a960f5c1e78c25036e0c8205ec891015e03142ab84ed058d02d62ab801d063e03140348151102d02be06280b711923994a0d80c51cd202bc05e8a31003a05e48e280b4817b031426f8e69015e00740bc82f5017a05cc44680b7022e041c05d86df01c648449058d5c81770d9437486ff0efe3d14875812306fe46148eb82a90186148c05d40e39cd202bc00e8179017a06c436f86f324262ac41ab811a817b02bc7348365016e03141c086ff0e021b7c375801d02f20bd490890731e8a07dc11380bd09be051c6ae40bd818a484c558800909da0fbc08340af9cd2056c87281c71afa147c0578106816f018c026d41b009a04b2057c4df0189013602680c5015e02dc0728d5d09da43940d5853f06d20bd430e91470de20484374867708b21b7c37994870f0a149490890fb202e128486981fb054a16ec1ce40b7815e0da46c788f70f021bac06284df020e451c05ac4ed21c902be02680b51b1e02dc062861d243a13b435180af21ca2d8480a85ad26a2434c08181b10efe281c1ab82d6816f02dc06240b5809a02f405a8a9d13c2045c0da80c4816b0d8405a8150817b045c05e8f211b2d02f66cb80c50cb6191c732806d8b6e187403640b58a7e16dc8698775264634ac3bf87810f06030c05a85390e761cf4361913921aa1bec2248486809b02f4026815105ee0fb205ec01d017a363c2db861d018a038c26f810701e24c240bc40f18efe1d2ca3a813281c70b2460040bd809a031400e921d15f20bdc062921d003a13b4872803516c209c40728d5d01e22be418586dd1e2a137c0838e7d16ed01360a781411aba14fc00e861d018a05846c785b72632204c05e84df21a6230c69582f900de041c3bf81ff03f21d84071849f0e7644e4224804c82c3007406284ed21ca00d498c8b08829f00740a08d5d0a7e01f412381411aba0d9430e91d7225e0d8c3bf82730de6387a0a0c61d018a03946c785b702820b241924141818a)) (q (ReplayFast.packedGroup 6 0x1dbc339837b0042033c53582ad14d9017e817800d21c240bc006801d0c7e1da436f835100f643e2012d3af00ee007431b805f01a60f440fb8209043613746fc863922b61da43b787670016045c36f86731e2a03e4188804918ae2cb40649132802700840098077029a13746fc80250c7a1d9c78a86e7115a01840419245295e2e22041c02116f101860108157021e2eb2012c01309d601da009c08303ee015404181f70026053427581cf00c2042c7918025201a42047ac40838026053431f87690dbe00dc170801d004203a47ee8b39017a49ac1ac887b13f9004e0a68037003a008400981f7010620b49c88918810700dc007401385c20074295801280e327444de82df1395010e31f87690dbe1dcc38287671e2a1bcc0144041a81e09da016c0210a1e4914a428be28053030c7ee4021804200a425280e2805301042ab801d00520154004804300e200b400984eb03be4034030402d8c7e1da439d8041005201541ab8021010602540898d7f033612f402681b11e5a421c9ba8d270a1e17e46038cff23b618c438b82c10059020e31f87690dbe00740108083097a03e42878048810700a402a863f0ed21cec0108557077e423c2ca855b0a7a020c275810b07b21ae428791ff19fd020e1df80410c6e02641e5863f0ed21cec010855b0a7a1654847850f190206dc67f4043804240bc0714029804207dc00e863f0ed21cec2b183bf097a03e42c8834c804301042ab8043029218fc3b4873b0dbe020c3eb8021005201840fb85631e9e327427a83bf116e18c4068808680c30b842958061039e21ec06b909e8053008404180430c7e1da439d8041094e129425482e1005214ac14783a6805307dc4688f4f116d00860218149010601042ab808f0c0e12940148025004200540308205039e05c4791408f8042010c02080830292155c03084eb201a077a041c05503ee3f8400e805503ee3562021c0410086052c02a863f03ee1da47f0873b0aba3d3c29e8c9d09ea0d4c45b863105fa366410588dc808701c40208357011e18fc3b4873b0dbe010c30782fd0106423c1df84bd01f23cec58592871665010e056863f0ece3c543b4874b0082155c31b8043011e028c2d891a926c6145c21688fd09ee0032051c0a317cd02b6056804106ae007404140ad8c7e1da439d8f4f03ee37fc599863f0ed21cec84783bf0a8218fc3b487670aae18dc02080430452186463c409ba1020032043c0870c21023e0568041018e002404d808f04be2fb45ee8be51eda1d9c78a8be10a3e1cbc5f3409b8082031c00480ad0aae22ec5f48cad0292026c1ac82e101c1031e06380fb0745031e02a81f70c7e1da439d8f4f008202b43518be6815b02b406380fb195a023c34d8ca2818f02b400e8b32815b0dec7b687671e2a1da439d85570c6e010402180a30a82423c7a783bf03ee015410e8615290a08a40bc40a398e639f4646409b98ea49ac64740838c7e1da437986df165a2f9c08e8ca88083020c04d80410146007401a895715ae12244f540a3803a010431f876926fe2cb2020c0830136052431f87690e761d9c2a0908f1e9e0efc0fb836b01460ffc0208a8515d6185c11440a38136052431f87690e763d3c0fb836b010600d4020805509120b7c4a94083814618fc3b4873b0ece00740418c5715e6185409a80a315da020e05180ad01062bba056c0a30c7e1dbc33980c70bb602b43b486df0e761d9c2a0908f0b620efc79d80f9045245d41e040c78146031c041c0ad0136052431f87690dbe3f7410080a31e761bcc39d8767063e155c30a81070266037c04141338c2a18fc3b4874b0ece15042d891a907ca4d8c28b84f7093610b4086c5010019037e11e8e6f021a414c80b805981be0162063cadd09022afa056c09b029200740518a85015a2a0411e8e6f165a052431f876f0ce61da43a5831f06f64bc499580c72541028e04d81490c7e1da43a586f30e764dfc0998139003a2cb427a908f0b6216cc2d781ff03f220c45ac823d1cde1c8c6ce825d0d7a11141d28721014610c417d8165069504e631f876926fe0e8a099c01d0c7e1da49bf874b0dca2cb204dc041013504bea5a915d02be145c27c81159cce003204dc09b27f9041e2a1829107c9030e0b983611fc63f648e7891b22ba3fa406180df1ca61abc36686db21664a1c168409b8c7e1d9c78a87690dbe026c00e811520c218541b09485212205e4402810701d1045656c948515e5026e00e809b0266143c09c409b811e026c36f873b0082051c09783bf001a420407c811502823cec0a14147a11e4a4a0a1c041150a521401d414180824ff209cc14b00aa07dc31f87690dbe1cec2ab855d214617fc1858b2b0c6230dc4fc4133803a18fc3b486df079203a2097c5092531041e0fd810682470834840405780ae214c49389052926236a07ed06b1e76057c36e86790a0503c61568c9a81c7142c00640c59d763adc27d8e2c80f703e403d408395ca2bb456f80ad15dd01ee284804880ef020c03b81f7003a456a03bc01d018a01dc59691330c7e1dbc339807b003a04e4978407780ee057403b8083005e0d440fb8f7f01f243e4a0082af10024ada062c07b003a020c0fb8c5726de3702041c0d300ed01ee01780770b4a41dc32e913d05d611a49df875b22a501e6920822080ef00bc02fc14924e6052402f8767248a) (ReplayFast.packedGroup 6 0x942e78264814701e405684dd0112030c2478e44807300e408280ac813b3ae46a6811d1d8500e603c84dd09c2007408c808901f200e2024c0b7014500e6012803709c2037c26e8079003a18cc2518039091e030c45580d70a1e025402f804920060c6c371825d1d1e1b4c226827c80f3007426f84dd006e038c04e80f909c2037c03c803901e6143c02f8ddb02f100e603d806100e2071c7f6803880f3138406f80e30c6600dc251814f09ba00d424780c31d7201e407980cd1cb5053e25d809c81eb02bc086409d829e137c25184bd077e027407180f502f1027626f814f094612f41df809d01c603d60fe82f701e9053e26f803701e1053601280c3091e3a4c77e842f0065052e0428106829301ec066830a80ff01fc04284430145050e0a18eca828f14fc041925900f5050e76884fb1c65050604480ac82730f44247413582363b4a05ac0b5005a1464017413380260432026c413009904c620b804c825f0f7c02641238816013208ec40d0099046e207804c822f1044026410f89060132085c3e300990036282800c820f141c006410181ca022201ac01d006902fe0728276806302fc018403b813a00ea07ec2f906d20afa07dc489006a037a07bd1bf004903d6401802481e70f0c02640f180be143c04140cd80f607f404140bb88fa0132057c4f3015d015e0b4800c8083002412f8041011a03a412f8009011a015c12f8009011a0d5c06c80c70017142c006800b0a1e012a005c31702e60bd4005850f0cc606c416b80ba811b0c5c01c807b00c201c403b808f0a3e3d6c07b811b0119010602080d8813b143c03d4041818e169c020802504be033430f835701da040405784a510020a841b080d101fa18c462380f92102048c04e815f10a2502c13c40ed80e203a62878094819b002404bc07700af143c04b404182f603341ab80408017002c02b40e38016058a070c00b068900ce005803281bf002c4d140dd80160b3206cc00b047d019e005806681af002c32a40d3801604c2068c00b075d032600581c0818f002c30040c3801606fa060c00b064502f6005822a816f002c47740b5801649e2057c00b190902b600592528147002c460409f8016242a04cc00b1739025e0058cc2812b002c605408f80162e42041c00b157901ee0058b3080ef002c63b407180162faa030c00b1921017e0058ada80b3002c554405580162bd2025c00b1769010e0058d2e8073002c657402f80163352016c00b1a2100a60058bc8804f002c564402580161982010c00b037e16d2005c00b00aa07dc31f8769003a03b200bc5030019004e252800c8017005c013802510021294005863f0ed21b7c009801d0c6e008400482e5196a49f4806809f0a6202c4137825103ee00b40744021804e009431f87690e961bcc009801d004200a45968a7f162206b405e40298042009c012863f0ee61c143b38f150ed21bcc36f910501f2048c0af802f0052347c97d8ae2805f004c0108c1125f62a9200bc00b004e005c01780210026007401c8c130086315a01cc63f0ede19cc0268013004200e45f19441182100e6943801d004202dc596402f8c7e1dbc339804d002600846908c9b15c61f9c60a4017804e009431f87690dbe004c00e802100720bcc00b908101f20c3462b8b2d16224a1c05e4017807218340128027001200bc00b80390c1a00940058077004e0024017823d0c620f641d58592802f002c03b8009002e0e4a01cc025004e002c03b8013001200bc400902f094a485c10190b71fd63f2c04a876a805f002c0268013003a00842e583b5005e02bc77d83e316722fcc66482a1199500be00980211a26303c24a8d18804f0094400902f0016007431b814d01a609dc0fb82090f6e10d4009863f0ede19cc026801d18ae2cb4013847f01b20372012c00b0c6e00bc0448024805f0034012814d0c7e1da436f850b01e6009e009801d18ae2c2c53c80f51665002e005802123ce004c31f87690de61b7c013801d06ae4914016811d02f1009e00980211f25002e009863f0ece3c543b486f30016008400e8027180600ec0979244804f004c0164025801a004c31f87671e2a1da43798021003a142c5f18b29025e326a005c8ab003a004c017863f0ede19cc3b486df09ba009c069821b041207dc1e8863704ee002c0ac80f90622143c62b8b2d25aa4bbc82d8a788027004c02f804b003a008401a848900e1004e010801300be009431f87671e2a1dbc33987690e96018411e8e6f0072143c64a802100be143c64b863f0042017c28787671e2a1dbc33980f0807318fc3b486f30dbe0c7c00e802101d200ec0248cf915a6030467b820f05ee00e497d93e90a920162030c02100c233e45698cf728ea02d2030c0210a1200340308d1f1a26193c68d4061804201845718d1928ea3482030c4a500420ab414d8d1480bf0094025805f0c7e1d9c78a876f0ce61da43a586df0026007431b80d304ee07dc39a80e9003a03cc62b8b2d25aa0ab4a3a8a848097004c31f87690096007437986df0042144401d804901e605f453492fb15a5012e03d800d00c20bac252801306f651fc04b89e30096147203dc37b28990186030863f0ece3c543b786730026007401d8c57165a14441568a0280c3004c31f87690de61b7c01080f305ee3cec53480610a2205f456981770695018631f87671e2a))) (q (q (ReplayFast.packedGroup 6 0x13a4072848e8017042c29081268007012400580290006197c007807f0015003e00e8003001e01c4007800301d1003e05680af002a002c009800f002e015c39488cf015e005c0af803b004e009407c8042804b026c0cd92c70049009e05780030016004c00780bf002e0054004818501360f4479684f1039a00940588370804b002495785310265005e0578013001201ca00ac1f7007603c401780c6801f02040a5400b815e02b400b800b005a440c020400b8016031c016800f001213ac06f801500be0a8c01340158016031c00780e3003a00541a681fd005d002e00180c7005a02b402484eb06ae012c06b80250b6200ac019800b0dde4752005c0c7004a16c4007836101be002c00180091dc640ec34c81db1c12393409e80311bad00ce1f8841b011100ae063800f06c2000c06f800901ba0dcc09b93511bf6071c0704015801e0d84071800900ee01ec0668fcf0066057c3c0802a801f000c076400b8006005c00a8309015a002402a800b00e20234030808f0106003a005c0c700aa025c056801706ae000c00a80090a1e002c04a4055815a005c00a830900820f6c0568017005a0cfc09d83570006503c004804b047a18c48ff91d5214222f43778340809700540568003002e0d5c07680d1018e01b406b4043a0d60d84063402d802e005418480ad0082003e00180ad002a038c0618025012e03b4025802d00861424007404b8186187c1b0855901ad00c645e91fe802f005417b80e300f2005a017c1ef004900ae30f86530a2e148408a401780060054071800900b2009c02a805f05ee0c2473e877f0dbe143c0a44015803a0362007c2f710860024009927d077e423c39c87410e861cec7e6871f0e0a1d5c0dd804d0262178409784f1027600c41af81b90701000e0578003009600740048013001e13ac06f8015004a00ec17b801701f212f41df83d101c6200c03381fd004e017ca4a80548043004c004818503a204540178106802b003c009806f01f212f41e583bf015a007406c842706a243e4010882301c60bdc6bf8025002a015c015880303ee0b8411b406f8096000c00e80d9004a005e17b800901ae031c18685b10dba01bc78a8098801f02b4007801680df004c004806f02be01ce08a92e7020d00be7ba8854802f000c8a2802e801f0084811804b015a031c06b80c30026002493e83bf01ee038a001c049002e000c0048645001e060405640038096005c00480210b56000c0654017815e012c00b80c30012021c0428072810f012c00b80c3001204cc075807389d6003a00bc0210c62012c00480af0026021c00b81331eea14c423a80251d32099200bc021015e01cc3188009010a005c275823d0256024497381148123004ca14816b097a529c8e440878026311c3188009091e0244937943902660454073808508c620ec84990350bea435c45e8395083a021c19594128113026c009863101120272039c04b004200247e080ca809702b400e80fa8067004c39b4021803a008407d80ac805302fc05640218066008401480bd01a200942a38009013e00b402f800f02aa012a019c02100520094004804901ae031c287800f006603f4047402f801213c2014c01d01b202f42e58021004a034400480730a2e02d408a8133010211ac0078547001202d428b8133085a166c39f87830e9a0454707821705ee1d14017923b06d200a404cc04b054e0262017c009005e03042608e1480e7031c05e80d1004a151c919877f0f021d2c375859d04ae1c4c071802101be00940688009012e012406b800f00e6463c0474021817a172c2758020812f002404b409d8026424c00a40899c36021a041c00900ee1c9c19f407f9bce02b2039c5af29061d5ca2284490f7d01ae25b818502860432022c11b22ca373201fc0c5022e01aa01cc06b02363b1471784fb1d8100de09a8d50802f00240074015820e4bfc00b400989be01cc27084df01be002400a8035062e5282004c01d0072137c00480e309ba128c24780c306ce1c3425e81e903ce03e403184df0072038c0a38f5101a1002601f84e109be007401c80090d4600dc07184dd002a011426f86a30072038c00a808f010601ec17a8079a64e0092022c0bb00f2012a004c01509be00e400e803701c6137418b83731cb201140048067019a01e607980bb02f2044402f404589be011201bced309be137400a84a30036123c03c803704864eec41d80f480f33b4c26e801b002a0ddc26f812880e70024056406381e63bc201cc4df09ba00e426f84dd028101160eb80d31c9100fe26f84dd0073030c096403789be02b200ac4df09c201e400a83d101be00e43198037006a01cc09c80c31d06032439a80bd0555005600a80df007200742518063006a12f408c85c1007201e426e803f008901ce53081f104d9018e01c84dd00f2040401f8f71008b02f4010403f8b96472c03f8734802b13740398063006e01e4022803f002a09b41eb848f0186027474191ef088600ca039c15300f100e601c8073022602b2039c03900c701e41eb9174807301e43198037094613742708039015a022425e89b900c64e6418d84af200646240a6805680c701e401c84dd015a0224061848f09c226e425184bd01be028c03184470a4d018e03c84a3097a018c04480c3091e18cc01b803d00e6064c05280a7063642d413480570596) (ReplayFast.packedGroup 6 0x47c016803d1a6d00a60168027000a01e400984bf0c8a010c302856d26ca000c2478ed30056132c25d8059006200fc014403780a64f52009c03b000a000c009806300e6152c03c86450ad2002401384bb25ba02547028dd3048a10aa009c0270082002465e8013006e142400e8005005a009c004800317362cf44d88097035d01060028003005500f612080a5021100de0028003003716dc1554013800a000c6608b950b6e0d94758808d1db500160228095003a00b402285bf0012004c00289ab12e601344de851f0081001601b801d005a01142df8027001200f400289bf135225c429f810b00fa006c4a94005804e00240028e490a6a3b5a002d0af08823b1c0028eb0806f00f40048027005a01b42028077008a012c02d8ed300aa019401b84ca80ab009c016805b007a01b40048027080a005a025c02d004e12ec02d80b8808b00b40138009002600f4025806d010e101402a8031097602e2018ced30012009c016806d080a00c403b8045006e017402b8f2d01224fe202bd13b0f6a19346a940378012009c202802d00e24ee430382ed097a0efc084803701150156016802700b5012e7248e050972012c9e7813d1ba500a66fe80291c85012e004803d005a009c25c80071da63b1c01fc027024638147248ebd027a4552014c13d1b99004e013803f002600f401480750276071c02584bf0216392402b8ec68097009c025800900a900ae014848f00563b4a02ac029006a334a025c013004e00a403a81c70276012c01f806100e2019c5cf8ccb0a7e01f47028e492462527c02a407580ea00b400489b280eb012c013803f097e042c01689d112ee14fc03e895b012a006e03085a70035012e013803f002600f400e8b07009600a400e81c700ea002459f4075827612fc08581211bfa378c02bc06d080900fe013803e809700b42df403f807e00f401689d6807f004c01e8bc3007e002465e403f8e4e00a2009c013007700240274013802600b40254013802600fa01ac10f0259004e01e8121097e00ec01a8509004e004c08580831bf900f6013803c80830bd41b28f5b226207740e4403d807a01d424780411da602ec087807f171e0bd402f83650012025441e8c7480a7036c02b4041803a123c0498ed2807b00b4013802900ea010401e8053001238142478ed3012a04840818c6c80a7009c5d68dd309763af40798b86807b009c00e817900c6010c07c809912e203fc5068e05027e354401e8052813301d404a8027005200740bc8009012e081c99c812100f6380a04bc62105ea03e4004809b1c0a048409e804f01660d940fb8a591ebd010600480751766270c6608041024201646fd4095805a009c24784cb1da5023e04780288123048c763408f865216dc820404180820d945d9408d87ea3efa045ceb502123522044cec51d92193475440878eb600ba041cf31215a043203fc02b005101ee28c85210051001600281d28007039400140798116000a02dc00500b501de002940880a3001402840758626000a02ec00500b9014e002805280e70964001406980d2000a038cf6f000501be0028fea80db00149cc406b8c5a000a033c62b0005018e314800280c31964001404f800a013a02fc00517d10166002837280af00141784055800a075a026c00512f9012e00289848093001460740438c86000a020c005181100fe0028b708077001460c4035800a3032019c0050d3d00c60028314805f00140ed402b821e4e7a014c0030056039467e8029000600740bc802b005a51c40018005138e002466280e519fa1964606811102422b740a285a71e422992016c4ed000500ae00e8003005a00ac67e84ed077e0024a1b8005138e331460689110dd252740008bb6805b00ac67e8d0f091e098c0318c92805700ac1df868b248e00ac1df8d0f005a24440e2803102f100ae92381791a1e244401581c5005a00bc018cadd0ada342c0fb827a805f244452d402d800a303448882c914b62b72015c0050006491c6878c0d07ae13b401582c105922b741ab85a9042a0492015cd0f04c604e42f087590e36013409a8130805303cc649402789d2000a012d21d0005008630e861f1979006e0018313063a3b1a002c025003600140108d6a800b000c01284ed000a1094274848f0462000a002c003229a000c01284bb003613a4002837b004e00d46e98a4513ee03fc067810f1da5009e0138003004a3cb4276801b0f8223247fd93d4804f000c27684e90036002401288c926ca12ec013906305d62d12013c4cb0b7a009c014810b139900a691c89be804f37646d5817f1c9d0096001801b09d20014276914d11922124303860500420094013839f072a15a425e875b096208440e540278006212430384e909da0ba401391730979009e0018027229a1aaa013c003004a008442486050c0e23248a6801b09d20014276865b0732192425e8569042212c408f40258006006c2768ffb000613b400d87c11092181c464914d09d20fa49ea402180ea000a00dc0030cb60d448a682230006006c012865b0c86181c25e84e900123cdc0108207004d006e00183510cb6192c8a684e9005217a400d90988053000c274848e804f000c00484e901723cc40c2803f00d5009600184e9229a2324276865b293204242e6848f00124d9400bc0371d8d0056001862904b24b74494400f8006)) (q (ReplayFast.packedGroup 4 0x43fb806f000a01ac19b8339284242ec00c4001804e000c0168009000a007407780690001000e004802d004e0014012848f1da6000c2ab800500d60074272800d0002004c0408011003e008c04280ef224600e2001c007000600540138035004e001c001802b0016005400b8027000e000c0078ed301760a8c02f4017800e000c04a4015804e001c001808f0555002e0038003197a002c662801b1981002e0058003004e00aa005ccbd009e000c01080270016071c00a91a119a1005608785b71da6014414580471c95002e0138cbd000626c408785b71da60a2c0238eda800f009c00387ad000a00740004007800a01ac00380710055001e003800500d60074272800d00260004008801f0046028405480ab01de234c891910f005e002a009c005003a04540408000801b001400e80eb0001001e65e8cf50092346415189c8800b00240168137004e0014001848f000a001c03986450a9615a40318029002612fc00a84711e62411c1fc80ab256e3d4c006807b1dad005600280070052004c25f8015048a005a003c02d000a00a410a8003000e00c400b828b006d00c60028029042a004c25f8003075a10140198252800f004c25f8029000a000c9c68007219e035417f875b26263b4c0158095007e0222014c00500f2009c01492630ae2) (ReplayFast.packedGroup 0 0xb40028003047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28896 : (runProg 6 (evenMask 217) (s28896,get4 s28896 0) p28896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have good : Claims4 f s28896 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4220,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4950,Z884,Z884⟩,⟨Z1814,Z5630,Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R (R Z7252 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4468 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨Z2044,(R (R Z5728 u102 102) u117 117),Z2044,Z2044⟩,⟨Z3355,(R (R Z7646 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z462 u42 42),(R Z4662 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),(R Z5320 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5844 u112 112),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3616,(R (R Z7846 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u46 Z665 46),(R Z4834 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5453 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6941,Z2652,Z2652⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4285 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z4985,Z909,Z909⟩,⟨(R u108 Z1853 108),(R Z5654 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3031 57),Z7334,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4518 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5239,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z5745 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3428,(R (R Z7696 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z503,Z4722,Z503,Z503⟩,⟨Z1355,(R Z5362 u127 127),Z1355,Z1355⟩,⟨Z2413,(R Z5861 u127 127),Z2413,Z2413⟩,Z3663⟩,⟨⟨(R u7 Z713 7),(R Z4856 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5481 u112 112),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4007 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5007 u102 102),Z969,Z969⟩,⟨(R u46 Z1926 46),Z5682,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u108 Z3103 108),(R (R Z7444 u28 28) u92 92),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4548 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨Z2200,(R Z5799 u112 112),Z2200,Z2200⟩,⟨Z3505,(R (R Z7748 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z551,Z4746,Z551,Z551⟩,⟨Z1393,(R Z5390 u112 112),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782⟩,⟨⟨Z774,(R (R Z4885 u112 112) u117 117),Z774,Z774⟩,⟨Z1718,Z5500,Z1718,Z1718⟩,⟨Z2840,Z7070,Z2840,Z2840⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4426 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1041 29),(R Z5039 u112 112),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1997 7),(R Z5702 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R (R Z7530 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4619 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5301,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5822 u112 112) u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3566,(R (R Z7780 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u29 Z605 29),(R Z4788 u102 102),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u29 Z1557 29),Z5431,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6881 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R (R Z5601 u102 102) u112 112),Z1771,Z1771⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7190,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4244,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4955 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,(R Z5635 u112 112),Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z264,Z4482,Z264,Z264⟩,⟨Z1119,Z5210,Z1119,Z1119⟩,⟨Z2053,(R (R Z5732 u102 102) u112 112),Z2053,Z2053⟩,⟨Z3373,(R (R Z7651 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z478,(R Z4667 u112 112),Z478,Z478⟩,⟨Z1288,Z5340,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5848 u112 112) u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3632⟩,⟨⟨Z681,Z4841,Z681,Z681⟩,⟨Z1635,(R Z5458 u102 102),Z1635,Z1635⟩,⟨Z2658,Z6968,Z2658,Z2658⟩,Z3942⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4289,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,(R Z4990 u127 127),Z932,Z932⟩,⟨(R u108 Z1862 108),(R Z5658 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z3046 121),Z7342,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4527 u102 102) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3443,(R (R Z7734 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨Z518,(R Z4730 u127 127),Z518,Z518⟩,⟨(R Z1365 u28 28),(R Z5367 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,(R Z5868 u127 127),Z2438,Z2438⟩,Z3696⟩,⟨⟨(R u7 Z720 7),(R Z4869 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5485,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z7008,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4023 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4344 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1935 46),(R Z5687 u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3208 126),(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4592,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z5283,Z1197,Z1197⟩,⟨(R Z2212 u44 44),(R Z5803 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3521,(R (R Z7753 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4768,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5397 u112 112),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3789⟩,⟨⟨Z779,Z4889,Z779,Z779⟩,⟨(R Z1736 u42 42),Z5506,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2858,(R (R Z7118 u28 28) u92 92),Z2858,Z2858⟩,Z4076⟩⟩,⟨⟨⟨Z163,Z4435,Z163,Z163⟩,⟨(R Z1072 u117 117),(R Z5043 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5707 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,(R (R Z7591 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),Z4628,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),Z5305,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5829,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3574,(R (R Z7794 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z632,(R Z4798 u127 127),Z632,Z632⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6899 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3859⟩,⟨⟨(R u65 Z847 65),Z4931,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z5605 u102 102),Z1787,Z1787⟩,⟨Z2920,Z7197,Z2920,Z2920⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4255,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z4963,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z5639 u117 117),Z1831,Z1831⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7275,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z270,(R Z4488 u112 112),Z270,Z270⟩,⟨Z1125,(R Z5215 u112 112),Z1125,Z1125⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5736 u102 102) u112 112),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3385,(R (R Z7671 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z483,(R (R Z4672 u112 112) u127 127),Z483,Z483⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5852 u112 112) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3641⟩,⟨⟨Z692,Z4847,Z692,Z692⟩,⟨Z1646,(R Z5462 u102 102),Z1646,Z1646⟩,⟨(R Z2662 u116 116),(R (R Z6982 u28 28) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4309 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z4995 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R (R Z5662 u102 102) u127 127),Z1893,Z1893⟩,⟨(R u121 Z3059 121),(R (R Z7356 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4532 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5251 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5789 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3454,(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z540 u79 79),Z4736,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1384,(R Z5371 u102 102),Z1384,Z1384⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z6738 u28 28) u92 92),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3754⟩,⟨⟨Z758,Z4873,Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R Z5490 u112 112) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,Z7021,Z2827,Z2827⟩,Z4038⟩⟩,⟨⟨⟨Z87,Z4358,Z87,Z87⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5029 u112 112),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5691 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7471,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4598,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5291 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2221 108),(R Z5811 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3530,(R (R Z7760 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u108 Z576 108),Z4776,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 Z1542 126),(R Z5401 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨Z798,(R Z4893 u127 127),Z798,Z798⟩,⟨(R u106 Z1752 106),Z5590,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7134 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4444 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1076,(R Z5055 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5720 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,(R (R Z7596 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4646 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z5310,Z1232,Z1232⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5836 u127 127),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3589,(R (R Z7810 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4806 u112 112),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5442 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6916,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3863⟩,⟨⟨(R u65 Z854 65),Z4937,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,(R Z5618 u112 112),Z1794,Z1794⟩,⟨(R Z2927 u116 116),(R (R Z7217 u28 28) u92 92),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4269 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R Z4980 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1845,(R Z5646 u127 127),Z1845,Z1845⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4506,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5741 u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3417,(R (R Z7690 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z487,(R Z4692 u127 127),Z487,Z487⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5356 u112 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2402,(R Z5856 u127 127),Z2402,Z2402⟩,Z3649⟩,⟨⟨(R Z703 u110 110),(R (R Z4852 u102 102) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1655 u92 92),(R Z5477 u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2735,(R (R Z6994 u28 28) u92 92),Z2735,Z2735⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z5003 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5677,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7413 u28 28) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4543 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5261 u102 102) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),Z5794,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3493,(R (R Z7743 u28 28) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R Z545 u79 79),Z4742,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1389 u92 92),Z5384,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2469 46),Z6759,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3775⟩,⟨⟨Z768,Z4881,Z768,Z768⟩,⟨(R u65 Z1703 65),(R Z5495 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2834,Z7048,Z2834,Z2834⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4367 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u29 Z1025 29),(R Z5035 u127 127),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1990 7),(R Z5698 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3301 126),(R (R Z7522 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4611,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R Z5295 u112 112),Z1212,Z1212⟩,⟨Z2230,(R Z5818 u112 112),Z2230,Z2230⟩,⟨Z3547,(R (R Z7767 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u108 Z587 108),Z4782,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1553,(R Z5411 u127 127),Z1553,Z1553⟩,⟨Z2570,(R (R Z6861 u52 52) u116 116),Z2570,Z2570⟩,Z3828⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z4899 u117 117),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R Z1761 u102 102),Z5596,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2888,Z7153,Z2888,Z2888⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4459,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5197 u102 102),Z1088,Z1088⟩,⟨Z2030,(R (R Z5724 u102 102) u127 127),Z2030,Z2030⟩,⟨Z3341,(R (R Z7625 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z440,(R Z4651 u112 112),Z440,Z440⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5315,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u46 Z2299 46),(R Z5840 u112 112),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3596,(R (R Z7830 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u46 Z656 46),Z4829,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5448,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z6927,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3875⟩,⟨⟨Z871,Z4944,Z871,Z871⟩,⟨Z1803,(R Z5625 u112 112),Z1803,Z1803⟩,⟨(R u57 Z2939 57),(R (R Z7246 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4224,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4951 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1815,(R Z5632 u112 112),Z1815,Z1815⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7254 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4470 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5206,Z1112,Z1112⟩,⟨Z2047,(R Z5729 u102 102),Z2047,Z2047⟩,⟨Z3357,(R (R Z7647 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z472,(R Z4663 u112 112),Z472,Z472⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5845 u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3617,(R (R Z7848 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z673 u30 30),Z4836,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5455 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2655,(R (R Z6957 u52 52) u116 116),Z2655,Z2655⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4286 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,Z4986,Z910,Z910⟩,⟨(R u108 Z1855 108),(R Z5655 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3032 57),Z7338,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4519 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5240 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5746 u102 102) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3433,(R (R Z7716 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨Z1358,(R Z5364 u102 102),Z1358,Z1358⟩,⟨Z2418,(R Z5862 u127 127),Z2418,Z2418⟩,Z3665⟩,⟨⟨(R u7 Z714 7),(R Z4857 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2745 u61 61),(R (R Z7000 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R (R Z5008 u102 102) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z5683 u117 117),Z1928,Z1928⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z7446 u28 28) u92 92),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4550 u102 102) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1186,Z5279,Z1186,Z1186⟩,⟨Z2202,(R Z5800 u112 112),Z2202,Z2202⟩,⟨Z3506,(R (R Z7749 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z557,(R Z4747 u117 117),Z557,Z557⟩,⟨(R u29 Z1461 29),Z5391,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2515 57),Z6790,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3783⟩,⟨⟨Z775,(R Z4886 u112 112),Z775,Z775⟩,⟨Z1724,(R Z5502 u127 127),Z1724,Z1724⟩,⟨Z2842,(R (R Z7072 u28 28) u92 92),Z2842,Z2842⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4427 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5040 u112 112),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5704 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3318,(R (R Z7559 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R Z4620 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1220 84),(R Z5302 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2276 108),(R Z5824 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3568,Z7781,Z3568,Z3568⟩⟩,⟨⟨(R u29 Z609 29),(R Z4792 u112 112),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1559,(R Z5432 u102 102),Z1559,Z1559⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6883 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u65 Z840 65),(R Z4926 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5602 u102 102),Z1773,Z1773⟩,⟨Z2908,(R (R Z7192 u28 28) u92 92),Z2908,Z2908⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z4957,Z895,Z895⟩,⟨Z1819,(R Z5636 u112 112),Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R (R Z7263 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,Z4484,Z267,Z267⟩,⟨Z1121,(R Z5211 u102 102),Z1121,Z1121⟩,⟨Z2062,(R (R Z5733 u102 102) u112 112),Z2062,Z2062⟩,⟨Z3375,Z7653,Z3375,Z3375⟩⟩,⟨⟨(R u106 Z479 106),(R Z4668 u112 112),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5341 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3633⟩,⟨⟨Z683,(R Z4842 u112 112),Z683,Z683⟩,⟨Z1640,(R Z5459 u102 102),Z1640,Z1640⟩,⟨Z2659,(R (R Z6972 u28 28) u92 92),Z2659,Z2659⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R Z4991 u102 102),Z935,Z935⟩,⟨(R Z1867 u116 116),(R (R Z5659 u102 102) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3047 121),(R (R Z7353 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4528 u102 102) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5246 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R Z5750 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3445,(R (R Z7735 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z522,(R Z4732 u127 127),Z522,Z522⟩,⟨Z1378,(R Z5368 u102 102),Z1378,Z1378⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z5869 u117 117),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3716⟩,⟨⟨(R u7 Z722 7),Z4870,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z7017,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5022 u112 112),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1937,(R Z5688 u112 112),Z1937,Z1937⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7452 u28 28) u92 92),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4594 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,(R Z5284 u127 127),Z1198,Z1198⟩,⟨(R u108 Z2217 108),(R Z5806 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3522,(R (R Z7754 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4769,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5398 u112 112),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨Z780,(R Z4890 u117 117),Z780,Z780⟩,⟨(R u106 Z1740 106),(R Z5507 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7128 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4077 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4440,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5044,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5717 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,(R (R Z7592 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4636 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z5306 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5830,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3575,(R (R Z7796 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4800,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u29 Z1568 29),Z5438,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6902,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3860⟩,⟨⟨(R u65 Z849 65),(R Z4933 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5606 u102 102),Z1788,Z1788⟩,⟨Z2924,Z7199,Z2924,Z2924⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4265,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z4964,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5640,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3018,(R (R Z7276 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z287,Z4496,Z287,Z287⟩,⟨Z1126,Z5217,Z1126,Z1126⟩,⟨(R Z2079 u102 102),(R (R (R Z5737 u102 102) u112 112) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3386,(R (R Z7680 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z484 106),Z4684,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1322,(R Z5351 u127 127),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5853 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3642⟩,⟨⟨(R Z700 u110 110),(R Z4848 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1652,(R (R Z5463 u102 102) u127 127),Z1652,Z1652⟩,⟨(R Z2663 u116 116),(R (R Z6990 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4310 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),Z4996,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1894,Z5672,Z1894,Z1894⟩,⟨(R u121 Z3060 121),(R (R Z7357 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4535 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3469,(R (R Z7740 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R Z541 u79 79),Z4738,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1385,(R (R Z5372 u102 102) u127 127),Z1385,Z1385⟩,⟨(R u46 Z2456 46),Z6743,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3756⟩,⟨⟨Z759,(R Z4875 u127 127),Z759,Z759⟩,⟨(R u65 Z1698 65),(R Z5491 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2828,Z7035,Z2828,Z2828⟩,Z4039⟩⟩,⟨⟨⟨Z88,Z4361,Z88,Z88⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5030,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),(R (R Z5692 u112 112) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7472 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4600,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R Z5292 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2222 108),(R Z5815 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3531,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u108 Z579 108),(R Z4777 u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1544 126),(R (R Z5402 u112 112) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R Z805 u79 79),(R Z4894 u117 117),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u106 Z1753 106),(R Z5591 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2876 u127 127),(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4093 u112 112)⟩⟩,⟨⟨⟨Z189,Z4447,Z189,Z189⟩,⟨Z1077,(R Z5056 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R Z5721 u102 102) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,(R (R Z7603 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4648 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5311 u127 127),Z1235,Z1235⟩,⟨Z2295,(R Z5837 u127 127),Z2295,Z2295⟩,⟨Z3591,(R (R Z7817 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z652,Z4807,Z652,Z652⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5443 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u65 Z856 65),Z4939,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5619,Z1797,Z1797⟩,⟨Z2928,(R (R Z7225 u52 52) u116 116),Z2928,Z2928⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4271 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),Z4982,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1846 108),(R Z5648 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3022 57),Z7298,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4510 u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5221 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5742 u102 102) u127 127),Z2083,Z2083⟩,⟨Z3422,(R (R Z7692 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z497,Z4702,Z497,Z497⟩,⟨(R Z1339 u122 122),Z5357,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2404,(R Z5857 u117 117),Z2404,Z2404⟩,Z3654⟩,⟨⟨(R Z704 u110 110),(R Z4853 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1656,Z5478,Z1656,Z1656⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6995 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z5004 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5679 u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7420,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4544 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5262 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5796 u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3498,(R (R Z7745 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z546,Z4743,Z546,Z546⟩,⟨(R Z1390 u92 92),Z5385,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6762 u52 52) u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3776⟩,⟨⟨Z769,(R Z4882 u127 127),Z769,Z769⟩,⟨(R u65 Z1704 65),Z5496,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z7056,Z2836,Z2836⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4368 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1028 29),(R Z5036 u112 112),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u7 Z1993 7),Z5699,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R (R Z7526 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4613,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R Z5296 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2241,(R (R Z5819 u112 112) u117 117),Z2241,Z2241⟩,⟨Z3550,(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u108 Z590 108),(R Z4783 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u29 Z1554 29),(R Z5413 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R Z4900 u117 117) u127 127),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1765,(R Z5597 u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7156 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5199,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2036,(R (R Z5725 u102 102) u112 112),Z2036,Z2036⟩,⟨Z3351,(R (R Z7632 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z441,(R Z4654 u112 112),Z441,Z441⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5316 u102 102),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2310,(R Z5841 u112 112),Z2310,Z2310⟩,⟨Z3613,(R (R Z7832 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z4831 u112 112),Z657,Z657⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R Z2635 u52 52),Z6934,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3880⟩,⟨⟨Z873,(R Z4945 u112 112),Z873,Z873⟩,⟨Z1805,Z5626,Z1805,Z1805⟩,⟨(R u57 Z2941 57),(R (R Z7248 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4225 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z4953,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1816,(R Z5633 u112 112),Z1816,Z1816⟩,⟨(R u121 Z2955 121),(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4472 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5207 u127 127),Z1114,Z1114⟩,⟨Z2048,(R Z5730 u102 102),Z2048,Z2048⟩,⟨Z3359,(R (R Z7649 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u106 Z473 106),(R Z4665 u112 112),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1277 121),Z5325,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5846 u112 112) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z679,(R Z4837 u127 127),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5456 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R (R Z6961 u28 28) u92 92),Z2656,Z2656⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4287 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z4987 u117 117),Z915,Z915⟩,⟨Z1857,(R (R Z5656 u102 102) u112 112),Z1857,Z1857⟩,⟨(R u57 Z3033 57),Z7340,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4524 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5241,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5747 u102 102) u117 117),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3437,(R (R Z7732 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z514,(R Z4727 u127 127),Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5365 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2420,(R Z5864 u117 117),Z2420,Z2420⟩,Z3690⟩,⟨⟨(R u7 Z716 7),(R (R Z4858 u102 102) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2809 126),Z7002,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4342 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R Z5009 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1929 46),Z5684,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3201 126),(R (R Z7448 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4551 u102 102) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,Z5280,Z1191,Z1191⟩,⟨Z2204,(R (R Z5801 u112 112) u127 127),Z2204,Z2204⟩,⟨Z3517,(R (R Z7751 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4749,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5395,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u57 Z2516 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3784⟩,⟨⟨Z776,(R Z4887 u112 112),Z776,Z776⟩,⟨(R Z1734 u42 42),(R Z5503 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2843,Z7073,Z2843,Z2843⟩,Z4072⟩⟩,⟨⟨⟨Z141,(R Z4428 u102 102),Z141,Z141⟩,⟨Z1050,(R (R Z5041 u112 112) u127 127),Z1050,Z1050⟩,⟨(R u71 Z2010 71),Z5705,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3319,(R (R Z7588 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4621 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R Z5303 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2277 108),Z5825,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3570,Z7788,Z3570,Z3570⟩⟩,⟨⟨(R u29 Z618 29),Z4793,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1560,Z5434,Z1560,Z1560⟩,⟨Z2593,Z6889,Z2593,Z2593⟩,Z3854⟩,⟨⟨(R u65 Z843 65),Z4928,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R Z5603 u102 102),Z1779,Z1779⟩,⟨Z2913,Z7195,Z2913,Z2913⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z4959 u112 112),Z897,Z897⟩,⟨Z1822,(R (R Z5637 u112 112) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R (R Z7270 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z4485 u112 112),Z268,Z268⟩,⟨Z1123,Z5213,Z1123,Z1123⟩,⟨Z2075,(R (R (R Z5734 u102 102) u112 112) u117 117),Z2075,Z2075⟩,⟨Z3382,(R (R Z7658 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z480,(R (R Z4670 u112 112) u127 127),Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5343,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5850 u112 112),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3635⟩,⟨⟨Z686,(R Z4845 u117 117),Z686,Z686⟩,⟨Z1641,(R (R Z5460 u102 102) u117 117),Z1641,Z1641⟩,⟨(R Z2660 u116 116),Z6975,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4292,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z4993,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5660 u102 102),Z1871,Z1871⟩,⟨(R u121 Z3048 121),(R (R Z7354 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4529 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5247 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R (R Z5751 u102 102) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3446,(R (R Z7736 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z529,Z4734,Z529,Z529⟩,⟨Z1379,(R (R Z5369 u102 102) u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z5871 u117 117) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3742⟩,⟨⟨(R u7 Z723 7),Z4871,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5488 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z7019,Z2825,Z2825⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5024,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u46 Z1942 46),(R (R Z5689 u112 112) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3231,Z7454,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R Z4595 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,(R Z5285 u112 112),Z1202,Z1202⟩,⟨(R u108 Z2219 108),(R Z5807 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3524,(R (R Z7756 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z573,Z4771,Z573,Z573⟩,⟨(R u126 Z1539 126),(R (R Z5399 u112 112) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),(R (R Z6843 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨Z795,Z4891,Z795,Z795⟩,⟨Z1741,(R Z5508 u127 127),Z1741,Z1741⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7130 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4442 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5046 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R (R Z5718 u102 102) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,(R (R Z7594 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),Z4640,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z5307 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5831 u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3577,(R (R Z7801 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4801,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u29 Z1569 29),(R Z5439 u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6905,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3861⟩,⟨⟨(R u65 Z851 65),Z4934,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R (R Z5607 u102 102) u127 127),Z1791,Z1791⟩,⟨(R Z2925 u116 116),(R (R Z7200 u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z4965 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1840 u44 44),(R Z5642 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z3019 57),Z7277,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,(R Z4500 u117 117),Z290,Z290⟩,⟨Z1127,(R Z5218 u117 117),Z1127,Z1127⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5739 u102 102) u117 117),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3388,(R (R Z7687 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u106 Z485 106),Z4688,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5352 u102 102),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5854,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3644⟩,⟨⟨(R Z701 u110 110),(R Z4850 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1653 u92 92),(R Z5474 u112 112),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2664 u116 116),(R (R Z6992 u28 28) u92 92),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4311 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z4999,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,(R Z5673 u112 112),Z1908,Z1908⟩,⟨(R Z3069 u127 127),(R (R Z7359 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z334,(R (R Z4539 u102 102) u117 117),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5257 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5791,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3471,(R (R Z7741 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z543,Z4739,Z543,Z543⟩,⟨Z1386,Z5382,Z1386,Z1386⟩,⟨(R u46 Z2458 46),(R (R Z6746 u52 52) u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3762⟩,⟨⟨Z764,(R Z4876 u112 112),Z764,Z764⟩,⟨(R u65 Z1700 65),(R Z5492 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2829,(R (R Z7036 u52 52) u116 116),Z2829,Z2829⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5032 u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),(R Z5694 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7510 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4602,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R Z5293 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2223 108),(R Z5816 u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3545,(R (R Z7762 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z583,Z4778,Z583,Z583⟩,⟨(R u126 Z1545 126),Z5403,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2556 u117 117),Z6853,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3826⟩,⟨⟨(R (R Z806 u79 79) u112 112),Z4896,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1754,Z5593,Z1754,Z1754⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7136 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨Z194,Z4449,Z194,Z194⟩,⟨Z1079,Z5195,Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z5722 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,(R (R Z7610 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4649 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5312 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2296 46),(R Z5838 u112 112),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3593,(R (R Z7821 u52 52) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z653,(R Z4809 u117 117),Z653,Z653⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5445,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2629,(R (R Z6922 u28 28) u92 92),Z2629,Z2629⟩,Z3866⟩,⟨⟨Z859,Z4940,Z859,Z859⟩,⟨Z1799,(R Z5621 u117 117),Z1799,Z1799⟩,⟨(R Z2929 u116 116),(R (R Z7228 u28 28) u92 92),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4272 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z4983,Z907,Z907⟩,⟨(R u108 Z1849 108),(R (R Z5649 u117 117) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z3029 57),Z7302,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4511 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),Z5235,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R (R Z5743 u102 102) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R (R Z7694 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z499,(R Z4712 u117 117),Z499,Z499⟩,⟨(R (R Z1340 u92 92) u122 122),Z5360,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2406,(R Z5858 u117 117),Z2406,Z2406⟩,Z3656⟩,⟨⟨(R u7 Z707 7),(R Z4854 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u92 92),Z5479,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6996 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4326 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R Z5005 u102 102) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),(R Z5680 u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7425,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4546 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5266 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5797 u112 112),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3500,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z547,(R Z4744 u112 112),Z547,Z547⟩,⟨(R Z1391 u92 92),Z5387,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2507,(R (R Z6769 u28 28) u92 92),Z2507,Z2507⟩,Z3778⟩,⟨⟨Z770,(R Z4883 u112 112),Z770,Z770⟩,⟨Z1706,Z5497,Z1706,Z1706⟩,⟨Z2837,Z7059,Z2837,Z2837⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u29 Z1032 29),(R Z5037 u112 112),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),(R (R Z7528 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4614,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R (R Z5297 u112 112) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5820 u112 112),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3563,Z7773,Z3563,Z3563⟩⟩,⟨⟨(R Z593 u92 92),Z4784,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u29 Z1555 29),(R (R Z5414 u117 117) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6867 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u1 Z814 1),Z4901,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,(R Z5599 u102 102),Z1767,Z1767⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7165 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5201 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2041,(R Z5726 u102 102),Z2041,Z2041⟩,⟨Z3352,(R (R Z7641 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z443,(R Z4655 u112 112),Z443,Z443⟩,⟨(R u121 Z1265 121),Z5318,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R (R Z5842 u112 112) u127 127),Z2336,Z2336⟩,⟨Z3614,(R (R Z7835 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u46 Z659 46),Z4832,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1614,Z5451,Z1614,Z1614⟩,⟨Z2639,(R (R Z6936 u28 28) u92 92),Z2639,Z2639⟩,Z3881⟩,⟨⟨Z882,Z4946,Z882,Z882⟩,⟨Z1808,Z5627,Z1808,Z1808⟩,⟨(R u57 Z2945 57),(R (R Z7250 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4217⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4227 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z4954,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1817,(R (R Z5634 u112 112) u117 117),Z1817,Z1817⟩,⟨(R u121 Z2956 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z261,Z4478,Z261,Z261⟩,⟨Z1118,Z5209,Z1118,Z1118⟩,⟨Z2052,(R (R Z5731 u102 102) u127 127),Z2052,Z2052⟩,⟨Z3372,(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u106 Z476 106),(R Z4666 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1282 u93 93),(R Z5326 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5847 u112 112) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z680,(R Z4838 u102 102),Z680,Z680⟩,⟨Z1634,(R (R Z5457 u102 102) u112 112),Z1634,Z1634⟩,⟨Z2657,Z6962,Z2657,Z2657⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4288 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨(R u108 Z1859 108),(R Z5657 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3034 57),(R (R Z7341 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4525 u102 102) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5243 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5748 u102 102) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3441,(R (R Z7733 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z515,(R Z4729 u127 127),Z515,Z515⟩,⟨(R Z1364 u28 28),(R (R Z5366 u102 102) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,Z5866,Z2423,Z2423⟩,Z3691⟩,⟨⟨(R u7 Z719 7),Z4868,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z5484 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2813 126),Z7006,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4343 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z5010 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,(R Z5686 u127 127),Z1931,Z1931⟩,⟨(R u126 Z3203 126),(R (R Z7450 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4590,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R Z5281 u117 117),Z1196,Z1196⟩,⟨Z2207,Z5802,Z2207,Z2207⟩,⟨Z3519,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4750 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5396 u127 127),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z6839 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩,⟨⟨Z777,(R (R Z4888 u112 112) u127 127),Z777,Z777⟩,⟨Z1735,(R (R Z5505 u117 117) u127 127),Z1735,Z1735⟩,⟨Z2857,Z7077,Z2857,Z2857⟩,Z4074⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4434,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u93 93),Z5042,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),(R Z5706 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3320,(R (R Z7590 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z4624 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5304,Z1223,Z1223⟩,⟨(R u108 Z2278 108),(R Z5827 u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3572,(R (R Z7789 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z621,Z4797,Z621,Z621⟩,⟨Z1563,(R Z5436 u112 112),Z1563,Z1563⟩,⟨Z2596,Z6892,Z2596,Z2596⟩,Z3858⟩,⟨⟨(R u65 Z845 65),(R Z4930 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5604 u102 102) u117 117),Z1782,Z1782⟩,⟨Z2914,Z7196,Z2914,Z2914⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4251 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R Z4962 u117 117),Z899,Z899⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R Z4486 u112 112),Z269,Z269⟩,⟨Z1124,Z5214,Z1124,Z1124⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5735 u102 102) u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3384,Z7662,Z3384,Z3384⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4671 u112 112) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5345 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5851 u112 112) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3639⟩,⟨⟨Z689,Z4846,Z689,Z689⟩,⟨Z1642,(R Z5461 u102 102),Z1642,Z1642⟩,⟨(R Z2661 u116 116),(R (R Z6980 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4994,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R Z5661 u102 102),Z1879,Z1879⟩,⟨(R u121 Z3058 121),(R (R Z7355 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4531 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5250,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R (R Z5752 u102 102) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3447,(R (R Z7738 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨Z535,Z4735,Z535,Z535⟩,⟨Z1381,(R Z5370 u102 102),Z1381,Z1381⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z5872 u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3752⟩,⟨⟨(R u7 Z725 7),(R Z4872 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5489 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R (R Z7020 u52 52) u116 116),Z2826,Z2826⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5026,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z5690 u112 112),Z1977,Z1977⟩,⟨(R (R Z3232 u61 61) u64 64),Z7469,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4596 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z5290,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2220 108),(R Z5810 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3527,(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z574,Z4772,Z574,Z574⟩,⟨(R u126 Z1541 126),(R Z5400 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨Z796,Z4892,Z796,Z796⟩,⟨(R u106 Z1746 106),(R Z5587 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2874 u117 117),(R (R Z7132 u28 28) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4088⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4443 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5051 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5719 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R (R Z5309 u117 117) u127 127),Z1228,Z1228⟩,⟨(R u108 Z2288 108),(R Z5832 u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3579,(R (R Z7806 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z650 u93 93),(R Z4802 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨(R Z2611 u122 122),(R (R Z6907 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3862⟩,⟨⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,Z5617,Z1792,Z1792⟩,⟨(R Z2926 u116 116),(R (R Z7213 u52 52) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4268,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4979,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5643 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3020 57),(R (R Z7285 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z4502,Z294,Z294⟩,⟨Z1128,Z5219,Z1128,Z1128⟩,⟨(R Z2081 u112 112),(R Z5740 u102 102),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3413,(R (R Z7688 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u106 Z486 106),(R Z4691 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5355,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,Z3647⟩,⟨⟨(R Z702 u110 110),(R Z4851 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1654 u92 92),Z5476,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2665,(R (R Z6993 u28 28) u92 92),Z2665,Z2665⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z5001 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5674,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3071,(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4540 u102 102) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5260 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5793,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3491,(R (R Z7742 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R Z544 u79 79),(R Z4740 u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1388 u92 92),(R Z5383 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2463,(R (R Z6754 u28 28) u92 92),Z2463,Z2463⟩,Z3763⟩,⟨⟨Z765,Z4880,Z765,Z765⟩,⟨(R u65 Z1701 65),(R (R Z5493 u112 112) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2830,(R (R Z7043 u28 28) u92 92),Z2830,Z2830⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5697 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3237 u61 61),(R (R Z7520 u52 52) u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4610,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5294 u112 112) u117 117),Z1210,Z1210⟩,⟨(R u108 Z2224 108),(R Z5817 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3546,(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u108 Z585 108),(R Z4780 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u126 Z1546 126),(R Z5407 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,(R (R Z6854 u52 52) u116 116),Z2560,Z2560⟩,Z3827⟩,⟨⟨(R (R Z807 u79 79) u112 112),(R Z4897 u127 127),(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R u106 Z1758 106),(R Z5594 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2878,Z7138,Z2878,Z2878⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5196,Z1082,Z1082⟩,⟨Z2024,(R Z5723 u102 102),Z2024,Z2024⟩,⟨Z3339,(R (R Z7616 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z436,(R Z4650 u112 112),Z436,Z436⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5314,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u46 Z2297 46),(R (R Z5839 u112 112) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3594,(R (R Z7825 u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z654,(R Z4812 u127 127),Z654,Z654⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5447 u112 112),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2632,Z6923,Z2632,Z2632⟩,Z3868⟩,⟨⟨Z864,(R Z4941 u102 102),Z864,Z864⟩,⟨Z1802,(R Z5624 u127 127),Z1802,Z1802⟩,⟨(R Z2930 u116 116),Z7235,(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4284,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z4984 u112 112),Z908,Z908⟩,⟨Z1851,(R Z5652 u127 127),Z1851,Z1851⟩,⟨(R u57 Z3030 57),(R (R Z7305 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4512 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5236 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z5744 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z500,(R Z4716 u117 117),Z500,Z500⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2407,(R (R Z5859 u117 117) u127 127),Z2407,Z2407⟩,Z3658⟩,⟨⟨(R u7 Z710 7),(R (R Z4855 u102 102) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u92 92),(R Z5480 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6998 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4327 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R Z5006 u102 102),Z961,Z961⟩,⟨Z1925,Z5681,Z1925,Z1925⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7433,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4547 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5267 u102 102) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R (R Z5798 u112 112) u117 117),Z2189,Z2189⟩,⟨Z3501,(R (R Z7747 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z548,Z4745,Z548,Z548⟩,⟨(R Z1392 u92 92),(R Z5389 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2509 57),(R (R Z6783 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨Z771,(R Z4884 u112 112),Z771,Z771⟩,⟨Z1712,(R Z5498 u127 127),Z1712,Z1712⟩,⟨Z2838,Z7063,Z2838,Z2838⟩,Z4062⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u29 Z1038 29),(R (R Z5038 u112 112) u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1996 7),(R Z5701 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4618 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R Z5299 u117 117),Z1217,Z1217⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5821 u112 112),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3564,Z7779,Z3564,Z3564⟩⟩,⟨⟨Z599,Z4786,Z599,Z599⟩,⟨(R u29 Z1556 29),(R Z5417 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6876 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z4903 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z5600 u102 102),Z1770,Z1770⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7178 u28 28) u92 92),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4467 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5202,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2042,(R Z5727 u102 102),Z2042,Z2042⟩,⟨Z3353,(R (R Z7645 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z452,(R (R Z4659 u112 112) u117 117),Z452,Z452⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R (R Z5843 u112 112) u117 117),Z2339,Z2339⟩,⟨Z3615,(R (R Z7842 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z663,Z4833,Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6937,Z2651,Z2651⟩,Z3882⟩,⟨⟨Z883,Z4947,Z883,Z883⟩,⟨Z1813,Z5629,Z1813,Z1813⟩,⟨(R u57 Z2946 57),(R (R Z7251 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28896 ok28896)
