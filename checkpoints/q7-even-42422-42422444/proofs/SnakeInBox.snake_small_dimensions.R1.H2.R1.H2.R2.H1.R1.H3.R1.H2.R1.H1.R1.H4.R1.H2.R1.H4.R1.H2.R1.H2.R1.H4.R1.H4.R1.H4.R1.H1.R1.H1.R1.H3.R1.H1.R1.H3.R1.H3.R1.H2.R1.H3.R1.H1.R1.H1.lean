import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223064088) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1117012564825030684) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1117021365884239974) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 114361557975060) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 918844284206678088) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 8043681235024925491252) (lf 12416589961) (lf 12416589961)) (node (lf 14027399305) (lf 1103489671851704356) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929895) (lf 7674638256163890004000) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 1080992560946429963) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8412580091001303466042) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 101164196724744) (lf 13893198023) (lf 13893198023)) (node (lf 17181868268) (lf 8191291228506517274698) (lf 17181868268) (lf 17181868268))) (node (node (lf 102814874558611) (lf 1026932871938015256) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 8486484168583169130568) (lf 106115288719541) (lf 106115288719541)) (node (lf 122059885166742) (lf 999876089398591500) (lf 122059885166742) (lf 122059885166742)) (lf 3260709))) (node (node (node (lf 1597573) (lf 1026906486007955484) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 1116991675177533484) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377215173) (lf 1103512759717183496) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175128805) (lf 7305649325995941199894) (lf 16175128805) (lf 16175128805))) (node (node (lf 112709673787525) (lf 136352864755784) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 1117009267900710964) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509461699) (lf 1103478677137915946) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943847) (lf 7674737337554715590692) (lf 16040943847) (lf 16040943847))) (node (node (lf 3422740499) (lf 1053928081825431576) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607919) (lf 136351924879418) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192721) (lf 6125039683181291503624) (lf 62128917192721) (lf 62128917192721)) (lf 3219847)) (node (node (lf 17594132414476) (lf 128649974775832) (lf 17594132414476) (lf 17594132414476)) (node (lf 32438948806682) (lf 8043735291414593568844) (lf 32438948806682) (lf 32438948806682)) (node (lf 122060489244826) (lf 828750301761896460) (lf 122060489244826) (lf 122060489244826)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 136350985707564) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8412616112101741101100) (lf 12148056197) (lf 12148056197)) (node (lf 12027736542807803314182) (lf 134701985955860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2040009) (lf 7453376400973216923670) (lf 2040009) (lf 2040009))) (node (node (lf 385035) (lf 136353669611527) (lf 385035) (lf 385035)) (node (lf 26391299309580) (lf 8855491096656953032756) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633050636) (lf 134704134553680) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175194289) (lf 828759099868315690) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801155093) (lf 981883680853491736) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 8855392024062220468288) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7305676339897124077576) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 6375596059) (lf 7527082315773431414812) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 8855419056655101018196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 1071957875780075532) (lf 53332689952801) (lf 53332689952801)) (lf 3244363))) (node (node (node (lf 319495) (lf 100064618610742) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 1117024660526858284) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 1103472078994309146) (lf 13490512069) (lf 13490512069)) (node (lf 1071986469458690218) (lf 7305703371390492999706) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695879) (lf 131950455947360) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1117009268034928694) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 1103496271471706186) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 909834889216999492) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 105559559241752) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319140) (lf 7822338331533634011208) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5704925252) (lf 7453376393276635529224) (lf 5704925252) (lf 5704925252)) (lf 3211543)) (node (node (lf 35736342700049) (lf 1116998271173656604) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 1117018066544001114) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 765699900402040852) (lf 15772475619) (lf 15772475619)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 9060483096) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 136349911613468) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1103464381204840456) (lf 55531042086981) (lf 55531042086981)) (node (lf 531485236082262054) (lf 936856480001851412) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1155211) (lf 954873081494143048) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8633977045384704884788) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 1103503965503078436) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 891813892027105312) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 136355548889099) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 8412616119798322495546) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 5903633718300100444168) (lf 16040714439) (lf 16040714439)) (lf 2097374)) (node (node (lf 120409073868947) (lf 116554675683352) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 1026930672914923592) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644735176) (lf 7305586270103599759372) (lf 16644735176) (lf 16644735176)) (lf 3227943))) (node (node (node (lf 1204363) (lf 136349911965724) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 7379535393577343860780) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 1103473177566429196) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081639) (lf 7674593214670058078230) (lf 16712081639) (lf 16712081639))) (node (node (lf 95118293049477) (lf 1026932871938015243) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 1117012566435643444) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 134702523875376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 7305703377987562766374) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 900814488306286616) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1117024661466382394) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 7305631303900850290696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3285391)) (node (node (lf 87971467575436) (lf 1080989262411497496) (lf 87971467575436) (lf 87971467575436)) (node (lf 12550750362) (lf 981896875395989580) (lf 12550750362) (lf 12550750362)) (node (lf 1826911) (lf 828752500785184780) (lf 1826911) (lf 1826911)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 954862086377865268) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 8043735273822407524396) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 134703462531092) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 6272613645666841002010) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 119856096346202) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 7379562420672666271798) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 134703730999358) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177905) (lf 8781532978078582079530) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980732527781374738436) (lf 1053941275965161496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 1117012567240949824) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 7674638242969750470664) (lf 6107586627) (lf 6107586627)) (lf 3162383)) (node (node (lf 10805829787) (lf 8633886960198017777692) (lf 10805829787) (lf 10805829787)) (node (lf 4362584096) (lf 136353669709908) (lf 4362584096) (lf 4362584096)) (node (lf 53332622835744) (lf 101165136265236) (lf 53332622835744) (lf 53332622835744)) (lf 3211601))) (node (node (node (lf 1368199) (lf 136351656099851) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 7379535397975390371892) (lf 1368229) (lf 1368229)) (node (lf 114912455614601) (lf 1103473178908606496) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177963) (lf 936849887898239002) (lf 16175177963) (lf 16175177963))) (node (node (lf 7600842271574581133446) (lf 1035953265466703883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 8634058111277509328950) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 5534653800828964536328) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 909835988728627270) (lf 1728691) (lf 1728691))) (node (node (lf 17593863946260) (lf 136352327270424) (lf 17593863946260) (lf 17593863946260)) (node (lf 1499191) (lf 8633995070778330677320) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 693631310173995020) (lf 14295916741) (lf 14295916741)) (lf 3326231)) (node (node (lf 87045020344130017658339344) (lf 8633977032190565351452) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 1117024663613866074) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 882793492458504212) (lf 15772442787) (lf 15772442787)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 16644136984) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1117021360918183964) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1103475376321282056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 7674539171474529533974) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8633995059783214399540) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233316286277107722) (lf 134702523793446) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192090855) (lf 828753601907441700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027071633) (lf 819740897712504856) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 1117002671233499194) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 828744803935240200) (lf 62127843434569) (lf 62127843434569)) (lf 2105585)) (node (node (lf 8043618171440365453450) (lf 1080980466318344216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 8634103157169387765832) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083914) (lf 6125012663782550487052) (lf 51683154083914) (lf 51683154083914)) (lf 3162411))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 8043645201829859950636) (lf 12148056227) (lf 12148056227)) (node (lf 8412634141899923931268) (lf 1103490769752735756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081637) (lf 882806692101259286) (lf 16712081637) (lf 16712081637))) (node (node (lf 6346382602072256233604) (lf 136353132675083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 1080962874132398132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1103492971191943216) (lf 1679437) (lf 1679437)) (node (lf 7584202832) (lf 909828290939273254) (lf 7584202832) (lf 7584202832))) (node (node (lf 29138736029715) (lf 1053936877918584856) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174817457) (lf 900825485033406528) (lf 16174817457) (lf 16174817457)) (node (lf 114912724066449) (lf 7453223270889304653832) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 10738704524) (lf 136355146186776) (lf 10738704524) (lf 10738704524)) (node (lf 35738356244511) (lf 136353132838988) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 7453250294686092181516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 1080962874132037643) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 981879283209945132) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1103472078725873686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830449360938) (lf 7674566195271317061658) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302673) (lf 136354072313863) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 7822320307239519846454) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1103492972534120516) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174948529) (lf 891813893100847152) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650343447) (lf 954863182198259736) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 1080969471202164800) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 909828288926007304) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 14966579355) (lf 819740900531290140) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695649) (lf 1117019165652992084) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 765696601867108372) (lf 7181475939) (lf 7181475939)) (lf 3162463))) (node (node (node (lf 40133852274697) (lf 1053944576715079738) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515687) (lf 8043645206227906461748) (lf 1515687) (lf 1515687)) (node (lf 14027399365) (lf 1103492970118201376) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 7674737332057157451802) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 136354743771236) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1053942375477149750) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 828739306377019400) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 936859785516154954) (lf 2007253) (lf 2007253))) (node (node (lf 50031738740763) (lf 109957605818392) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 954873078608461896) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 765688905285664780) (lf 1728663) (lf 1728663)) (lf 3277083)) (node (node (lf 106113677910173) (lf 8043735265026314502172) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 136354743484512) (lf 14161600707) (lf 14161600707)) (node (lf 6778798116) (lf 909817289648668692) (lf 6778798116) (lf 6778798116)) (lf 112159246352395)))) (node (node (node (node (lf 1106053) (lf 918820095219302428) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 810742497369554988) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 7231844335302459260950) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 1080973870792310856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 954862083492184116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1103492970520854566) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194343) (lf 101166076117028) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 981870486713761816) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1117009268303364154) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 828747002958528520) (lf 62128917192781) (lf 62128917192781)) (lf 17248952513)) (node (node (lf 18143888236557) (lf 1080983764853276696) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 1117019164847685704) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7305604284502109274124) (lf 122610245066955) (lf 122610245066955)) (lf 3178801))) (node (node (node (lf 872488965) (lf 1080958476085461003) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 7527172396562072010796) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 134700912082964) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 936831191234363414) (lf 1876169) (lf 1876169))) (node (node (lf 7527046286980775231620) (lf 116557561462868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1117018063993864244) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 16443179070) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194349) (lf 891803990382592038) (lf 16175194349) (lf 16175194349))) (node (node (lf 46732801122323) (lf 864790088797028376) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 1117002671636152384) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 7453232278088559411208) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293449)) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 1117024662674341964) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827035) (lf 882806691430170636) (lf 1827035) (lf 1827035)) (lf 3293511))) (node (node (node (lf 882795696314450053) (lf 136351522578484) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10847144907794593103878) (lf 136350985355308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 1103489670912180246) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 828753601236353050) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 125353386082400) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907620) (lf 8855337975369133785142) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936861435992506508) (lf 1103492972668338246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 107764488110142) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 1080966172666970136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179428) (lf 1117018064799170624) (lf 3557179428) (lf 3557179428)) (node (lf 1728659) (lf 891787497708175368) (lf 1728659) (lf 1728659)) (lf 3227925)) (node (node (lf 53328528793625) (lf 7379562406379015110684) (lf 53328528793625) (lf 53328528793625)) (node (lf 140750441808032) (lf 1026940568519573594) (lf 140750441808032) (lf 140750441808032)) (node (lf 15504023779) (lf 909811792090447892) (lf 15504023779) (lf 15504023779)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 900825487650652224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450149) (lf 8633941016587685855284) (lf 1450149) (lf 1450149)) (node (lf 13490495625) (lf 1103475378200330276) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 6494019613846566944800) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 1080990361923141643) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 8855491097756464660534) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 7453115184498247565320) (lf 14027448523) (lf 14027448523)) (node (lf 2039993) (lf 8191246189211708604484) (lf 2039993) (lf 2039993))) (node (node (lf 85232590957989897410068490) (lf 1080973869248479256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101167352135830) (lf 8855392028460266979400) (lf 101167352135830) (lf 101167352135830)) (node (lf 14967005383) (lf 882782497342128140) (lf 14967005383) (lf 14967005383)) (lf 3277089)) (node (node (lf 105563922088092) (lf 1117009266290098204) (lf 105563922088092) (lf 105563922088092)) (node (lf 8338874188302428700867) (lf 136355548889184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676933) (lf 909823886718533652) (lf 15906676933) (lf 15906676933)) (lf 85771235328024))))) (node (node (node (node (node (lf 155653) (lf 112159246352408) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1026906483659112476) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1117024664419172454) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 114354578505748) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 221195) (lf 954873077803057159) (lf 221195) (lf 221195)) (node (lf 1515697) (lf 900818887963639860) (lf 1515697) (lf 1515697)) (node (lf 1646729) (lf 1103490771363348516) (lf 1646729) (lf 1646729)) (node (lf 62129856929871) (lf 8781442900588476366880) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 136355146186763) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1116998273186922554) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 882780298318872584) (lf 14966972619) (lf 14966972619)) (lf 17248936159)) (node (node (lf 120407060603027) (lf 1080976068271767576) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8634058121173113978952) (lf 12416639157) (lf 12416639157)) (node (lf 1745097) (lf 1071933684510261260) (lf 1745097) (lf 1745097)) (lf 3309861))) (node (node (node (lf 1204359) (lf 1080949681804935196) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 7379517379178834346028) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853765) (lf 134699569807372) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 7674584207470803320854) (lf 16711999717) (lf 16711999717))) (node (node (lf 95118293082253) (lf 954875280248963148) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 981883681256456244) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 134702523826218) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 828755801064947750) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 1080949679992307736) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 1117018064396517434) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 6493974564656153624584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907)) (node (node (lf 15944663597068) (lf 131948912312344) (lf 15944663597068) (lf 15944663597068)) (node (lf 102816351084699) (lf 954875277631717452) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 720652910354235404) (lf 122060489179290) (lf 122060489179290)) (lf 3162431))) (node (node (node (lf 2483134469) (lf 900818890580885556) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8855337969871575646252) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106405347334) (lf 16443179028) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664420122824) (lf 7674737329858134196246) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 385031) (lf 136353670029396) (lf 385031) (lf 385031)) (node (lf 24741830492172) (lf 1117021362528796724) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912724082885) (lf 134706147819630) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363505) (lf 882806693443436586) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801187861) (lf 98962489376792) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 1117009268706017344) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 4228112407) (lf 8043591149838238384156) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1117012568583127124) (lf 1581121) (lf 1581121)) (node (lf 6510329936) (lf 936825693676224524) (lf 6510329936) (lf 6510329936)) (lf 3260747))) (node (node (node (lf 581639) (lf 100064887046198) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 7822239241346715402292) (lf 15503646887) (lf 15503646887)) (node (lf 13490512069) (lf 1103473178505953306) (lf 13490512069) (lf 13490512069)) (node (lf 1071986469458493610) (lf 7674638252865355120666) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433759) (lf 16644104288) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 981884780768084022) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1103512764146368586) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 936856486981271620) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 1026926274868150296) (lf 13745439023113) (lf 13745439023113)) (node (lf 134152768102578) (lf 8043699260418551283784) (lf 134152768102578) (lf 134152768102578)) (node (lf 5704925204) (lf 7674737322161552801800) (lf 5704925204) (lf 5704925204)) (lf 3227927)) (node (node (lf 53328528744465) (lf 7822320292945868685340) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 1117019166055645274) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 792721498568917012) (lf 15504007363) (lf 15504007363)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 131950455947288) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8855464061865049227292) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 1103469878763061256) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040911075) (lf 936857579513495572) (lf 16040911075) (lf 16040911075))) (node (node (lf 1269899) (lf 981894679258415176) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8855337974269622157364) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1103512761596231716) (lf 58829979639883) (lf 58829979639883)) (node (lf 110620845065368920025317422) (lf 909828290536620064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 136355549110384) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8486403096093294919738) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 6051207670890045292552) (lf 16040845519) (lf 16040845519)) (lf 17181819102)) (node (node (lf 6862900449933387776138) (lf 1026937269984591896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 1053952271081799752) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 7453160222693544607756) (lf 1794139) (lf 1794139)) (lf 3260711))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1116994973712465964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 1103475376589717516) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 7305676347593705472022) (lf 1974503) (lf 1974503))) (node (node (lf 112710479093893) (lf 1035940071326973963) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 1026919677798645812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 134701986070576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8855513644349823500462) (lf 101166210334758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 954857684640038936) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 7527172407557188288576) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858317001) (lf 7453205256490795139080) (lf 114912858317001) (lf 114912858317001)) (lf 3293443)) (node (node (lf 10738704538) (lf 136354743484440) (lf 10738704538) (lf 10738704538)) (node (lf 102816283967642) (lf 8412697194487219961932) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034767) (lf 828753600296828940) (lf 53332690034767) (lf 53332690034767)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 98962489376779) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 954857685445673004) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893165251) (lf 134703730999316) (lf 13893165251) (lf 13893165251)) (node (lf 60480320979018) (lf 828750302701420570) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81605370723245044590002182) (lf 1035947767908483083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 134704133701694) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057660081) (lf 7674737340853250474026) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980840616371454885892) (lf 1080962874132037656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550856883) (lf 1026926274868412480) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 101164197068808) (lf 6107586579) (lf 6107586579)) (lf 3211535)) (node (node (lf 10805829783) (lf 8855247889082935050268) (lf 10805829783) (lf 10805829783)) (node (lf 35738289045536) (lf 8855464092651374805076) (lf 35738289045536) (lf 35738289045536)) (node (lf 6510215200) (lf 936831191234035732) (lf 6510215200) (lf 6510215200)) (lf 3244369))) (node (node (node (lf 1630343) (lf 136351656796214) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 1116994974249336884) (lf 12416589991) (lf 12416589991)) (node (lf 1646791) (lf 134702523744288) (lf 1646791) (lf 1646791)) (node (lf 15906726117) (lf 936833390257618970) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187857) (lf 1053967664244621323) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8855419040162426601526) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 5903588682303826657288) (lf 7449747535) (lf 7449747535)) (node (lf 134155586912434) (lf 936857586492899398) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 17593863946248) (lf 918844280247222296) (lf 17593863946248) (lf 17593863946248)) (node (lf 34638307680295) (lf 8855355999663247949896) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154714497220) (lf 720652908340871180) (lf 134154714497220) (lf 134154714497220)) (lf 3162395)) (node (node (lf 87046200935750735069642768) (lf 8855337961075482624028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 1035953265466703968) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 891800691847462932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9059893259)))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1117024659453116444) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 1103478674856214536) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 6125039690877872898070) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 1026930675532202056) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831894059) (lf 8855355988668131672116) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 134701314981926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 7305658340891777351716) (lf 16175194347) (lf 16175194347))) (node (node (lf 14027202705) (lf 864776894657298456) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 1117004870256787514) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192783) (lf 7231799291609604079624) (lf 62128917192783) (lf 62128917192783)) (lf 2105537)) (node (node (lf 8043618172539877081226) (lf 136353669611544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 8855464086054305038408) (lf 16711688377) (lf 16711688377)) (node (lf 51683154083866) (lf 6272586616372495335436) (lf 51683154083866) (lf 51683154083866)) (lf 3195179))) (node (node (node (lf 1597603) (lf 94567060471852) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 8412580083304722071596) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 1103492968776024076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112393) (lf 891813891356016662) (lf 16175112393) (lf 16175112393))) (node (node (lf 7526974222789667537028) (lf 136353133191244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 136351522226228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1103496269726875696) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584202800) (lf 936849888703545382) (lf 7584202800) (lf 7584202800))) (node (node (lf 46730922074131) (lf 1080958476085461016) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686353) (lf 8412616123096857378880) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 7674584199774221926408) (lf 132505178579089) (lf 132505178579089)) (lf 3211529)) (node (node (lf 1302559) (lf 136355548889112) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1117018065604477004) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312652513787934) (lf 828759097855049740) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 136351521865735) (lf 11074117765) (lf 11074117765)) (node (lf 56628540137507) (lf 8855419034664868462636) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 1103475377260806166) (lf 1646665) (lf 1646665)) (node (lf 131407546245323) (lf 6272631660065350516762) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433745) (lf 136354072682586) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 8043681236124437119030) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1103496271069052996) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419117745) (lf 936849889374634032) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84022336846697872777953286) (lf 1026920777309929496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 136352327532608) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 936849886690279432) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 14966579351) (lf 1116992773615435804) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 8855491114249139077204) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806339) (lf 792718200033984532) (lf 6778806339) (lf 6778806339)) (lf 3211615))) (node (node (node (lf 9739988966106397196292) (lf 1080966174479351866) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 864790090944610356) (lf 1368201) (lf 1368201)) (node (lf 14027399365) (lf 1103496268653133856) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 828752502127362080) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 136354743484427) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 136351656443958) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 630578718783406088) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 999913478834339920) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707987) (lf 1026930672914726936) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 8412670170690432434248) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 792710503452540940) (lf 1827015) (lf 1827015)) (lf 3293467)) (node (node (lf 106113677893777) (lf 8412670146501176623132) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 136354877718624) (lf 15235342531) (lf 15235342531)) (node (lf 55531914428452) (lf 101166210138132) (lf 55531914428452) (lf 55531914428452)) (lf 9060483083)))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8412526040109193527340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1103490769484300296) (lf 117111747322053) (lf 117111747322053)) (node (lf 127008828350631) (lf 7305631311597431685142) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 136352864206855) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 8412670159695316156468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206375243971) (lf 1103496269055787046) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192058031) (lf 882806693040783396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 85768349646872) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1117012566838296634) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 7305604282303086018568) (lf 62127843418129) (lf 62127843418129)) (lf 3162371)) (node (node (lf 15944730714125) (lf 136354072313880) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 8855491107652069310536) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 136350984929287) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 7822320301741961707564) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 134701180551188) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081609) (lf 7305793441184017317910) (lf 16712081609) (lf 16712081609))) (node (node (lf 253969) (lf 1026937272333533268) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099844) (lf 134703329247300) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507192107185) (lf 7305793449980110340134) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004497941) (lf 900818886352863256) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1117004870659440704) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360118928) (lf 7674593206973476683784) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326217)) (node (node (lf 6375612447) (lf 1116987276057215004) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 981901273442500692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 891813890684928012) (lf 14967070879) (lf 14967070879)) (lf 3342663))) (node (node (node (lf 1105927) (lf 900819990092513334) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 1117018063456993324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 1103490770423824406) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7305658335394219212826) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 125351037239307) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 1117002670965063734) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 1103496271203270726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 108863999754302) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 136351924568088) (lf 12282159251) (lf 12282159251)) (node (lf 3557179412) (lf 1117019164310814784) (lf 3557179412) (lf 3557179412)) (node (lf 14698569923) (lf 936823494652968968) (lf 14698569923) (lf 14698569923)) (lf 3277077)) (node (node (lf 35736342732825) (lf 8412580074508629049372) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027619828400288) (lf 1080983764853325914) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772459235) (lf 936833390257324052) (lf 15772459235) (lf 15772459235)) (lf 3342687))) (node (node (node (lf 9740205143287027277830) (lf 136352327852096) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 1116998272784269364) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 1103478676735262756) (lf 13490495625) (lf 13490495625)) (node (lf 15906480301) (lf 828759099197227040) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 136354877988966) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1117021362663014454) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 7674476113383164837896) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 7674755370644922777670) (lf 2105589) (lf 2105589))) (node (node (lf 87421711769747) (lf 136352864206872) (lf 87421711769747) (lf 87421711769747)) (node (lf 828762948696850582) (lf 1117009269242888264) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967005335) (lf 891789696731086860) (lf 14967005335) (lf 14967005335)) (lf 3178789)) (node (node (lf 864779649745649808) (lf 981870487116922908) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 1117019166726733924) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 936845484885409812) (lf 15369543845) (lf 15369543845)) (lf 94567060045848))))) (node (node (node (node (node (lf 286725) (lf 116557561364504) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1035913683048071196) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1117024664687607914) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 891820483057057812) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 954873081225707592) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 8412616116499787612212) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 1103492970386636836) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 101165807681568) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456909) (lf 136355146457194) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 7822320309438543102010) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 891787497707831304) (lf 16040714443) (lf 16040714443)) (lf 17181819102)) (node (node (lf 120409073885339) (lf 136353132675096) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 8855419050058031251528) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040021) (lf 5682272791614206427148) (lf 2040021) (lf 2040021)) (lf 3162407))) (node (node (node (lf 1335431) (lf 136349911932956) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 8043600165833586163756) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1103464381473275916) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023753) (lf 828753600967917590) (lf 15504023753) (lf 15504023753))) (node (node (lf 112710479126669) (lf 112159514951756) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 8412697181293080428596) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 134701583417386) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 7231889380094826070054) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403111059) (lf 136349911056408) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1117019163908161594) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 828750301493461000) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3252619)) (node (node (lf 17594132365324) (lf 16643784728) (lf 17594132365324) (lf 17594132365324)) (node (lf 12550815914) (lf 8855392030659290234956) (lf 12550815914) (lf 12550815914)) (node (lf 120410617757850) (lf 7305631306099873546252) (lf 120410617757850) (lf 120410617757850)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 918833285130780683) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 1117002670293975084) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 16442179604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 136353669611531) (lf 385055) (lf 385055)) (node (lf 26391299260428) (lf 1117024661063729204) (lf 26391299260428) (lf 26391299260428)) (node (lf 130306155323595) (lf 134703328297022) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191877809) (lf 936849888971980842) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122309) (lf 1026919677798285336) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550840499) (lf 8412697187890150195264) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 7305703361494888349704) (lf 5704933443) (lf 5704933443)) (lf 3293453)) (node (node (lf 6375596055) (lf 810733701276532764) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1026937269984690260) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332622835744) (lf 7674737324360576057356) (lf 53332622835744) (lf 53332622835744)) (lf 3342667))) (node (node (node (lf 1122439) (lf 1080963975187660854) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 8043600170231632674868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 1103496268250480666) (lf 14027399367) (lf 14027399367)) (node (lf 1062978719843958954) (lf 882806692369694746) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695903) (lf 16643784715) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 8412697182392592056374) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1103512765488545886) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 999906881764573252) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 1035933474257109016) (lf 18143619768329) (lf 18143619768329)) (node (lf 134152566751396) (lf 8412634141893413404744) (lf 134152566751396) (lf 134152566751396)) (node (lf 46734747664404) (lf 7674755336560062316552) (lf 46734747664404) (lf 46734747664404)) (lf 3277079)) (node (node (lf 53330676293657) (lf 900805693824106524) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570650179) (lf 8855491117547673960538) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 101165807435796) (lf 15504007331) (lf 15504007331)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 16644104216) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1117018062383251484) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1103472077786349576) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007367) (lf 936859778536783892) (lf 15504007367) (lf 15504007367))) (node (node (lf 1400971) (lf 109960223260744) (lf 1400971) (lf 1400971)) (node (lf 25841543503907) (lf 1117002670830846004) (lf 25841543503907) (lf 25841543503907)) (node (lf 99739700883462732043010058) (lf 1103475378334548006) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666798638) (lf 936849888300892192) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14026940553) (lf 774704900767711256) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446929) (lf 8633977048683239768122) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 6124994647185017716744) (lf 1712209) (lf 1712209)) (lf 1949918)) (node (node (lf 8043492070650799079562) (lf 1035944469373550616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1080973869248675912) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 7674521151578461880332) (lf 52232909840411) (lf 52232909840411)) (lf 3309863))) (node (node (node (lf 1597579) (lf 918828891043889196) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 7379562415175108132908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 1103478675124649996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040039) (lf 7305703369191469744150) (lf 2040039) (lf 2040039))) (node (node (lf 112711552835717) (lf 1053954470104891403) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 1035926877187604532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 1103489672657010736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 882806693175001126) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 94564442800152) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 7822320312737077985344) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 7674566185375712411656) (lf 132505178595533) (lf 132505178595533)) (lf 3318163)) (node (node (lf 87971467575436) (lf 136354877718552) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244535) (lf 1117012568046256204) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 7305658327697637818380) (lf 53332690034719) (lf 53332690034719)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 1026919677798285323) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 8855392013067104190508) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503777987) (lf 134704133701652) (lf 15503777987) (lf 15503777987)) (node (lf 60480320978986) (lf 720660606935629850) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187979) (lf 1053962168901124186) (lf 1187979) (lf 1187979)) (node (lf 130303739125925) (lf 1116998272918487094) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 134706147213374) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952529) (lf 7674755355251759988778) (lf 17248952529) (lf 17248952529))) (node (node (lf 1237015) (lf 136351521865752) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1035933474257371200) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 882806691161735176) (lf 1745107) (lf 1745107)) (lf 3244303)) (node (node (lf 14966595743) (lf 1116991674103791644) (lf 14966595743) (lf 14966595743)) (node (lf 4362469408) (lf 1117018066141347924) (lf 4362469408) (lf 4362469408)) (node (lf 1859683) (lf 720660604922314772) (lf 1859683) (lf 1859683)) (lf 3293521))) (node (node (node (lf 1122313) (lf 900822189384204346) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 7379562419573154644020) (lf 1450151) (lf 1450151)) (node (lf 13490512009) (lf 1103489671583268896) (lf 13490512009) (lf 13490512009)) (node (lf 15906726093) (lf 7305793443383040573466) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 1080989263955099748) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1117012566569861174) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 6124949611188743929864) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 999907981276201030) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 954873077803057176) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 1117004871196311624) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827027) (lf 738667307118788620) (lf 1827027) (lf 1827027)) (lf 3195163)) (node (node (lf 87046201075363972919820304) (lf 1117002669220233244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 1053967664244621408) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 936836688792256532) (lf 1876069) (lf 1876069)) (lf 100064618266635)))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 7379508371979579588652) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 134702523547656) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 6493974572352735019030) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 1035937874518523976) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 1117004869854134324) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 1103489671985922086) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090831) (lf 828755800930730020) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 900805692213133336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333661712) (lf 8043735281518988918842) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750395977) (lf 7305586267904576503816) (lf 53331750395977) (lf 53331750395977)) (lf 17249018097)) (node (node (lf 1286173) (lf 119853210615832) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 1117018065336041544) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51683154018330) (lf 828747003226963980) (lf 51683154018330) (lf 51683154018330)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 94564442800139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 8633941012189639344172) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 1103496267310956556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974501) (lf 936849887629803542) (lf 1974501) (lf 1974501))) (node (node (lf 7527046280383705464964) (lf 981901276328181844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 8634103146174271488052) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1103503966308384816) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789599792) (lf 999900283486847014) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 29139004465171) (lf 136350984929304) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 8633977051981774651456) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360118984) (lf 828753600028393480) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3227913)) (node (node (lf 2214846491) (lf 6641602571436743295004) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 1117019165116121164) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312102422429726) (lf 7305703363693911605260) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 136351522545716) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1117012565898772524) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 1103478675795738646) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 6493992588950267789338) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695889) (lf 136354072313867) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 900819987475267638) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1103503967650562116) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107209818288) (lf 891809487940730928) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256524826167014998022) (lf 136351656099864) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6863008549520194945170) (lf 8486529200181396406336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794259) (lf 999900281473581064) (lf 1794259) (lf 1794259)) (lf 3178773)) (node (node (lf 1318945) (lf 7527109337371195686940) (lf 1318945) (lf 1318945)) (node (lf 140750441873584) (lf 1117021364676280404) (lf 140750441873584) (lf 140750441873584)) (node (lf 7181492323) (lf 101165404733460) (lf 7181492323) (lf 7181492323)) (lf 3244383))) (node (node (node (lf 79791760533807327459983364) (lf 136351924568075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 8412580087702768582708) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 1103512761327796256) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 828753601639006240) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 136354743804004) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1117018064128081974) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 7231754255613330292744) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 909835981346619454) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 1035937872303685656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 8486457146985404858440) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 101164465160204) (lf 1826967) (lf 1826967)) (lf 3178785)) (node (node (lf 864779649745649808) (lf 8634031075386093895708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 1080992560946430048) (lf 14161633475) (lf 14161633475)) (node (lf 6778552356) (lf 909820588183601172) (lf 6778552356) (lf 6778552356)) (lf 16644136967)))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8633886968994110799916) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1103492968507588616) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 7674566193072293806102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136196747268) (lf 136352864723016) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 8634031088580233429044) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 1103503965637296166) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 891813892295540772) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 1026906483658555416) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 1026922976333529146) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 7674539163777948139528) (lf 62128917192777) (lf 62128917192777)) (lf 3187075)) (node (node (lf 18143888187405) (lf 125351037239320) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293658) (lf 1117021363870974024) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245001371) (lf 7674539165976971395084) (lf 122610245001371) (lf 122610245001371)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 136350985674796) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8043681230626878980140) (lf 11611185285) (lf 11611185285)) (node (lf 12027628456416746422278) (lf 134701314785300) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040049) (lf 7453367393773962166294) (lf 2040049) (lf 2040049))) (node (node (lf 385041) (lf 1035944469373550603) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985633099788) (lf 134703463465030) (lf 43985633099788) (lf 43985633099788)) (node (lf 17248952559) (lf 7453376409769309945894) (lf 17248952559) (lf 17248952559))) (node (node (lf 46731190542357) (lf 918833285130780696) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 8043735284817523802176) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360086160) (lf 6494019600652427411464) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178765)) (node (node (lf 2080595991) (lf 6715425576528734748700) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 8412697198885266473044) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1827023) (lf 909828289194442764) (lf 1827023) (lf 1827023)) (lf 3162443))) (node (node (node (lf 73735) (lf 954863185889493046) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1117019162968637484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985364615176) (lf 1103496267982045206) (lf 43985364615176) (lf 43985364615176)) (node (lf 129207851638955) (lf 7674593216869081333786) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 126450683084811) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 1117004869988352054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697804) (lf 1103503967784779846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 64877763379250) (lf 114361557975102) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12282224791) (lf 900825483422728216) (lf 12282224791) (lf 12282224791)) (node (lf 29140413874196) (lf 1117021363334103104) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569875) (lf 7453367386077380771848) (lf 14698569875) (lf 14698569875)) (lf 3293461)) (node (node (lf 53328528777241) (lf 8486367050803601473564) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 136354072363098) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 738678302235164692) (lf 15369789635) (lf 15369789635)) (lf 3162479))) (node (node (node (lf 900799099506311300) (lf 136352327270411) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515685) (lf 7527172400960118521908) (lf 1515685) (lf 1515685)) (node (lf 1712329) (lf 134702523777060) (lf 1712329) (lf 1712329)) (node (lf 8855504637150434525356) (lf 7305703374689027883040) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5436088337) (lf 136354877718539) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 1117024661197946934) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 720650709317615624) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 8191264204709729747014) (lf 2105581) (lf 2105581))) (node (node (lf 102815008792731) (lf 954875276826345496) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167352037526) (lf 981894676372734024) (lf 101167352037526) (lf 101167352037526)) (node (lf 14161600663) (lf 909804095509004300) (lf 14161600663) (lf 14161600663)) (lf 3195173)) (node (node (lf 105563922088080) (lf 8412697168098940895260) (lf 105563922088080) (lf 105563922088080)) (node (lf 46734412128323) (lf 1117021365750022244) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 107764488110100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965375057944))))) (node (node (node (node (node (lf 548869) (lf 119856096296984) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 1080949679992864796) (lf 3422855203) (lf 3422855203)) (node (lf 55531042054213) (lf 134699301371912) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 909834881834975252) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 614411) (lf 954873077803057163) (lf 614411) (lf 614411)) (node (lf 1515657) (lf 8486403092794760036404) (lf 1515657) (lf 1515657)) (node (lf 58829174317131) (lf 1103496268921569316) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856897071) (lf 882806692772347936) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940557) (lf 136355549077616) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 900822186498523194) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 936823494652624904) (lf 14966972615) (lf 14966972615)) (lf 2097390)) (node (node (lf 120409073901723) (lf 981901273039798296) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 1117012567777820744) (lf 12953526455) (lf 12953526455)) (node (lf 2040009) (lf 7231799293808627335180) (lf 2040009) (lf 2040009)) (lf 3211559))) (node (node (node (lf 1597575) (lf 136349911056395) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 1116992774689177644) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289221) (lf 1103472078054785036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 7305658333195195957270) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 1026932874287022156) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 8855419039062914973748) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 1103503965905731626) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 828759099599880230) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 810742494416699416) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 1117021362931449914) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 720650711330979848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260675)) (node (node (lf 88521223397517) (lf 1035953265466703896) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550815898) (lf 1117009269511323724) (lf 12550815898) (lf 12550815898)) (node (lf 999919527894007962) (lf 7674566187574735667212) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277119))) (node (node (node (lf 2483200005) (lf 918833289358835764) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1117004869317263404) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512067) (lf 134703328296980) (lf 13490512067) (lf 13490512067)) (node (lf 61030076801099) (lf 7674755344256643710998) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647199) (lf 136353670062164) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 1116994974383554614) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 134703462531134) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177937) (lf 7305793452179133595690) (lf 16175177937) (lf 16175177937))) (node (node (lf 83417800140907063963435012) (lf 1035926877187244056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 8486484164185122619456) (lf 12148170915) (lf 12148170915)) (node (lf 5704933395) (lf 7453277314084833198088) (lf 5704933395) (lf 5704933395)) (lf 3326221)) (node (node (lf 6375858207) (lf 8412526031313100505116) (lf 6375858207) (lf 6375858207)) (node (lf 4362584112) (lf 1035944469373648980) (lf 4362584112) (lf 4362584112)) (node (lf 6510329888) (lf 792716001010696212) (lf 6510329888) (lf 6510329888)) (lf 3178833))) (node (node (node (lf 1237127) (lf 136351656763446) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 1116992775226048564) (lf 12416508069) (lf 12416508069)) (node (lf 14027399367) (lf 1103472079396962336) (lf 14027399367) (lf 14027399367)) (node (lf 1071985919098699946) (lf 891813891624452122) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 16644137056) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 8486484158687564480566) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 630578715964833800) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1071964475802632260) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 1080969471201902616) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152768102564) (lf 8486421118188385828936) (lf 134152768102564) (lf 134152768102564)) (node (lf 5704810516) (lf 675616911396077580) (lf 5704810516) (lf 5704810516)) (lf 3293463)) (node (node (lf 53330676293649) (lf 8412616103305648078876) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 1117021365078933594) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 87965091233812) (lf 15772442819) (lf 15772442819)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 16643194891) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1117019161894895644) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 1103473177297993736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 7305604289999667413014) (lf 15504007335) (lf 15504007335))) (node (node (lf 1663115) (lf 109960491696200) (lf 1663115) (lf 1663115)) (node (lf 58826892337187) (lf 8412634130898297126964) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291179273090748661770) (lf 1103478676869480486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143398363182) (lf 891800691847708704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 810733698323546136) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 8855337977568157040698) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 6493929528659879837704) (lf 53331750412361) (lf 53331750412361)) (lf 2105593)) (node (node (lf 8043618172539944263818) (lf 1053958868151468056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184565) (lf 136352864403528) (lf 136902151184565) (lf 136902151184565)) (node (lf 50033349713947) (lf 6051225687487578062860) (lf 50033349713947) (lf 50033349713947)) (lf 3326247))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 7822284272944942678060) (lf 11611185315) (lf 11611185315)) (node (lf 7822338331541218279556) (lf 134702523580428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892553) (lf 7674638250666331865110) (lf 1892553) (lf 1892553))) (node (node (lf 112711552966797) (lf 136353133158476) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 1053941275965521972) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 1103490772168654896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 891813892429758502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 945853788618670227) (lf 1026915279751708696) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953460881) (lf 8043681241621995257920) (lf 12953460881) (lf 12953460881)) (node (lf 132505178579145) (lf 828752500516749320) (lf 132505178579145) (lf 132505178579145)) (lf 3326211)) (node (node (lf 10537353356) (lf 1080992560946429976) (lf 10537353356) (lf 10537353356)) (node (lf 35738356244527) (lf 1026932871938179148) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 828755799320117260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 1053941275965161483) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1117009267363840044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 134706147213332) (lf 15503843527) (lf 15503843527)) (node (lf 60480320782378) (lf 7305631313796454940698) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1187975) (lf 1080983766665396314) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 7527172402059630149686) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 1103490773510832196) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248952497) (lf 882806693846089776) (lf 17248952497) (lf 17248952497))) (node (node (lf 30238247673875) (lf 900819985864507416) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 1053947873035288640) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 891813890416492552) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 10671579287) (lf 7822239228152575868956) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 8855473099850629562452) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 738675003700232212) (lf 6913040483) (lf 6913040483)) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 102263910301754) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508041) (lf 7822284277342989189172) (lf 12416508041) (lf 12416508041)) (node (lf 13490512009) (lf 1103490771094913056) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 7453376403172240179226) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 1080989262411497483) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1026920777310273590) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 6493884492663606050824) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1071965575314260038) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 981894675969933336) (lf 50031738724379) (lf 50031738724379)) (node (lf 65425170161703) (lf 8043735289215570313288) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728711) (lf 747674506507747340) (lf 1728711) (lf 1728711)) (lf 3244315)) (node (node (lf 87046201075363972919787536) (lf 1117004868243521564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 1080989262411497568) (lf 13624729795) (lf 13624729795)) (node (lf 6778798148) (lf 101166075904020) (lf 6778798148) (lf 6778798148)) (lf 109960223064075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 7822230229749414133804) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 134699301715976) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 828750302432985110) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 1053952273028038728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8043735278220454035508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 1103490771497566246) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090799) (lf 828759099465662500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 954848888546885656) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 8855392020763685584954) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 7674521149379438624776) (lf 62127843418185) (lf 62127843418185)) (lf 17249018049)) (node (node (lf 18143888236565) (lf 1026940568519524376) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 8634112164368642523208) (lf 1531963) (lf 1531963)) (node (lf 50033282596890) (lf 693631312589963276) (lf 50033282596890) (lf 50033282596890)) (lf 3309867))) (node (node (node (lf 1089541) (lf 1053936877918584843) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 1116998272247398444) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 1103512759985618956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 891795194289569814) (lf 2040037) (lf 2040037))) (node (node (lf 7527046286980976582794) (lf 116557293027412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8855464075059188760628) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1103512762401538096) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583957040) (lf 1071957877524906022) (lf 7583957040) (lf 7583957040))) (node (node (lf 46731190509587) (lf 819754091852234776) (lf 46731190509587) (lf 46731190509587)) (node (lf 8855301943827497320592) (lf 8855337980866691924032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 941365585509941392) (lf 7305658325498614562824) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681)) (node (node (lf 2214846487) (lf 7379472334386467536924) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148527) (lf 1117021364139409484) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070927) (lf 7674638245168773726220) (lf 14967070927) (lf 14967070927)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 136351521865739) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1053936877919010860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 134702523662358) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 7674584209669826576410) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 136354072715354) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 8486403093894271664182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027697860) (lf 1103512763743715396) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811091) (lf 7674737344151785357360) (lf 811091) (lf 811091))) (node (node (lf 10256632915856673923078) (lf 1026922976333217816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1482805) (lf 8855464081656258527296) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 1071957875511640072) (lf 1728707) (lf 1728707)) (lf 3195157)) (node (node (lf 35736342749213) (lf 1116994972638724124) (lf 35736342749213) (lf 35736342749213)) (node (lf 140750441873568) (lf 1117024663211212884) (lf 140750441873568) (lf 140750441873568)) (node (lf 6913024067) (lf 84666556301332) (lf 6913024067) (lf 6913024067)) (lf 3277151))) (node (node (node (lf 9740205138888510980100) (lf 136351925231674) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 8486367063997741006900) (lf 11879620745) (lf 11879620745)) (node (lf 1646789) (lf 1103473179177041956) (lf 1646789) (lf 1646789)) (node (lf 15906676941) (lf 7305658338692754096160) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 1053968763756265483) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1117019163639726134) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 7305541231908302716936) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 936857579513495614) (lf 2105593) (lf 2105593))) (node (node (lf 85232590831888008332066826) (lf 1053952271081603096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101167352135846) (lf 8634031099575349706824) (lf 101167352135846) (lf 101167352135846)) (node (lf 1630359) (lf 76969974857740) (lf 1630359) (lf 1630359)) (lf 3244321)) (node (node (lf 88521290514576) (lf 8855392004271011168284) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235375299) (lf 136355146186848) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 101166881308692) (lf 15369789637) (lf 15369789637)) (lf 16644104203)))) (node (node (node (node (lf 1335429) (lf 85771235885084) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 8855247897879028072492) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713432342661) (lf 1103496267042521096) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071983720075411622) (lf 828752501456273430) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 136352864206859) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204361732267) (lf 8855392017465150701620) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 1103512761730449446) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194287) (lf 936849888569327652) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127763) (lf 1035913683047514136) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 1035930175722487866) (lf 16174686383) (lf 16174686383)) (node (lf 53331750363153) (lf 6051252706886319079432) (lf 53331750363153) (lf 53331750363153)) (lf 3195139)) (node (node (lf 17594132414484) (lf 126450683084824) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820228122) (lf 1117024662405906504) (lf 34088820228122) (lf 34088820228122)) (node (lf 122060489244874) (lf 6272613637970259607564) (lf 122060489244874) (lf 122060489244874)) (lf 3260721))) (node (node (node (lf 4630585349) (lf 136350984929291) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 900814489917128748) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 134701583253524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974473) (lf 7674728322658879438870) (lf 1974473) (lf 1974473))) (node (node (lf 647185) (lf 1080980467862077524) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 1117019163505508404) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336164282380) (lf 134703731900490) (lf 42336164282380) (lf 42336164282380)) (node (lf 16175194321) (lf 7674737338654227218470) (lf 16175194321) (lf 16175194321))) (node (node (lf 46730922074117) (lf 954862082686615576) (lf 46730922074117) (lf 46730922074117)) (node (lf 3557187603) (lf 8412670166292385923136) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823225868432) (lf 828755799051681800) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195149)) (node (node (lf 4228112411) (lf 7379508363183486566428) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 8486484175180238897236) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826975) (lf 936849886958714892) (lf 1826975) (lf 1826975)) (lf 3195211))) (node (node (node (lf 188423) (lf 981884783653765174) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 1117021361991925804) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 1103512760656707606) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458690250) (lf 6494019610548032061466) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433735) (lf 128649974775819) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 8634031089679745056822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062962225558880396) (lf 1103512763877933126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 891820490707484740) (lf 2007267) (lf 2007267))) (node (node (lf 819742003734659206) (lf 954868679756480536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557064724) (lf 1117024661869035584) (lf 3557064724) (lf 3557064724)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (lf 3162391)) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8855464095949909688410) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 747685501624123412) (lf 15369789603) (lf 15369789603)) (lf 3285391))) (node (node (node (lf 1138699) (lf 136352327884864) (lf 1138699) (lf 1138699)) (node (lf 1351817) (lf 7822320306140008218676) (lf 1351817) (lf 1351817)) (node (lf 14027399305) (lf 134701180764196) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 7453277327278972731424) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 136354878021734) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 7379562422871689527354) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 792708304429285384) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 8781560015069509140550) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 112156629106712) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617260679318) (lf 8412697192288196706376) (lf 100617260679318) (lf 100617260679318)) (node (lf 14966907031) (lf 936825693675880460) (lf 14966907031) (lf 14966907031)) (lf 3227941)) (node (node (lf 105563922071696) (lf 8855419025868775440412) (lf 105563922071696) (lf 105563922071696)) (node (lf 55530505150531) (lf 1117024664284954724) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 108863999754260) (lf 1892455) (lf 1892455)) (lf 100064886702104))))))
set_option maxRecDepth 524288 in
private def p33197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe3f4877c802f1cbc00b472b8e56005a393c727002d1c8e39180168e3f1c7c00b471b8e36005a7e4c0f500ba3f221ddc399037e0bb41dd4f85823e017c7c24f4f811a3d3a7a6c08d1e993c6e0868f1a894f023c25340b9811202e205ac08901690d9637983648953023c25444ad811e12b2132c06904c90ace04682b28557023415542ad811a0ab2157c08d055d0ac604682b088a301ac228415f80ce057a03ec06500f902ce04480b28163022405840b7811202da2fec6ef0bf915ae378856a86c71bcc1b143678de60d9a1b0c6f306c13c3e0458f0e831b022c0c6418b8116062a0c8c08b03213cee3798f3a9e5f01447974f0780d23c1a813c6f50db9409633b87009f933f2403950238bce00d27d6c0f71f5940861e887010cee0e34127501f832a07da80ec0670396057a80dc67b05b13e5617380fb078a0c3a3c9cf950f25406635f853ca02f07340fb50158cde0b6a809c6930e221c2a3d4c7d90f511e261e087890fca1e923e2c7ab0f891dae3f3876a9f87020407882bd0086025a3c6c0171f861e32808c08b03a240327dacfb505353c7e0288f1e9e67163c36e425980c209623a7c0651e65032e3a780caa01f044c27d80e8a01b044c805c4fd01d13f9600b8fe50e8140267d3809aa00f0c740745005863e03a23adc7df0eb5400e22c90018d5e14927ffc0850e493ff63d887309ff706540fa4f8f9f1e032a7fcc7b30f7f1fa43df4ff7811a0bdc07444ab811e12aa3a4c05d01961d243f3873100ee00147b7432d865a03a23dac10f03ed1d3606587490e9a1f9c3f287310f6a01d4003843c9fe3032c3a4874d0fce1f9439887b51fe210f2257c08f095d3fd603482f901d13fce22d85229fdf06fc0418fee9fe3001c03b4f7986da3de27f7c11f06da1c927f6c03901353fae39a87949fd31f1c2924fe78da214f23a9c75301953f963f287229fc7032c3a487e70e6201da7f0c05d02ca05527efc7350f953f763a480ca9edf3dbc12c4fd780ba3f5a7edc7350f393f6607a807b80ba01ea7ebc03d00e53f560b280f505ca3de27e9c05d1f0d3f461e283129f3717042944f7980ba3e6c3ec878d04ae00440028f789f37017439c87671f353e3e7c7825a8f4f1f7c3d34f7f81963dfc0f74721802e032c390871e8f2f1f643cb4fcf81ce14f27e5c1bf01063f2a7e6c20b05b51eee3d587ba9f970eec0ba87a90fb21dca7d3cfa701951d2e3a580ca8e530e64065872902e93f267d881e89f8f0174076809700ea3f1639a8740852f021414b4fab8f9e1eac3a349c9811204141688faa924324844a48a9d027a2722490c921027605044fa4921931e050c4904fc38fb21caa3a8c75101953f0619e835a9f7f0e1c1ea4fbd85060dda7ddc28307b13ee627f80e88f0b04043c24fb7867a0d627dac0cb0e421e4a3c8c7e70f213ece3f287889f631ddc39ac7e50e693eb60308fac8e4b017c3924763822207f2392c0cb0e9a1c943b181589f5f09f416c4fad807601ca39fc7e90e7d3dae7b583109f57014c0584fa98fd21e4a7c7cf8f0f113e7e0308f9e9f4f1d243f3873c9f1703c415e83108f0b022402680b08e5b01340d7471d8f0a1e3438e872d0e621ee47c54fa58e9a032a7c5cf8b00ed3e8e3f287b49f431e343ec87b89f3f082412c4f9d87c611127cdc0730006054a7ccc097061e3e5e39f8f958fd21e6a7c9c08f09f203a27c6cf8d01953e463f287629f1f1f943a64f8d8e9e3cf40a947a18e5a1e827c5c007087d1d7e3f3875e9efb017c7be4f8980be00f407a81651f0f01cc7b4c0cb1ed21cc23b8c7df0ee13dd67ba87849f0b06f40a94f838fce1e123b6c7e90ed91ec63f387b08f87032c3a687250f6a10f2394c76d0e431fa43a5400982ee1db43b887210e521d2c3e180cb001212327c0c77503d53dfe7b48774831f022c0c74f7d823e3dee065874d0e4a1d8c0aa47658eca1f7c3c54f7982a601cc7bbc75f1eeb1f9c39847578fd21d5a79cc08f1e713dce396878c9ee317443254f6f8f1a032c39687508327022c09281929edb0c3c7b5c0cb0f323da63f387489ecf143426b4f658116064a10ac7110d321c1a109c213042a1baa7b1c51d0b853d860ee85c69ebf02942704f5d82de067a7adc6f306860d8a7acc5430b253d5e0ef83c89eab0e9c1d4835105590cd67a886ea86430cd419080e89ea71ae43804f51805e00c42f54f4f84320bfc15641e1861a07841e64f4d85fa0ab27a5c677084a135a29fc40f002e1eb43f3871a8a6b14d406a853e8af315fc2bc812e9e470fbc7914f49811e14041f784ae9e8f1bcc1c683609e8b1e643d1c7e70f453d0e38987009e830194084807c9e7f1edc79ec7df0ec91836228860d0dd53cee1a28360841f036c0708034841b083410786ea9e73140c2574f378df2162279ac06502223cce23f807c9e6313942934f2f82123cb6032847900f91f463f387d083ff033c06e81fa83f307fc06881f89e5713f429e4f29821e0cda793c5231e4b1ec43f387c69e47023c28084a69e3b023c1f48f1c9e4313ec035845f07ce114278dc4fb1e353c7e032810d08ea01f278ec4c309f2129a78dc4690a793c6637087009e2f12242c84f158912193a789c67b0e013c4624485969e1f04b40c64f0d8aa2154c01a4f0b86161ada784c341075a0e6a783c21105fa0992782c30b057d3c0e28b851d1761) (ReplayFast.packedGroup 6 0x6ba6cec19d032e36728c6c3030d69462e2a185629baf375c0ce8d96a313065c0cc8d768b1f163c2e686dca30f15542dc85a6a30b015405a518385220e6a10cc21704321baa8c0c08505c61d4238dc06104061c6a853c3e7214d45fe27883e30c0a11128bec605088545ee88584aea2f3021c27787dca2ef0bc40e38fa4a2eb03c407d8ceaa2e7080c1155171820a0b2405a516f8c8a0ab28b6c10f039a03a28b5c04f00f9229e2e885f2910345ac4408407114d45ae2048403112145a625a84b31af1459e18583c6a1b7436c21e51658a121c128b1c111020635fa8b0c039096a02628aac16322a9457e39e8096a2bb150c78b503fa07e1d02874cfc5012d1b4e076803921d214dc0ca86d2a2b719b4330515982563d928abc71f0e653dee02f8f7a9fd73fac14b51558232066c0de90370ede05d28a9c057006945462f186ea8f270b8c1878793052d453e1718205056e0a6289ec5012279453616981050169452e1a583a4a29302bc0d851478b9e17c28a2c32307b5450e11d8360a2831c5c380513f8cd21c0289ec3ef08a11c5633c8700886f1c54380442d885a008421b513b861644e628e86b6a26f0e441b3513580aa132c1f4842ea2670cec1ac5131868a0eaa897c54f0ad544b60408085220d44ae1248364a2530d141b25127830a06ba892c4250ad5448e1218366a24310942fe511f854a0eaa88ec5db0cbd446e24e859ea233020c04390f4a22f1bbc81251158e321c02889c1e50b9544462ef85dd0069443e0ea850d0b9523f62a7859e915722ac38788fca21b0614885c5550b410cb618d832ca2131a7c074510786160b0246ec24306c122ae45588dc91970a9433048ab9156232c45ec5b90e1122ae4558083010e43d445e90f98de21c0247cc2a5074923de19e83a0915722ac87c88f891d3082c15648aba20a22ac336867711ee440c4745105810e020487e5103810e021487b5101871a0d9a87fc32307a943f628c84bca1f7077c0d050f9810e0214338866911d223dc87bc5d10ca143d62a18596a1e701843dc8fa31ee63e940068258a1e3021c27887dca1df022408180e8a1db015405950eb87320f02874c11103f5439e39f87b2a1cb10fc871cffd00ed402e0e6811120153e7602f8f9d1e7e0562870c75f0e79437e0ce8096a1bb178432f50db9ffa01d286cc04d0165435e092901ca1ab16dc869c5550b3d43460e781250315433e33d84de8b37166c78750cd839e057a7e4c3c503723f22865c1c306da054a864c0f3008a12e404d50778cd641da863c73100ed408e3c682589e0300f403b4efd8bd2408a77dcefd09d213cc77d4efd9e02139c77e50c58c2e1baa861c5eb0dd5430608781fca17f038c0fe50bd87e60fc437550bb839607f285cc7bb08791ca604282ed0e513ed604282ed07323ed2395c7830e5542de1e98700a16b13ec22850b389fa42c623f853ca15f1a7438250ad8a861642855c2031fae3dd412b50a986860d82853c46308a1429627487dca14700e422d84b900ea42867e28098a13f074c0af509d8cda199284dc6ad0d15426633490978d26198a84ac3230f09424e07181f48da712c404c46cb8da61b2c38050918b9e17ca847c0ed007201ca846c0e70a6d422e3898706a11319cc843c7110e0142161cc81bf02e9420e1a583aaa10319d416e507f8ce61c02818c205053240c4116507d8bc2199283dc3df08791a5634a80e8a0f30fac21950778bb6199283ac7590e8141ce33486649f633ec40f5504582024112838c4b9013141be0aa8f3d0e4d41ae834906aa0db13ec29b506b820614f2834c6cd0d8e1c02833c33d073541961f3842ea0c700cc218506186820e727c0c7dd1f013fa63ee8fe8a0bf1f5c346505d856a02d282dc39702e94166106824ea0af1cd403b50558a120f9c22850538de61bb41ca505187be10fa827c66f05b141360de811f02a9412e1f38463086541263e38522a08f19b43805045809a410e241807ca08317ec219407b8e6a01ea81fc73500e540f61f38432a07701cc81cc7310ebe1f9281bcf9102a940d67bb807287db3fac03b43eb87da0fac375503380a60b5426a80b4a0631dfc3ca502f85ca40b60788043057a3e62815c1110a6d40a6202900f8a2e12ea804cf9102b1400e3c58f3d02b13fce7d982569fdf047c0ac4009810e00227ccc0811f313fb604090089edf01847b74f8f80c23e3a306c06b0c193f8607f90028e3b018c38e4f89836e3e227eec0f91fe53e6e2748f9a9fa30b9c7e84fd589ee16d27e3c2f11fdd3e762778f9c8fd302047e347e780d6403a3f2c1b71fc11f8e0db8fd48fc302047f6407780ba01da039c05d00e501e602e807880eb017403a4175810605d212bc06104ad026e040809a813b020404e4299810a0a620bbc08302ed05e604181788883018c220443f80c610fa04bc081012d123e043848e887b018c21e444580c61112221c06308850976030825c84b7018412d415980be05620aac05f02a9055e02f815682a7017c0a9448d810e1232248c0870921026604080988fbf146425d429b810a0a6a249c08709251c8e3f287228eff1f943bf47598fca1d623eec7e71fb91c6e3f3871a8fb71f9c3ee47bd8fce1ef23d5c7ab0fc51f663d587da8f9f1eac3e747af8f561eba3ebc7d90fc11e0e3ec87828efb1f7c3eb47798fbe1de238fc7e90e3d)) (q (ReplayFast.packedGroup 6 0x1cc43d8843ca3b301a40328d34a1cf439c04c51d7804e00642fc8432a3ab19e47a151d38282159a405c8090a3a202a8dec385237947467ed83109c2f372470b8d0100ce01948e7c1611a21385e0338dc900ca34926e4ce1702ca059c6e44e179bca058c70b51cda00609728e5cd1702c2341a8e4c66b0951471e0b18e3490bf0384067885ea38b033c07091c3a0d214f28e0c1850355171637c85c4a37f04647bd4dcb82ca059c6e545c58c8216142e251bd80d2019c1a1837a8b8b03840678027003218f431b853d086646f48df81d501c2033c29e806b00ca3bac6a98ee308ae171444651bf80ce019471a8d5302ca3a328dec5c3101146ee31b8432a37303840679018a36f1cdc3db8459087a001c03a41579eee055a8dac2e51edd1c7638e8258a3671b94374821aa3630acc8d7c34b074d46b610191ab85e6096282bc52320ae1f2a8d4c04d020201f2107c20f08a1469e2848450a34b178433350af8e2242ba8d1c0e501aa07f28cdc4cb23330fa425351898236066c0bb507d85d203c47d24fef8b1a05e2773c1bd1fdd3b2602f81c50ea10fde2ab83f70dd53b1e175825c9d4b070c0ac4e5f892a435272ac9f30dd5394e057867b09b92a6e0ed83c893e7141432b83f70951271e4e38a9b123a05044f94a9b8276050c4c549c7928a271c09e8a9a8d331a643824e498a9a1baa6f3c4070aca1b5c2f94de18db20d726ecc4071ba317442f74daf8aaa167c89e85809b3f10142f74d858b9e17ba467c095098123261a4836491731a042ea864a914b19ec05782da911f023c046907c90e70c0c359486f9dce355c22b8eee90db34d475684571d5d21767518eb10c923ada411c823076d20ae044808d0cf2092416e482381120234191880584760b5a26dc23b06cd0ede1db84db10ed1ffe2d485c889b70edc03f863d105621cc43780db019a1904436853d0a3a02240468dbf1d8a0ae415d8ed304f23a7a1dbc80500fe1ffc1a084db10ba0edc46b88410112022c41188b30112022c04a816f1b29217606d80cd011e022442e89050cda137c6c284dc90bb210414883b711ae022404583a102de208e0d78828903f089415f44db900a21043ff834100fe231c40f888f10ba229448282910e2622d447f87070cfe19342e888f50cee242c47380db019a136c312853c89b7023c044808d09b6208c20e851d114122d637a85d50db92296047808d0cda19942e685e10dba1bd447f485d900a207c04780890ce61374339852f10b9223e047808b0a82150c2d288d690bb210406c808f011a00ac35f8663120a0a446cf88a1118e036c016801b011a18ac31a88ff08a223d421984071d923b1c3028ea4903f201403f80db019a207c42e863f0a75222e15e8dae90bb01fc4028841103e239c42e863f1215217645988c7011e00b400d808d0a32208c482907711ea10d42048ee290470a44762481f9166231c47380db019a00b400d885d114120162c291950b0e205440288b9111e232445288198a86201e2018560900b37644038804902f14542e148078112022c2e381d5035120162c28dd90e2e01fc06d80d7019a201440f858703ee201c29e86d107b5201e2e18817011e0224016801b0a3a145441188190c6219cc21984da900b01fc06d80d7019a46542c381f7233205bc4648805116a201c4458dd103ba04f4467853d0a3a37b26ecc717106316a4384480581ae033441881f71009375628b86b09ba7173c36e4dcd811e022c2d14d879b9a36342598d869b9b12d425b8e3e90d7147435848638a32170a40ac08f0112205423e847709b1205606d80cd011e0224016801b102a10cc26c84df10bf1b1c29e481581b6033404780890cee18c48cb47ff90d61ffc8ca885e8fff1ffc8c7881490bb14dc217851508063b8a3ffc86301ae0334045819502de161442e87ff03ee077409e8dcc9ba319a46f34dcf881217ba6cfc62b04c9365e33887009b2316a42d34d8f9bca37540cc8d7480ff0e4c03f4d858de2106c38087190a792336044808d06564622424c33b103b04ec1ad481b86760d6a409cd851b220db46cb4805903a2334148808d1c9220140cc819b1bc120167248089011a35c40cb8d9e8ffb122432543b7811e022c1db47f98ff2204c3fe81431009204e09e813b10911fe63fc88130282206a03fc87700fe463c8cd88288feb174414884890ca109d62a180938282158a03fc089011601fc414838d10b21fd413a88410126023c044808d0116363c11288f520ee24141488d93057a397a6c7c089011a022c6c78e53057239523fac38d10b20ee610e8fb6876f153c2d242758112023404582d701270f3c0d6407f80fe024c044808d01160e344088859027635a46e782bb1ba1024e044808d011609d41c6881110b204ec6b48dd30572374203fc86b06820e741db83b91082022404691a1102221043fa83c3011e022403f808d011609d411d82db10b219bc33d813b120a22cc6b48dd91ba6024c2438f6ca3430c8c16b519f8e261c228cec5a90b25182e30586eaa33705bc8ca88d6a31319d416d4e49811202340458d931c9206746e8509785223922726c5d90dd5379e047808d212d375e2e885f09b47375c8c48de70336368a6ebcdd71c994666044808b1c9636540ce8dd4a32f14f426e5195811e022c8c351938de61c028c8c089011606b28c7c0890116) (ReplayFast.packedGroup 6 0x3af404384e51a2a47cc7498eb905ce3e2268ac2831f5d143e2b48119032a0a5c22d8d29033a059c035850f1b760a0c6da88e1a0723eb2287c821052e15a428787f385063452287c50f1a82033c00c80b301ba008c0c6845b00d6132c2ce8ef90b8213a43f98d368a1f35040678019016602c433d81b702ce03d4035845309ae480c3808d451a6e143c27584e50a223bfc35e88e09a8b021c7bc8ef49a8301ac17282f11da934de0db816701ea00ec02d8f869a53065c0ca816701ea01ac067806900ce016c00c8d991cb6399c7078e6d016606dc2658e6f0506021c2728e611f5a0b947b44d1590420a5c2b4816700d63bac682cd1b1011208641081b700ce01ac62d8cf788a64712410c2970ad2059c07a803b08a6038406785370a7a12c467b8d05104241a2667cfc51f592086229806b00ce1bbc9018c5b199e30c40d88119033a355c20388209a0b038406784530a7a14dc0b3806b00ce016c263906918b6336404386d10d7e32bc66f84f1241d33de07080cf08a614f40358069192e41a214bc06500d6019c68a85691a9e341469481b7023205840aa8f910eee114c7278d6301fa346c0f58195033a0a5c67b4d1b8b823fe214bc0fd00ca01ac0338d15036e04640b081550ece1e8479e80691a6e033c02d801901620ad414b8d4123ea0b2428e85111a8a1fcc17280ca852f03f4032806b00ce34540db811902c205547c887770ec23ea40348d3701ba008c04282eb04123dec14b850f072e07ac0c581971a35393e07080cf1c9e14f28fac0cf003202c415a806900d6019469b82c91a8a0b9407d83109ab306746ac51f3819e006416580b09c9f01940358c1b20d1358604282090e3d356607780989a0b01ac03280671a2a046460d845323ee0f4468291f31ac534168fb806500d6019c68a8d59038601a469b83cf1a8a0b941b68e0b01fe34143928fc70102346c0d38cf69a0b01940358c1b0a1e13942888d6111c234148fd4e0b81ba033c0fb4e058082066c0a4485b8dca15aa2b4c56910b634f622986f910bf478c2c4485b81c2033c229885b0a7a217c0328c1520d1216e2b4885f10b5344e1728d3c9a0f019c0328d1308aa345a451c4531145216e032885b1a0d34f61758d3c90bf381442f856908a6382c07080cf0a7a1b3479b8f190ad5382e8fa84531c9d3816702845b23ea01ac705521f86da1f8a7d8cfb100e5217e702845b23ea114c035885f1c15487615e809a9c0b47d42b4806b1c09486e2d787d90ed147d622c84570ad2114c8fa91c51c1148661e890f8a42f1d4c3ec85aea427080c12b460785223c222b4c4532426181c79b856900d6019c2d48580a427484c90ac45324064712909ce012426019422c8d00a42701ac6ff521183be172a907c0f705ca1f747bd8731000601ca906ccdb08b6333a905c2091edd4826112835ea40f0bac7cf4907920e0c2c43d52058cea1c0221dc2e504060af47f6809b08761d047d98258a407009c00c86f10dde10ca6b2cd65096e33ea45dc185235d228e44088a3080a22ea8fcce8d08b23a228dac14f11c5181e0a791f911c5048e3db8fa31e7a3e94005815482430b9402d874b236a1c7c30386010242048c36e52018de247128ffc7bf0f0d47f61788f78a3f744548fb51f99ff2170a8fbc0dd019e07f28fac02700321bc43778433188d47ce42f8700a3e300e47c351ef9dd647b622b8ee2a083009c00c90409c9f0384067853d00d632f48344da5a07e02626abc19d1aad36666cc8e4f033636926ccc19d032e36628f5c5f90e0147a603580671c36058c6f551258a9a44928f3c49d0cbd479633d80af09c13fe628e8ff9029e241a872c20323693fe638890e4891b0f8c8bf8ff9091943960a790e523b2478e2a6856a9a0b03840138d04a3b3114c2c451bd87c612327bec1bd1ef946ee3748580a1cb009c00c845321ca18d421950e588a6385c87c5075907a215411288f09c6308942fa4e17804e006433985f90861355e04c907502913416339866909511fc60328081010e1fc467884cb1aa1200e3f58f7a8b8b0bcc1728d570d82350a0a7c5c50df2053c2c2845300d6019401380191006353c8dd91e09007114c03280270032116422a880290cb47846a7486190ca21820a7c14f0c8220020a7c6f9029e340e06e80cf03fa0952476c015000a439244cc33b1169053e2e2814f1131236619583da917f116c71d48998c8218f44058800900746ec6a641d99012202c28a86731005053e38b85c50dda01ac03380650df2053c8de85850b0e076438091d710b6226445b84551a9d22de0328d4c9133116c0b18e3090b701ac42d845908b6381242dc06b00ca341422a8d0284ab019c0328e1683b3019c032888d110a210c0a081d91b9234020ecc1d50b8d053e2c286f900ca009c00c91d90c6e07643208433029e223445b91e511b1053e32080270032171431b84330df2019c032805b0c5a22fc3f7885b110a224444a863d04aa094c44c85210a2634446a68151029e478a45fc51d0c7a019445f91e511d9219628e8864a3cb101c6a651e3881a100439041d98b8a03e48ec86370df2019c01380190b0e10cc8f187ef111a216c316863d112a226412a851323ca016c01f80770e621f740ec85c6a3cb38c40b285c6a3c701ac8f0c45908b63b7a8ecc6f923b201a403391df9c4a47760b18df2a3b7))) (q (q (ReplayFast.packedGroup 6 0x1c043ed828304fa019469180691a42024402d8d1f05be1d723f6c45900ca01a469080f300b6202c369c6d30b891fae229877303ae07fc22c92030e021e0c3edc3d123ed1e0e00c8453004e10c404880650bf60a0c68f82df1a460af4419851510591dce0708027003213248e484308ebb0af43fd86d384060b9490e843b0e8205447f946cf8406408a364c59d0319171613e8d1e84ab06dc07d8f7a83ff15a40ff806503ae114c03382551a22315c22c91c5238d09562b481ff02c609540328c1503ae114c45b8455238a354a12ac1ff1a0601a403281ff0ad2058c69a8453182a47146a986c91a5e080c36980270032095421885f90b8909560ff856902c612c43f8811904aa075c06e80cf00ca016c0fb81950b8a13542648cf11aa203cc04c83e31fc91b260ff8d030032114c01381ff0ad2058c2fd8431096201943678cf101e6075c27386d300d234d408c80df004a0f0c2e2867b0cda13241568d5104f234fc68983e30d92350c15c879b061d171603281ff0ad2058c60a911500d201940ff856902c634d403385c48d9f01a403281ff0ad2058c69a8c1504aa114c06e80cf00ce1b3a369c06900ca07fc2b481631a6a305412a845301ba033c03380410092011c6788d4d1a5e1b3e14b90330e02354c0fe87190b8b0df46a5836d10c107fe0eb856900ce01940ff8d1102321b3c6a984e70ee607143ed8d430eba1fb425887eb00ca07fc229856900ce344408c86cf1aa6075c27384551a9a1dcc0e287db1a861e0c3b087570e7e1b4c0348d35182a037c067805b0fe6475c8208d2f04061c7c1f18d51099642dc67880f301363dec15a85c5066d1fce03280671a22046406e80cf0abe407c0a447ed80ca07fc229856900ce344408c86cf1aa6075c27384551a9a1dcc0e287db1a861e0c3b087570da6305406e80cf004e006421784310abe17e42fd90b71a5e011c7fd81488fd71e0c3b0875703fe01940eb86cf1aa611546a6856900ce344408c8453010200043f88cf109621fca3edc06500ce34440348d3505ca03fc401477383fe019436787731aa51e0e0ff80650d9e354c2b480671a22046428887739ff246d2369c1ff00ca1b3c6a981d709ce15a40338d11023234943f581b701fa40dc369475d808e09e469746d380ca019c68881b700d234d402d8fa505e2352a367c06503fe305467b46c9810201a40328d3501be016c01287bf0e7e1c7c6b0848f040634fc3228d2f055a0ad4163809b01e2350a14bc0e1019e134429b41ff852e03d407b80ed03ae116422b845303fe3b4c7678db30ee639ea0ffc45301c2033c7f381d708b233040ff86c90d9e1c020ffc45300d6075c22c91ef052e03b46df856900ce38d408c80f523f201a47598cc10076037c06782791d3e080c36984d5216e0cdc05781fe8da7033c0138019086202d43f985ed056a1d743c1822c852f15a401d80730e621d7c0eb84590ad201a403382971c6a3acc08c90cb1db90a5e90a82968d1706dc0aac11902a914460e28154852f075c22b80691d5a116477187390f421cc43ed8f8308a6038406f80cf00d60194012853d23721ab4368886f1d9e13d430282e906223e7c34582b522de3b0a0ebc45301c2033c03582970a2232f40eb91e123863baa0ebc2970a2201ac22985690076075c0338e3302c61b4c77580f90232272477681c509d2019c0358e3300d23abc02d837d1db60bc41b687ed1f19272614b856900ce01ac2888e3302c6114c01d81d70da63bac2d48ff910111b4e03580e101ba033c3b9853d237236ec35686d11dde03b40398ed105d21ccc39c873f0f420c4c1e186d28fe7033c0138019016610bc0ca89c88ee7480c070906a8a23114c3f992030ad20a5c0eb828300d6019c8e286f904fa34540b180711c8638b47108e370ee636247058511034e046c707477380ce01ac03481631c4e00ec067805b01020af43b981950276405c8b98e450efe13a48bb4773857a080c172902d10420f0c3a0877f1f6645cc12b835706d20e52288c06700d601a471382e508a6480c8e28e43019e016c00c8e0b034e34a470787730ee2020c0df87a10196144427283111c820ad426580b49a53019c03580691c4e0b9407080df00b600940ca81a71c1e020c0df908502ee05d4715858b072e466c1558e41056a13947b683c323ed238626a843090430af404b47f3852e15a43f986f91042058c40648bf86160f32410c06b00ce22fc72147f388a6471422986f11e6d075e03581d71d121fcc1418e7c8fe715a4035806703ae386c08c80691cee0a5c8f48fad0e621d7c8658e8e83af15a414b806b00ce059c41081d70fe623840db8e331a2b1be440648e1852e15a40b3806b00d2019c68a8ebf1c863b5c08c88e09a2b0a5c2b4816701ea00ec68d8fb09393157c0a4450f8232059c07a803b2075075e41082970ad2059c07a80dd019e01ac0348067004600640ca819d032e075c75f8e431b8a39c40db80b103160ad41cb850f13920b247508ecb1fae080c1758fea8a1f019c0358e4300d23afc6a08f791ded075e2b4819d032a0a5c0b380f500d6033c034806700b6006422d850f1c66389c6c48e3b016602c426582b5050639047168d41010e13947d687310e721f743d081d7061d143e0ca8569052e116c0ce806b019e01a400c850f1d5e36b475d80b301620a0c26584d51d52) (ReplayFast.packedGroup 6 0x388e2e7833b204d388638787089c3700d41a98e178ab21baa21bc6ed086d383e38887089c171bb48a04e05841617f26e2c32305bd36d631f84329b5b14c46ccc41f09c136360a1881a9b13050c2b14d638852358612585fc9ab30a0c16f4d579426050c5eb4d4b839203a23bdc32b0ef5351e21484e09a8b050c1ad4d438282050c48d4d4188fa14f269fc5cd0ca134f60a1835e9a7708fc2fe4d39847e0b7a69bc1dd12c534ce0ef8d318a3a172a695c1df033d243e0f2890e8423084417e82b29a53077c5af4d1f8c7e202268dc32505bd345e2b186db06b5345607c90568e5306fc3944d13837e3ed2688c0f11f31171607d85c49a1b03e48db4d0b810241f2683c4051b093416030917699f707147ce4cf785da43aa679c4eb1fc115a6337856899e3046c7024cef80864872676c1c11fdd33ae3788e4899d313d48be4ccf81e641c262bc04121bd302607990a2939303f47cd490181f63f42477c1c71fa91fa601c87e88d930744364443b820a10ea46cc0411ab122de38c88d8915b049486647e181da1f82454c34507492116335911c8d331c4434c459b83a2166a41cc6591e9d20be38787068c9f20bc334864f0cd623bc422866f107208940408085058620e241bc62b0c7e1142417c8450c9e20dc41784b1115222dc45648ed895612a42a783e90ad522de422864f116d23ae302871c916f22dc41b48e18dae165a454c8a9106f02040428901106e19c442788ea91bf020c04288f691b7142c17f80e8916f021c042862b1156175432848ad8cfa021c04286510baa189c45548a98cf219d488188ee906f240433a8836906b1bf4382464f908a193c41791050102021446f866f0cd620d442788da8c9f20bc32791031152441446d48a98cf2441441a464f810e021432780870102021416086af097920be37e8087010a20bc3358677116e22b2417c82f0dfa22a433688eb010e021445bc64f109b19fc383482f916e20bc337867b109922de0428081109f0894161482f905e19b4427485186960dda427d103106d213688188ac909716e438248459096213c4289105108a19dc336884c909f19a4338884d909e440c426474d8e9a000400790da90df1f74430c00f087920ce7bb8074905b059c01d8fc890430d141d3480b856e3e52404c50505fe196c355471d91da1c72401c2091d8d1fee2dc910a8fe7102445347f197a210245da46d380721b4a3f6c47f23511fae10182f104ad1f6e08090d88f07153c2d047818dd60fac2f2c5e500691dee38c86d48ee718448d3474f821a1d3a3aec2111e991b4e07690e900e51b3e33685e70936197a2b4c2a505b110ee16483cf80aa02c214bc3df09ce43243a081ff9f4610f20ebc0511e59048630291aa8033019c032812103fe075c22980dd019e01a401380190ad210ec6048d0d1a1247143ed91f703ee0a5c1e183cf032a343c13e8d0b0e0240bc2fc88e119d110ee033845301c2033c013801908ae116421d86cf0a6e0a5c70e84310fb647aa367c45308ae10ec07080cf2386114c22b84590d9e10ec03382971c3a13543ed87008d9f114c22b843b01c2033c8e1845900ce037406780691c5238746c6827d23ee07dc1418e23078606548178e2e8ad3019c09081ff03ae15a422980690d9e00ec22b845902ce10ec36984b10eba47147148d8d050635646678e2e8ebb1b4c22984570876038406791c302ce03d422c806700d2016c14b8e2909960a0c7238e2f010e13b41728fad0e621f740dc8e388da7114c0b380f508b200ec03380e1019e01a401380190a6e0a5c71484310bda17ec1418e231c5e080c7eb87330e7e1cbc2e2822d20ba3632367c0650242019c0ff86cf1a2e346c37c88e28d9f01940338c0919ed17160ce88208877019c9018c58852f019c683845708b238fa0a8c6f10dda16220a5c1a7016504860908d3d03fd04860ff85690df204840b0880c824315a40eb81ff02420a5c0a58150852f04842b4829702c6054214bc45303fe048490191c504fa019469980691a760374067802700321f6c8fb81f70e020a0c1e181950bf23524817843109aa33ea0ecc5430ac105462e588088297114c07080cf00d2019402d81631a4234b414b828319d6348c02091750a6e12c436941218ad204840b08d048243075c273845908a615a408c81ff00ca054421d8ceb0df20a0c2c48d230abe03fc0a584b109964494695808707c617140eb845900ca01a469082e501fe07fc37c84e70ad20464229804704061c6c0ec81210f8e1ab40e28ff90a4d052e03280691a420b940678027003210c405a80b30bda17ec15a81951a3e011c101822d0ef61e043bf8f830eb61e7412b814b061e0da41ab83c3072910ee9018027003247dc3ed843b23d610c221dc3cf240601a403287011c2e1354264867719da33bc6798cf90df2190c07f82e503860db404385ff1f1d076603280691a42016c32185ff04fa1b3c68f415183ae15a40ff80410eba03cc273845908a6480c06e80cf00d2019402d8027003200943b991f703ee1f6c1e781950e02385c0ec85f9086212c433d809920421d047d186f90c8617fc1c3844510c20f8c0a88d391a8e10ec698477388b2114c01380190ee610c42fc87828ee7019422c8d2b096a0244286845309ba385c14187ed1a451d762b481d703fe010422992030ee61fac25880f308b2)) (q (ReplayFast.packedGroup 6 0x101c0ec52698282206a933c02724c71c3c931526587d610c2931c6ed0c7a498633e8700a4bf10240ec525d905e0bfc1564f3b87223cea92dc6b124b2170a92bc0e50a6d237645492570559009e46e8026a4b319fc2d4911ca4af0bfc845525581ca14ea8f5d2470cfe20ba46ec34523d62374929c6390b11494633f9246a49f14748894f67890a3d9a926c503095523761c888dca497155c3755249890a43d2923c30b0d6949160f285c6a48716a4710522ba47e47a602a81ae9c0b145488948e18a321ad244cc68122e515ee387834b23f6452c384857b105d0c261848305019516b60a0835a804f18dc84380268a8f155437545458a0612a2013c639004d04e60f283cc804f009c09c91eb152a2a34550881915510ff691585908273381401391eb11c2226409c8b8715da2f9c46888d514aa2eb420185150ac2159c2e585c3097615142a381450376121c2da92430fa904e60ca91e90a860e5c2b181d90272051420183fd15b6227c44d8a45173a3c5c78885ad02ea1dbc921c723043e44ca8f4c543148e2edc5b68add067622d45da862117723c0c2e185a9233e3c2c59d489997622e3c91e8bdd17ee22642018f1723d216a434c48e1a3d62f245bd8a4f174e14545e18ba717aa122425e809115c2172c0ea913305762384913c16d0351381601391eb244e46bc8a5816d248638142d48f59175a205c5c34e058e121c3437e82ff1c09490e5d8923d17ba3c445fb523f835606bc08180b4a44f2f0c5ea8ba7091246e68d791b9229547162a18f109c0b38141569117803e00cc217457b907215ec375510d89122382726c6ef1c99421e2dc910c804f18e488b8713210e009c53d8ac5151a2acc89d8a20804f489c01387fb248248fc33b9087232e490c91f8677238a17f2921c4172485112e20b85fc804f19dc8439197030a490401384170896489c921c3fb0dde15842a085430dd6234c9105227a10e47ac88b87132485112e37385df244e0e92013c185248205b433b9087232e445c38991eb0dde009c91b92250bba155c2fe86eb06720d2c2258485043a189c9219245157e2aa45618a670a8622d2922d0f522662bb2225c55709be135c1fc80a5089614f2921cb4316f62f5c5e4913b149d351e33b80ab1a8d490633b8021015610a475c489995e62fcc91e889917ed48fe37383a6a47b2f742a18bc8a32f022404780cd01b6465a91dd2210749489e9139224a473022c1d340e182223d7a013c0cf01c2009c29e84d6a46f177c11985fca46b146428e8a7ca4672b1454a894d14f648c628c9112a45f1754340864ca44f037c15651eba44e478c2158421083215348f791eb244a022c91651eb8dde21e438991eaa45b0e9c1d4808d244148ae2d4919ea453022c04683a8a44f0f0c8f1842b083210948c8854d23de489406780dd230a07f40d85191819a035c0fe9190a44b488401a922383020e9a8f4d1e917b948861a8835300693d562ef821a9d1f0ea40468f54920f3d242558e8f0b0120f6483883ca43b06ac0d7810303f93ae675c84dea42b137c083853ca41f0bdc1564f558e263d541d4920385fe1c1a8fdc34b0eba0dfa8fbc6fd0e0d47d61d288390dd5421e3778671210d47ce1f484a8a3df1bbc1a885df0dd547a65fc8bb1171e122480751d78a321ac28e4c1f307b1471e2a0856aa38b08741d3833906b146368c683d8a37305b414588e09fe73fcc1ac51b782da165a8dac16d235d46ae145914aa2fb0c2c8bbc5190d6d45d633f86b2a2e70c2c3594781806a0d443c0516f857a0d7a8a0c3e9095944763878704a207057c2c04af1a2662bc2875c1df0b8d43a60ee819ea1bf29547ca8aec8ebb1d741d250d98de2433633991149d4319cc75050a38dce0e9283ec515097541c682085f2834704ec0d1506b812a43ea82ec1e502d1415e453904187f615aa81dc6751d4140de79683c6a047153c810c0570ad5381670282ac8ef719d43bd500586a60e927cfc3031f3d2da6204840716d138162ef8e049ff710242b04ff980ae10ca7f9c33907493fbe0b683a89fd700bc1564fe78696452c1c4875d06ed3f961c483769fc3206c57a4fd5879a0b140ce835e9fa30cc41ea4fc982da34aa7dac09105893ec65798f9514b13ebe1128d3c9f5b18f45614f9f83aa0f32199c33320093e760ef81db12850f2e0ef90fb05720f2a7cdc05301713e661128dd69f2b08948994f79881243dc25f82bb0fe53dde0b685a09ed3025425f4f4f80a602ca7a6c33b1ddd3cb618182d89dff19fc3824ef98ba2373a77bc81b15e53bd61ad86db0ac934fe69f85fc9ddf08741ac4ed78aba06242d04ed581220b7a765cd8d15f53b1e1f7850109513b0e11f82d89a770fa469d4ebf812243ea75ec4f90a793aee0ef81db13393ae625784f909c13aa60ee85ca9a6f34dc4ed4ea18de2421a213c4270ad53a4e00c889c90f3006443c48978032225a747c0e502bd39f601780310566039c2574e7b82da23da73bc02f1ec90d7619d835c9ce310748f24e6f8a6203a272dc3a30dd5009e0138e5a9cdb0fec6e84e6182da06ba72dc0e1095d393e0fe81ac9c8b1c4c3824e438dde3d0a720c1431f8138fe28282ff1c7d238647086509c7f0acc01984ae9c770de471bc1cf024a0632719c21d07f617f2716c1110a7938ae33f870c9c5305b41d34e2783be069269cc3231a71) (q (ReplayFast.packedGroup 6 0x1b4a7a3c4850ca13cee52e8225157d3bfe26a81ae87f30fe49104de7896634525fac8dd06c1225e2048896945f29841128ac4943705f41d34897880e2db22b2c4090ac91a7e34f87068bcb451c5ad4565880e2d8a1d9c6810eb908c690183a4804f08c401383b30aca2fc22a5c09103610ece01382310aca0ecc37888f111ea179438987010a9a225c2a5867d143615aa2f2c027046215941d986f116b226ac2c19113172a14747028bff21122eca2a5ce8f0e0e05f42a54231846228bc2b285e514bd08c65178231068a15945614bed8f8a123a5e5c11b1f95241e9268906945f0ecc11886e91cda15aa118c231145e159452c85e595f20eca2f1c6eb0bc617925ddc4150ad508c6517856504622aca5a7c7191fa12be62a68aa2945f0ecc51786f10a9a225a551c22514ad28be1d9854d0de215941188aa3145d2bc62d48efe954715343788a57044a28dc49a81e523ea1c34539c5a90b8d295e1ac86d920e128be5108a7b129a07941e691f506161c1c3888ac4912f47d4845423187660d949119239145e160c44b8230945f08742a690568463090411886f311ba3c3450cc3eb0ad5237611882410069155e2ab91508a971a7450c43b3876615940138bcd004e15942a58ab9210e2f84323c2751355152e1a288dd0de6009c2b28a5b17fa2fc45ac908717c2150c41088a902da0a2c8e290f51eb2152c5d9864721122be45ff49a983ca26aa469cfab0a450ece84383b30aca2f7491e856517ee17444d48ab30ba23ec48d788d3229526a641088a911a705b4145854b8b26122c32643b59f622aca1d9c3b3076a421c2b2854b1442295413a89348a9715941d983b511a6295c5178a73179626a47cc8ac5152a1c4484487090dc616a42a583a694e72b0c13a89b093530c2c1e681d513523c2a52bc3b311a6150c747919f02da4672517c8d30aca0ed453d827512d1234e2b29087076a2aa44698b49145e47ec4cd814d02824172469d08717ce235c4698e8f0e26467c845817d0b7a19fc50c875d17d128ce7ca8afc945f437c55449a9835617042a5496f952a3e5456e43b5868a23741da48c18f7a1cf22a5c16d1eb10ed68438565104222a42a5816d14aa0ed438685a91eb10ed61da8a5e8a9722a4145882102da1594843854b11822f9c60285430e2225ba460d08724ea19fc38687070b521c447ac8be88a9720840b690870a962d745f385430b2622fc2d485c124a21c322a5c54b0d5a22a4145882102da421c93a867f0e1a16a47ac89a88a97152c3aecdd70d660adc93a454b9bb21a045ad862f1671122e2d48e2a876715945278bd507663e6455043b3a10e2f0c5ea848b07660e0c3ae448b8e261c1c45483b58cfe28ca1d9cae1068a1bcc5ea85d1118a23045278b43145e15042a5854914ae0ecc1da88a923ea0a2c38386510e22122c5eb8f05117e089c11081e70e41295e52b8b42945f2d0c1a28365149e2f541a286f3043a0e9c0b68f110b2e2e9c517908917ad295e1e481e51325237645488dd04163d1a4d4c99b14aa26a45f44a198d3e0c84497d1c901d115ee204840716d5159649780270aca1bb450c857b15dd286649780270aca2fb48438bd9143216145e24a198a862864555833b116a18b45f54a19904205b4387896fa33a1c222b2c92f0aca295c50c8aaf044a25bc7f38af094333cec4b7c02712de10dc931496f8aca24bc5a78a5722ea2fd22b2d26714e625bc843892f1d1e467c0b685a90b0e16145518a1914a224b451f8a4b0282101c2a1856495472a8c2c986db0a8649c454c4aa3954626545be8bbb044a2ac60a08de68ebb0d2c3ae885094e725bc49784370b0a29cc5258dd90b0e28fa4b7c96f1bad29ce7cc8a7322ea2ac28c6c0ab03613de60b681aa9e770d141c78362979712247bc4b3f8a32172a57cc30b248e17041e64a538282345a51ac64116dd28ce1459274945f121418582c501223c14453864907f649e492349a9861604e24b7c21d1e7510de3398436925f1bb4013870f0af6499c3808673125e3a3c8cf816d030a20bc2d4926f0cfe161c2c28a2f146a25bc5ef89a904ea2f2a4b7c96f1466294c7ac8a4c9467089451989999782266420391d2946b28d457c851d0b9207548c64af992e62dfc13a8b72946b21ac4b7c96f147a3d6451d496f844a25bc519c5930db60d624b7c96f15a649a45b74a2f8dda1c043398a2f154e3d6454f4a2f8cfe21ac5408f590b0a29fa50dc427082a4882498c51d24b524be32092670e1e1bb438086730af6009c50d8a2f146624bc51a893114de26a251ac70f14de24ca498c22522663e6457c492f926228d4520924f125d28d61858a350a3a47aa51ac13912e524c62c29175146a1474889892b1bb224c251aca3b147a09d44944a33830a0e9c92e83a8945f286c3208027210e28bc5a2896304ea161459f4a2fa4ee161451a8a33145d49de112926b86b21b642f84a1b8b0a286a537c1e5143b20c42e34a1ba10e1904933870f0dda1c04339802724f629bc93b8a1b156e2a2c9358aa6943745d450e8a151bb2286a8bac30b22ea20ba93dc34507220d8a93cc50d09b128ce5168dd9146549761a8925ca4ef29fc49f924f153d29be5368a7914ea376453752758ba21932939c70f105e39be28587088a5714ac7375271844a0d62937c345071e22a446e820b06c149b624484baa4d7) (ReplayFast.packedGroup 6 0x4206044808d21014e5600d802b27294e5e044808d20294e56193824e911f19bc4474ffd80723ff49954823a262208a8d2c08f011a46929c9c21d05ad4e460ef83cc883b19dc8cb841d254d420e046808b21054e3e1f184ed088901fe046808b070e0ea403f5131811a022c89850b5a27a42d426e538d806600c41aa538b884a216c8904d0f8b4a343c2cf5389a70e0a8491d5387806a06249165385811a023c83b4d618cf210ac6b05383854a15a49c0c2dd01670414059537f8bbe08dc890537d84760b629bdc9a50a3226129bcd37915414d3637686f10de62b149a68bd692a311646414937926e25440a18910876f1b8c37f808d011248e416d83b6a6f3102454a537781f203dc659492f863224ba9bac07926e73ff49725371898e041c27c8538a6df03fc187536d84da0f529b5c20326d30b9412c5367802a09629b2c27d18294d8e7fe8078886b132c21a536189a243b2873c0f325ca12d4873535f8e7e02629aec1c302a94d6e08782dea57b03e495e5359896a34529abc14313d94d562de90aea6a728240a18bc8a07b1bbc378903ca6a3253411289aaa69f27e40a089cc8ff31bc4379918f0ff14d360a089b2a69716042c191a6a69317843305347839a467a9a2c5e126871a843304f2d875a3c241e3828b1e594d0631689a4a67f028c16f52c586064b1299ec71321fd4cee10c82aca67318bc2c4533785420eaa831c01f20c54cd6350908aa66704240fb52a98a164aa2998c5bf0e114cb60e883a683db17040f64e8181f203d4740532980ba03dc17180caa05b0f14173902c804b00cc0158025003e48ea7edcfdb1fad4a6e026929a8d9319bc15283a9074a1b9c09586c90cc91a462f086909b2b4cb49948d948d831b0440445d3857a005400387870e7e1cbc677822d0ba60ffc2f7532f870642a2996c19d1b2923ae27a88eaa65703b403b4e6f9cde1aaa6d0c2ff056536566d081971b294ca60cd8e4aa64f23d4420822510b14c963bc879ea64700e404b5321823e05da98fc21905553f6e7ed830e9eff0b9c7bf531d807201d298dc4f923e54c6604a8934a62f062c98ac01d2629371e018801d0cda19ac2184d0f83a2062a67fcdc71a1e33fa3c9c205056e1e4a98ac03108614c4e019803106aa0faa988c1611ae94c3e04282e3056e3db2502c64123512776502891f03ca277285dc10921750fe61fc83a4a61b48740e581aaa61704240fe5309801e3dbe00a8f6e8a8b0fa42a252dd8cd64b72983c6fd05b14c168d48288a60719d416c5301893a16928e8c0f723a201da97fc5b925fb140c2534e0b8cda382a833c28b20cd4bee252859e87030e047ad52f981fe13a47b652c58ba24b142f852f786564bd638c83d8a5e7015c94352f18b72434a153c2a7053a009a977d0b703e94bb60e4818aa00303fc8004fe380ba3f8a975c615214d4ba60e28154a5cf023417e80e8a5cb13b41f1843ca5c7046c0da8176a5c307140ac52df820e13e426380b30042129a6e3c16702ca371a96ec5db0cc14b6e28c85c8a5b31a4c33052d78cea3d0a96ac0f700ed4b4e1d783c6a5a3178446552cf830a1ba41d352cd890a197a965c65b09510e7619e839c91c7050c2b3488d911a238a863c5550b72160238dc03d0e36431a964c4770ad5455e8ab8076911b00642c3888ca58f1c4438352c5a4ea087414582d8a587232c15290a2919719bc465478d84061e343f545c580821712686c4e71a1933de0df8cf68d17058434552c18e260f5a77dc5a91df51a4633486908d3f1c4434f52bf815e433a6b1c67b1ac538fe32d8e3ea24319dc8904cef81e233ba62bc0ef18ad3e3602f8f8c8247017c0914fa18c0a45fc7d0825aa57b116c01f8074a5771e2c39b8073000a096286dc1651a1a116479e87e50026000c86d516f81063df2194d16f07990c66194831901d14ae68d48dc8a56f1aa438352b58cfe1ac2959c34906c54ac60888fb8a55f1c1c17f8231075204ac0c651098d3a4422956c543255704f42b152a985f645b2953c089011e137a952c08b011e1692951c15b06f54a861bc826706fd4a7e277858d23794a763748378a537040405a52999e8206c2687c16702c2343a94bc6e706f14a563b68732a527167c2d290d503a203a292ec42b24b942fe06990bea52307247b2431b85ba0b7c18d82b2a44f0a4447b51cf85220afa6e4cdc91a4a473c6804ec183aa489a74ac4190aa215aa348c6910cc1222e760888b1d2939de73b82aaa50f023c943528fa446151a7e8c1831fa14a3617b82fb0cc14a2e17b82aaa4af034492b4ccf808a333a944c34506c54a1e1f48034a50b0cac16f4efb89de3bea933d26714414a0e1fa84a687f31ba437383f897970bb41cc8bca82f705ec0d581cb025d4a068fc8d24a4ff05fc2d0527d83b22e1a93cc03b00e949be1f39262a4cf29ac1488ac2a4c70d1c1a48034a4bb10648ce5223869a488a92dc3710dd549462b886eaa4470d3c01a520389fa14da82bd057243947ee28a85caa33b23241b283470069437e28a84c08e9b018c3a6505d83a2415e0e681aa9fcf1be47714d138412344a7e8c55d0b413f2e0ae85809a770a9469d8185075134ee7e58d3a95272a4c28a8a8a9f9719bc15280af047e0b727d8c66f1e8534ee15285db0cde199433085051a76129a262c4c50e013d1e1458f469f5706142d246d3857a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c3c5802f184635fc8b1900d1ad635cc1e283130d5a4f846bd84ed1afa506c2ff92071ae2196ca0b541b8d56506632b86eaa7c3308c9f053f7984613a42798d7b27c343149f091a69edf008c01480c101d6503407484ff1afd23be0928d69282a35bc01180290182360c7b780eb281a03a46bf84fb09fa13e46bd8d811afa1634477517f8c8a505c6b848efa2fe4fdc4774f6f9b0604946b481bf282a35bc0308083282615e47d28fa30aee35ec3028f6f088915e6093812509ee13d46c085791af5505e1d382b2a82b4f34a0a53bb84da4eea30dc61b0dd550560948127005e0994611860f0dd54fd622c93fe8c33186437553ed8cb21baa8bdc5050cae45ea3d2cd6b036e0da407580cd1ae603040368165022a35d46bb93ed078a0efc3d2873504ce4fd2a03c4eb05ea3e927dcc52309623c8c7c2c58b0b5d20ce17d8fb88efb1e3c7c187bb0e6210fc00380788247048c21e42f39ee6200a060d3ff0182114c7c28d7f281a1df46bd93b71ade039422d8d79214e15cc2ff86110aee36046c18d6721560bcc86540c19f0a35fc06084e91b021df4140c5731af503064198ce70efa35ec2368f851afe5034a0380c1276e35bc0d980d122d635b4872828081833e146bf940d276e35bc04180c11ad2073c6b390cb84ba35da419d4151ad63e146bf940d276e35bca0b80830002002c6b481cf1ace35dc0b288332195505e7c28d7f281a501c9db8d6f036650443a454159f0a35fca069407276e35bc0d9934b0392339c6b48d7701060bc43a4540d81f24ffaa03d3ff0bfe1df46bd81b301ca504ca068451227a0f9c6be8d79010e501aa09d3b71ade50461788d76a81f429c6bc540d8efa11ac6bd5407807e3f8a3becf851afe501c6b381cb1ad603f427381cf1ad2020c0d993b71ade01846bb82f10fba1f1c0e98d810b82503467384590a4612c4065877d01ca16c42c5858d1afa3f8c8cc803f1af150369db8d6f00c23e146bf94071ace072c6b580fd09ce073c6b48083036635dc1788fa51f460344241807d00a235e4a05c45520f550261439310a80f3e146bf94071ad6139c07e90db27fd501e7c28d7f09ce4edc6b7934b0392339c6b48d7701f23f1a9d3c36d0fd542ae27990ab1af53e169ff8f851aed4d9e79e87e4a15713dc2778d83215635f27c2cf8527d142ae1f787729f0b3e146b381cb1ad603d40e78d690106074c6c080e501a235049db8d6f05e201840d986ad0d7e24046c193a70f313e1607280d11f0a4d9c6c1847d20313e169db8d6f06da0bc4a048f851ad603d490f90ab280d50263b38f73276e35bc1b681b323fa1fac07b94079ada09e46b946c58d8a14f2a02c2190565500e232913ca80303dc9ff4f85839607246b38f851ad14ffe9a58ce6a7ef1df43db5367a7fa4d9c6b581cb0392359c6b48d77276e35d46b7828327ee3f1a9b3cd7526ce09c46b75367a7fa05946b385771af603d40d9805d1aee0bd40e78d6901063e947d98fa327fe4d9c22253ff8c0a4fe29fec4f509ee35ec9fdc5731b014fe62bb8d7aa7ef03dc6b953f59fae35b29f9c0851ae109ae1358d74a7e303e47f153ef807a4f7a9f6c2e705ea35cc6c1811309fe3fd29f5c4e507c2123a9f4cd7327cf0a0c6ba51cd873205e2347cd830d5e13ac07f85ff05c215dc6b3805f038609746b782fd1ae246043eb868e84bb070c02f836d1e923e943928fb3002209727a4c00b001a4732773c2e105f235bc6bb820906da09743b28ee68d23360c07380d309d613d427b84f11afe35ec6c08d7d08923d24348853c9e9316e47a453bf822635fc27384e9277e35ea7bacf7500ed4f960b293e382be359a9f0c4651afd0c463578310a7bf35d41338d6c84f709ec6b653dd802209629edc065021603a29ecc1b905ce1f729ebcf7504b5454e1f5915286e735d41b98d66a1af080c17284e700c603fc06a850b0a0a36046be808721ae35ac0dd8fa51f464b9422a81d71af1435e04384e700c64f3c97287b91f463dcc7d28257038a07041b48d6721ae35a29ead3cf1ae603fc01e80770e621ec49dd8d830a0a4b946be53d3856e35c28d6c10922c6339c9e7803d27a142be85786050f723dcc8d653d181f201da140cd73050235d29e7c45908aa339c7978d78a79b0dcc6ba53cb89ea110a905c08524154f262ba8d66a7874f0c9e3c0ff05e61164475531b89864c6a9e2c4c31af14f0e673827b84f635d29e0cd67277f15fc6c053bd84ce35d29ddcd7305d203fc22c88eb277335bc9dbc2711ae94ece9d98d6b203a4ed60928d69037e35da9d9c1b5115a35a29d8c1211af54d2e1438d74a15f18141ef84f50889118e23187729b2b028c0d84d8f8e2203a488490af09fa1b5250bc54d269526e66ca8d8e936b2d0c4f0814314f524ae4958a17137205044da4a17827604f450b492b925624340a18926a75f1c4499853ad9b4637de6fb91699b2a37926fbc3c51b2a37da704d1691c1138369d68e0d096e35fa9d6c4b9096635f29d5c6f10b114ea63f88bfaa74f13dc3ee443580aa1bbc37883e908694e969ca82dca07b015481e53a3830e20829d0cf7b02464e7e009843ca73b08742b4539b8256062a9ccc01f006610ca3fec5d50ff94a9e0ef8f5c9b63023c04690729b2719dc95348718522023c044808d011602546d88d93091205bc43852a7884a4a9a69cc6791a71) (ReplayFast.packedGroup 6 0xdbc6c081791ad204b409581291ace504c08b802f1846141c30d8d830c321d2413283690e4a1a460e18d768c37186c1398ce702a64eec6bd461b86de360428381291ace008c01480c11afe402c27e8d6b01d206dc0868ce702ca0dbc6c081791ad2054c6bd81291ace504c08b8f7b0e9a021c22b8d7d1af2167478e4507804600a406080eb281a03a427e8d7e86df4ee43c98d7302a635ec2838d830c0a186c0948d67022e0bdc6b88d7706da0dbc970461b8252359c348861a8a0f1e4c6b981291ace0714a09811705f63dbc283874982f235a4018802f010a021c6b887491af91e9e32d8da08f3f181414d4793a802186e0948d67038a054c6bd81791ad2504c018802f053618146c1861b010a021c6b88d7d05fe1d26282865b05660624257461b8252359ca0981c5022e141e2838724853743cc984844482f305e43a48d830252359c04181531af6504c011802901820bec7b7829b01d24f6c087811319ce35ac6bf816509ce3df214dc7491b0604a46b381bd0106054c6bd805f2826138c28284ff0ea635f46bf87bb07c64fd421e41799ae635dc0bc9401276e35bc0948d671f8e054c6bd81291ace008c01480c109c6139c0748d7f021a458c673921f1ad505e6a0087491b064edc6b781291ace06f40a98d7b2826045c01880e705fe35dc6b8836d07320a6c30d817909da162c6be86a5095d1d269db8d6f0252359c3a48d732802141c3c947498e92054c6bd93b71ade18140948d6705ee3b9c6b8474982a635ec9db8d6f0c0a04a46b387490d23141c348474982a635ec27a93b71ade18140948d67037a020c02f94130ea21d4c7b987bb0e911e4e0a98d7b09ea04a46b381bd2826020c9db8d6f0c0a3e3a348c1531af604a46b38117004600a406080eb281a03a46bf84fd09f2360467d8d7c8c3704a46b38083037a045ca09872482a7186c34881291ace141c0a9461d8252359c01480c10c3901e679e873700f118760898d771fea0db46b7461b8062186c23584508c37054c1b481291ace00bc07382651ade141e1b68d7682a704a46b39413022e054c27185070a0213ec6c08d7d1afe0714043940d0e49054e9ff81531ae61e4c6bf803108d6156422881291ace045c0608c230ae636040e281591e7a186c0b28d751ad6458c3b1853d0a6e0f4483f461ba80217fc0948d672826308c95d8d6f0c3618740958d831ad213dc8b746918c2a35ba0a9c7931afe00c42358451004600a4060815302261f9c4198ff70d211e4e9fd940d006211ac22885ff0ab204a46b39413022e308c0e284e90e4a020c7a48d691ade04ac30d45798af201da3b2d2d50af3001412b41538252359c02f9413022e00c40a982f905ee35bc6bb8d71038602148048fa5281a35fc23384510bfe3a941b7c7651005054e0948d672826045c01880230052030461180e927b603ac0878ce71ad605940db81531f1a3cf404180010e6e35a403a812b025a1e9a135c26b1add0a6e3b78fb3041209ee1b6825682530dbc0948d8305fe35c406982fb1ae635dc6ba81251ad20e64a0080c104fa35b43c983c3078a07f46b5412986de04a46b982f705f235c46b7827b0f0e0a6c2ff9206853709ec3c3836f025235cc17c8d6f05ee35c410493b106de04a46b982f91ade01849da81251ad2020ca09827b0af21d2ca068d7f01ce00c4233845084f704946b4836f025235cc6bb82f71ae20e6417c8d6f04124ed40739413022e00c47d4876d053605e432286490b1612bc6be4129a7f204a46b7934b19ce01740928d6906de35dc17e8d71073250040698117018213d4394819504f60f0c1e281f51ad509eea00879327bd04a6a0093b506de039c0928d69010600c42ba8d8109ee04a4673879f1af609ec2ff846f08a109eea00827a8f3f5004302827ba1ca09ea094d3b500c204946b4808328263e947d187511ee604a46bd86050e931e7c0904129a76a04946b4808328260dbc0738129024e00c461187490f4f114c30647498e923f8c2ff803f281d1e7e00a84448b1f4f3c4758ce68aff3e8c972436f86de35da249c5751b010dbea0a8d6f00c204946b48083024e504c08b802f037e23bc7b7879f0ee20dbc27185090a1614143a98d7b1b0235f43e2858d19da0f8c1cc917f09250dbe3cf877111de3dbc0928d69282a35bc0948127005e308c1b785ff218a35ec9f081bf2826045c01882090732482c903817909da1e1c2c58d7d1f5212bc322829a86df00a401180c101d21e7c3b888ef1ede04946b481bf282a35bc0948127022e00c4017857f22f60dbc6be8e55282e3ce46b8858b23990dbe01888ef1ede04946b481bf282a35bc09381290052008c06080e90afe1e7c3d38771022e00bc6118d13282e35c41cc8cf70dd605e41b7836b0b1d344e0308c230c8a1bac32c8d12a2f723bc7b781251ad250546b78031024e04a40148023018203a42bf879f0ee2045c0178c231b0245ec6be8ced07324f866b893ed282d45ee6b48e550b4212ba72ac0610c8a196c689cd131ae115fe611857f1b0213bc6be917b0dd515fe611857f1af6139c6bf8e5509da35f272ad41b0a6639523cfc8ef1ede04946b481bf282a35bc03080830252049ca09803101964fdc6c0879f09ce15fc6bd479f8062049c09488ef024a35a40df8083282650546b780611ede032c01480230182138c07493f71b02)) (q (ReplayFast.packedGroup 6 0x35ac0898d7f0aee15d46bd8d8109ce06eca08825a800f4fe46b982811ade0b9400387310f623e0c10482570872096400a844084af001c39887b1041235cc1408d6f05ca4d2c0a98f83004635fc08a84e7087a005412b83692039082600387311ae60a046b782e52696339c22c8d7f087215d41048d80800f008c060815f1ae60a046b7836909260b949a58ce702a613cc12d81bb1ad6458c9e785790eca001c85c878e84b7054c075934b19ce017414d84391afe116412d4281804603049e6815e84b73fc40008578841313cc3d8815301d64d2c673805d0886111422c800f22c60dcc3ee415382a608246bd828104124fe20a9c1531afe096c9f493b71ade0b949a58ce72802008c06084491af200fc22d82f91fc61cc40068f8304ae0da42718d76889311cc6b8808d02a635fc12d82091af601ac9f493b71ade0b949a58ce72802017406083e708923e940438d7d0a0203a46bb82ff0d1e08246bd80871afa142628090a6889311cc6b8808d02a635fc1048d7b00d64fa406084490a1211440748d7705fe1a3a284d3e9276e35bc17294012696339c02e825b041235ec2808d7d010e1d4c3d581531afe14246c186af1ed60ad407384731ae2308c34686450ade4cea239c1531afe096c1048d7b27d24edc6b782e52696339ca00805d010a482c8c08fa50bfe1f5c39a82f91af20f9c224913d234e35f46c186490d5e1a32224d34b19ce054c6bf873505f235e410484611af50be601f845b27a1054e0a982091af611cc17c8d7d010e11242be8d7688934fa49db8d6f05ca500417c8d7d010e4d2c673805d04b61d4c3e28d8321e21e641048d7b09f6112406085ff1e4211446bc83dd007e15dc7c38d6702ca14e46b5457d84b64fa49db8d6f05ca500401180c11f1e0da4271c36d27c511ce6bb81c3038e4f02224c20908ce35ea17cc2091af6500c1048d7b0bfe11246bb82091af6096c9f49401276e35bc172825d1ace15f41f784fb1846183401180c102be0dc46ba42818ae6359c0e28d8084b7138c1048d7b00d603049fe8d8304b6360427484ef1afe35f42328f93227a1a6c29e425b8502082630e82f90412163c6bb4209841235fc9a58ce727d250049db8d6f05ca10e40a98d830e3a115c6bc825b0f1e1eac7d08d7d09f24c6c2398645213510e630284388c3b13b42798d7d1b0208246bf84fd2696339c30e845308ae4f1429b461d841235fc9f493b71ade0b949a58ce7280223ac21cc1531b050be69f493b71ade0b94a0082f91b0613d43cf42f98412054c6bf420988724fa49db8d6f05ca4d2c673940101824f1c17c845909ce360c38e85ff041235c404682ff01d2019c6b386910c32021c3f78d1f1af908261048d768c371af47a9461980ba3fc2104d3b71ade082404284e72696339c22c93e905ca500402e8ff109ce4d2c673845927d24edc6b782e50b1e095c3c78f830e624b5400390b88b1f070c6b38369276514e6174876307860c4c35686810a6a12c4247447388e6130c29c457988b24f42283d3e51ad5118e01e8f7487e7139c22a905085f335ec6b782f91ada0fcc6c193c727fd0be61728063281a138c9e18d830a0a142c6be8d81010e0f8c9fa87c3004603040e28d672696339c97287b90f763dcc39d82f90af10fce17283030a0a35f42858d8127ea021ca0684e321ae339c01e93d51fc60dce0dd8d6a85fb05941b942f986d2057a137c5db0bf9054e9f38d731aea09bc1388d6f04fa04346738d6d01a60bcc6b586bf09fe11f437c815305fa0be46bd436f810e35f217ec611214e1dcc355864307e619ac2fe42f98df20b94a0080230182308c17c85ff0d56190c2ed82fd1ace05947c48fd7001640e217ec15f0ae2496a17cc2e5280235dc0dc829a82a7054c6c080bf27910bce088826f8d7e13fc6a0420f87ce118a0bcc66f05bd05660dd917882a713cc6bd8467215504a60898832817f35ac6738165025235dc05f80c700d247f46b7412982a6030409482fb2019054e011802b003600b40478d7d09da35ec3088467041d04a66b58ce71ae6054c27180c101d204a46b787a51aee0f146738165017e03249de8d6d0c263f6c78393d282a70c046b78129a43e35da011cc230062054c6bd81791ad204ac096802309c613d427984ed1b0636046be859d283212ba011c1791ad204a46b39413022e008c01480c106de36040ac826f1b061d2428580e905e635fc8b19011021a35ac6b98ce702ca0952179c15906de36041378d830e92141c0a98d7b0252359ca09811705e635ac0db90db1ef6502467342f382a635ec9e7826f1b060dbc6c0934b19ce04a46b3941300be056428387490d223fc2137c15906de360401181791ad20bcc6b990111afe054c6bd826f1ade181428381291ace504c14d81b71ad64d2c2c742f382a635ec1378d6f0c0a0dbc6c081590a0e04a46b39413004600a414d81b71ad64d2c8058ce7278e35fa0acc26f1ade054c6bd81291ace504c0ac82fd05f2360a0acc0e704de35bc0a98d7b0252359c08b80bb281a50046bf8d730c3a0bec17b81591b0635c43b3860505e50bf61378d6f0252359ca09811705fe35dc6b881c306da3ffa17cc605219509be30c82fd1ae20214a0982f91ae650040948d6700be35dc0e18fa51f22045c30d8d6b1ef61f94988826f19cd186e30c830101a6030484581fc8c33) (q (ReplayFast.packedGroup 6 0x442a78ec5550b72212c3fd88fd21a216046d786a11d8d3b9e37186e928093b0e2de91649d4b04ac0c84ba98a3a145c5d443bf838e0efa6b9d0471ae509ee178827a9d3302149944e8389d64002740c4ed237933de2328cf68457044c1154e7f8e32187273cc4e7281539de33d91929cab072c3b14e3d870e4cf271dc0f71d01387e076931c9b5b0cac9814d9780724caa6c1c19725c5360633492d89aff01a49734d7d8cea4a120c9c1cf032535ee0839360852f115414b4d798aaa4a4a18dc6750635359e0508dac87e30f9c1f8856a99ef13ec8154ac3a4360552560c10321d9117e22f906c8297040c0a54abba13e1c3255ac2b926452abe02a83e9099610c21dfc2f5077d2a262ce8f3894f30bfc32d88e890cb219477546298c522b0a4a4c3070d0e1aca314c64115122abc4a48a790c522b0428e8cf68c5318dc55a8641151218a455d85cf1ace17ba6bbc4071aeb158436b85ee9ae73c4c0134af182da1fea54ec51d0d622bc42e14a91870e1e924a4cac30c82252438b86ed15222a242c28a9d1aea359c6b94d75955e3eb4560851d08ba172c0b385669ae7409455a4a919f5a2b045578a91158635cc6b6911c9ae72a445578fad158235c628c8d6f8b52170a6b6c67f23ad35ae23587729ad31bbc6cb4d67880e161454e4d5f8e3243e26aec26104c61aaa6a0d1af069638ea68fc16f0b25344e33d90f899f7150c7bc85928e2b1bbc38a4cf78b9607944a44ced8cf20c8c761472f8286067a362c225228d174e19e881c867f020402e80ed23e108ae27f86c4826b080c03082bd008602043c385d30e7e1cbc38f8fc304560cfc09a835a99d30ddc0af4ce7a526128c0748c238b7649fa5d2c0950589272e9c690bc91df15d471041659cea38940b28d3491d71bdc380486f82de4182419c5cf1b9d202e92185c68f4b1e948cf426f8cd609ba401c71307a91f9e33f86af0fcd1fbe2dc87eb8aaa446a3f3c7ff0e191f9612886e526010c8619092f48fc73bf483947d79d223a641b68e1e8af715ec5bc840517491f1623e85348d87139c86d46bb8d861aec38047c3821e4bba3dcd3af22111eae35387048f4b1c4c1eb83d525521c1a3cfc06b24dd1e4e0c5819103a2167a3c6cd5f096a35723c5cd871c791d9604882b911151d3606990928e93040c05b471d89f2129a34ac4570d291b062bc84e723b51a6e02981ae8d2b438c972469180ba0b947c340d7819a035c0fd468f852248ba346c3912285187633a90f88c33444412482668b670e147ad458f8d264b1a2bec66505ba14148cd45398cda479a283c03305560ac417f86ce89c717a412844938cde0a9416e44738d2e1a52233c23b265d118633d82de8893091c8944443888604f40a089ca888727dc09d8a9e8883298452c8519148d10e6509813b15890dce71a8e0102c6354a1b7d29d0b010bf60e4933285d707447b2429b8bc2176c32142818e2e4db47f2426b8d021ac2133c6790bf9097633f92dc84b70fec10e88a684af19bc152866484a3127484e4209848e0d920abc1db061639fc74186491cf1054e01a8f0d17750456336867b004d030608380b0817f07249448e76804713a40e387dc802304641b6878c801b03f4852400b80aa4a1a003c08901564892001d3b91aea000c17282831ae5000e0a9800b004635ec00180bf22c5000e005934b0182054c08a800d1afa35ac0118d7b000e359c67382091ade000c398875f1f06119c89e85ff27ba1f92006c0071ace4d2c27884ef0021000e6b582091ade001c6b3934b19ce05940608153022a055c00580231af603ac039800d000635e479085ff26ce4aea104d3df000e359c9a58ce702ca03046b9815301d63f5c39c87a1041235c44058d768413055c00580231af6185478340c18016054c08980c11afd055e005836902ae35bc06080071ace054c9a58ce71afe458c0898d6b0fc635ca0abc369018e001c6b3815301d64d2c67393bd1ada03048b18d6b02ca055c7eb40c1804635ec05fc4e927f5008e0038d6702a64d2c27384f509e635fc8b180119b0602fc6c0400b82a603ac9a58ce700ba001c6b38d770386002c7d28fb31f22008c6b7836d04f600447524023a696339c9f78209000e359c6bb81c32696339c02e815301d6002c3ee8731001a35e401180c11f0e4f946b58d7504ce09446b6400da696339c01f8256801708246bb80071ace054c0678023010a021c000800d1ae235f40058d6d04164bcc6bc82570e623e0c13d93bd1add095e0a980eb2696339c01180c105f201cc8b185068017002c0038d671aee4edc6b7836d0fd61e2c79e8ea4841308249dc425182a603548d692eb1af508260038d671aee070c0a980eb2696339c8fe934b19ce054c0038d6702ca35ac1288d77038603ac06980cf019a008c0608c231f8e09741bf8d690bfe1ba41a58f65041215cc2cf8daf07de114c2309223006e016411e8fe3263e4fca104d34b19ce054c8b1800701d635ec2c084590c3216741b7400782a603ac9a58ce700ba008c06080070226043c6bf8d6b04121ec412d825727ca0bf46b785771aee35ec0dc82f108b221ba12dc153277e001a12cc5c10b65095e003826b27f208243d88153000e043c6b581131afe03ac9a58ce708b2139c67492e50886360c6be85ff0d8235c4175874d0376124a104c00704d61cc40a98007021e) (ReplayFast.packedGroup 6 0x3c5a14acb6d071e23ac5b78b05110e2ddc5bc888316e6122414a8b2d1ee219fc84542958912374487b8f7107fe102c14a82930cfe1a0c28d81710b2a05ce2d4870c82e305c40b987208a37146c18686b691f737445c148eb871e23ac47d84091ba22e7247dcb9117262dfc24485431e2205b40b789e7171223c659f90fd03aa02440d448eb961a3be458448898a862222461c393113b00643d248978d4217847ac85a921ea01ac242926e91271664386488996ca2d9c8a3821d226e29f4049896a871f0e3c4448588912345cc92c859091131c3c37687010ca620ba1c7c89d115e225c38788c3071e2dac51c8b6711122cac5b29147043a08941c9836714f922265b29173228e19fc10e82250cce224c53e438f915e1c3c4618891071e497c5bc8a3b11d62cb400c888907261e92475c8af16ea0c2c8f58d8509720b148b9821d044a19fc53f866711270e443738360871f2dcc5208b9311d62ccc1c78a850a86024c4b9438f8032224c1c787a491d747ac28c8b8891871bb403448af8bc21a84333489d912e1bb4387882f0caa1c0244bc643112b1a848fb900c91232dfc5b78b810aca3612446c6ed11d51af62ed86ef0a721af482348858142137243cc2a52146095a433d2cf1f5521563748faa90874a340828336907b2dec44b8b94906b00642ad92fb006920962dc88fc901b1bac400c0191df91fde39a87c08faf4d5c5bd478d8d424b42300c01917e909763528706829f179c97e413385160972035c6a10e0901a6337870080cf178435088350cc1019694881b080b71e3467a401980b601941c98065029e16a400c813306c50066034806500d6019c2c2814f0b5216042a0801910022214049884280d3161c032c06505060194034827906cd01a6749863900ca09e402d832320ea019c034837d0fae219a032c06508fa48042c440659d26016c300885500ca0e1c433880d11e21fdc83a862f11f6173c41e85831186373c45791e51b1a209241ec8f10c5e23ec1fd8d84901b18e474947f79d26180402d8065070e219c899885480cb01a403282890c7218bc10e88f1228e23ea300c6390c5e23c447d805b071a01a403288a30511103633990f884a716a433f8e44827f4a141b2413380d6019c8dd40dfa27e009a06ecf830e624b52067c4e70879016e44e858301be225444e883d2506203443c80dd019e01a4032840d1186050409f813310aa0e0c433860103fa016c0b18d2106da349a02dc7f7003201a4033806500b6384c6848253050618e423e84771c7623c470c840122ad20f62c388fa881b22742c3840d10f22034300c1e51119103644e85871186037406781fd00d2377c06e80cf03fa01ac6f5889d0b0e037406781fd0c02103444e80df050618e431f827d1bc623c441e8dcf1121103644e801910f20374067806b00ca07d42c38583111a4a540ef880d118604f467e8deb0c7211f423b88f11bda37a4200840d0d814a5644e858710494a4e13e9128a50b1ba42b5489d80322274941c6f901bd225600c88949a0716a492248958c5a18bc44e4891915e11860578460817702ec03a40df9a06037c40648818ad61ba41b140df8c5a18dc31e870f0c821bb406f80cf00d2019400c88951122173c4518289066e17bc78985851101228e10e914691032204451888490f719d48c9487990f621e293fc5e10d42187a937c6fd0cbd21ee320887aa4b70a941d44f0f8a9e3c3a90fc6eb07464c7a90dd2290f49482e32f866505fe4c7a8bfd17f0d6147be37791ef1c351ee63dc92c6a40f163c01351fd896a1f82108c2d702f208426d3cda7033606646f64da78006065c6d34d4b8116352a8f8d1f11b7e03fc6d951f181e203cc76951e78df60f6a824c095000536a615b8da882474e8400781229b3702040438d9a8b33166428192829c8f17048244d8b9e1a15aa2aec4090981156e2ae855b0069361e57e8b5f075a2ca23c5cd870f16362c25c8e468a5313ac3578528a39b095c28288caa173176c85c51bd966e27ac0ef8b8c9b07360c94a911aa35b19bc2f482a30cc140561529014867f058c19f519b8a0a4b2a46dc08d11b5412627280fd02b241228c0c0d101ca14f28bfc4b30c9545ee1128fb6a2df110c49181431295459638392a90e11458e06980e303ed446e01d80f502ce01ca885c27f06cd44260af81cb1d1943ce04282e31f4943c6089853ca1cb1c4c1ec50e3854a4b7286dc3831eb5435e37485510aa623741b250cb89ba0f3e1e784d6a18b02bc33d8eb8a17308fc13350ab8a0a4662852c3fb238d086e2f4821aa13704ec953509387163792839c63717b1418628e826a8323101c6c2412d8322063c71b812d006203942288580a0a307440c7504b87ce3b0e7618450a07302449c94f9799de3e5c7c55011890a403635090dca0171a8432150098b9a402275fcebf05ad40261fd8266a0030fec10e82669fff14142534ff5890a198a7f8c15b025d3f960b7872e9fb7015c2fd904a9f8f08bc11e80349f5b03ec187932503dd3e860b7813b033d3e367c6934f027a04ec5504f8d932624940a1894c887310e44d94f89875a41827c3c4030a2a159c2e5819d098116b619e85ac866b4e6c19a818a9efb101c4714f75a62a15aa7b7c2f105da3a8a7b5c9a312ce077c4914d2997f234a45094f53922a27640f289e49e9336bc79cc57521a2)))) (q (q (ReplayFast.packedGroup 6 0x29f600c8e1a948700648034a3b803248ea1fcc01907f10c6600c8318947300649584a1d80324aa24f5c0191af1278e00c922493b3006494349bf80324a3a4dbc01924c525de00c925c92eb00648ce495d8032488a295c0190a55237600c88dc929f00649104929803248b23c0c0190f01245600c8ff6912300648b6432d80320cb241cc01921dd03a600c80e8806b006401a47d780323c32382c705070a1c440498b8f151a1f5c44888388faf024c41e856703b21f5c8438b8691230064339869f26aa1c446b990870dc648e450d80e90a6602947af84dd07d2163c25747058e0a0e1438886f3012635cc5c7883993da077c50e4705870a1c145ca87a5148a2e3c5b6883d13da3da48358ffb03b243ac242816d0a8236445c347a58e2221ea382c093210e20f493e44498c7a0e120a7c7110d260a940a78704870b024c1c28b790f4a2dec5b889e3165a077c4b681f9089229fc09d88491bca0e2c56847a596e22de40498b7b0dda1c3c6b987a516c115ee19c8e2888930d140ed88bf0d1a28ea1c2c385166211244ec895d03ba04f495585c70a82150c2d48b2f1eee067a224c385166e11240498b310dda1c3c6b987a516550e16448857b08921c3c04981f91072245449d81431036253c1a5870907160e1248ac1db027a067c0d2816d01222454529918b1ec24aac54085a90a82168248ac1db1506206c56a838b22d120e64df8a53122915ee4488449012624a45c989eb171a46f44bc813d0af604f41a2870f0dda34ac2e392ab02da16a42a083ab223a1bac73b88388af715ec2b349298892024c4ba8a4312ee25c4475892892ef076c09e819f02da20824bac8910892024c7a98a43117e26da448c449012625d44488a8b14a625e2448c97911224a224bac4490dda024c3878d7315222b4c4ba8977210e2b624bbca7d147208947ca8f0523562b3a4bacad308921bb4049870f1ae62a444ba8a7d14a625aa4bac093106625d45438a5312ed2a1e77c862892eb0a943c6914b15ae25d49348a8695b310243d281d916f92b4e224927b01252b262f3924a92ef3be44bb4a918dda024c3878d7317262e245b28519222625ca534c40912d5290e1a2868c88932ce45ca844901262e7c5c789ed03be171c2d48e2b112e2a343eb872f231605b4520c7fb170d225e0ef8345117e29141d282a5051649d45ce444996722e5444b8b9f08922e3a51ed13314470874444c4611f3e4522224c093210e2e1c2a18889151a288c01386f3068a112483c92bf07ee431244bc093210e2e545cf8b6d107a2e3c5c385191b0a1f7c2ae8b99091202445ce8e61112d232e40088ca9453077c59f48898ac20fec4448a45044a0c2c7ca82bf23562b6a511c3451446291418588bf06ca075410e8fb50361288e15288a88127024c50ac63d0b1127a6379913e8c2f185c2c043cb971a46f4405439f87960e7a4f3c1df101523ae18593909123294c1c88a8a910716e47104093812616e47108093172a220c2dc85550fde167c5ce84850ba238ac3254889a292443c8f24883973e024c5b6883d171e1f7c24292f08f4b218c92c91d6852b16e48cf4093852a18f4049429596f60a540498b110f4a2e54339871123262a348bd8a448f4b2c4404982950b2a1e945c348159b421c1a3d2c54303b20fec3ae8a8d067a35144f6475d815e4afc0d78485236d1656339871123250e3e336934281270a541c780930b2a006440a87a48b2b0e3c1c98092870b15d41bc4093871e1c3c376829501262de45b9838514fe3c4c51d8225228e16521c2c2950e1e39dc51d91751659024e1c7829511120e142d9809316fe2e145978a81147a08948b98f990cfe2e0c33688828127024c5c98a4324ee2a2a049ca41012628b493b8a6c812745d42a18a15012624a22d9c70f0dda3c4a1c2ca230b662dfc5c28b2f147a0e1456983ad22cd0e163878343070a464c1b0866d043a375c5c145b38e1e29a43ae8b37148616cc56c860713ce2e6a3aec543145223ac2a18a910e1e26dc4ec917311221d74784867f090a27a4145866d0cc52a46475870f232619b45488a2d0eba2cd2548cf8902da1c3c998921c91d716cc376870f159245d44754a69972629065999175148128a69218d1e91131c3c3768b09161e2bfc5488a691e2628a4316822511112a4651191751451288e11d9136871f0e3c5bd488780322a421c7c38f052a2e545c38a23110d2a167bc839c94471c4c5cf86f31e2629143ae8b9d13cf19b48c9475d909a1d7247dc7131e2523ae7898a229113451c585438f871e2dea441cf050be20a2c2e68660871f2e1c14a838f16222e545ce8dd7043a2ce44418adb043a4cbc443ca8d0a86024c4bd488386820eb47848f8923060a2c0b78a4513da159633d80af05b9146e96286b2871f2e1c2a18295172a19b41c78b9908174034350848502e616421c7cb11071e150c6c2914707f6158c10e932f151a08943eb8a4523ca4afc23081131d790e3e336838f15b62ce4784828b268a2e621c7c5430b9e2b6c1a09026852b0e3c31e8294829f42640a78d80871f2db45bd82950c562e542048d8517310a5614a838f16c62d843168888871f0e3c205851b16de159447d451b88160a5428d8ef916f212247b886810b2b18b45ba451b88160e3c14a8b7716d236143168b9688170e3c14a8b7317222dfc2a1870f1062) (ReplayFast.packedGroup 6 0x280a487c90f13892dbe28b8f0a92ef463c4bb4b6b8cf6029c68d4b2b8dce2cac4db42b385be0b7418b82b29667101c202897c8af703942bd4b2b889a187a57fc53d09b12b5612083668ebb1ba45dd875c94db463c44d84151101290e46e83668ebb109c4db424d87f61d7211cc13f0ad6093411c4a41835e468c5854a3f830200d2516c1d30e1127a62c68d8293cf061c4f285a30dd24cb24f2c1870b49267e2118413136d19c633886ef2229226e1b382411135227e2e985551fa2440a44dc9b706c5208619588208d4f1a9c16c48979af60b7a43dc10305b508e611c87d68893074422442358de208d21e5c54d0b3e16941e585bb2735202e96e90770d46129a3fac03514fe492a3a9c5b91b5d156e2ad859e8ea3091411980348d7727740ed81df133d1a9e7a782da8c3b14cc29680e88bc715342c045d38aaa308a2bdd12f262e1e0a206c1f303550f2e378854f0dd50dd637483750b010e8609d81db1bc90d068cf850b21150cce285892e85ab1aa435380e88563178467541e1a31e2bfa0d1c2190561037e71b837e817f42f4306409383c218f40f0871101260b541a090d916da0ccc52280df13da02542c78e8f02da02fc54681a312f502fe1a082d503c202fc0494341866629145888b9505aa078438880930de2103489f8b6d173a0d041e58ada86830a441a083a102da1fd452040bf8e220e7c05f43cb83c2422c38880930de21aec7df42d585aa25ea1cfc61d01bf1bc406f433383c21c4430e809285ab078404982d506662ce45c7839f151a04ec695857b06b50e7e37883450a9a40ec8fa92c686670b5458883330ba62a32199c2d5171e2ce40ca81f903c21c4404985e3148a0f2c9aa8b11114206545c3816f1f1243ec56d8091275e0e0c0c783331bee0e7a2f1c7a503c10f2e2068f1c85ab0b5404981e107961c4430e854d0ea2178c5518a8c8ea328b45518a6c8bc729bc51f43cb83c21c445998a6f17110b560f0809313da1c4437889e910f61c04013867305aa15342b5931516c248aa0f0c0930b0a07821c2c393161107865ca81e116de0f2c4bd8a8d027621241af8adb1c7a0e121e5c1e1071a0784450889c878339bc38342358a9a178a0f0c09303c2161459c41e18ea627940f0823507820f2c4f3897103b622fc4178e21147e19fc3648b8b24ea0a2c8a588a915aa212454143c183c208d440541e196de27943a98b9f072e227c44d897b171e076c9088f611eae07841e685130d5e071c17388970ea22a343d48849078127965958b948ea7024c2c28752901727947a9880a8ea72ce43a98a4316222dac1b48b6f113e2e7c4bd8b8f03b63d5c9c8921107620ebc18685130c8617fc1318f8f1ce92dbe11a89ec8ea72dbc1c58b6f16222ce411a89ed113e226c5cf897b171e076c7ab85c7272248441d883af061a144c3a983830fb22a3484d85b496df024c2c28b6b846a2ce45c789ed161a3d5a5b4c5b91e912d9e18b832501d12c365888b39075a2b6a521c23503f10c66350870c85a7035407281f484bb05f418c4235961a08d404986f10e2635cc586823501261bc4389870105a619f452181b124521c4c0f981f1233e09745b1c5bd01d1290e914871316c6439408281ab02fa290c5b2c6a30e0d2d8e0f9918523c50b4e58682d310970c8c87242d3961a024c37887130e0208d4169922903e607c48cf908b1612212c46d827d05ad0b4e16982cf21ca069c1d44235965608d2425c71315b1132626486538ca612d42598db88ca73b8425c8dbc80b7016c6b284b3097233e2264cdbf1de212dc771423581262c3411a86f10e261c04336918f0ca615ac26a84c9035e06c497881f303e24a448ac86eb1ea21eac95b80e88f5716f43d546538de21c4c380854f0aa6019426a885e80cb01940d74235961a024c37887130e0208d433e87130de21c042a6856b1b8e48ac5b092f10ca6212a5b0d3311ec908d658680930de21c4c380866f05aa024c8f1918f046a06bc0d89315252108d611a8b0d01261bc40548431110e4c4a11acb0d01261bc438987010cde08d416ad2f110961414476423581262c3438982d5035e06c40e4929122b208d446442d581262c3437887130e020b548804b37a62610c2586cb0d165716140494b0da3222c342d48b39171e49144bd4b0d9656024c5ca8b370a9a109c5dd895d16192cde59c8b9f12f62db49188b8e870b0e145464b3585f61c32595c0930a9a2caa598c6ab0e192cae5958092965f03448c24b2b8ad61c34587820f0b012c3e456930c961b1bc42b586eb07f6230e2e685ee870b08945224247a35206c211ad18f0de23c4c123823524ca0062049c093070a48a44618588904348a438991c90f7102fe1c680bf10064b049d1832f03ed11262cd818d06a647d205fc82111520d141c688032582450c18e80be870b0e1431e844916f51c1608280b68893112459c83850c7a1c1200cc0191b15236e00c88da961700646a5455b8032156a584c01924352c1600c91ee95ff006486b4ad98032459256bc0191f8d2b4e00c8ce68667006419947e380321f8a30cc0190c31178e00c85e2864300641904473803211ca3dcc0190f71001e00c800695a300647c9400b8032002a567c01922a52a4600c92f28253006409441538032054a545c0191b1d24be00c892e950f00649c44a8180324e1a53fc0192221)) (q (ReplayFast.packedGroup 6 0x1b5496f865ea1330e4482a8c238e9a0e4431c82090b11260e2aa8d229027204c4c1474d8e9a09f41c1839106ca1ba41a4858f2132308c752815f1f8e190c2dc8baea13309f489483650b1e1ba43a683912132420669186428e9b09f4894874c9537291c527883314b5260e8b3898307911d363a683830b1e0e441c0827d06ca1ba437383491d4a3f1c3218ebd153641d62df8f6524393f1e1c892529d7b463c75e4ea584723f1c3214abba102459c409cf531f3e38523a6c3910de60e0c2c790990c860e0413e83650dd21b9c1a4874d0042204c54dcbaf15761c2437e90749027204c97e920b0dfa19523a6c3910b1e4264321909b1b5e0e041c183910de6163c84c827d06ca0d2432186e70dd21d344098baf157619fc54d48138b1e204c37e884d1535204e38087030cc11d3605c8ea506921ba437983830b1e0e041c8828704e20a0c145931f0d4a1d3455d8813126a26ec52c84411d51195632a8706a13709f41b286e92591426613e8639270a0e4409f8588a10341f45ac4f53879222fc51583ad144d2a6e2c18daf0d62110471d8f5322e62a6a437cd8710dd41f65ad9079967620cc5a150758042007c35286a30556129c3324cff831e0744384481390260c2c67f895b1e12255270ac95b075a25524c1c9831269204e59d89e1159a2c0c5a480951025290680685e10d4209c430f8f230b720c6218bc317148206c26f1c5bf0dd2190c5878bae89431284351865e9a4716e479c8bae99ff33fc6f18d2302c638524cfc99f0c8525ae4bf896aa0d700f42bc481382de204a724c6f317123922813c3f709bd141e4008507006936c68138db08fc700d425287e29bd337a446e50558b06190a5cbd195172d409e37292a49cc30e048c88e609b370f7c6cd500780aa37aa7fbc1830ea63f1e8c781e10826267c46e836496d3160c5b44fbf8de63ed6388913e9f3f07940ed8a089f3b3cb44aa441b883607827c9ce131f1e07945044f8f92d2384c4f04f89973a2db42448b869ef32c647968ae09eef2d741d98a369ed319bc5ad8af71e5a2c927a9ca5b22e62d6254dcb5b10662cea4c1c1db13751e2e4eb895b15362c0a02dc98300b6058c3c54f4fa27a415432f4f4b8cde4df27a4cd8f1355241e483892494d3077c4d2496d92da29a44b94f47936237444d54f0d80a201f277ec8ad0aea1e0a75dcb230522296a2bdd1410a8a15ec4764eb99d722c4a6f5cebb00c934966928deb1d0d3af61a48065136e48fc75dc0b501a23d9275ccb3b15ba291c3038bb69d2b4a6c94c4e939ba23002684cbd51a122c62727cf651c9d39f6121826e9cc3226c597c5e70a0f141c6ef456f8ade057c59781b09c772f245eb8519174d38369c082d89a1f343c7068bcc9c372f0c0b789f89c33343c453d147114e30026a5c66d213a352c32f4e0d8806101c5d94d0f880a101c5d349719e0625c224fc5511c1a343c24f88ec9c2707740ed8b52920f26940ef89688adf072c48340bf8ade02fa6f5c4571d1126de1a289b70a0e37aa706c0311bd10cde07180d1066d382635d89649c0f1bcc9304df7a28e2fc26f5c6e71bbe26da6f4c4a51a1d21be57e8a1317d221bc5944ddf893642726e7d1471355128e25190d49b8f283c4d68bd1255a2f8a6dec40917ad362e2e98d8b13d536be5098bd717d24ab44d94d1b8dd22ebe235858097472f142018bae95ff10142038ba29487022404780cd01b62bfa411c66d232e20021c6c44d10450e061c0838c9047346c675834914850e361c688231139366e01f86c0920f4acc0af44ad920e00c42564d918b121d741b2465d89960b6c32e8e7c9b1f28345f092ad1799260e7068e091c0d25e6018843292e32e7c5b68519171d25ae4bc896b0a3225c24bfc9831346145c4bf4d8b893e03a26b2cd651a69260e28a851d1305360e3378dc49af31b9c3304d659d5e11647594d4b85fe0aaa69bce911b560aec7514d27807600e40014cf981ea07ba432c86519f247b46a94d21840604d49b44d1b8dce0d8a684c291149d33f628a8bb899f3478422a8d4c8a77044429d425390d6094c7b14cf58a3a3aa2673ca7f17eb25746754bbba716364c21286771d2a3ae4029801926fe02c406a8107095e3d2a5cdc4610aca0bdca024b97a5e21fec24c818300692e56180870697270fec2604b91a71610949bf824b0031093612681d8971b023404482dc971719d40468089274a0b6a415d081065a4cfc074413f9d2a04fc215897484931094897420990560924104912b17133a5421589b6970b17646754b8383b6099a5c0d1e513b2394a5bfc2e725f12d8e1ef86c093231c444184443a2de110c4c84ab58e224812503c5bf16c511760b3845c93bf1d3441c41e183c215aa487cf9d121d08e612182388c330b6416f8f072609099e4ef81e5140d0826464861904ce1b9c10449c5938a3aec69b8b4a8a5303fc294497781da2ad212cc4e904b107b607e81ec8d8703d4361423992ee463c11c457d8106366a2a8c55117750e262be866085030e24140401180c20042348c0f70d210fe691483f896fb038c9574b79880641f2569c55515a51b0622c86c08d2b00fc34a476586061d925bbc0fb27b100360dd800c84b306ec12c4a81a4522a025bac66f270507b60dd81ec8c3320ac30c4a87a4522a1a5b9d2291475276e2b28f47257d27164ed891d03ca) (q (ReplayFast.packedGroup 6 0x24c5cb9193208e38842df85730782034c795807d0486393a11cc23924f605a211cc16907223d6c0b4839109b60e040fc85850c8218dc049870f0c7a0cd4120827f069238842d485b90aea15cc67f83c11b92034c79580b110ca0fec18b81f904710d2619a824102d20e4426d870f0c8218f409f866d165e1fbc67f919711ba26dc2ac8974866b44dc0b4431792c23d8c4b3424389aa219211cc2391b46247c6c2891c847308e46c28d77131908e64ab83ad12a505e650385e282d305e40b4827d251105e68948169827e0cd418b90db02d2090c1c0813f0b2a08741b1416984860e041a4813f066a165411c836506720d1c0bc8169172e22f42e9918d0dfa16246b381fc82d305a455d81e515e62fcc5fb923d11690d2609f83350b2a0e048c883171cc20e0c1218363043a0d241b24363907a0d9a121c13f066a0e048c882430c72364218bc38104762dac057831708c10d2633686f30dd21b9c1a489b7241602ac24e8064847304fc19a841b047216543214335827e0d8c3888e77066a3d6c1b183811f7e179431a863f0c0e0e6c04984070d7117961b18ea1027d0e6e58c8ae1168634247844363866a136c1b143678bca2d621b1c3351eb60d8c2c4898306c60e044094363a0aa04fc1218366866b199c3d2813f0de6220c1b187ef1cbe15543fd85b9066a038c59843638702199c09f867b04760e0c453839b06c61d34349813d1ef1229e82a88838cce04fc11d836687370e6c68d899f10e30c0c76a466784fa04fc37990890cce220c1c1813f0702204c3f7887102d1204e40989e116063e3c5a483631eb9220e3338381070604fc2c180931d42220643889e112d22d4c67a8b5e90e3220c3a6478b803e02c2333c13f06cf4e2c929436393c225a409e8b428413179c013413f841204fc1b18345228644c444d86f31592009a1b1c13f09b60d8c37983670c6e18f438792608adf033403e4367a1b60e041b18667043a090c1b388a70caa386430343678cce09041218209027e2204611922b0ade3fdc6f54363827e136c09f820906c60d9c1a3834904821e2c8c785b9106920f654d8aba8f170d8c1b382411d79082609f928904110d86687883c8413082409f84da84130d8438888bd06c218fc1b082091429195631f8092841304fc7ad83610b1e18f431a858301260e041048d8e86c30d8438786370caa381a1b0c65506c21e2c453821d0ccd1e2e31c83610b11199e09f836686c3160c32a8b69027e0d841a18ceb0b9a199c6c780931b3e2ee45d88bb520c22eda333c24321510d865b48655070204fc1b08a691b1d0d86438854d04860d845c4856a8cab195409f8f5a8cab04fc6d091230caa19041c08667232a15543c548839f3e2aea3c5c36306ce0d246f4466790262eba32ac13f2246190c441813f22160e046d0813f2246190c3878cff03f210b404985350de60d8c1b387010dce3e6c32a8865227a15dc3338dc90cfe25fc358878a9b4336842c290549b43176c73e93851c912ff66de8bb8914f2ff4453914727512ff65fe8bff17f6361c9174d8f97662ff45918a0d17c2361c0b7910c8c0f2d645fe8b2315ea181c52d4d879d762ff2691c6e50bce248e218856a90e324144148877108222cc43888d68f1707e47b5878b1245227e763889e9a371a4c3a68e130799308e2a685831ee92ebe5ac8b3b1686497c5a44a9b953607946fb8bf295770f247a98d869537373c4d64813902636ba534c209012525d609785750e1120c66e591ca84cb2e54132478b9b4e394235ccd851d25082675c8d9f1a0e1744600416996be2d647bb8b5a827f04fc37981688347427c38441698e221c0435c870682af418c1f585ea827f09f4894838307220e0409f83650dd20d241048169161e16245d785b90b7e055c7b281aa82d304fc104827d06ca1ba41c8912903460e041c8827d22520e0c0b489690e9b26944928e151ead05a61c1827d027e0d941c08391225205a410482830b120d1c31c878b26fa1bf46c7907d10623e7c3a685c717611e2e19c828b102a368437e870d0b521e2c4ad8f9d12d11e2e6c7878b20f9082613e83650dd20e4410492c90c8504fe13e912902d20e0c1c88381027e0d941a48ea5161e05e437485890c722ebc2d48eb90e9b1d342e3886303ca2d7a3a6cbf117ee3be45e441578dd2407494892530c86415c5d7413f84fa44a41c1839107020d94374813f02ae068e691858882f3256c49a895512d2181c4d841579b5e371c9298178827f09f48948b69070207e40b486f3070609f41b286e92252068c1c88283095a055c09f905482af036406d8829102221fc420890512161aac0ab417995762a6a0b4c74d0f4a0e44141827d0e9a0e0c1b281691e960a7c9cb8179014619bc37380a912ea128407483811bc609f41b2816907220d247528fc6933f1a4c0d28f9f14d11a4e4eb8f2d13a50e6e4f08b0316923e3c7ae41698e9a1e9413e874d06ca05a437482830ad24e5c1c8839b1f8e42022e7ce1512d10e6e104899f225d05a613e874d06ca1b9c1418f4b02f219bc2b4838307220e0461186930c8642647b4847d1b5e114c19c828b08d63d242e7907907361e2c6c285f11c2a16a40e3804b1f3e346c3868949029a19fc71f816902d61ac477d8e3b27e204f4413478b873638547cf85c716420eb4579439b87361e2a349c6930e22) (ReplayFast.packedGroup 6 0x18163188092887f17ec21643098b3a4bf2146c74309de021c0778c57019607a410f828d06120afa00aca77128e0794556400589ea18143be8121002a00149b1843e9bc71a242474de1a70a221a459c4c91165377e1a59239110d0c8619081f301d1112e2ab844a9aab1bbc38990249aa346bc8a588bb0302155c22582a90542009a3fac6ef0fe92e7e11f80268aaf10a41379240889719dc53f844b13c50e266cc8b9e84a319e42ed8d3b054a09bc1c482510aad349e0fc8de48adf04ec0ee8f5c8497006c2b74237849608dc01a4b839a4e01d24dfc9bf02bd2d466938072969b018c04384ed1f49277617292128d77277435d81dd1699099e13381dd17062d42104c05704110abe01382ae9a33022404784dc883f35446aa858d1a31014e339852f0c661dec20f805309c11dee105813f049d0976389825d0ef5276e6e88dd707f608744ed4dd5a23e1b9c12b4dcf884209ba6e5c6e30755371e32486b49b7b1024471451b8d02146a6b1ce7b230d2c162a6841908562c1251dc5db054a358c43f8a3a94cf08945334daf844a4242533c13f14cd369e49a829112b5368e25c8f2707e5368607890f29b3b13942598fdc9b3318dc0494d918ebe1ec4279939f0a21363e0e68e209b170a7c16e4b3383622ccc0d74979803a25e26bed1a31c5934b6069908c9a3737b469681631c390e8659c89ed12f60e84546413585ca04d2687c1c31fc533f6191823f08c104d609a921299cf4d4449a4bf5805e00741274bbb9d5e13cc75a4baf83ae15aa5d1c2a11ea92e265ee923d1e2e2fda5bad37b136521ee6d38e511b4e36746ed47d78dca35843eb46a790f61a9a599c1c921812cbe145922e8ab30d3c2ac4b2b973229746018b6f176902de05b893495ff0fec10e826e816f26147c680b72092249256ac5d50c9922be30e84dc889b150c0ec85c30b220fec7b340678d4249fc8ad8067115e113497f45398bb614e2561c5f710b52aee20b842912b92a6e242866494db28440a18bd494d32f440a18a0e9003179c0c0880115ae02a42494a41937604ec49a49b782de2aa21b7c34f254505760ae81cd06dd0a061a5828084bf296449a81dd1375086e1a6825f041a086410d499f80a603024b8c97117f233f45cf498b843238324c1c34b11f120d615188348ab315647f84981811a022416d497f854200924bac6e31e2525ce028843292db463421949678156366224dc49b006908be117823d0031254e7e28d96847319b411c8f1912a508e60c28238906b3f4441a49618a623d7a2f8cde10be1255e336849709fe135a199c95700f908c63898a1b0462467c199870684bb097480a4957821a3d7a4a9c49d1f55247e83193150015229e45389e291db0a9424980ad11bb21fc5b948c9867223e2453c2a916e50d9e6d683671af9227e018818c9137162c79148939302262c2018972911f2ccc4b6482b8bda20aa441c02d1b150e3e2f0838e8943179c25048818de2411a43fc5e71bbd05c6041817090f304fc82c4011808e004235dc3c30d7520d66e688348ef71b2438443678e260a7497b934710721a741b3877a90df0a945ba8557004244bc8518257239a129a12ec2a510f20ea4961850504b920f68e286289057101404948138e3244fa402caff1745156e4ec855a8f4b16f45b3479fa26a06c23aecdd5201e19fc966474da70a09bc2ed842b08322fd235cc5990cbd1aa6449865e8d271c4c1e0468d885610646734667803a019230bc6ef23a9181e38990f88c030aa44f1454b83aa152a2f2c10b05bd178e3358e428b2b1c4c7dd92c087130a941c4458185ce0f147d6455796ea015424944db890a19fc42240df81be0e9a233c1c51585113e96e88450556039c8cc441b81a249521cdc2a307110e460338599115d0e369c283468707266c244898486f71b9430b870c86cf13fc27e870a86cb2cec5ae848916910d8e10690c286931a6c91f43478d4a1a8c0744345a5e216e444f43178cea20aa124c2191029090e38992b68483121483b4239893a4c042d186e50e0614e20f0c249177505e65f88a0d03be2d620b4cbc908122ec209fc13f25264a2209fc13f0c5a05a40f0919502f1078609f816906861bcc1c083830aae07848c8889a83c305a41c18343027e098c1bd819302ba119c1c08179011a023c0668829108221dc43f881111ae22bc0fa81db02de425c4824179827e0d0c379838304c60dec2ab815b0c0105a609f816902f24ce42dc9195027e0e3477e85e282f304fc99c81690472136c09f83810b06024c315888114da07846118ad51bd648aa0b4c13f267204fc0b485b90aaa3bf42c0844f11fa160c8ca827d1b220c644764169827e18ac0b48178847735dc0494179a67204fa0b4c13f0702090411d8365119205a48c781e1161e019405180a904861e7c354817882d304fc120862702d2160c049838110de0c5c414881119ea239a18bc23b06ca15343ae8f030d6e1ac4181867f04860c5c19ac0550ad50c5e1a3823b100a0acc37e8814848708ec1b2813f04e22caa0b4c23b06ca04fc0b4888f0eb9090613e83810472160c0498881231e07844648d9100ca401c91542398c4e04fa104c055056505a63378a40827f0e043798169072208e48c8889b027e0d14925868d041104fe0b4839104720e0409f91911136008401880330c7a18dc37986410e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a439e8b771d5517161f4919b095210c475186450bf6453c74841e980a20c1425a8eb107d207a46f9430599de09fc74841e9944617142fd8e908227041c0868dab1a6a2a14089908e82b3083c7574113822239d44c48eb714d203ac28681131d4e041c6d5810d1a6a2a146f987370ef21ccc39f873100ba06742e28c5703d607a44bb8e91056a0c147518a790b8605647584a85821a044448b4a838ae63ad20b2c57702c926260888e75131229a60dd81b71d6a29762ba8e249313262475784f502263a9c174810d1a6a041c6d580390102044407589171fa5288e2188a0f896226b646c8df29313044c75382e9021a34d40838dab007202040888e7501d615cc2bb8eb502ca13dc0dd8fd292cf34d47598d6508b6429c75649179cea34d447fc1671be523864c481df122d21c6376870f1ae520d68ff8e809027190454148018c5a2f1a3f8c1af051639ea35dc18524b508e611c80268aa719bc16f904f015220d2214c0ab0852137a133c2671ed5107635d8e0886ef355c562432992ba0dda117c22f22910a465ae8afb075a2c9a117c635083a16cc5c8822f1ce21622117ccfd0c7235f2071c29116b6038c592822f141e0ca45e88bf303be04fc55f8a690aa51b3e0ef83cd10e2389a2a9c81b0e5e46d457b43998aa62b5a194c29116b608bc507832918062fcc6998e0686531bc455a813f157e29741488b5b045e283c1cc8a69065208bc507829116b6076c4d6439f9dea2bfc69e439985222d6c52e839f0616300c6f4813f157e08bc5078f3b07320d7a1cfc13f157e29741488b5b045e283c1cf8bfb1e763f521cfc39f176a23fc33b8425246e1b3c12280188d9f0e7c9c58bb486530ca40d2439f827e29741488b5b045e283c2588ba51e762fec31c8635165508be0718b25045e0a445ad839f1806297418586cf17f604fc55f8f3b103e0a2c7f9422f8d9e2fec11787f11cda30023f8c7f1015e08bc0718b25054a21fc249805716e51fc63f8880118011fc65f9839f18062ed428c822f07f6038c4708b24845f0e7c6018bf301c62c941178bb50fe214644098c0111c313043ef80910912449c5f14813845e20063f88bb5073e300c5f980e3164a23fc409825710023752409c4850fbd08be09f8abf045e204c5e8422f845e30043678bfb115317444ed422f81c62c9447f822f11d91fc63678bfb176a1fc42028e068d9f2fcc1cf8c0312ce2ed428c88e101c62c94367802711520a2c6008a23210e2f8a511c48924da4024328496791c2038c59286cf004e0a445ad88ff027e2afc6a88a3d15ed23860718b250d9e2e7a454c0e3164a1b3c013813f157e22a42b2821d229644cc57b48a9976a0e7c0718b250d9e009c6018c0117e622a41d283a9157e1b9c1a5818515ee2f8c899848920021f7a367c39f18060a445f980e3164a2d6c69d8a5d06161b3c96e867f12ce23845da49678d9e4b7433f80e3164a34ec52e839f18060a445ad887f248e2dcc2868d468d9f0a2c0718b2505520a445ad839f180634ec52e830b0bb61bbc47f8967176a08e48b982bf0cfe0874367855714f9259e1cf8c0301c62c9469d8a5d05222d6c8be8bf2873f038c5928711073e2f4409f8abf1027294c4d640e381c6283c09f8abf067a0d6c1ccc13b1359038e4b3813f157e0a445ad80e314463eda071c29116b604fc55f80e3062f204c1e440e387320c5c6008bb505222d6c60180e317e6146454280d31bd607f45cc4deb8e121c1c2d4867f0b920f1435a4b99827e2afc37e8b98950b0c5c6018bb517e60e644b38c01027e2afc0718fb7043a23fc1e086fd0d3a03a45428b99836206ac048816d21fa23dc324828b17312a1614891a28d3b1bf4051935b1b29038e07180e50d564174386431792ce04fc55f869f1f6e0874963869d275e0c5a1ccc29116b62fcc6f58a0f1c1a0a2c7ab8399150937ae6f58bf30e1a16a41488b5b0b1e300c4b3813f157e3edc10e888910c62ed26f5c58f180637ac70689670cfe0a445ad813f157e3edc10e8889176a475c5f94e0d827e2afc19e8a0f11ee05b40b78be31a8a0d6c5e8819b0a9e44bc2d2930107f6121425f8bb49bd70a2c6f5813f157e0ee44b3866f052240dc5ad4deb851619fc2c78c0312ce19bc1cc8a8517e62e664b3813f157e3edc10e856505b22ed45c0c30311c12a161488b5b12ce04fc55f8a0f17e63edc9c8821d06063afa4b3c13f157e259c5fd8f3b1f6d259e52e89670c6a300a4b3c29117e62d6c31c913b1731204e0ea8a848d931b248cf47e38cf614ac4b38b808efb06243f1429185221c4c38a82910efa2f44409866f0c0d20961fd85ee9027204c5fd8c011bd6300c4128be305221c4c6898bb5091240a4703c583173120961488bfb1bd61c4c6898c031802153c4128485176a17441488bf30ca20a2c83890fd043a02448d04deb9cfe0a466f58af7052204fc55f8a0f109226b2148c29110272f443bec13f157e37ac57b926913590a4652e813f157e37ac57b8e070de20a444098c03027e2afc3be8bb51bd62bdc33585db22660874137863907f61d745cc429194ba04fc55f877d176a2fcc6f58af71802009c592829111ee05b47ca8bfb0c6a06ac60181d5167d1df652e877d1bd62bdc6aa8e079f2a2fea6fbc387228937ae47f88869bd318d45fd4aad8c9a1b641ad477d827e2afa3a1c4c30a69) (ReplayFast.packedGroup 6 0x15cc6cd8eae80db044c759806d09d6139c0ac8eb6819b487c75140bfa3ba34d2036ceab019a0354069806d1cea224475382e7017e36ac0848d350072020432980eb0aea343c712406d9d56194c07581b900da34d40858ea705ce15cc2ba8eaf1c4a048c0b0c1611be501b6089806d1d6502fe0898eb30202040c69a8e7500db15cc0368eae801f13947584001801e3abc05f8dab000207a414c8eac860b3e8c73c429980c6044c75984e709720a6475542e38a463c9473c4299821239d40858ea701022ddc39e830483d3000423c800f03d23aba000c0bf1b56003c75780011a6a0a6417181131d66139c2d4865301d6365c39d87cf0b8e148a171c0bf1a6a36ac3298a850962000405f8dab02263acc25a8eb109723ab41f483091cb215142cc80cd01aa034c0078eaf053239d44488ea709ce018c64885750dd6389432b81bd1a163ada14ccd35022601b475940bf82263acc000800f1d5e040469a81031cea01b62ba86c31c49003e2b9800181aa3244000800d1d5e11ac05f400d81a2034c06a81131d663ad42e08e75107236ac0848d350072043c7538653001a3ac4007851900da3adc17491d11d6612e47568ea7056a0af415c8e911d46015c2a3400f801a3ac406880d301aa044c75985c11cea20e46d581091a6a043c75384e9001e0ad415e82b91d223a8c53c88e91d6e191417486af19e6417c3e6400f81a2034c06a81131d66170473a88391b56042469a865312a61f82006c1131d66170473a810f1d4e034406980d5107236ac0848d3509d2194c1f1800d23fa15fc3a0400d82263acc25a865301a60ad415e82b91d223a8c4748645091e2a143e040019d6a0004757800f1b56003473a810903fe25dc75841ff821234d401c81ff02263acc27486531a2a01b60878ea7021234d4040806302263acc274865301d6035406880cd192212c425c85b113e63ab475183e923320b8c254864500da1e547d487970e6a1d2c76483f70382389402b8e59024a26fa036c2b905c6018c14c914f04023a445488a851b4207040e28e59024a3892006c1ff0102018c0898eb309d2194c07580d503761f240068fa50e961f1c0368fa90a4634d425884b50972042c7588ead1d4e014423d85c48f9314a469a810b1d4e1a1e1738eaa8b6312c425c919b07d23ab2294c1bb02263acc274865301d6035403687cb0faa148c25884b509723ac47568f85233101b603681d50ca61cd448b8e1e83ff018c0898eb309d2194c0758eb703fe3a9c0878e750a523ac41f184b50a46391c3e587c910c21efc6f145299d6e07fc753810b021e39d4031865302263acc29485b11392288c3e345b183fe3a9c0878e750376044c75984e90ca603ac06a86871b463ab443087cb0faa148c2d884b11313162c8cc48618ca63e8c9e545299a6a39d404081131d66194c006873111fe387a0ffc08100c6044c759865301d60ba429487c702cb008c755400f80023abc75a800f1d62040469a81131d663ad432981ff02ca3ab20ffc4e9007e379a0b2ceb107c6040c73a81bb020a3a9c03181131d6613a432980eb02ca3a8c0ff90f282cb0154758810102263acc0b283f70596151e2fd877a87ef34d48358e9082cb0f8c0898eb309d2194c8ed400f820639d40dd81051d4e018c0898eb309d2194c075800f0e621cec39a87b10f9e43cc2a385230a523a8c1ee84b123363ada007c1031cea06ec0828ea700c6044c75984e90ca603ac64881650a4614a42588eb707ee3a8c17190f3001e3e8c2a343f787ee466a007c1051d4e018c07580d5001e0f7c3a58ead1f52015423b85c48a8f194c0898eb309d210f20b2c1031cea018c0898eb309d2194c3e587c71f460594430800c82cb041475380d519220ba41718eb71d46196c0b283f7095105960808d35022626b4759400182263acc75a84e90002262475883ef02ca36ac08081051a6a3a9c17482e30a8e3adc75187cb23361cd44d6c4cb14d1059675a800113123ac40898eb309d226b43a087470e6a1f3c2a38ea7021e042c0b28d34935b3ad400089891d620fbc4d68d35021604247538e7505d20b8c75b8ea3141e466a4d6c9891d62044c75984e9157e3a9c08789ac957f194c2a387cb150b1cd46cb49ad93123ac406281131d6613a432980eb02ca1cc439d87d10f9e3ee20b2c06d0ca605924c4c1131d6613a432989890f961f2439a873f135a3a9c082810f021636ac69a816582ca387a4d6c65302263acc1748a851b5612d46cb8d35021226b473a4a85820234d475b81131d66083c534c2f91d59262632981131d6603ac29184b5096636ac75681051d4e0ba44c4400182263acc75a84e90ca6259c6d58101020a040c69a8ea7000214a42a38eb71d62083c6ce8eac800334d473a81131d66194c07581650001151e32981131d6603ac29184b10a8d000602e87cb0f8e1cd4006800100e9151e791865302263acc64885291d6e27cc2a3496782263acc75a84e90ca603ac04085771c4a017c0e289669313083c75b49779a6a00e40898eb309d2194c9ac49678fba485c3e3858b0a4612c425a8f231d61194e4bb845302263acc06a8989041e18442b98967227a3ad408581010212194c7538dab1cea0c1439e8a238fa209624c4c70d0ae625de22981131d66359475784551d5a07a60858ea700c6044c75984e7021239d40808dab0102)) (q (ReplayFast.packedGroup 6 0x33480b810b08a611942388eaf177601b4756410b818a39d4000800d1d6603340fb81f91922495c8669180819b031473a800d1d66026c69a8c911be6058c7128e55019a11c4085902b219a38b2085c0c51cea026c69a8df302c638940e58009001a3acc27e84f921a606bc0928f6510a222b2066c0c51cea026c69a8df302c638940068eb300120004648847d0157217c0558125035d026e004800d1d66031473a800119223c7c23f8f35003a026c42f80ab8c7a35f4795853d230214d438b84f9035e35cc8698f64813707dc8c080458c7a217a004c00d1d66031473a8045013602ac0048f351a6900260068eb30136131c75884d30962031473a8045034e39646f9811b032a32440b18e251caa042c2ba90b71d6a3aac75384ef0b1a0b9c07b8008813700347598c91013602fe83485348137003423e8eb2808b031473a800103ee011469a80c51cea072c8ef4045801a1fb4759400d813601147578063001a031473a800103ee07e40d981c9039a0f0c72c8eb51d56020c05f8785212a0ad45bf8ea6817f031473a8001013607dc0e580bf1c49026e0228eaf09ce018c006850d018a39d400081a71be6396404d8d351aca058c01d8e25039607f408580cd1d5a0f7c01d86c082170704080c5751d6903361e18d3501f2020c64880cd216e3aac75382e727e1033602a8001206613547489185229a0b3c753930f1d45026e822800c808b0034022846f235101166f980451a69013e00081d6801b013c7128001001a3ab40eb80be809f15dc6d580c51cea072c0808df3008222b472c819b009e057c01480cd003a03cc28680011d5e018c04d8eb121ce114c03e8d648137031473a81cb1be601044568e590336057c08b8031003a00bc75581bf0e523a8c17b8929013504066d5800d1d5a013c08081951be6010407980810a1a00040eb8d3500ba15dc2b885751d5e359475a8bbb21ce3ac404783e902163aac19481c71ede015c3ee8d3722bd042e0ca8dab1be6010464882f704323aac42881c7013504066f9836f06d2031473a81cb000232440fa83c310a23aac67492ed069a39640cd8bcb1d460bdc8d8928b0cde1f0a027c00d1d5a00040eb800d1d5a0a242fd80571a6a013c6d580c51cea000423b8df302c638940e58101096212d40ac8430820300e49e887330e7e03cc80f8098809f143400081d71a6a35946f9804582c60fda006cdab01e6000425c800d08a6115422d8eaf1a6a09fc03e82851d22008475382bd19de1dcc3a28eb70f420ba4188400d9b5612e402283fb0a1a013c080800d0216023c75884d907c2103c09f8847028237ca085c3031a6a017425c80f30102031473a80cd05f21ccc39d87350e7e1f3c6678525032a1ed40d98eab280e1aca006c04f1a6a36ac3d7800c8203013c69a8ea71b562a1425c87410f821f2c3f08cef1d060ad415c8e911d6e3a8c1058a7905fe0ab4758864527d5013e6d581010042013c74884b909060a147538cef0e821d1c7d187cf1d063adc3b98e791d5d04060009042819b13ac2748eb7143a3ad2062c0c502c23892062c8ff1a6a0314759800103ae3ab42bb848304fe0a1475791a91d223a9c6d582bd052d031647f8d35090209fc8d482851d2237cc6d58ea7033a40b4755409b81020aac3d382b51d6e025c17a8fa680db0f7c7fe843c801b1cec6cb4001801a026c6d58101122e026c6d581011a6a0414753806d1d6a003473a81bb02263acc2e0865301d603147518001056a160475540c580ba06ec27490f30e6a3f62000c09b1b56040469a805d020a3a9c0368eb5001a39d40dd81131d66170427480010dce1ba407580d31922487c72c8eab01060f147bf409b9be6044c759806d1d6a003473a85c109d2194c0758041033a07b4756809b11a6026204dc0c502263acc06a84b1096a4664758400d80da3ad400080d501a2034c41c810f1b563a9c6f9800d0ede026c15a82b9019a3a8c72c81c1042e0aac0cd811b20b5026e006874101a2034c06a88391b56042469a8039018a044c75980eb219247f404d8ead1d6212c48cc400d9be6034406980d5107236ac0848d3500da3ad43298fa30e6a387c0b18e250aee3abc00692e503fd031603680010dd2162c2d080c5032a044c759806d1d6a13a400080d10256062c75583a3038e3a8c0858dab020204140818d351d4e39d474c85c1078a1de448b8cf8821700040628195025603440c583a31d4602147558f6f00da3ad40e3810b1a6a042473a819d1be5042e0898eb300da3ad4274865300724fc2062c06d0ca60c246d5810b1cea042469a80c5001a3abc23d85771c4a151499085291cb11516542876e8a53043c75381091a6a194c06691dd0fd111ee036800d1d5e3ad40e283f78aee3892062c10b1cea04241848dab00da3ad41fb80c512ce25dc75781ff83fe3ac21fbc1131d66194c0368eb509d20c246d5810b1cea042469a85af150a1f52085c10b1d550a663458df283db12e44698cce821701b475a81131d6617041848dab053207b41e28ea7021614a469a429980da3ad40dd81131d66170427482988613044c759806d1d6a13a408281031d4e39d42e081bb1d560f140f682998eea1f442d7415987d23ac2066c0010dce1ba40698c91056a0ae4066406d82b201b40f4c5731d5d01b60368ead02020a646d5415980da3ab40898eb31a6a) (ReplayFast.packedGroup 6 0x3ac40368ead07c237cc024801309de06ec0438009000213ec2bb81131c4a1d8479e805f02321efc065872704aa03d47538d35038e0c7c29e4175817a004c0dd800d1d620b3c2bf8b4c818702f40068eb1002613bc0dd808700c60b3c3a540bd817a37cc0368ead009200347588009018638940c58d350aee3abc436817483171a1c0c540c381860b840068eb100da3ab41f08df30092004c27781bb010e002408c868b20de1d843df81b51a6a085c6d581c71d4e042c0db41c7809a08040068eb104ee3a441028ea3059245c415684b10c8a123a0dbc00105d23adc27f90b0836b3cf439b81ec82171b4435f810a80db37cc0368e250d163cf439b8f1f223634d2036c00d1d62004c27781bb010e37cc0048f1f1a6a00ec07a806d1cb2073c7e9808b00020b8407484ff02473adc17a8eaa80db34d46f9800d1d6227a4009400f832a003c87640139d6a15cc03680130246031c6b291a91b5505964808b770f31048e75a806d019b000464884fd2385004e0098eb4818f37cc0ce804e802715cc757800d1d62004c6f9406d8ae63abc0068eb11be6114c009c57525ca0594712400d801a031c541400d80da36ac0098e751be6067402784f9001a3ab4024800903ea12c40ff8d3510da0332063c0131cea01b46d58df3033a013c27c800108ca044c3b0873f038d01b606384c71d66004c73a81231d6a01b475781130ed21f6412c412383d201b60098e75018e131c75984b11be60034756800900da3964041811b036a065c09181b700020b8475582f51ede0b9c75b8ea70cb60b243c582ac836f004c03681aa8247115427383df00c603f402487dd1f4a1c843aa87ad1f46051c20883f30446451a036c2e300da031c2638eb3001a3ab422a84e7002639d407e808f001200040e880e905c215d471281b702450b8e06384c71d660034756845509ce004c73a80fd09623ad42e082e280db031c2638eb3001a3ab422a84e7002639d407e84b11be6002428184951d6a01b40dd85c103d6148c0ca81970f8e39646c88e371c49031e0fa8eb3002639d40068ead1be6031c2b985751d5e3894273845520f6059679f868a818f004c73a81f51d6603f40068ead00123ad40dd85c100da07ac0ca87db1a6a4af4063873080db031c3ba4013802636ac03684f9098e11f4815406d9d6600347568009018e1cc495e806d1a69031e0068ead0f621d7c73c8eaf0ae6044c75a406d802641146d54013801a37cc009806d009e06540cd82fd1cb101b627c847f008a38b2009c091010237cc00480011a6a03b4009819b1cb201b428083ef0ae615dc5858eb51c4a0b8408c81c51ef613dc6b58eb680db34d40068ead1be60024757886d17061cc43d8875f20f6031c5dd815514b9004e69a80ed1be6003475680490012013c009886d019a11f40364013809e37cc0068ead009233dc2b984b11d6a059404c400d801a004c6d542cf81ea03ec14b41c7838e14da14bcd3503170a147534175a6e601d20a4c0ed1b49013e75980f31be60104004804f1a6a0524758903f22c105260098148809f013c0a4ceb31d5a00246048d3502ea05247574175999e0c143a0414981e637cc020800908da15cc2bb8eb51c4a044c08c87610e7e1d5c667809902923ab4258855f00a241920b2c7411f22044e6f980090aee062a04dcd351d2200243698ea6801b132c0048477123e18d49b8800c802711dc6f980090002004c04d85730aee3ad471281c502aa3cf439b8e1f0225004e0098eb3098607d2009c013059e34d2009c0f3052e3abc2738df30082002468680750eb61dc439887330f621cfc21e8013061238942ba8eb502ca39640e0819b19e2462404c87e902ea157c2c584b1056a0e5c8a09117085a42ac22741659d5e0a5c07980091be6010403a8731061238940e785751d6a018c040808f00020c4428280e905c20592188ceaf001237cc02080f300ea1cc403180811d6e3aac17a8022861300246868f3d1be60bde9ae8eaa859f000478642978a1a00040eb8d64851b3e44345409b8ae6114c0008eb5051a3c3404d428d88a61404000828d1e46162c14b85371d650a5e6f98009000213a42bb8e2508ce147c2e08515021e39d46d581a721d90a3628084b10986132c7598dab01e613a41fb810f810237cc0048001023207147bd815505c21d84585873f11b239d204dcd350ae6114c6f9803b0012396414684b10986132c759810f1b5603cc712819b01360262146d13d00023c8c3c1845f085a3acc311862112e1085e0db8df30232017c0ce8041010e0024000868b0ec23e4479e873f0eae1ddc46c8149028e12c425b855f1d5a014423a842f24060f7475a828d0e4d07fe23f8df30002131c0e38dab0e821cfc04080ef0eb23e4429e82171cb207fc2bb820a842f37cc23f800919e2157c50a41ff9be607fc2ba820b8d1638920ffceaf00c637cc00480011d6a2eec0dd874b02aa0b8471281cf15a107d627c800108fa14da0f6d11b1be5071e6f984b1098e23646d5418ba5d238920b0c58d02ed056625884b5085e01546d54117a57a3f7c6ce411383ae34d2007c4b10996003c291410f8aee3592085ceb705d23a9a066ce1f01da4282062c50b01d1026e870904c80f734d4004807a80db000425884b724ae34b45688eb0801b25ac7594009801236ac04d8d35001a3acc0628e750002))) (q (q (ReplayFast.packedGroup 6 0xcc010824e801f03dc8a7803d07d900365e48801179204fc54c800d0c6e2f12006d26b1b0a2f243768225149617b4387864116e23c4c402400993823edc4ea4001800211ac0094001801e34d4009800d1d62021c6f980090002011475680491d6a13bc026845b1d6615dc27d8e250a7a04640e2810b0da23dec07b8ea6809b012475a8df3001e34d401d8013001201e408940498ae6004a022cdf3001e34d401d80130012011475980f90ae63ad481a8112808b004c000906d002612c41fb8001002601146d584fb001a3ac41078eb709e201240668eb48093003c69a80ed1be600ec00481c5021e055472c876103364d7a022c4d120d9003e0228013001e39d40068df3001200042368f2f235236ac26484d9027e013c49e81950336050c72c897d03923c3c5d740458026003c73a84691e5e011478d4013801e39d40008c9100260124026805f1e3e11fc3f680aa80bf01340248195001e39d400981cb1be6324469a803b00be114c436876305e60f0c75b806d00ea36ac03d84b1013215d40d7873d1d6a22b475587a306d20efa03dcc910092013469a805f10da01d46d58453032a1f1436386d10d9a43e421f809a80eb134483487c480db03dc0768ea71b561b44268853480bf37cc01d800d1d623abc0049374809b0134024800f1cea06540278dab034e114c6b2872d1e810136759804d01f203fc14b404d801a3ac475792e50f761cec7598df30012000493c8d35009a12cc0eb8eac809b003c73a8013001a3ac475792e5009206540278dab0f661efc0d38e59253e0402024c00f1cea004c0e5800103ed004e02480131be6389408c800d1d623abc1f184ed00c6003c73a8087009a4b9402f87610f7e1cfc740848f0b1619140368eb50b1a396403a8195034e36ac020809901e2027438f8ea7056a0804147920f1d4501d60078e750392114c0c6801d1e8101b6757800d1d620f8c2768e2500260134222805f0ec21efc24785d51d02162c3b387a90e7e1db40078e750002073403688db1d4601ec03a8eab016239640c6900520a102c61e1867f07761bd4304407b832a02c403d8e58816306540078e751be6022c0d38a1d1b563a9c02080f1013101ee0078e75039a000446d8ea31be604648428eaa80db3abc0068eb107c613b47128013009a111402f87610f7e123c2ea8e810ece1ea497280491be6046403180871d6e1a24301827f1d22011c38f820700da3ccc72c4075801e39d40e6800103f501b6031800d1d62021c6f9811907c6011c38f800f1cea07343df8e810b16114c0008eab038601b40fd8df3008e1d5c39f800f1cea00240ca81a7028e36ac10f809c80db0f0c1de83972522007403e405f9c4a37cc00482f6809b37cc00487b71e7a0bda024ce251d5e00347588df3001234d401d804900da4b92024cdf31a6a00ec0098e25023200347588eaf07c613b4031800f1cea021c00484531aca0bcc75b80cd1d6a0714288906f0ec21da410087bf0f76123c222864510ba1a247bd80f701da3a9c6d582c9241d004e6f98e25001a3ac475784ed0012004c759805f1d5a12dc6d5804d1a6a21b4024907b00db1edc3dd8f3d0e7602ec0aa404d801e39d40268f3480bf38940098eb30962324423880be802712c40068eb1001e39d400084b5096636ac7568055158246140a581951cb2004c07c8f2f1a69004e0de8df302323abc0078e75001a3ac400987611f221db45a6817705c2163475a81cd1072142c75b82e905de3a9c1648ea2802706f46f9800902a9003e0048001002606ec02f8eb3018e03f42e08dab00ea3ab403684b121da06540f587770186004c0dd805f1d66170400480fd018e36ac03a8ead000201b425890ed032a07ac3bb8f9100aa02d400780890b5207540068eb11be60f9c0ac843111fa06ac1058193024a253c4f18237174501b602f80c71b56003c03d805d00d901ee009805f1d66170407e800d1d6213bc0dd80871be6002403d8fa51f0206540cb8e590186017c03a8ead1d6603f40068eb1002613bc0dd80871be600241f380b1237e3892058c00100be031c6d580751d5a01540588e37150e434203dc0751d5a01ec71280bd0186083c09140c3801e017c0638dab1d5e030c8d48d648187003475883e31f46017c0678eb2817b017c0638dab00ea3ab402a808900263acc2e080fd037616a40068eb11be6002400087770f9607ac0f78f31032a065c18380b11cb23a9c16482d1024a38dc2ad91b30b3d01ee02f80c71b5601d475680131d66170407e81bb001201ec75382991f221ddc0f581ef032a10ec7b783c680f737cc009805f1d66170407e800d1d6213bc03d8527051a1f2a03dcdf30232004c02f8eb30b8203f40dd8009060e07bc3bb8f910a2101d6007805f018e36ac0098eb30b8200347588009022e01b68d48d34801f004c02f8eb30b820034758800900da3abc0078ead022e11b469a406d88a601b40078eac80db003475883e30026017c75985c101fa13bc25985230f963e8c067400f88a6017c0638dab00263acc2e080fd03760024000847900f61ddc3e5800f03d5017e00981bb001a3ac46f9800900da3ab402480bd00be114c23f84651a6a3abc07a80750e6a2d3202fc06d1d5a004c0068eb11be6017c6d584b711b21d0439f8f910186044c757405f80da017c75781750fda21b202fc0bd001a) (ReplayFast.packedGroup 6 0xac5c6803523c60f9c2c286e713b2197c2c1874d069604fc08c828d03f209ec128822a851b00ac146422b8cde08ac14b92810df20a3e806828e845708ac44b428f851e190a14bd1a90bca01f2147c6f10c350a363378b8d110d073e0e789ee82f746a4692402b82461b9c09f802b0b0605ea015d385005505ee091834d069e1b9c33786f10b0a478c34689d90cbe01a4388900a82a70d6407c412393060a342c1828f19d6179c2ed85e9056204fc337854d0ad6015c09287ef028e048c2ac80351716208a0a3c54d0ad602bc8c8914902a605ec3b190c1028e1372146c583051e33ac2f385db056219bc2a686f1171a0a34406855923c610c44c187ef02464524230817b21810a36675854d0ad619bc2c2858300aa0a3416f428f856233ac2ed85850b0619bc6af8642851b0c9c14d427b970e06245468b11171e15bc4f642599f6e013212acf8d1bc909467c98906849f3b4476d83c51d11093677382da847308fc5c6421f9f1a0d7a10bcaa11f6e2c62105c97f004d081e5c48bb084031c4c19791c883ff467c84586a5140d07ee621870083eb290451040c5839a03120f7cfb7033507b60698fce80f724dc03d89cf028226f20f5c1271c2d07a6017801d1ea229f20ebc4cf0a69070e17881c306da1e2413d41cf930a2a545d68fa11625071e4c2881d152906f67e080c283730bec41741b79b1e4c2a0dac8e112bd067602b8878813b061404e40bd817a069c169419b8186256c320819d12b2256c387819a81fb19bc07e419d8c7a256a0cdca9d0311065e95a8844832704fc1ca41918c6a024a0c5c3c71f6e0c0c10e906705b106266cc897a817b072405e40f381e645820bac66f1b15019e2f080668233153c08c41658222480a0accd93172105561c78390828f19ec32e413d88924142099c08d0c0104b6337839a824b176c6914123a0a204b2090cdcd0ab50466018849e822f0af47134113827643a2087d2dd05163c12085d239147e0e9a06ec03d01ba2772082cb3906162912080c38721fd03f66cf84050b9a1d7207dc8a311d903e65598813156616140068d770c6e2aaa07bcf05026645ca076c22506160b141af819d117d037e3788a17019f4e3456440cd8b36396a065cd29079a2d7a063c99303b2266a061cb210c822c8431b8b21160e2c743168b1f0b0a064400640c1885a3f9a05fc9351442050452740bd834e277a05dcac523ae2aca05ad39d06b101b61a388ca80bf2aa4500884915d900ce0198a26809f04ec504404d809e25144a6804d00d9013e31b894c809b253402f894d0c5a251c320893b1a0e24f4026804f129a1c3c440404f929a013c3148681076602d4493405f80be01b41298942816b18a46eb821d1ba21744326917f0d660a2c49e8303203502c681c90fa81572844500848913dd02861c189b080c704fc54640538696037a01bc5dd0bf9004e4c293191249001638880ab047200143399193015600dc24e80630d7a1dec02980132046028201bc673015600148c986350026383c0588a89006d02c60558635000a19cc8c980130c7e43e4050c67301423fe426b40a18ce614bc7fc899f09bd001631a800480c719cc24e8db10fca138c331877d030e1a5c239861d1109001600292f08067299c57a4005800a383c2ce8dcb20fd00160028673006600de05887008067167470740058ce61c0404686730b1612c437089e50b3e001426e84df0a5a14cc30e8d7f122a236c17086ad0c563c840198c7b196e32c46478caf040620d40904033806632646148c9718ee3a044608cee806700cc01b8f97186100de10180370f0e1e6c0908f8b186d00de3df873f1d0233bc61940339916321464184f509190016370859f1f5627940558785006614b429980c11af635fc48a88db004200dc0fb8837000a31d46368c6718de42bc63440058d5a20dc0508063195a32dc6098c8f195e115c0b3800480c7018c6638c1b19be336464b81b902ce021c278869080c703ec05a8063181a1a5464240b59832335c6688cc5192a059c27a808703721a42031c0fb00c6338c34a8c2080c7018c85784f51932324c04381648143313c6238c3b189242bc61e40338dc23eac2d2818901561e1404686730d5a162c25890cb09ae034c07581050206028436a820f00661914154803507ba02d405d80bd00ba446c6208c4b188a3134624845905ce021c27281b91fd102f660f8c13182e307460d808709ca018c0b240bb8e621ce43de87a1092232c44808cc8816b30e46058c7118e631bc01d85790fee1242019c6f1055a00cc6da40ab8ce6383c05589e70e2235a473b8b8b064e02d416f82d9014e0a7446d861d0da902d605586730e221c046b48e771716279c05a829d059622ba05ac6e3074902ae70786730b3a02c4055870081631b8c1d340ab864e02ac24c808f0ce62b5c056c2df260e02b4150803481571264017801d1501027642a83aa81373e34001407b827a04ec5314079847e094203ac29d075101b631e894a809b013449c404f8c5a251a026c943127e01b449e804d1276253431d804e80db253421b804f9296250c49f8641127634c4027890e80bf190449d404f9276013449e8d77128a08bc493913b0c62252a026c403100e2de440b81d90a8212142d4859f128101262a1824c808b02bc3f88564805700ac046801b011e093c33786648027)) (q (ReplayFast.packedGroup 6 0x3cbc1b9409f8cf602bc26e91e5082a12ba032c01100ca00440048051032640ec2c1854d229225c4256812302423bc41b281e517ee2f742448bb080cb40ec2c191490a69014642580110b0640ec30b805103e607c484582d50c8501468c78010805f16fc3d240118a9a00bc389805100221bc4124854d066a1534191902105ad0146008801d003600bc3898d130786160c00482b5072e467c0d185b90b7e16f4845823d06462df4074818d06ce4394075809f021214d44b883c10c26035c72e8e111cae39ac10181c2802300bc3898d130786160c004854d056a1bc4028832300ca0e5c872919f02ca4d1c8b181f72666040c03f85b9249a422c0758d39015602cc1d389290afa0d4c1ee815f1e864b5c16689710782184c00880d781b6035c6fd8d491b6e455471740d785ce035c7a2830e81b7380c71c8dc322aa356a06bc1bf0779004672e8e111bb6395c0088e6a816706341d180310c1607a2055cb73113e0ea2032c6f10012160c09f802f0e26344c2a6824919da02ca028c02f0e26344c09f8583001215343788b0904923c7467f84ad00a202ac032867901672cdc2b540ab92e214d41ed80b31cd23bc409180d71b7d019699887b50d4d014633a832b0d4e22da017c5830012064c0fc8251005e40ec091402f8012064c0fc825100a2019404585830a9a1bc433d8551211202ac01780350f2644948f1820d04322abc16e402f8aa222b42a686f1005e04ac89286eb0bd6036c72f860d218d036e828837a815704fc2a8808b03f209442a686f1129e1bac055802f0742379489284390bd634c407c804f268102ae378854d0dd608d453f864280cb160c81d806502450146028801b0ff609440fc80090326160c2a68427095a048c745867526aa4ebc34f80ab065a2a2c04f89b880a31fec12881f90012064c2c1854d025e036c0a5894f06a61544256812300a23a2c9d780ab02be4ae44dc414b827e00240c987fb04a207e47258de50296053409d85cf079225a20a6c9b714d5052e0c989d313c2275c1d68e84825f07e404489b91051036e378854d0dd61fec0048583025e036c84481e10c85036e12881f9032612b40918e8b0cea3e24055863502ae036c4dc90bd02f504be11a862b0b062e140498009032607e412881230296143409f854d1bca04bc21c814d0aee14748fc816b2681052e0c981f904a23a348f184d11372172c50441238a6a25c474641019f9a0b7a05ec04d1f82066a028c19303f202841288e8a801700d44a793368013160c09180090b0a02f2004c00b047a002c004826300a10026080867b00121bc411a8d1913021b2c8cb41018a9a002437891510246248a028c27d06dd002e2c1800b0dfa19ec080854d0ad6002409183fb19d617342c285ef00a1002e5c6800b001233ac307814b046a3ef42a6833505bd052e0ad837e8017002409185850016190c33a832705b215343788ceb043228642f5412380122b0c6754121a5e2028477840db8bd60d8c00f898a81af066405540098012478a05ed03b0c85002671e800880a3035c0494009a076036c1a6834f0012022401a8413082a02441fd8343067201442c289710982071c4f7405181b60d341a78009011200d41f3834b0a9a01442e990751f95014600480a301b60d341a78089006a105434683e708260d2c37380511eca161409088830b52098432189710c3e19fc05e40d796b22fc45d98e05135502f635885c317f1014602881aa80130d341a780db13b201441a583430dce002c2a685830b0a06c41e5879301ae048c00491250aa225748cb93951301002637880db0b06161402881b1069a0d3c4ec834b0dce0f2c005854d0f26035c09187010e220d341a780db13b20d2c373805103620f2c2c18585001615343c980d7043a0fec29a834b068625c443d80bd0011048e10e805106860ce437e867b0cea37dc4b882510b96054a06bc3fb05660c6c33d81d701ad036e1fd8051069e0d341a586e7001615346b0806500ae108c02a8209063616140eb81b10af60f2c3c980d792e221ec4f780bd9412284c05587de80a30d341a5800b00a2006c8f1805700aa082437e881515b20b5a032c54d084d014602890bf017a1c2402881f923460d3c1a581cd107216e40324051910e02340288ced017a344c06d8051119a14ec2c2802d0b0610c40478089070e22ca05ec6fd017a25744c083d300a102f637e86f11e8607e405e86fd0696002c2a6855107e20a340ae814b03fa4304069824c817b1bf41a7834d0696002c2a683d100a200d413e81f9056602f41f8828c80a3464406b402b811e126a005c123069e0d341a586e70cde15340158021084e0464028822b079644bc811800b0ae60b748cd870c8457014433781230dce153401584271e46197c0108d6a80a300ac11e802b0a9a0cd402841758cc23ffc33240518056048c1a581191b0607e4015854d0ad6014409f842702460d2c08c858502ea160c13d86e71ac20084337825104560a3c32f422ba5fa1c748dd8371250105d6091834b0056046479c90c68233006c33790f90152199c811869d02ea2b4a015c123069e0d341a586e70cde15340158b8d006a160c8f189d907ce197c332829f052e046487c869d13d60194164822b03560a3406283d106ea0a22146d0571f964872115c34f06960bac7e58f648233048c1a6834f0cde) (q (ReplayFast.packedGroup 6 0x35a063c083130a037c4d980c712b601e431c893516de062207bc14f0106037c4d9813f009a17b44c2862f24d6062407e8ce681bf18ac07180c712b6020c4c280f700f226ac68380de81ef020c31a8935027e01344c289ab1a0e36bc4bd840901af160c4c940c7818e035a06fc63f12f5031e09f804d018e00140418fb719ce19bc10e8f2d12aa098c93f8f232019035e09f804d0106261406389ab1f6e339c071883301ed031e04189850bb619ac06b821d04de0fec31a89b30eba037a041c0c7124a163c4d98083033600144cd813f009a0f0c4d282511fca264c2c18d33031103de0148992818f0f0c06380af01ee0874599846081ef020c0cd80d7827e0962063c083033604fc026812d0106066c002813f009a035c7db821d04de0fec06340d78bb604fc02683b92241020e09f804d010626cc31a89ab01ae0a94673926a81af020c4d98d810dbe4222041c66d000a266c06b899301060ea41d2816d0dce2a6c87a4083800a020c09f881105160a9449a830b057e0874673826f0aae105c45340d79022035c07b89aa81af04fc02685ed01ae24d4673830b103e451c551828b02aa038a06bc083054a159443f821d027e0134408839914ad020e09f804d1022249406b8993029626cc0a989ab01da24d404188f882a7052c4d980d71326204407bc5db1476448449a821d01ed053e31389aa8297035c4c986f1027e013455a89350c6a2be44d540d7924a04fc02680d713563ebc49a88c91a89035e09f804d02860e7a067c6351365001606b87ef01ae00144c980cf12b604fc026814b124a051e6a286db1b110016067895b01ae00144d990870052051c49a40df8c7225ea067c0cf1356053c09f804d01be3f020a7c9a5225e0fec2108425031226149788515090a12ea06fc397019e26ac09f804d1f1a035c11780df1362369c57888f681bf08bc49a85390b1e19fc8b989b281b72cfc43183c50b5238ac35a40d7819e26ac06b89350c6a26cc5ba8f0a81af033c4d589a50e2a1c444d98b7501b5033e09f804d102217b406b89850242053c4c984091dea3e340a980cf043a037c6734153878604fc02681211176061435d819319ce0d249158e9a829f053c2f6813f009a00a48438ce703dd053e06b89850bda26941e182510b0647ec04940d7827e013406b854f154600a449a40d781ae1fbc4d840d78bda04fc02686450246052c0cd80d7043a0114673414b827e013445d8027147a2552091c13f078624941288f8d0246067c05e91b50325051e1e18251117d04be09f8121009904b66738fb68257189c071412383f2094412a4121930a26ac4d881211df2264a090c9ab136226141ab85d10052339c2f984050b0625ea075ca95139a0254510408789aa06c2042c66d092e255c32f40838dd21544213894e810304fc327888d01d621f40428827010602040d081db101d0216091808511aa048441f8083010e43d401488c4810b048c0428869025622ec43a412b824604fc46f88568243048c090812301d621f48968909056a048c46f920710e90216091812102462394096883f0246021c042812f120643dc479822f11624414095412f8246237c43a833b1a761aec47988d50f1a22ac37a8dd31b0a15042a183fb0ad62312096c0eb024621f404080851f2a441c479812b8c6a2422092c141001904060808a9082471c3c37681230e01046620484be81d70a5407588d5027e193c88c8118824704fc3274121827e215a08cc607118903ae376813f0e26193c38040df8b72174c2518b670aa5036e358848b0b85035e1af80cf9f6e256c0a08b18816718fc31e8719275644fa032c1bd01f1014677b80f8805f20c468d40298b06002437880510cde019404f80290c0e00bc05988ad1666046405782c9024a4d143a98174816700a4028866f0c0e0024032813f016500be01480510cde181c0048065027e00bc059cb0f20ae0c6406f870c805f15342b5802f00520144337860723221bc40048065013e04fc2c18119024a2cdc675812b06aa08dc151904e805f00a4028866f0c0e4644378800900ca027c2a687ef08c2109c057820d006a06bc09581470dd500a6028802f056202cc00486f100ca027c01493970bc21a848d6803503d604ac3fd80cf0ae60c62067c66f268a0a7c35090dd24fe46ec13492fd16d6281a017c06516d201440149397016600243788fb5013e16143378583053633ac0178035024e478c7a78701237616f4381865f094e1094321402f8de201442a680d723c500a6004806500a21bc47da8585027e160c2a691e3019e2da406b829b19d60d5401480510cde160c6758f4f024e00bc8dd40d7841a17a409640cf8166033c378800900a2019404f85850cde160c3509345234a0ac42f091ad05160b1c164803503d604ac0c981f9052e37244dc819b12263c2448840b38b06002403280510de23ed42c2854d027e007c00e83550165033e3788fb100a1027e09f80ce80cb0144152854d00ca23b443f902116e5019602880650b0640ec2c2878d1a76190a032c0510f1a16142c180090a9a1bc44378065029e027c059c29b0dd5027e378854d041a0144373835304ae2a442b540659dfa1d4a028c585002300242a686f1002201441a29087084e2e6c1068b9680a3004481d858300121534028819300ca468c6be809f12e212b4090856b161e) (ReplayFast.packedGroup 6 0x35dc02940a78b0a029c0a98053027e055459e8a711462101c7184155827e055454b8a490c5a1b145df415580a604fc129815701f2014c0aa8ab082af014c129899482ab014c129822514a1029e0538153827e2a9c02985851331029e2c28153014e014c59e84070c5a36145a340a78b0a17b471e8155014e0e1458a415580a6101c2c285ed08a616cc1c98ba90a6a10b4771415380a604fc538811984a603e2029c05302322fa432083888233046432a414f97ba4e445a4412394de265a08cc6330c0a2e1a07bc6350ca9014e09180f700a6046458d811d17ba1c4c46b919f0e0e08c42d4867f12ea2eb40a5c519025b17240ea86b50606439208ecbdd1402467c2d48f610025017e02f8012823303dc08c8b87067a0d6c2c18bc30282004a05ec0bd0d91014e07b8b8702460464029811d043a04b458d833d06b62d2408e821d025a2c6c0a7866f05be052c05781548297047410e866f169218e45f0812d1636052c145814f05be088c1148bad031623dc1d8811b02a605565008143025d054e040809111a206540bb876f17ba1c8c28c83ff0981053e1818bdd2722280402291771759052e337904f05ba0c0c5ee917727222eb40578a00825b18e45f0878d01c623b45d68833025d04767db812d054a2c6a029c0f7170e048c08c8053023a04b67db91331636452c576411d97ce04745f088d70b062f0c3f98d3d175a28047db835922662c6c19c8aed05420a748d78a1b03021f8a029c0f717ce04645c3811d17c204b4145922f01c6014c5d68ef9028f00a45e1405397ce17444ed8a010b062f0c7208d8d16362bb41318052825b03dc08c8b87023a2f8410e8be70ba218bc0718d850d021acc8bf830320362eb208ec08117ce234415a85ed0c4e038c917828b025a2c6c45c914b15da0cec899881b116a011c102822d023a0f94395412d8c4e038c5f3922f05161a0433c8fb7043a051c117812d1759051e5008e41025f160c5e1412d85b22e045ee400582720012091c11901ee2e1c31c8be114aa08948a381218c5e038a08cc0f7027e2aa207bc6411b3103b607682bb057a3282076cc79057231ea05cc88b0eca0aec74b40b78df60f6482940ab86e2049c80e40a7978628d45de8bc3072618b45df86c514920c8c8a3821d08a6186433d8ba1001a1c5c7db8b3f044a07545248393228902860c7818d003a02aa009c00512d20a544d28083136602e45ba8985014e26c405b800512d2028438990fd1172038c12180110f56004c25580270b060abc6d385351d99020e04180b9800a25a46aa813f000a25a405b86f111f626ac0268935014e3e644d840b7827e007c4928993028e013200fc0b7014e26c40138da7033604fc026801f090a264c47b816d230e266c2c680b903aa33ea05cc13f009a029c4d880b7004e066c6d389a511ee007c242816d230e266c2c685c6816f00144b4801f090a029c05b822f014233b414580ec816f02dc057801f090a433c1fd80a71e8d02de05b89b313560ad4002801f090a264c05389b1027e01344c28b750142102405c80ed81da219c4ad40ed803e121409f8d63009902e62e88195090a0a2c324809d03360a4c2f984c10452344435a40b7935600144b4832b003e12144c980a713623be44c280af08c2096c867401f803e0a2c05389b1016e26cc31a80ec816f007c14580a7136243dc917812b1355007e0028969003e264c05b821d1b5a02e44d5832320360b5c4c28b750122157205cc00512d233b400f40b7803e02dc0028ced12d102de0028969003e26ac19180a71362264c09f804d0fe626141af88a51f19007e05389b1027e013449a801f0172369c15d80b68173029c4d8813f0172339c32885d5025502e609f804d017207ba076d0f71355007e49a80a71362007c10e80ed1b4e0b0a076c21d0173029c09f804d016f009c10f401f827e013449a80a7136200144b4801f004e369c05b884f1aaa26aa05bc993134a00144b4898521fa26cc33881191355007e49a80a7027e3e3404d801f01da02dc05c870501aa00842548df1056e37e2076c13f1f1a00144b480f7099a03b47218ce6803f04fc04d8935003e03dc26684cb0586029c4d8813f1a7e339a07bc13f1f1a37c49298ce6803f04fc7c680a7016e02e406980d5003e008415684a91be903b609f835f0099037e19e8eef01af146413783fb0fbe136c35840a7814e26ac33586ef000a3d0c4b440a7800a25a438980a70d421c1a053c0e3027e0134002896910221b148a38935043a360c01481ff1326029c4198984817b1c4c12e82a50e124b0c05183a903a20d1a041c9850c6a26ac31f81890c56341c0714005827e013404189b1000a26ac05e81211152020c05e80110245033e1af8f971c4d001600280ce817b00144d98083136218d449a813f009a3e644d54005810626c409f804d01ae26ac05e8005126a339c18580ed239e2494013895a817b035c041812e800b001409f80831362035c4d580bd1f1a160c6e883fb10bd02f606b89ab010622a44d8400581ae26ac002813f009a020c4d8867b017a0d7c40d821d12aa146c07182631112014a06bc13f009a035c06f822f124a03dc1af821d0cf21b3c4d240f7845e05647c640df810626c400280a1018d035e49a80831362189c44c80e2818f22e4095408381ee038c041898501be031c4d586431066))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae4a88c8680c7018c00c40ed80fe03b46168c27056e30aa082c271182903c623e815081b7089453d404b807e30640258c0c819b0b949eb92d4807f00fc01e8c80818f12c446c407f80fe1bb431793aa80ff1bbc376807f0c8609e4141828518fa305401e809388fa11dc2358cbd19822d8c65d407f850a0a0c37786f10dfe3054368863f1982006422d8459197632f42168509207a1372031ccc108b232f200ccd99003100960b580f88033018c049802516da06441c48019167201fc33c80c71622062c5c7897101b5031e0c88389019a27b403f80251a762e7406380cd210e27b2063cf89018d01fe522802500322ce40c881c7071100960c88389019a27b400c8b39114201fc5888093045e291408288bf03aa06c40d591c10122060488382c505160874012844a80ff024c31380e301e22e747db821d00fd03c606689ed012608bc52281910d1e0e2203fc019072e03c458680930cee1bbc45085db04de448455d8b7b0dd6150403f40f1803206441c480cd13da024c1178a4522ce2ce2066c0cd067a03c2066c19107122c440888adb02fa29144c1914b173a0a2c066922f01c503360c88389032a2c44049811115b605f452291af2296260c5ce80cd05420a2c1a588a11c9a1f5c5bd814315590336377867f0d021c3407185d9019905f600c8b3903220e244758b8e80330e04546817d16220cf400c89ed01e303c41ad417d87022a3400c89ed1bbe2b6c088c849002503c609d80128033024c0c88389171e0e04546801901e22e7200cc01916221914013822f0cf20a543228b871f12181c1fe854316f500660c88389003229140498111173a05ee347812a82230e04546809303220e245c780f19bc22b6c0b28d5516d900661c08a8d03220e245c788a106463edc078821d173a01146c1904f16da25c404880a90546035c26083fb00320d82078c1910712024c3138ced165e038a075c1c502f5038607882bd061d036606c85ed01c2024c0758407027e18a48e9811112622682088c63d135d03ae2f68093080e04fc3148a6d0acd038609f86290c8229b450880bd002617c41128a5f1c7a212457d40d997aa27d4320800d131e07742f6809301b234c45e940d98c7a2f5205ec0d9027e02f40de8bd513ea00340ef892103f2424a06cc13f0c5202f456f8921103502f609f8629017a2fdc5ae8a1114da077c765813f0c523f0439791b5164d02f62f68641047502ae05280e1035900ae052866d005613742988642811719b40c0808b11ba0aa41d181d1006901b692d82a50cde026c16e823d202a0c94045806c8137022405180a924b601b60c0817d00d9021633585db0dde452c15491af03020d2c50d90831aa22b3c04280e9014a03840d8407f9f6e38cc2b0405b8072016c03ac0290141016e02d81d50e2604fc45e919f0b5201d42e380f91412003491e8d8880eb467c2d480390e2622f491481d701424d1c02d81d5104224bc103807502da162422980531eb22f5c59f8ba680b700e4316863d07260d04845889d01b21aaa01cd33500720e4c009807f070e0754389813f03fe163c84588bd0e12034c08481f30206044433f85a9013602f402d80ab01d604f640d8adc81d73bdc0a58afd1092284a055cac501f24b6c54a405b827e1c4c45e87092116004c07184391f1a07d4378854d027a47d41d486e70156202402781cf152a03ac02d85191725073e09d86c513de2834582805a809f013c07c409b8026075409f809b17ba030c07c8fa11411026e0ea813f039e15b404d86f10052160c04f931f1016190a04dcf8d167e2ca45098f5d17d100e63898b6503c207ac5a786430a76120c23b846b0b0600e40ff8089011e22ca01cc13f03e6040c7c6809b1a0237fc6fe8e0100722d8a0f5c1e10c7a190404987c50b0a10b40f588650212092c0ff41eb8ae6467a0f4cb23044a29aa0f0c1e1065e200a0f0d38503fd02e644580b91b5236ca0edc20103fd075e384850b0e0d07461f59026838f0c2c35686b70c7225c208bc11706bd070e0b6872e837b070c5a08b43038e06f459641c78c822d0a0e1c63d168506f6498800c831b1b6c2b1415b801a474c07c412d883200da068c13f154203445a1800d025a27e40ef8f8d03f223ac0ad8bd71bba18d41128bcc825b03445a1813f15420ad40968027163234247db8225179a18d45eb91070a9622fa096c0d10b1e2f5c5a1800d000b0c2c00240d1825a163c09682b517aa028458c813f1542231c3dc80d101a64d543899227117a0c8470d40a18e26467c7478295004e2df42df818d1fd60282096c13f17ae2a840968217044a2f3431c908b16f619fc0de412d827e2f5c0068aa1233e377c2d4908b15c219fc7ca812d179a147431c8b7a82b70874550815b22662b820adc1c3179a0914119821d118e085c1a587f502b64a820e1c21d0386451c07141c38c5e264c5a18b7b03862f5c0e380e30d32340c00641c7843a18d48a38bcc83872d0c89d800c837b21ac00641a38cf21b8c7a14081810214fa011c0810045068604093f0833f020438d419b81023b220ccc0811a09005e0408016831302043a5417b81021c920bac0811ed905ae91a8a92821f146492380d70cfe087408741659e9a035a0aec63d02a5056631b8aa482af18dc4cb415582a618dc5ef415382a6029c2c28155001a261c927805282ab) (ReplayFast.packedGroup 6 0x228c071407997ba077c03c88bf14a9018e500815300c503265a488eb17b9018603080c582aa2fa2030c0c500c22f72062c0c9018903360ae80628193014c28e8d4124220e2c50040c580be2d240ae80b78c6e2d1203bc0031e25017e08e80c50b0a18f431b8641003201dc02f80b680ef27fc5e08f7d17bd017e02f8585018a01dc32080190c6e0a040648bd919ea27f2064cd771f822c52062c13f138603e402681dd0c820064698863d154d02de4cb89871efa246203bc13b028227c202fc13f00ee017a049c6390031020668380f680ff18d45f4407782ba055c0ae813f02b20574031863710922b92031c63713f901860ae907280bb0244883404b81fe078c2e5403f90b617742ef842b021500f608690b2804700346a180f88007000c0a8400f821a13fc80c40038906000c07b86ed0de24762001c08100960324031800f000600f413e807f007e31a40118c66807f1bb40b38012807b020413e80030102012c0648063001e30f403f8c3b004703741b480b6800703c40018c4d00c603c4007800319360b94040807f00964ddc06486ed0de21bcc01d80770e621ce413e876b0f42321c01e80dd06d21bd40c98f8d078606540708ccb186a0dac0d38c65023606fc0cf81770bae152436e400381920064317806300c21abc040807f01e2012c9bb805d01920064007827d007e01dc3988f830006327c64582e5199a008c9d38ce50aea317a001c07f26ee01dc399873f0e621dac0018c3d18ee01fc37686f10dfe1bcc3fc8093032a3f0c6148103034e318c08d80c5191a0b6415b80be818b0bfc40480c5193232740e0816081271bb437886f31f19000e03f937700ee1ce43d0873100ba1bb437886f305ca024c0018c2718763e3408180890ed606540d38c610236033463c82ff101203146428c89038245e2066d08518fd000e1728f8300fe4ddc02e86ed01ba0da40c983b707860c3c15a82b7000607cc0f880cd194a008c9d38ca70aea314a066c2ff068e0aba001c6ed0de21bfc3798f8d000630fc081874910120f3a049c2e500ee1ce43d087330e7e1bb404980dd01c20da41e1819281271bb437886f31876024c0ca8f8c8127024404b80f301da202464240818096032400c86fb0dfe07ec01d809280c30184040807f23ce31ac06686ed16bd020603086ed0de62b1403f80f100964ddc0648063001e020417280db07860e1c1898afd0f3a1cd4780807700760d7206dc06301e2003c064804b00c20204376905306d2037406d80cd16bd036e13e8c66819b1bb400981e517f1020603f937718d2020403b87390f4224046494081807630f2030c1d500fe03c4025937701920064031800f00c2020401f807723a21ce417387a107920c5201fc477007d020637786ed0de60ad40668bff145e0202066c6ed0de62b14377817d18ed018613e806081031bb43798ac50dde2ffc04080db1f2a033206dc03b2411020637786ed228e2ffa030c6fb0dfe4d340fd404b980e4d340788c1f01b630640828c1d09660f8437f84d70192003c6078c1504fa012c6068c070406018437786ed0de21bcc0409379151d02063768013028204c4040410581e2307c37f80c90032018c31786af184220246089365181a0adc03f82d9180e1bb437886f3017d036e064847700310326064936508a6003c03f86f11e6e0a22064c45300c6003c078807f0dde1bb49bb80c91936036c669845719b6190c2ff8cc104fa15dc6438c5d26d63e0c3988fd702c6313206dc0f10192114c06d827d1981036e37786ed01e2190c2ff80db19b6003c64d8063190e4dac690878f186a1eec21a938f19c1036e37786f1085a03c40078c9b00c61bfc1f3903d1ff242d461a8c870bfe3482064c45300c6003c37786f108b611640648c95192e10b481e8fdb041e12c46148c77193e0ba43578f968193116422d80c904fa32ec3788fdb1979032603182e508b6114c07886ef0dda190c064816b190240f410785730aee309c6458c8918a230ec27581c5067d03262ff82e508b2116c03f937708a64dac3c38fb31f063dcc39f87311fae032490686110aee335c2b98c5909d6066c66a40c98dde1bc421684b119de03246248c3102c610d462d8cd90aea139466e8199198d032681e80030aee058c612406380fe03c46598c13001e323c9bb80630dda004a031c0630e62017403f8c4102c6315465582f1004615d465a406380fe018c03b803b1881018e03f82f9195a114c22c8caf207a31045a8857702c6315201ec00f01e201fc60f8c9b1966321c9bb846326d5003e078800f04e23302007c27104d201fc078810526ee018c37786fb0dda190c229803d1e0e32a463e8ca30322003c6618645060239ba01ec6ef0dda190c37680e318fa01fc654826108a61bbc37980c9034200f418580db16b1068603f86fb07a900f603f8ca90d5e330c37680e308a631f478087390f421ccc39f86ef0de2073c9b7803d14b6293c0d08c2f106633ba0d0c07f19521b8c37d83791972075c38483c503a6078201ecc7d007a01fc65486fb0dfe0b7c16c8809197e13940d081b31972075c1e281e1907231aa0e7c07f19520b9c65c40c99e021cec3e7803d0dde1bb437886f3158a2f5c5ff822523a20324419852480c70414078861500c5064601e86ed0de61abc56282e90dde47440bec22517fd018e317827100c5)) (q (ReplayFast.packedGroup 6 0x18d40028c0482c704fc3148027001205865ea815d94a6004a0acc397027e18a40abc317164d05563138de106620c7434940378cee105c01b41538b72007a081cfd1003d03fe08180ff0696141a0a8c54f003d053e1a580b480a7014c04c404b8a32444c025414b8fd6007a0a3c5a3003d04c6897801e825f1214090c59f003d04763c1801e822f0c1c96940a79aee006204dc403003101760098bf1027e2ae402e8b59023a007c13a8bcd0b0600640f28d31248a26445ff405d8136029c02e8713022e28340788d8701822c8c09f8ab9025e23dc0b68eff23c50176053805c8137029c04d805c80b7016c42540a7823a007c09f8ab90052191c5e640878e2601a202ec117141a0f0c053805d1646021c5f84117827e004c55c813b022e212457a4117827e2ae46ef8116823b0a545ac85b917e2383c5ff812f00520482043c087135604745ac8bb31c0a02ce2c18018810f2ecc1cb83c3014e04fc0598ab917fe26ac043811d0262007a053cb590e260304053871311ea19f43dc840d13560a5408e8c2316c104c609884851ae223f2098c7df07f644ba097c11d1355048e3fd801e823b2f3409f8a531571045e7e08b22810f2c8c4d5856f141a0cf413a8bcd06b615342c1856b00320fec04385a920262ffc698851d08b9021e4d592450b8e205c5ac81d51766021c30340a780ba009a04dc13f1572377c57a871301da283405088811b1a2f3202ec06d14b60174389919f17e2163c38380f10b522ffc33f814b1765017602e858f17fd01765ac809b117e0ea40ea828b00ba06a204dcb59027e2fc455c816d014e2ecc28c81171646026c1528120813704fc55c914b15ea44cc10e809b14b6459c9238deb0cfe0e9437e8d788137026c24941178a3219147db88f71f820e7402382ed1bd61bf4818828b0576491c25e867f1fe9029e0538b59027e2fc455c811d1646045c090411d97e20474090ca5b135222fa08ec13f157228f44c18af4814f2d6409f8bf1157228340bc88eb14b600a45e680a70b7215540e185a0814f283409f8ab900522f340a1801f014e260c7f0411b9dca3b842c68e6480f7271c03d8f951255045e7db821d0089012e43191d722ee13dc174804a8007000c0e8408b8006022a086c0030339042e00189ca813f000c04f410580061312081c003043501a6001806881ff000c40640fd8006494207bc003156903ce00188fa81e3000c82340ed800635ca070c00326250376001931e81b7000c92540cf80061e02064c0030425031e0019068818b000c7a140c180061c0205ac0030dd5029e50681791eba2c8a041c003204221e2025c863167e012c0dd817480ff1cfc063401f803e18dc03f8083016a2d1203fc0c50962007c05380190b0a033c28a807f0a6a03242f684050181032600f8585018a029c00c80c9080618dc5de40c980fe007c2c280c50962029c1c980c8819f007c2c280cf018a029c1c0801901f200340a084030acd033e067801f0b0a261a067c0c50962007c05380190abe100c1c98a15019318dc21680c50962029c00c85351dc6145428b8bda818b032403f80c5003e029c31b8e0b0032033c5e08be51bb22f7a067c01f0c6e029c38b801902a62a745ec40cd90ca0062062c0c9003e029c00c8ba11aee0312064c585003d031631b8baa816f1064215895c816b057400f4083803e05740418bd9003e1c3c09140a78c82007a041c637003d01fe31e801e80a71cfc0c4401f80fe020c00f8bad00a62f840538409028d029e053801900a62f846c28120814f029c0298be117d2007c5d684050106374407e8be6814f08740418675064e0b7c048801f175a014c5f0840521be2f7203fc07f15da04fc8998aa880ff04fc5548fb71636020c03f805317c2020c00f8bad0fe6051a041c13f1552007c5d6805317c2295411283590db217cc2028409025e006203fc98317cd014e0298679003e2eb403f8be70bb618e485c863500320fec3ae8be880ff01fc029862701c608fc33c868100bf2b54145887305b1014e09f8aa914aa014c58d863517d2007c5d68bdd02f6037c5f34053803e014c02d859480a7017c0138a550c6a2fa45a4801f175a043c5ee401f803e01e45f4401f803e014c0148a5480a7014c5f0813f24ee2aa2029cbdd00a6017c1178d5514aa44ec5a4401f80be04fc554801f14a62f0a03cc0032111019628b801880c3101c00c405f80be18f4030405f80be2d245ee80610c6a04fc5548a0100be01843568be1029e3d5c17380651786050c6de80ce80cb04fc500805f17c2053c554806100f22954032811680f31c4410a80531a26038c6838bac80cb04ec0414063a14a374a030c0c500c2017c0538b4880c301840318a0100c20334031cd3300a501860308995027e03e44fd813b00c90186030807920e6054c03c406180c6018405a8078814f029c05b40b580be04fc06480b514e1032602f833b016a35142c281bc816b077c02981551c4214743ff406180f2018c030805f027e29945658ae315d6077c05a8ae911d60f34512830301620a2c917862d15cd02c61d283a9067205b40588358816b04fc532805f15962bac0ef88eb144a23e41e68339060602d203cc07900be04fc031806115da2aa45f480c9067629546a28011178501e60318be900be2d24029807917c22f7428e86b706060c2c52a878d0ad2) (q (ReplayFast.packedGroup 6 0x34ec09f80050022022406a80e7045e189c07181fb15ba0cec45a854300522e9a044c23f0c6a002c00f86791a7602243138b30815b25c4047c1eb1de102261538b3505b1017e33c8238803f02248c8801f011e04ac31a85a91a76001402f84891172028e8ae8bd680bf34ec0028635045e2ee4340805e811f34ec21584190416278a044c1a30159007e69d800501d2122411781d30c6a007c04880890152028c04789710979023e50382a707f2111c5b9401f81d234ec11781d30c6a023c00f40e9845e34ec00286351772017c340812a811f19e411f8d58803f132431c85348017061400581bf033e48a41d4829d01d2028c0d7400b830a07dc081801f011e1b941fa800a83f7281c71587fc80bf08bc31a86791772189c11f805f01c5002e33c800b046e47a42fe41f7830a051a0f9c81b15c1010e021889280cb2b140328a9483a7140c0e9413b952a04ec4f741f19b7e3b4c15e8e9e83df04ec7ca89d283d73bcc2c68e6883bf233c4e64175944229040ba40cb86060c9c19180ca82df2a5493b8a46822f189402e4041808228844e680f903be01e445f8ac48083273403c8ac5022e29ec0208a95145203e208bc041022e2a5403c8ac501f2054c0abcd6d1c89045e0088a6b139a05bc3898041152a00a45508069107901060798041024629ec07c801114d6273495380291f19010625880f301f200445358079158a27340b682b510a629ec69581df21f601040ab9391022e0ec41868fed0a26172a00cc4550031079e22b801883c7116400c41e188b60062038c071003101be037801883af147400c41d38b1612aa0c7c58b031d07462c58f64803f168400f41cf8b4e007a0e2c49d003d05fe0bf801e8383129400f41bf8b6e007a0cfc5bb003d06160c2801e82e3155400f40eb89e603aa0a6c0790781003e240800e826f19dc21440fb92da10b2056d2390461014e37286a8808717b4447401190b2004402180770b724bc472f87fb1dae1264056404784d6038a021c01f00a62a842a180431f1a158a021c01101f2010c0798a7b000a08bc02e80af0cf6011c05dd1130025011e2868e6d09c100460218079008e017407c80bb00222a54002801f158a14649bc926c817703ec33f908b14f601e407c8a9501762b1208cca29139903ee0218005008e01747b88079158a2a5407c8043000a122400f805b14f602ee5149087139902760ef92da808f04ac33c8a9500f22b14021800500a62a8411f80f90a32024c00f88b9245e1214145809d05ba273404880468127206404940538022010e02980430cfe02ce54a80790175014e42c878d01c628ec47688a300b9010e3c680e321c6017407d8a951b0a341c0599378802f014c02180170fde007a00bcac501f2005c00c913b04a629ea00bc0e30336160c5508043158a03e48a38d85044e08841fd84010b062a842a18a6b0b1619142588853231604644e6814d1a3e04dc87a85ab17da005a08cc583154219b44298859089a25842d581ff14f63c2c4a4850d0a42135c0b8924880a718bc56280f90032014c89d8a7a80a7006408c8ac48087067c33f908b033e2b1400286850d060ad49338a6b01f212c44298a7b06160afc160804322ce23ac45f83b103ce014a0d0ca7b0616160c89c8018833f0ad49338005158a067c8b98a7a833f03e4389927500ba2b5407187090c4a16a47b18018833b146454a405180a24d4c07c40b186ae26d40ef83cd060602c414582a5000a48bc071862700ba1f9c93a40479f0e1574023419b8c7201720cccb3b176227bc7e491ae81ef2a8c02e40819376077c51b40798c7a01e407b863500ba04fc31580e30102064654a86c5148d020631a805d0c56020407141898dca1ae20c3c13f030d042e0858450830f03842194183819209920bec10b234d02fe52780bf0acd05e619e833b158d05d6510816b9036289a0b0ca95044a291a0acc5150031055e1e48a7a825301741b08dd081b32e9c5298a94817b060c00f40ad830e19ec56b8b670159028693b805c808f024c02e4005800a2d740238b2702c20282023c013027e18a419e8047103a2842002c13f0c52001405e834b074e05b40238a1117ee077c06c872f17a9036605e800901b230140238a1117ee23ac52f40d9808e28445fb80f714be18d402e80d91d422edc31f80950032101486f40bd827e18a40238a1115f602f46c68bd4817b2bec5fb8011027e18a452f816b067649c402e400597ee2c9c09f8629008e28440ef800517aa3f943978af1003d001605e80050022297a05ec13f0c522c9c19e805d017a49c452f40bd80ba0f0c02380110179011e0b08a5f02522d7409f862902b22c9c19e815706b20a44112804700b9058609f862900220582094c12902ea00445ea4175827e18a40098275052a007a094ca5f027e18a40ac8b270252301431a8162825305d45fb8bb70e26241435685190b86221c2d48013167e07540d581b1115a4a6c01783d90e16106c09441758e260564593813f0c52355403b8a5f02c745ec02e4159a10e007c013813f0c5200a45ea82750025011e0ac801f02c6011a0accbf702d62fdc1178635176e301428c85b9256a1c32023c63502ea08bc5db82b5164e05641d78bf70bda04fc314833d180a0d647e0804702ee40c447b417782da06bc0d5809103aa43f42c692da82eb2fdc0b5ca5f000b) (ReplayFast.packedGroup 6 0x2b41e880c0815b160c2c280ab224a18d429a8971050e004c0178575233d02ae2c280130a9a15ac2fb85fb0b06449431a89710a6a001c05091a91e5e0a147468d3903e2097a050ce0106e6354c07e8167024e4422027c19303f20944746404b80c6009a003c0070c6e012c00383870e2605541ea404b800e012c8c8854d0ad602dc56180b48097001c09f804b224a07e41288635002614d44b88ded0276013c59f843881273b8c6a981e71dd5012e31c8006806f296490480f88013075c2e540078b0a01e401b800900ba15342c1856b027e004c1fd80931442210441d8a5903ae02540038a2b1f6e012c0b084270aa2257446180b4812b004c75489ba812715342b583fb0b06017401b813f0012024c07c81d7012a230c0a7409580ba29ac0448a95098245dc15e85f48127153407b4037801201742a68a61027e00da01cc03917720d5c530809300ba08947db8b29003e284c694809508720692049c03916be29840498a1300c6028459480911f6e0af415d88f71d820f32049c03916be2fe431c8971242100e601c8a130126298402e80ab1652377c51940ab82c6298201cc06316522984055805d01423edc04882bb11ee05b401c81a88157018c594917b14c102860318b2917f22ee40508fb715fe1302050c63902b1024e6f0811115f902362e1858302b1022e0448a95158a2884185917701f102265108397002d02160358aa11ff6066a035caa101361582032c079158a2a8433780f902ee43d4242900d01c620cc049805c80c7007c335800280bf046453d4033806603e2029c01300f204fc13a9232807f026c0ec403182d2361200fc003027e002c0138669005600c402e8007003e034401f933901c500fe4198190803f15342c1801e806f2a8c5624033833a2b12018c02b027e377c003805d006200cc2c1882b12dd00ce01b813f0016009c42c81da8063002c0138039027e004c6ef800700ba00cc9bc803102823e545704033806600de02e8e31000d00ce09f8aa1035607640c24031800e0174904937880570454001401f95462b1453d80651e15001e0058003022a291c013866b00ba04fc0038a4f081202fa003c00b14b2000c08a8a47004e19ac02e807908821bf42e185a900d6038c2c1882b1b09000e074800b00a6007c02f803f004e00c424280030dce0d4432f86650cfe0a2c04683a3018a00cc044802b13c6001c8f484de8067002c03c8053004e00c424280030dce1994062865f0cfe018c1d18037011a1a8c31c8085026e253c20b8032810b007c03c81950a6a25c404281ad2536172c2e1858d1cc63474735882d078a158c0de408583aa172a01bc0790cbe1a944218f290351000e06283a700a601e40058027143648e40188485003e05b42c985a90e1a1a8c1a38037014a022c26e84df0006359c09b8e2d01f500de0058053003e01e40b685930b521c3433f803700c72fe452c917316a500de005803f00a6017c00f8079074a0a2c013816d0b2616a4386867f0112196491c8181006e2d7c59d80d701b61d4201bc00b00f204fc02980a122e603440ae8ac4806300c40058053003e3fbc2cb40318016014c00f802700f216442d4919f0b2e05b403180850bce128432f867f005618e401885fb04fa02b4019c4d7015614f2018c0370bfa25c41fd86b109762ee2015c67f004200c40058027055202341458053003e017c071803f00f20174044802b068e286c19c8dd30dea00cc8a3408580a6002c00f85910b52165c0b6919f007e017c78382a7011a01e4059894f0d360212059c0530016007c71485968143298422086b08113038c03c813f00ba02cc7118a2700662bf47828acc810b06ac3968f2903260a22031c05f00f22024386405f8016014c074801f0816009a00fc543003d014e00580270c0e014c9a2900d0016009c2f0919119d615348f18353074647a41f480ce80a7002c013803f00f2038c029805f144e0cec37a808500ba018c6c2408594b229848928165148d017e00580270c0e00fc03c805f00ba0214892808915fa2b340878adc8113002c013860700a601e402f805d010a176c04491330c720874892812d0bfa25c45dc83fb085612ec09982408113002c01380890016009c8928165167502268998f0b043a373c0eb408597f22d4c1858639224a25c435b405f8bda01e482a4053801604fc303807914422b140d080f8807f014c1a58ceb0b9a00fc8f1882500b9014e929800b00a61c34013805f06320174005813f002603640368409003d01b60718d8500b9017e841834b14360d1c8a5865b054e0214052800309ba137c2958a3901f5014e09f80790016377c06091af030a452c153828b02da009c2d4870300a6021402e8f59149e06f45eb8aa10616207a029c13f00a63d640a78a4f1542176c050401f81a2293a005c01f011246bc0b6818522960a2c005805f0cfe1c342d4802900d90226044800b803e002c454805c811300a4005801f027e004403c808901d30614091408980ba022456e8ba70676150c45a80e30c5e0d840ec40d588121f7a044c08902d23742044c4891ee202245fe81d917ad022634087df01c618bc415406d9eb244345d3405f8016017493a801f80da0012005cd3b0016007c02f823f01120d2c384914b0e1a286c14580d501c61a7416a40d58cfe2b5400240ad8a6a02b2044c00b00be)))) (q (q (ReplayFast.packedGroup 6 0xc0088033037a00d62d680128067002c0188035006628a44fc403582a6002c0188519006600d40b68147090a23c201ac003001600447db821d00620e7447b8deb05161c3433f92470d6a293c181930680670574008c13f00224de402e863900510046001800b027e004403c8033152a00c43ef8485006a49b40028065008d00d609f8a9502a602142a08120805304fc005803100522a54550806b007e026c2a08153025e1f7a014c029000a04a4001800b006201e44b88029000a00d401c81bd167e28a40ea89f902f6293c33c81ab0362062c0b68091078a23dc6e390fc807300fc04d8b3f10c6159c47187df098215840dd80ef0b52051424284870b6a15043e981cf0e7e05b49138096806b2e9c028826b025500a6001833d00f225c40188035174e0d6c7db8029043a014401c819680a301741b08d748073002c03c89710b9607543cf826e806b002c018800301be002c03c803106c21f7c3218485112900c609f8079158a00c40ae8bd68063002c03c80310b52160c4b885c2806300d4018813102a204848f985050e1900d60058079177204fc5628003067a0d6c018805106b2087448580350071014603c813f087100d6034808d0d3a16a408e870d02fe0d1a018c00b00f2001c0298bd6801701e45fc800b000a01e40188dd1000e05a2018c05d0c4e038c340863900c5002e02d800b00ba00c40a983188063038c0188d8502a24102005c13f01f201440018fb7043a016c473800b00be01a434e8035002607f42d681cd03920474006405f800604fc07c8fc1000e4d4a02dc00b00d2002c028805b01c601e402f870d0cfe018c31c805d000e00c2031c9710d61017e005805100b6038c33787030312017c422805d006241046c2405f8b5212142818591215a26248e3800c80b7000c5a9866f0d4240349a4889b051649fc784826315e50146043800b8006014452c81630bc6002a028c13f01f1002e0058003008f04fc03c808b14f5002e52c8b530016017411286c51e0a44cc071828b15e6098c033400b838e2962001c003005e002a008c079027e2b1402f8a94801704fc535800b002609d4031400b9626000c515813f14d601e459480c30a32002c0bc8ac706b207a40b2800502561a0491782b70d69002e03c8b290186146443b8887160601b492340038006002c5898079000a030c5948519008e0014313805d1ba21024031400b80b6001c005813f000a02040288f8d22960a2c09f8011155a01b633f81530e190146005813f00220014040807900ea01440368485012a027440d8afd14522b3204ec81b13a50256005813f002201e41bb80b10fbe22e44fc809b0812020e08b80e280db05c40364081827e0044005800501021224014819900e90206005813f002246e403a80810cfe192c78a86d705163fbc7884081801605cc0404051827e0142040c079027e028c8568051037a02744fc4075805204f2027c40910661f7c80880e28007000c31c80070b11000e02e80031626013c071883300c7001c58c404f8cde01740018b13018601e4594900d090a001c06a8b18800719bc001813f1306004402e926b043a15a443783030196013c40d8add22ee2bca027d35322ee00a201ac1ab1b2a06c405e817f071a02a442291ad038200d2013c0630016009a025ceed1cce16347744041806e35340f18ede806f00640f08d4e805f012c00f8357000e00bc0688f8d1a2d00be01b8ddf005d00de0038a4f1376007c52c8081038646bc017c02f003e05ac0038d1701a100be00f800706ae3e32014cba7028627ba00fc13f003e00a40ea85948053007c8cf8a7301f1007e0208a7a800f00a401780070a9a020a003c585005e01742c18007003e01e409f8029009e00dc1da8f9503ae2bf2027ca6103ae296201bc0f903ae2b1200fc13f012a01d400f8037000e16140c9802f00ba160c6be82511ce600a40274095818e00da03ac075006e02548f18037003e01d426883fb005e16140038dc500ba013c2fa401f80ea00dc00f80950c0d007e01b8075003e025626791e280db054c090401f8a9a01d421380370b06007c78f8332803f001c2c281930b0600bc01b8075005201e4009801f00ba35f40368e731a5e059c6f74075806e160c29a8585005e00a402e8583014220ac0b7404f802605d411280aa806f00dc09f80b70aa2160c2c280ad009e00bc02e8079211601d404a82710c861dcc93f80b280eb1c4c0788074816f00dc0278585027e00bc02e8029003e01e4303866d0166005c5178a59016b1ac433f8d6f1c8902ce6eb8004815b00dc027813f0b0a00bc74f8029264e2272055c0f91d52273204ac585005e01740038029002e05d2027c585027e00bc00381931d3e025400f804e812b1614017805d002600a4036c01714b2444c51b401780f2089400b4037827e00bc01b8c230b0a007c00385830a9a15ac831835507f601746e8806d0562001201bc585005e00a402e8583000e02b401b882b015500de01b80952412077c54a40ad802604ec0fa882b03de077a055c1610be22a52050c62b00d900be2c28583224a18d44b88535000e15342b585fb0bee004c0178193005202848d48f2f050a07c47468a5903ca28da017c585002615342b585f90bee10ac2c191250c6a25c429a8007015600a49158e95115a028490c802e815715342b585f90156) (ReplayFast.packedGroup 6 0x22b42ba8577004a001c0048005001a057c0938979019a14d407e8f5102960414005400d807e28b40014009800622b48228025000e019c0d48011001a00040eb89b90011003601291810e9e00740af4009827e03e4006891b24d22742001c02b000e00fc03c80250066000c0048013002201fc4b58a6f0069004e09f81d701f200340538089133a005c40d4009807e01e40008535002a01d403f80111b9201dc35b830b125a48444864003804a01e40048001007e001409f8003003e020403980650e1201c41e0810b0ada027c02081831ff20a22001c0250066002409f8005000600c40098021007e3b0a010c2850002093c00c8086802700fc03c8021013e01f406983c08007009400480010072001409f80031b92004c0264003807e04fc0738003172a042c144804100ae061a009c001007e01e409f805d02fa0104014939912f2061c132801b00ae0154144801301ca01bc03486aa802700fc38481d10b7a06a45b3807a801300e401f8079004a00240198005027e14d48c081ed002a00bc38483c121e238b429e856d013e19b40838183051208747fc8dc9007601dc5fa80128077063c9d69147123900e60a9805e806b04fc5f780391345005603c803d001e018a004c025000a0024003898d014e269a004c00700f200cc0028015001a2f3c0f28008802b00fc00a8a6f17d5005603c813f00c2474c07c8015010a172a019c005027e001c012805b00f200cc0258043008e01848e94033800e013c09f800700b600cc02880530092075c0a080010a6a00ec0368034807701fc2d6803a806700cc02d404f80b600cc0274011827e001c0084089814e2bba009c07f007e46040178e2d0a7a004c06980a5029a07140e881a8810f3b6476783c51d0d021607c81d71579020e09f815a8047075c01140038372000a00fc01f217d020600f81b7000501fe438800280eb007c6be4015803e0052039cd8f000501c600f90c080df007c19b406d803e2712035c8ef0005019e00f90ba80cb007c8d14063a23a000a02fce2100050176417800280b7007c0de4053803e2d5a028c01f1695013e00f89628097007c53b4049803e29d2023c01f12c9010e00f8b54807f1bdc001403b803e2c02013c6f9000500060018641003e00fc0fc80030c6e000c000800700763b8c021803f0c5a009c02380cc804f44f42b9802709b1011e00f8003036e00fa01dc03f000e38047978d530076000c7978d53032a000437b8637085a12c402381491b7d009e0d38026807f000c00f8e8d000e380409f8001007e06d40248ee300c218dc4e3404987f6000c00f86370c5a27146c2841c807f091c01f8e8d000e38040008d53009236fc00180f5007618dc039842d00fe1cca024c03f00061bdc31b8007085a011e26a80c0807f3a3470082471aa6024c2bb850f1c69009e04781468003009c0008372804f000c00f80271d1a072c85f91a3107236fc8608ed3000e00fc0ca80011aa6009403780710ae215dc04983fb0dee00ac21684b101da01dc04c810d01ba1d0439e8e9f03e23b143bf8791040a453c6e8822c804f00040138d52807f007c0008d5303f23a34013c1671c010006001813f007e3a3470080070b0e005c8d481dd03ca36fc139827f050a009c000403f8006281401f804584e6000201fc01f217638d49858edd06da0bc48d18109217e2c2c734811f039a3bcc0d9803f1d3e09dc8b591f108da03ac775403f86da400c9d34039801a01840ad4035803e349a008c01f0886004200fc0030726007a018c0e112e500be9398002803f04fc003803100f200d4221800700f200d4584802f162e3f0400f402f803e00bc0a1818d003e35140174035800600d43208038805f000c015800700f200c409f8641007e282c4fb8443005d00fe01a803983ae02d201ac0030c6e19040038b09018600c4006813f006a280c03080230acd00d6003800d1c82007a019c0611b0900c68c7889c805f01842b3402b8c6e000a012c6410005007e0018641000e04fc07c801f03ae03140128673153e19dc55b80610cda37443144025800604fc320801f0c7a0092014cd0103c637fa00fc00307261c5c00f83d6804f3a7c8178ed2803f075409f85cb01f1005e09280f88027485429a400b8016046a008c1f904ce3792005c41f03ce012a002c62d0007001c008800500161ab409f8003011200bc5354011802203cc00140118022001400f4011800600ac09f8011000a29aa008c079002619ec0028010802704fc03c800514f62a8400880af01f2004c05d8139248a012428683030b52040c72991e502021182008c13f0111002e03c813f158a00160098a53002604fc00680d1149e00147c689f91f822c64089816d235e07ca002c003045e0174001813f004e2c647db821d002e01145274003827e01e40018ac5000e2f5c00880050c2e004c02e814117fa159a001c00b0062000c0028713109a475a001c0070052000a018c13f152a002c6b8800b027e2a540ab8004802304fc005800500f200445628a9502ae04fc03c8ac5152a35c40054029806a2e9a008c003000e004401a8a4e8023000c003803501a100160038005027e03640094005800a002c01892310025001600580330062146401481bd002200149368489081222e40414011837a000c00580111f6e00c406f805d009e08943378a368067)) (q (ReplayFast.packedGroup 3 0x4fc15580ff1a9601543a180b9000200344998a4d04ea287a005c009003600b401580070865002603c80090022033429a81ed001e43c429e81071486002c03c800300be01742ba856d0c2609a41bc80c90d5601641a7834b0422141a005c00300d60df2004c003001209cc2bb837c801309fc14291a9008a005400080090032004a004c015000201e40048e9b1d9e0654005401380060da47688e9d026a36ea008c57300bd003e2de84ff00c500360128007006e075c041892c80170b9401291a900060da490987870e7e3f0c6dd8db9003242bc000800f1b8100260128007027e00440118dfc800701e401f802b0006) (q (ReplayFast.packedGroup 1 0xfc03c805f00ba0de494e929706fa0d2c139826d172a09a46ae8009000e10b40058a0702a62dac004803f00060014825800712f24e64216800b00f2) (ReplayFast.packedGroup 0 0x27004a00ac0358003005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33197 : (runProg 6 (evenMask 217) (s33197,get4 s33197 0) p33197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h95 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s33197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4002 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5034 u60 60),Z811,Z811⟩,⟨Z1720,(R Z5864 u60 60),Z1720,Z1720⟩,⟨Z2629,(R (R Z7132 u28 28) u74 74),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4470,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5355,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1863 116),Z6370,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2826,Z7439,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),Z4711,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5515,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R (R Z6738 u28 28) u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7834,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z631,(R Z4853 u76 76),Z631,Z631⟩,⟨Z1421,Z5682,Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6898 u74 74),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,(R Z5206 u60 60),Z871,Z871⟩,⟨Z1752,Z6026,Z1752,Z1752⟩,⟨(R u116 Z2693 116),Z7208,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z286,(R Z4508 u60 60),Z286,Z286⟩,⟨Z1054,(R Z5380 u60 60),Z1054,Z1054⟩,⟨Z1909,Z6450,Z1909,Z1909⟩,⟨(R u127 Z2862 127),Z7547,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4747 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1217,(R (R Z5570 u60 60) u112 112),Z1217,Z1217⟩,⟨Z2050,Z6780,Z2050,Z2050⟩,Z3320⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4885 u76 76) u112 112),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5709,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6936 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4248 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5252,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1789 u43 43),(R Z6126 u74 74),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7272,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4581 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5412,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6550 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2911 116),(R Z7633 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z456,(R Z4791 u76 76),Z456,Z456⟩,⟨(R u57 Z1248 57),Z5614,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6822,Z2083,Z2083⟩,Z3375⟩,⟨⟨(R u7 Z720 7),Z4941,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),Z5765,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2463,(R Z7000 u28 28),Z2463,Z2463⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4342 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5310 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1846 108),Z6238,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2767 u125 125),Z7346,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4662 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5471 u60 60),Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z6654,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2952 121),(R Z7742 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,(R (R Z4831 u76 76) u112 112),Z547,Z547⟩,⟨(R Z1336 u94 94),Z5653,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6863,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z775,(R Z4989 u60 60),Z775,Z775⟩,⟨(R u1 Z1666 1),(R Z5826 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z7070 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4022 u76 76) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R Z5040 u60 60) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7147 u74 74),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4476,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5359,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,Z6390,Z1879,Z1879⟩,⟨Z2838,(R Z7446 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z365 71),(R Z4723 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5526,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6749,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z644,(R (R Z4861 u76 76) u112 112),Z644,Z644⟩,⟨Z1427,(R Z5687 u112 112),Z1427,Z1427⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z6910,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4116 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,Z5223,Z884,Z884⟩,⟨Z1757,Z6050,Z1757,Z1757⟩,⟨(R u116 Z2697 116),Z7222,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z290,Z4531,Z290,Z290⟩,⟨Z1067,(R Z5395 u60 60),Z1067,Z1067⟩,⟨Z1920,(R Z6494 u28 28),Z1920,Z1920⟩,⟨(R u127 Z2869 127),Z7581,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4772 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z5584 u60 60),Z1222,Z1222⟩,⟨Z2055,Z6786,Z2055,Z2055⟩,Z3324⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4891 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5725 u112 112),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2401,(R Z6949 u28 28),Z2401,Z2401⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4276,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z5269,Z908,Z908⟩,⟨(R u107 Z1799 107),(R Z6142 u74 74),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,Z7295,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),(R Z4624 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5431,Z1105,Z1105⟩,⟨Z1956,(R Z6578 u95 95),Z1956,Z1956⟩,⟨(R u116 Z2917 116),Z7666,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z462,(R Z4795 u76 76),Z462,Z462⟩,⟨(R u121 Z1271 121),(R Z5630 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6834,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3382⟩,⟨⟨(R u71 Z733 71),Z4948,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5772 u60 60) u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7043 u28 28) u74 74),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4363 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5328,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1851,Z6298,Z1851,Z1851⟩,⟨(R u126 Z2800 126),(R Z7357 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4675,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5484,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7748 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z4836 u60 60) u76 76),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1341,Z5659,Z1341,Z1341⟩,⟨(R u108 Z2164 108),(R Z6885 u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3430⟩,⟨⟨Z779,Z4998,Z779,Z779⟩,⟨(R u65 Z1692 65),(R Z5835 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7074 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4044 u60 60) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5052 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5982,Z1735,Z1735⟩,⟨(R u116 Z2645 116),Z7183,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨Z1032,Z5369,Z1032,Z1032⟩,⟨Z1896,(R Z6410 u28 28),Z1896,Z1896⟩,⟨Z2852,(R Z7491 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z369 71),(R Z4736 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R Z5530 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2036,(R Z6754 u28 28),Z2036,Z2036⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z650,(R Z4865 u76 76),Z650,Z650⟩,⟨(R u84 Z1435 84),Z5694,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6919,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z5239,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1761,Z6074,Z1761,Z1761⟩,⟨(R u116 Z2703 116),(R Z7249 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z294,(R Z4547 u60 60),Z294,Z294⟩,⟨Z1074,(R Z5400 u112 112),Z1074,Z1074⟩,⟨Z1924,Z6510,Z1924,Z1924⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7591 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z443,(R Z4780 u76 76),Z443,Z443⟩,⟨(R u84 Z1226 84),(R Z5591 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2069,Z6800,Z2069,Z2069⟩,Z3351⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z4899 u60 60) u76 76),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1556,(R (R Z5736 u60 60) u112 112),Z1556,Z1556⟩,⟨(R Z2425 u63 63),Z6976,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4303,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z5285 u112 112),Z917,Z917⟩,⟨Z1814,Z6178,Z1814,Z1814⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7302,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4641 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5444,Z1114,Z1114⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,⟨(R u116 Z2923 116),(R Z7690 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z499,(R Z4803 u76 76),Z499,Z499⟩,⟨(R u121 Z1279 121),(R Z5635 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z6842 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨(R u71 Z746 71),(R Z4959 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1651,(R Z5781 u60 60),Z1651,Z1651⟩,⟨(R u57 Z2512 57),(R Z7056 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3750⟩⟩,⟨⟨⟨Z159,Z4408,Z159,Z159⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5344,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 Z1855 108),Z6326,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2809 126),Z7378,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4686 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5490 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z6721 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7754 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z615,(R (R Z4842 u76 76) u112 112),Z615,Z615⟩,⟨Z1370,(R Z5665 u112 112),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6889 u74 74),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3446⟩,⟨⟨Z787,Z5013,Z787,Z787⟩,⟨(R u65 Z1700 65),(R (R Z5841 u60 60) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7089 u74 74),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5201 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨Z2652,Z7194,Z2652,Z2652⟩⟩,⟨⟨Z269,Z4502,Z269,Z269⟩,⟨Z1046,(R Z5375 u112 112),Z1046,Z1046⟩,⟨Z1902,Z6426,Z1902,Z1902⟩,⟨(R u127 Z2856 127),(R (R Z7522 u28 28) u95 95),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4743 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5549 u60 60),Z1210,Z1210⟩,⟨Z2044,(R Z6769 u28 28),Z2044,Z2044⟩,(R u126 Z3305 126)⟩,⟨⟨Z654,(R Z4880 u76 76),Z654,Z654⟩,⟨Z1461,(R Z5700 u60 60),Z1461,Z1461⟩,⟨Z2332,Z6925,Z2332,Z2332⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5247,Z899,Z899⟩,⟨Z1765,(R Z6110 u74 74),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7260 u95 95),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z298,(R Z4564 u112 112),Z298,Z298⟩,⟨Z1079,(R Z5406 u60 60),Z1079,Z1079⟩,⟨Z1937,(R (R Z6534 u28 28) u95 95),Z1937,Z1937⟩,⟨(R u116 Z2905 116),(R Z7598 u95 95),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z450,(R Z4786 u76 76),Z450,Z450⟩,⟨Z1235,(R Z5596 u60 60),Z1235,Z1235⟩,⟨Z2079,Z6812,Z2079,Z2079⟩,Z3357⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z5750 u60 60),Z1565,Z1565⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6993 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3649⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4308 u60 60),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z940 u20 20),(R (R Z5296 u60 60) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z6202,Z1825,Z1825⟩,⟨Z2758,(R Z7322 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R Z4650 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),Z5451,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1972 u110 110),Z6630,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2946 57),(R (R Z7733 u28 28) u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4823 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5641 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6849 u95 95),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3415⟩,⟨⟨Z765,Z4979,Z765,Z765⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5817 u112 112),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u121 Z2535 121),(R Z7062 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4422,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5348,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z1859 108),Z6354,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2816 126),Z7423,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4699,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5503,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6725,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7800,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z625,(R Z4846 u76 76),Z625,Z625⟩,⟨(R (R Z1390 u95 95) u123 123),Z5669,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u107 Z2226 107),(R Z6893 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3472⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5019 u60 60),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1706,(R (R Z5850 u60 60) u112 112),Z1706,Z1706⟩,⟨(R u116 Z2598 116),(R Z7122 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4006 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5036 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z5866 u60 60),Z1723,Z1723⟩,⟨Z2630,(R (R Z7140 u74 74) u95 95),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4473,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5356 u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6374,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2828,Z7443,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z362 71),(R Z4715 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5519 u60 60),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6740 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3245 127)⟩,⟨⟨Z632,(R Z4856 u76 76),Z632,Z632⟩,⟨(R u84 Z1422 84),Z5683,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6900 u74 74),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z5210,Z873,Z873⟩,⟨Z1753,(R Z6030 u74 74),Z1753,Z1753⟩,⟨(R u116 Z2694 116),Z7210,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨Z1056,(R Z5390 u112 112),Z1056,Z1056⟩,⟨Z1911,(R Z6454 u28 28),Z1911,Z1911⟩,⟨(R u127 Z2865 127),(R Z7568 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4748 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),(R Z5575 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,Z6782,Z2052,Z2052⟩,Z3321⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4886 u76 76) u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5710 u112 112),Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6937 u95 95),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5255,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1790 u43 43),(R (R Z6130 u28 28) u74 74),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2713 116),Z7273,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4582 u60 60),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5413 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1951,(R Z6566 u28 28),Z1951,Z1951⟩,⟨Z2913,(R Z7644 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z459,(R (R Z4792 u76 76) u112 112),Z459,Z459⟩,⟨(R u121 Z1265 121),(R Z5615 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u7 Z722 7),Z4944,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5766 u60 60),Z1606,Z1606⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7004 u95 95),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4344 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z5317,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1847 116),Z6242,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2769 u125 125),Z7348,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4666 u60 60) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5481 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6670,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7743 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z548,(R Z4832 u76 76),Z548,Z548⟩,⟨(R (R Z1337 u74 74) u94 94),Z5655,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6864,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z776,Z4992,Z776,Z776⟩,⟨(R u1 Z1672 1),(R Z5830 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7071 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4038 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5044,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,Z5970,Z1731,Z1731⟩,⟨(R u116 Z2640 116),(R Z7153 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4484,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5360,Z1023,Z1023⟩,⟨Z1885,Z6398,Z1885,Z1885⟩,⟨Z2848,(R Z7447 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R Z4724 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5527,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6750,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z646,(R Z4862 u76 76),Z646,Z646⟩,⟨(R u84 Z1429 84),(R Z5689 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z5233 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,Z6054,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7231,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z291,Z4535,Z291,Z291⟩,⟨Z1070,(R Z5397 u112 112),Z1070,Z1070⟩,⟨Z1921,(R Z6498 u95 95),Z1921,Z1921⟩,⟨Z2874,(R (R Z7588 u28 28) u95 95),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z430 65),(R Z4774 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5587,Z1223,Z1223⟩,⟨Z2057,Z6787,Z2057,Z2057⟩,Z3325⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4892 u60 60) u76 76),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5726,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2403,(R Z6961 u28 28),Z2403,Z2403⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4287 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5270 u112 112),Z909,Z909⟩,⟨(R u107 Z1802 107),(R Z6146 u74 74),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7297 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),Z4631,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5435,Z1108,Z1108⟩,⟨Z1957,(R Z6582 u95 95),Z1957,Z1957⟩,⟨Z2920,Z7668,Z2920,Z2920⟩⟩,⟨⟨Z465,(R Z4796 u76 76),Z465,Z465⟩,⟨(R u121 Z1274 121),(R Z5632 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),(R (R Z6839 u28 28) u95 95),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3384⟩,⟨⟨(R u71 Z736 71),Z4949,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5776,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7048 u74 74),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4364 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5338 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6310 u28 28),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u126 Z2803 126),(R Z7365 u95 95),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z334,Z4679,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5485,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6716,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7749 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4838 u76 76),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z1352,Z5660,Z1352,Z1352⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6886 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3441⟩,⟨⟨Z780,Z4999,Z780,Z780⟩,⟨(R u65 Z1694 65),(R Z5838 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R Z7075 u74 74),Z2556,Z2556⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5054 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,Z5986,Z1740,Z1740⟩,⟨(R u116 Z2646 116),Z7189,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z262,Z4492,Z262,Z262⟩,⟨Z1038,Z5370,Z1038,Z1038⟩,⟨Z1897,(R Z6414 u95 95),Z1897,Z1897⟩,⟨(R u127 Z2853 127),Z7494,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4738 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R Z5540 u60 60),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2038,Z6756,Z2038,Z2038⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z651,(R (R Z4866 u60 60) u76 76),Z651,Z651⟩,⟨(R u84 Z1438 84),Z5695,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6920,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4226 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5241,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,Z6078,Z1762,Z1762⟩,⟨(R u116 Z2704 116),(R Z7250 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z295,(R Z4548 u60 60),Z295,Z295⟩,⟨Z1075,(R (R Z5401 u60 60) u112 112),Z1075,Z1075⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7592 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z444,(R Z4781 u76 76),Z444,Z444⟩,⟨(R u84 Z1227 84),Z5592,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2072,Z6801,Z2072,Z2072⟩,Z3352⟩,⟨⟨Z705,(R (R Z4901 u60 60) u76 76),Z705,Z705⟩,⟨Z1558,(R Z5741 u60 60),Z1558,Z1558⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6982 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4305 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z5289,Z932,Z932⟩,⟨Z1818,Z6186,Z1818,Z1818⟩,⟨Z2748,Z7308,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z321 71),(R Z4642 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5446,Z1118,Z1118⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,⟨Z2924,(R Z7692 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z514,(R Z4807 u76 76),Z514,Z514⟩,⟨(R u121 Z1280 121),(R (R Z5636 u60 60) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R Z6843 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨(R u71 Z749 71),(R Z4964 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,Z5783,Z1652,Z1652⟩,⟨(R u57 Z2515 57),(R Z7057 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3752⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4412,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5345 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1856 116),Z6330,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2812 126),(R Z7401 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4687 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5492 u60 60) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z6722 u95 95),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7760 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z618,(R Z4843 u76 76),Z618,Z618⟩,⟨Z1375,Z5666,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6890 u74 74),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3447⟩,⟨⟨Z798,Z5015,Z798,Z798⟩,⟨(R u65 Z1701 65),(R (R Z5845 u60 60) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7097 u28 28) u74 74),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,Z5202,Z859,Z859⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨Z2655,Z7195,Z2655,Z2655⟩⟩,⟨⟨Z270,(R Z4505 u60 60),Z270,Z270⟩,⟨Z1049,Z5376,Z1049,Z1049⟩,⟨Z1903,Z6430,Z1903,Z1903⟩,⟨Z2858,(R Z7523 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4744 u76 76) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5564 u60 60),Z1212,Z1212⟩,⟨Z2046,Z6772,Z2046,Z2046⟩,Z3317⟩,⟨⟨Z657,(R (R Z4881 u60 60) u76 76),Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5702,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4245 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z5248,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,(R Z6114 u74 74),Z1771,Z1771⟩,⟨(R u116 Z2709 116),Z7265,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4566,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5408,Z1082,Z1082⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2908,Z7605,Z2908,Z2908⟩⟩,⟨⟨Z452,(R Z4787 u76 76),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5606 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u112 112),Z6813,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3359⟩,⟨⟨(R u7 Z714 7),(R Z4935 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5761 u112 112),Z1574,Z1574⟩,⟨(R u107 Z2440 107),(R Z6994 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨(R Z942 u20 20),(R Z5301 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z6206,Z1831,Z1831⟩,⟨Z2761,Z7325,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R Z4651 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),(R Z5452 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,Z6634,Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R (R Z7734 u28 28) u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4824 u60 60) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5645 u60 60),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),(R Z6851 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3417⟩,⟨⟨Z770,Z4985,Z770,Z770⟩,⟨(R Z1658 u94 94),(R Z5820 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2538 121),(R Z7063 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4462 u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5350 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1860 116),Z6358,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2818 126),(R Z7434 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4702 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5504 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z6726,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),Z7818,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z626,(R (R Z4847 u60 60) u76 76),Z626,Z626⟩,⟨(R Z1391 u123 123),(R Z5670 u60 60),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2228 107),(R Z6894 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3488⟩,⟨⟨(R Z808 u112 112),(R Z5029 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1712,(R Z5855 u60 60),Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R Z7123 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4012 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5037 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5869 u60 60),Z1724,Z1724⟩,⟨Z2632,(R Z7145 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5357,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,Z6378,Z1871,Z1871⟩,⟨Z2829,(R (R Z7444 u28 28) u95 95),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z363 71),(R Z4716 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5522,Z1184,Z1184⟩,⟨(R u71 Z2019 71),(R Z6741 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z635,(R (R Z4857 u60 60) u76 76),Z635,Z635⟩,⟨Z1424,Z5684,Z1424,Z1424⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6901,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4114 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z5214,Z882,Z882⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R u116 Z2695 116),(R Z7217 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z288,(R Z4528 u112 112),Z288,Z288⟩,⟨Z1058,Z5391,Z1058,Z1058⟩,⟨Z1914,(R Z6458 u95 95),Z1914,Z1914⟩,⟨(R u127 Z2866 127),Z7570,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4749 u60 60) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z5579 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,(R Z6783 u28 28),Z2053,Z2053⟩,Z3322⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z4887 u60 60) u76 76) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5714,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6939,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4271,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5256 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1791 u43 43),(R (R Z6134 u74 74) u95 95),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2719,Z7275,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),(R Z4583 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5415 u60 60),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1953,(R Z6570 u95 95),Z1953,Z1953⟩,⟨Z2914,(R Z7647 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z460,(R Z4793 u76 76),Z460,Z460⟩,⟨(R u121 Z1268 121),Z5626,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),Z6832,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378⟩,⟨⟨(R u7 Z723 7),(R Z4945 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5768 u112 112),Z1614,Z1614⟩,⟨(R (R (R Z2476 u44 44) u46 46) u176 176),Z7017,(R (R (R Z2476 u44 44) u46 46) u176 176),(R (R (R Z2476 u44 44) u46 46) u176 176)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4358,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z5319,Z969,Z969⟩,⟨(R u108 Z1849 108),Z6274,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2770 u125 125),(R Z7354 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4667 u60 60) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5482,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6706,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7745 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,(R Z4833 u76 76),Z551,Z551⟩,⟨(R (R Z1339 u74 74) u94 94),Z5657,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6869,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨Z777,(R Z4995 u112 112),Z777,Z777⟩,⟨(R u1 Z1677 1),Z5832,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),(R (R Z7072 u28 28) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4042 u60 60) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5045 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,Z5974,Z1732,Z1732⟩,⟨(R u116 Z2642 116),(R Z7158 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4486 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1024,(R Z5361 u60 60),Z1024,Z1024⟩,⟨Z1893,Z6402,Z1893,Z1893⟩,⟨(R Z2849 u63 63),(R Z7448 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4734 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1202,Z5528,Z1202,Z1202⟩,⟨Z2030,Z6751,Z2030,Z2030⟩,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z647,(R Z4863 u76 76),Z647,Z647⟩,⟨(R u84 Z1431 84),(R Z5690 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z6912,Z2310,Z2310⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4210,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z5235,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1759,Z6058,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7241,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z292,Z4539,Z292,Z292⟩,⟨Z1072,(R Z5398 u112 112),Z1072,Z1072⟩,⟨Z1922,Z6502,Z1922,Z1922⟩,⟨Z2878,(R Z7589 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4777 u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5588,Z1224,Z1224⟩,⟨Z2059,Z6788,Z2059,Z2059⟩,Z3326⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4896 u60 60) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1554,(R Z5730 u60 60),Z1554,Z1554⟩,⟨Z2405,Z6964,Z2405,Z2405⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4291,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z5274,Z910,Z910⟩,⟨(R u107 Z1805 107),(R Z6150 u74 74),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7298 u95 95),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z318 71),Z4636,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1109,(R Z5441 u60 60),Z1109,Z1109⟩,⟨Z1960,(R Z6598 u95 95),Z1960,Z1960⟩,⟨(R u116 Z2921 116),Z7673,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z493,(R (R Z4797 u60 60) u76 76),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5633 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3385⟩,⟨⟨(R u71 Z740 71),(R Z4950 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5777 u60 60),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,(R Z7053 u74 74),Z2507,Z2507⟩,Z3694⟩⟩,⟨⟨⟨Z141,Z4376,Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5340,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u108 Z1853 108),Z6318,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2806 126),Z7370,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4682,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5486 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6718,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R Z4839 u76 76),Z599,Z599⟩,⟨Z1358,(R Z5661 u60 60),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6887 u74 74),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3443⟩,⟨⟨Z782,(R Z5000 u60 60),Z782,Z782⟩,⟨(R u65 Z1695 65),(R Z5839 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z7077 u74 74),Z2560,Z2560⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5196,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5990 u28 28),Z1743,Z1743⟩,⟨(R u116 Z2649 116),Z7191,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨Z1041,(R Z5371 u60 60),Z1041,Z1041⟩,⟨Z1899,Z6418,Z1899,Z1899⟩,⟨Z2854,(R Z7502 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z386,(R Z4739 u76 76),Z386,Z386⟩,⟨(R Z1208 u20 20),Z5543,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2041,Z6757,Z2041,Z2041⟩,(R u126 Z3301 126)⟩,⟨⟨Z652,(R (R Z4876 u76 76) u112 112),Z652,Z652⟩,⟨(R Z1443 u76 76),(R Z5696 u60 60),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6922 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4227 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,Z5243,Z895,Z895⟩,⟨Z1763,Z6082,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7252 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z296,Z4560,Z296,Z296⟩,⟨Z1076,Z5404,Z1076,Z1076⟩,⟨Z1928,Z6522,Z1928,Z1928⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,(R (R Z4782 u60 60) u76 76),Z446,Z446⟩,⟨Z1228,Z5594,Z1228,Z1228⟩,⟨(R Z2077 u112 112),(R Z6808 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3353⟩,⟨⟨(R u7 Z707 7),Z4921,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z5745 u60 60),Z1559,Z1559⟩,⟨(R (R Z2427 u43 43) u63 63),Z6985,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z5290 u60 60),Z935,Z935⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨Z2749,Z7309,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z322 71),(R Z4643 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R Z5447 u112 112),Z1121,Z1121⟩,⟨Z1969,Z6618,Z1969,Z1969⟩,⟨Z2928,(R Z7698 u95 95),Z2928,Z2928⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4811 u60 60) u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1282,Z5638,Z1282,Z1282⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3412⟩,⟨⟨Z758,Z4968,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5784 u60 60),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u57 Z2518 57),(R (R Z7058 u28 28) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3753⟩⟩,⟨⟨⟨Z163,(R Z4415 u60 60),Z163,Z163⟩,⟨(R u84 Z1007 84),Z5346,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1857,Z6346,Z1857,Z1857⟩,⟨(R u126 Z2813 126),(R Z7413 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4688 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5497 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6723,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7776 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,(R Z4844 u76 76),Z620,Z620⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6891 u28 28) u74 74),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3469⟩,⟨⟨(R Z805 u76 76),Z5017,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5847 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7112 u74 74),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z3966 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5204,Z864,Z864⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨Z2658,Z7197,Z2658,Z2658⟩⟩,⟨⟨Z272,(R Z4506 u60 60),Z272,Z272⟩,⟨Z1051,Z5378,Z1051,Z1051⟩,⟨Z1905,Z6438,Z1905,Z1905⟩,⟨(R u127 Z2859 127),(R Z7524 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4745 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),(R Z5566 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,Z6774,Z2047,Z2047⟩,Z3318⟩,⟨⟨Z663,(R (R Z4883 u76 76) u112 112),Z663,Z663⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5703 u60 60),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4246 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5250,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1787 u43 43),(R Z6118 u74 74),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7266,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4571,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),Z7612,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z453,(R Z4788 u76 76),Z453,Z453⟩,⟨(R u57 Z1242 57),Z5609,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u112 112),Z6818,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3372⟩,⟨⟨(R u7 Z716 7),Z4937,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),Z5762,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6995 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4332,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5305 u60 60),Z943,Z943⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z6214,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨Z2764,Z7327,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),(R Z4655 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z5462 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1974 u110 110),Z6642,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7736 u28 28) u95 95),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4826 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5648 u60 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z6857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3418⟩,⟨⟨Z771,Z4986,Z771,Z771⟩,⟨Z1659,(R (R Z5821 u60 60) u112 112),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z7068 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3818⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4463 u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5352,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6362 u28 28),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2821,Z7437,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z343 7),(R Z4703 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5506 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z6733 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z7820,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z628,(R Z4849 u76 76),Z628,Z628⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5680 u112 112),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u107 Z2230 107),(R Z6895 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3489⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5030,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1717,(R Z5858 u60 60),Z1717,Z1717⟩,⟨Z2611,(R (R Z7129 u28 28) u74 74),Z2611,Z2611⟩,(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4020 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R Z5039 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1726,(R Z5958 u74 74),Z1726,Z1726⟩,⟨Z2633,(R Z7146 u74 74),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4475,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5358,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1874,Z6382,Z1874,Z1874⟩,⟨Z2832,(R Z7445 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z364 71),(R Z4722 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,(R Z5525 u112 112),Z1191,Z1191⟩,⟨(R u71 Z2021 71),(R Z6743 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z641,(R Z4860 u76 76),Z641,Z641⟩,⟨(R u84 Z1425 84),(R Z5685 u60 60),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6909,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4115 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z5220 u60 60),Z883,Z883⟩,⟨Z1756,Z6046,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7220,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z289,Z4530,Z289,Z289⟩,⟨Z1064,Z5394,Z1064,Z1064⟩,⟨Z1919,Z6482,Z1919,Z1919⟩,⟨(R u127 Z2868 127),(R Z7578 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4768 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z5582 u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2054,(R Z6784 u95 95),Z2054,Z2054⟩,Z3323⟩,⟨⟨Z680,(R Z4889 u76 76),Z680,Z680⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5715 u60 60),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2347 u125 125),Z6941,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4272,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R Z5266 u60 60),Z907,Z907⟩,⟨(R u107 Z1793 107),(R Z6138 u74 74),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2731,Z7278,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z315 7),(R Z4584 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5429 u60 60),Z1103,Z1103⟩,⟨Z1954,(R Z6574 u95 95),Z1954,Z1954⟩,⟨(R u116 Z2916 116),Z7660,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z461,(R Z4794 u76 76),Z461,Z461⟩,⟨(R u121 Z1270 121),Z5627,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2093 57),Z6833,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3380⟩,⟨⟨(R u7 Z725 7),Z4946,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5769 u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7042 u74 74),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4362 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z5325 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1850 116),Z6294,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2771 u125 125),(R Z7355 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4668 u60 60) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5483,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z6713 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z7747 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R Z4835 u76 76),Z557,Z557⟩,⟨(R (R Z1340 u74 74) u94 94),Z5658,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6884 u74 74),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨Z778,Z4996,Z778,Z778⟩,⟨(R u65 Z1689 65),(R Z5833 u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R (R Z7073 u74 74) u95 95),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4043 u60 60) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5049 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5978,Z1734,Z1734⟩,⟨(R u116 Z2643 116),Z7181,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4488 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1030,Z5367,Z1030,Z1030⟩,⟨Z1894,Z6406,Z1894,Z1894⟩,⟨(R Z2850 u63 63),(R Z7454 u95 95),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4735 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5529,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,Z6753,Z2035,Z2035⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z649,(R Z4864 u76 76),Z649,Z649⟩,⟨Z1433,(R (R Z5691 u60 60) u112 112),Z1433,Z1433⟩,⟨Z2313,Z6918,Z2313,Z2313⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z5237,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1760,(R Z6062 u28 28),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7243,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z293,(R Z4546 u60 60),Z293,Z293⟩,⟨Z1073,(R Z5399 u112 112),Z1073,Z1073⟩,⟨Z1923,Z6506,Z1923,Z1923⟩,⟨Z2888,(R Z7590 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z436 u74 74),(R Z4778 u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1225 84),Z5590,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2068,(R Z6796 u28 28),Z2068,Z2068⟩,Z3327⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z4898 u76 76),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1555,(R Z5732 u112 112),Z1555,Z1555⟩,⟨(R Z2423 u43 43),(R Z6972 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4299,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R Z5275 u60 60),Z915,Z915⟩,⟨(R u107 Z1808 107),(R Z6166 u74 74),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7300,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z4640,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,Z5443,Z1112,Z1112⟩,⟨Z1962,Z6602,Z1962,Z1962⟩,⟨(R u116 Z2922 116),(R Z7689 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z496,(R Z4801 u76 76),Z496,Z496⟩,⟨(R u121 Z1277 121),(R Z5634 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z6841 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨(R u71 Z742 71),Z4956,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z5780,Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z7054 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩,⟨⟨⟨Z156,(R Z4396 u112 112),Z156,Z156⟩,⟨(R u84 Z1004 84),Z5342,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1854 116),Z6322,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2807 126),Z7377,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4683,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5488 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6720,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z609,(R Z4841 u76 76),Z609,Z609⟩,⟨Z1359,Z5664,Z1359,Z1359⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6888 u74 74),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3445⟩,⟨⟨Z783,(R Z5010 u60 60),Z783,Z783⟩,⟨(R u65 Z1698 65),(R Z5840 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7085 u28 28) u74 74),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5198,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5994 u95 95),Z1744,Z1744⟩,⟨Z2651,(R Z7192 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z268,Z4498,Z268,Z268⟩,⟨Z1044,Z5374,Z1044,Z1044⟩,⟨Z1900,Z6422,Z1900,Z1900⟩,⟨Z2855,(R Z7512 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z387,(R Z4741 u76 76),Z387,Z387⟩,⟨(R u84 Z1209 84),Z5548,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2042,Z6759,Z2042,Z2042⟩,(R u126 Z3303 126)⟩,⟨⟨Z653,(R Z4877 u76 76),Z653,Z653⟩,⟨Z1447,Z5698,Z1447,Z1447⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6923 u95 95),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z4239,Z35,Z35⟩,⟨Z897,(R Z5245 u60 60),Z897,Z897⟩,⟨Z1764,Z6098,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7258 u95 95),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z297,(R Z4562 u112 112),Z297,Z297⟩,⟨Z1077,Z5405,Z1077,Z1077⟩,⟨Z1931,Z6530,Z1931,Z1931⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7596 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z447,(R Z4784 u76 76),Z447,Z447⟩,⟨Z1232,Z5595,Z1232,Z1232⟩,⟨(R Z2078 u112 112),Z6811,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3355⟩,⟨⟨(R u7 Z710 7),Z4925,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1564,(R Z5748 u60 60),Z1564,Z1564⟩,⟨(R u107 Z2438 107),Z6987,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4307 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z5294 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z6194 u28 28),Z1822,Z1822⟩,⟨Z2757,Z7315,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),(R Z4644 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z5449,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1971 u110 110),Z6626,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2945 57),Z7713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4820 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1288,Z5640,Z1288,Z1288⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3413⟩,⟨⟨Z761,(R Z4977 u60 60),Z761,Z761⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5786 u60 60),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u57 Z2521 57),(R (R Z7059 u74 74) u95 95),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3754⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4416 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),Z5347,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6350,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z2815 126),Z7416,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4695,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5501 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6724,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7777 u95 95),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z621,(R Z4845 u76 76),Z621,Z621⟩,⟨(R (R Z1389 u95 95) u123 123),Z5668,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6892 u74 74) u95 95),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3471⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5018,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1704 65),(R (R Z5848 u60 60) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),(R (R Z7118 u28 28) u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3967 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4096 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,Z5205,Z869,Z869⟩,⟨Z1751,Z6010,Z1751,Z1751⟩,⟨(R Z2665 u123 123),(R Z7205 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z285,(R Z4507 u60 60),Z285,Z285⟩,⟨Z1053,Z5379,Z1053,Z1053⟩,⟨Z1908,Z6446,Z1908,Z1908⟩,⟨(R u127 Z2860 127),(R Z7526 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5567 u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2048,Z6779,Z2048,Z2048⟩,Z3319⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4884 u76 76) u112 112),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5705 u60 60),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6934,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4247 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5251 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,(R Z6122 u74 74),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7267,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4578,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5410 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2910 116),Z7613,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z455,(R Z4789 u76 76),Z455,Z455⟩,⟨(R u57 Z1245 57),Z5611,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u112 112),(R Z6819 u28 28),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z4940,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),Z5763,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6996 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4340,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z5308 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,Z6230,Z1845,Z1845⟩,⟨(R Z2766 u125 125),Z7332,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4659 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),Z5469,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1975 u110 110),Z6650,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),(R Z7741 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4828 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5650 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6858,Z2136,Z2136⟩,Z3422⟩,⟨⟨Z774,Z4988,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5825,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z7069 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩⟩,⟨⟨⟨Z194,(R Z4464 u60 60),Z194,Z194⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5353,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 Z1862 108),(R Z6366 u95 95),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2825,Z7438,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R Z4704 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5509,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R Z6737 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),Z7822,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,(R (R Z4852 u76 76) u112 112),Z629,Z629⟩,⟨(R (R Z1393 u95 95) u123 123),Z5681,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u107 Z2233 107),(R Z6896 u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3491⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5033,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1718,(R Z5860 u60 60),Z1718,Z1718⟩,⟨Z2613,(R (R Z7130 u28 28) u74 74),Z2613,Z2613⟩,(R Z3992 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33197 ok33197)
