import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s39383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 1130514570298343492) (lf 57349)) (node (lf 87046201075363972919787536) (lf 8412526029114077249560) (lf 7010483408616565243930) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 1035947773142974516) (lf 1630279) (lf 1630279)) (node (lf 129207851638955) (lf 1117019165787357270) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 13490004101) (lf 900805696441352220) (lf 7305604282303086018568) (lf 13490004101)) (node (lf 1450121) (lf 1035922482764546076) (lf 1071961172301643838) (lf 1450121)) (node (lf 1695823) (lf 1117015860944044090) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1103486371437723656) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 123151745237003) (lf 6051207673089068548108) (lf 1543675923)) (node (lf 16174686383) (lf 1080990364876013596) (lf 16174686383) (lf 16174686383)) (node (lf 15101255881) (lf 126456723128384) (lf 15101255881) (lf 15101255881)) (node (lf 3514795) (lf 1103466581167652886) (lf 3514795) (lf 3514795))) (node (node (lf 10805780629) (lf 131948912214023) (lf 747678908983590932) (lf 10805780629)) (node (lf 4362592315) (lf 1008900882987483180) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 119855223881804) (lf 6510338081) (lf 6510338081)) (node (lf 3375413) (lf 1103492970386636836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597573) (lf 3252619) (lf 1130525565817438282) (lf 1597573)) (node (lf 6644080675) (lf 864774696439644184) (lf 7231979448788838760480) (lf 6644080675)) (node (lf 8486466157489704943750) (lf 1116991672091082804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324303) (lf 9150666044325327929434) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 94567328596012) (lf 8191093033839028895752) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 85767544586268) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040845519) (lf 136347898544186) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 1103463281961631756) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004465171) (lf 105562176585792) (lf 7453205258689818394636) (lf 29139004465171)) (node (lf 3557187603) (lf 8855247897879028072492) (lf 3557187603) (lf 3557187603)) (node (lf 6376087635) (lf 109959619117128) (lf 6376087635) (lf 6376087635)) (node (lf 3244303) (lf 134700241387542) (lf 3244303) (lf 3244303))) (node (node (lf 85772310036618) (lf 119856096591962) (lf 891794095449096212) (lf 85772310036618)) (node (lf 35738356162593) (lf 864790088797077556) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1080992560946430028) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 1103492970520854566) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 5534653800828964536328) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1080947480969445400) (lf 8781505953182282924068) (lf 10773132750418740527108)) (node (lf 110514274869385) (lf 126457259556922) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317645164718) (lf 1053967665586847844) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647185) (lf 94567329153068) (lf 8191210127429340741640) (lf 647185)) (node (lf 103915460010125) (lf 8855301932278463594524) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1116998268757835840) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 1103489670241091596) (lf 2056429) (lf 2056429))) (node (node (lf 810733705035423890) (lf 109960223162440) (lf 5903633724897170210836) (lf 810733705035423890)) (node (lf 12148056213) (lf 864785694911365164) (lf 12148056213) (lf 12148056213)) (node (lf 745501) (lf 1053968770064531528) (lf 745501) (lf 745501)) (node (lf 3162395) (lf 1130512368456482842) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 15436177534) (lf 720658410730946582) (lf 88521223397517)) (node (lf 4765294659) (lf 864790092957876276) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 1080983764853276756) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 134701583564842) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 83571944095768) (lf 666607518621007880) (lf 13221798021)) (node (lf 125906229436549) (lf 1035953268822147096) (lf 8191210149419573297200) (lf 125906229436549)) (node (lf 129206509461699) (lf 15435726906) (lf 129206509461699) (lf 129206509461699)) (node (lf 140753663541424) (lf 1103463281693196296) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 3288473613) (lf 1080962875944468532) (lf 5534689831825006821388) (lf 3288473613)) (node (lf 16040452263) (lf 963856087936303132) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1035947773948280896) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 1103473178103300116) (lf 17248952513) (lf 17248952513))) (node (node (lf 13745439023113) (lf 136347495530503) (lf 7453178241490100633620) (lf 13745439023113)) (node (lf 2039961) (lf 1008900880974118956) (lf 2039961) (lf 2039961)) (node (lf 69825364451407) (lf 131948912214092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 1130512368859136032) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 8412417942723020161048) (lf 7231979443291280621590) (lf 6375596059)) (node (lf 55531042021443) (lf 1080962874132234292) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 136354877866068) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 1130525564072607792) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548869) (lf 3162479) (lf 1130534361507938372) (lf 548869)) (node (lf 106113677893777) (lf 810731504266543128) (lf 6272640667264605274138) (lf 106113677893777)) (node (lf 12027664488512367419398) (lf 8412724202890844700724) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9224444022773874507946) (lf 9150666042126304673878) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1138699) (lf 85767544340491) (lf 693629116385280008) (lf 1138699)) (node (lf 58827831877675) (lf 810733699934355484) (lf 909834883848290372) (lf 58827831877675)) (node (lf 7449747535) (lf 1080989262411497530) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 1103490769484300296) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 125353654517818) (lf 7453160222693544607756) (lf 10134659219)) (node (lf 16174686381) (lf 9150638988642703196188) (lf 16174686381) (lf 16174686381)) (node (lf 16711868569) (lf 9150666030031676768320) (lf 16711868569) (lf 16711868569)) (node (lf 3211529) (lf 1103472078725873686) (lf 3211529) (lf 3211529))) (node (node (lf 10805780617) (lf 136348770959444) (lf 765693305882492948) (lf 10805780617)) (node (lf 8523358271) (lf 9150611975841031946284) (lf 8523358271) (lf 8523358271)) (node (lf 17248821409) (lf 1080987063388209228) (lf 17248821409) (lf 17248821409)) (node (lf 3506485) (lf 1130525563267301412) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3449251) (lf 138003608223824) (lf 1597575)) (node (lf 11208532131) (lf 9150449835259330035736) (lf 882793494874718240) (lf 11208532131)) (node (lf 40136939708425) (lf 963875879145439290) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648386740300103758) (lf 8634103170363527299168) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 81000834017453136398098442) (lf 94567060308012) (lf 7010528434717234380808) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 126454306652188) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 8043681241621995257920) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1130488178260787212) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029701) (lf 105558753935371) (lf 6494019602851450667020) (lf 29138736029701)) (node (lf 12148170915) (lf 94563100737580) (lf 12148170915) (lf 12148170915)) (node (lf 6107521051) (lf 1026930672914825288) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 137998776467478) (lf 3195157) (lf 3195157))) (node (node (lf 119857170497674) (lf 1117015860944044043) (lf 81370840432660) (lf 119857170497674)) (node (lf 1441187619047604256) (lf 981883680853540916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 136347898544204) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1103503965637296166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 702645114081869848) (lf 6493884492663606050824) (lf 2483200005)) (node (lf 12148056227) (lf 981868287690965016) (lf 7010555475006696325162) (lf 12148056227)) (node (lf 1663051) (lf 119852807847994) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 1080992568865325162) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 98961147199495) (lf 7453367386077380771848) (lf 1187975)) (node (lf 8707655931444491223180) (lf 900805693018800156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 1008911876090396736) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 134699570298892) (lf 2105533) (lf 2105533))) (node (node (lf 1677910035) (lf 1117002667811340360) (lf 6493929535256949604372) (lf 1677910035)) (node (lf 7986274327) (lf 900814491930394668) (lf 7986274327) (lf 7986274327)) (node (lf 696397) (lf 8855491107652069310536) (lf 696397) (lf 696397)) (node (lf 3326235) (lf 134700510019610) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638221) (lf 128651921178730) (lf 7010501420816051503126) (lf 103914654638221)) (node (lf 5570650179) (lf 8412616116499787612212) (lf 5570650179) (lf 5570650179)) (node (lf 135805726941383) (lf 126458870366292) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 138000118644778) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 1026904287253135384) (lf 6272568599774962565128) (lf 319495)) (node (lf 15503515811) (lf 1053968766843306008) (lf 882802290967740464) (lf 15503515811)) (node (lf 1053955576127045770) (lf 8456405050) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 974899) (lf 1103466580228128776) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 105562444922938) (lf 6124985642184786214924) (lf 5435957257)) (node (lf 35737416605713) (lf 126454306865180) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134423) (lf 981890280339488832) (lf 14430134423) (lf 14430134423)) (node (lf 3187075) (lf 1103478675661520916) (lf 3187075) (lf 3187075))) (node (node (lf 1261021641035644936) (lf 9329164364) (lf 7010483405318030360596) (lf 1261021641035644936)) (node (lf 32439015923739) (lf 1080958476085788716) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 1026938369496236108) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 1130525562998865952) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 6641602569237720039448) (lf 8191210135125922136086) (lf 1318945)) (node (lf 55531042086981) (lf 981883680853753908) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621361844068098120) (lf 128651317035092) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211615) (lf 1130534360165761072) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 1103503967784779846) (lf 286739)) (node (lf 123705863905425) (lf 83568521330712) (lf 7010555466210603302938) (lf 123705863905425)) (node (lf 127008023060679) (lf 8855464075059188760628) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 1035951074228043866) (lf 16175177957) (lf 16175177957))) (node (node (lf 614411) (lf 981870490002604060) (lf 720650712538939400) (lf 614411)) (node (lf 10994736881380117200906) (lf 8264952078723155656732) (lf 999907975236288582) (lf 10994736881380117200906)) (node (lf 6375989319) (lf 131956831289402) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 134699301863432) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 128651921014842) (lf 6125012663782550487052) (lf 10403111059)) (node (lf 12953460881) (lf 810742494819418156) (lf 12953460881) (lf 12953460881)) (node (lf 16711753881) (lf 963880277192048712) (lf 16711753881) (lf 16711753881)) (node (lf 3326217) (lf 1103475377260806166) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 126458199195659) (lf 7231979442191768993812) (lf 1269787)) (node (lf 69823216705567) (lf 1117019162968784940) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181459523) (lf 1053967664244621388) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 1103475378334548006) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3187075) (lf 138004682096720) (lf 1335443)) (node (lf 15235080355) (lf 900803496814116888) (lf 7010555471708161441828) (lf 15235080355)) (node (lf 57729796874309) (lf 126456722620474) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058063) (lf 1080987064327864416) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 94567328809004) (lf 8191120055436793167880) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 85770363158556) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 105558754033728) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307161192) (lf 1103473177566429196) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 83418980732527781374738436) (lf 126456723234880) (lf 7010555458514021908492) (lf 83418980732527781374738436)) (node (lf 169328347856932) (lf 1053936877918699564) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 1117002666804412488) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 1130493676758532122) (lf 3211543) (lf 3211543))) (node (node (lf 2214830107) (lf 1080989262411497483) (lf 6272586621870053474326) (lf 2214830107)) (node (lf 12953575585) (lf 1116991671687921716) (lf 12953575585) (lf 12953575585)) (node (lf 1603338648727339044) (lf 1053959967663112276) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 1103512761730449446) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 83572212318232) (lf 7453115184498247565320) (lf 10000343173)) (node (lf 11611185285) (lf 1053925882802634776) (lf 7305766430581369323562) (lf 11611185285)) (node (lf 58829174300739) (lf 128649974612026) (lf 58829174300739) (lf 58829174300739)) (node (lf 1657386792662138928) (lf 131956831404144) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695883) (lf 98965106884660) (lf 891787498379329544) (lf 1695883)) (node (lf 11879702699) (lf 981870486714155036) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1080969471202066496) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936815292) (lf 137998105378828) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84023517438318590189256710) (lf 9328820300) (lf 675621314945531924) (lf 84023517438318590189256710)) (node (lf 1396180759026647062) (lf 1008900880974053420) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1826911) (lf 1080973870188331080) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 1130493677161185312) (lf 3277089) (lf 3277089))) (node (node (lf 846763051944411276) (lf 131949851967495) (lf 747680008495218710) (lf 846763051944411276)) (node (lf 15235326147) (lf 900818889976905780) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 123153758814292) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277139) (lf 1103489672657010736) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1368199) (lf 1116976278524854283) (lf 7453160220494521352200) (lf 1368199)) (node (lf 1368229) (lf 8855491081263790243864) (lf 8781532989073698357310) (lf 1368229)) (node (lf 44535388921925) (lf 1008926169741606970) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 1103472077786349576) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 5100748811) (lf 7231790286609372577804) (lf 9731940489)) (node (lf 1369129474381414416) (lf 85770363371548) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16577650887) (lf 1035953271506501696) (lf 16577650887) (lf 16577650887)) (node (lf 3252619) (lf 1130512368053829652) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 119856096297044) (lf 720657311219318804) (lf 84122774184073)) (node (lf 1414162721943142426) (lf 8634040091381441675308) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 1117010363385823308) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 1103473179177041956) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777241) (lf 774702704428941336) (lf 882787995705966614) (lf 53328528777241)) (node (lf 125907571876035) (lf 1053941275965423668) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830516477995) (lf 8412697199984778100822) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 138001460625470) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1103512763877933126) (lf 1106053)) (node (lf 1008911880453030032) (lf 1080947480969297944) (lf 882790196339834906) (lf 1008911880453030032)) (node (lf 7896134315035445444742) (lf 126455917822004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1053968771272491098) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 6493992579054663139336) (lf 1663115)) (node (lf 129204361715875) (lf 9150395794262824747036) (lf 111057654382666) (lf 129204361715875)) (node (lf 14966972619) (lf 1117021358502264890) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 134699302060040) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 131950724382778) (lf 7305604284502109274124) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 810742496564248620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136353804779672) (lf 126457259589704) (lf 136353804779672) (lf 136353804779672)) (node (lf 3293453) (lf 1130507970141470742) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 126458468032602) (lf 855765300040679444) (lf 85232590831888008332066826)) (node (lf 12886466734) (lf 1053936879261270060) (lf 12886466734) (lf 12886466734)) (node (lf 15369789635) (lf 128658296356940) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 1103486373450989606) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1130534363252768862) (lf 1089541)) (node (lf 1351717) (lf 1008889885857775640) (lf 7305766427282834440228) (lf 1351717)) (node (lf 12101532530700077023300) (lf 105561572507706) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1080995317913796814) (lf 1117019166726881380) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 774704907479523466) (lf 126455381057580) (lf 7231979435594699227144) (lf 774704907479523466)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 1026926274868248640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2105593) (lf 1103478675124649996) (lf 2105593) (lf 2105593))) (node (node (lf 99516339658901) (lf 105562445430848) (lf 7453340366678639755276) (lf 99516339658901)) (node (lf 12148170917) (lf 8412580083304722071596) (lf 12148170917) (lf 12148170917)) (node (lf 1126020317460381850) (lf 1035953272043372616) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408153) (lf 1103478676064174106) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 131956831289355) (lf 6493974572352735019030) (lf 18143888187405)) (node (lf 12953460897) (lf 864790090139303988) (lf 12953460897) (lf 12953460897)) (node (lf 1099008066820260036) (lf 1008926169741606996) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 1130507971483648042) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 83571944030232) (lf 7010429355525432049672) (lf 11074117765)) (node (lf 15369281669) (lf 8855401009271242670104) (lf 882798990822244394) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 117653516222522) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753663541484) (lf 1117021358905032810) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 927837190414745734) (lf 1026919677798285319) (lf 909801898499457032) (lf 927837190414745734)) (node (lf 11745452199) (lf 1053928081825824796) (lf 11745452199) (lf 11745452199)) (node (lf 5704818709) (lf 9150548936441364922432) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884563509310) (lf 1103469879568367636) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117657945956486) (lf 123154631229516) (lf 6272586620770541846548) (lf 117657945956486)) (node (lf 1482905) (lf 1116987273641558060) (lf 1482905) (lf 1482905)) (node (lf 69825498701911) (lf 123151745450060) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260709) (lf 1103478676466827296) (lf 3260709) (lf 3260709))) (node (node (lf 4228128799) (lf 7084252369413516525592) (lf 765694405394120726) (lf 4228128799)) (node (lf 14161633475) (lf 1008905279020564532) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 1117018059967332436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490133) (lf 1130514568956166192) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 810733703893778460) (lf 6125012661583527231496) (lf 9739988966106397196292)) (node (lf 1368201) (lf 1080947481909264408) (lf 909831585313407038) (lf 1368201)) (node (lf 5167996941) (lf 1080983764853276730) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 1103475376321282056) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 117657073008698) (lf 8191020978444014092300) (lf 11879456905)) (node (lf 11216124835161333661712) (lf 8412724189696705167388) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976533143) (lf 1026926276613275712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 134700107366420) (lf 3326211) (lf 3326211))) (node (node (lf 10805780631) (lf 125351037140999) (lf 738671708118220820) (lf 10805780631)) (node (lf 12685058205) (lf 1035947772606103596) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340878) (lf 126458467663948) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244337) (lf 1103478676735262756) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 774702707247513624) (lf 1071939182068891670) (lf 53330676293657)) (node (lf 1026930679425286276) (lf 8412679166894570913844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 1035953272982896726) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 1103512763341062206) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 134703328395332) (lf 90117)) (node (lf 88521223381137) (lf 1035926880542687256) (lf 7305631313796454940698) (lf 88521223381137)) (node (lf 98530627489893313900199942) (lf 8855419039062914973748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498250) (lf 126458199523414) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 13490069641) (lf 85767007469579) (lf 7453178234893030866952) (lf 13490069641)) (node (lf 96768164659336) (lf 8855211860285916020764) (lf 891820483728162884) (lf 96768164659336)) (node (lf 5436465227) (lf 123153758814266) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1130507969201946632) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 123154631229498) (lf 6272568601973985820684) (lf 1812111379)) (node (lf 132504104607919) (lf 1117019161895043100) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950551) (lf 8855491103254022799424) (lf 16711950551) (lf 16711950551)) (node (lf 3547567) (lf 1130488178931875862) (lf 3547567) (lf 3547567))) (node (node (lf 10268876937) (lf 131948912214027) (lf 6494019607249497178132) (lf 10268876937)) (node (lf 35738356244511) (lf 1035953270164324396) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 1026943867054456908) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 1130514568150859812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3375481) (lf 134703731245130) (lf 1138823)) (node (lf 2886000675) (lf 864774696976515096) (lf 7305766425083811184672) (lf 2886000675)) (node (lf 1646665) (lf 900825483422728250) (lf 1646665) (lf 1646665)) (node (lf 1648379043718709326) (lf 1080983765792981082) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 80999653353768227677749252) (lf 864785695783780396) (lf 7010510420318724866056) (lf 80999653353768227677749252)) (node (lf 1053937981793255562) (lf 981870486714007580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 900825483691229248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1040503) (lf 1130484879725854732) (lf 1040503) (lf 1040503))) (node (node (lf 46732801122323) (lf 105562445021248) (lf 7010501415318493364236) (lf 46732801122323)) (node (lf 483379) (lf 9150395803058917769260) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 963880277192114248) (lf 6376087579) (lf 6376087579)) (node (lf 3260687) (lf 137998776270870) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 1026943867054456839) (lf 891794097059708948) (lf 981870491076804746)) (node (lf 1441187619047604256) (lf 900818886352912436) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 1117021358502264908) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 1130514568285077542) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 5682227753418909384712) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1116976278525280280) (lf 882795692287361060) (lf 10773348923200854310916)) (node (lf 13490512009) (lf 1117002666804314170) (lf 13490512009) (lf 13490512009)) (node (lf 1076488969238724782) (lf 9150666049822886068324) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647199) (lf 98965375107124) (lf 855758702970912776) (lf 647199)) (node (lf 130303739076749) (lf 9150449837458353291292) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 105561572606016) (lf 5839151171) (lf 5839151171)) (node (lf 2056381) (lf 1103490769752735756) (lf 2056381) (lf 2056381))) (node (node (lf 810731505810817156) (lf 109960491597896) (lf 6051207677487115059220) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 900814488574951468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794709) (lf 1080990367828803656) (lf 794709) (lf 794709)) (node (lf 3195163) (lf 1130514567479771162) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638235) (lf 1080992560946429959) (lf 6125057705276382412822) (lf 103914654638235)) (node (lf 5033730115) (lf 900818886621462580) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 1117012562409111636) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 138000118448170) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 83568521052171) (lf 5682272789415183171592) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 8855464059666025971736) (lf 855780693203468336) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 128649974677562) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663525040) (lf 1130484879457419272) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5682263784414951669772) (lf 5435957261)) (node (lf 16040583343) (lf 981870486714220572) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 8634058116775067467840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 1130494775867523092) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768329) (lf 136348502523980) (lf 6125039689778361270292) (lf 18143619768329)) (node (lf 136352328220824) (lf 1026915279752036396) (lf 136352328220824) (lf 136352328220824)) (node (lf 69825364418639) (lf 136347495596108) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 1130514567882424352) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 1035913686402957336) (lf 7305766419586253045782) (lf 4228112407)) (node (lf 46734412161093) (lf 1116991671688069172) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 15436070996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490135) (lf 134701986414640) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286727) (lf 3244399) (lf 1130514570432561222) (lf 286727)) (node (lf 123705863938193) (lf 864774695634288664) (lf 6494019610548032061466) (lf 123705863938193)) (node (lf 12027664488512300269574) (lf 1035951071677906996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177963) (lf 1080981566769725526) (lf 16175177963) (lf 16175177963))) (node (node (lf 106507) (lf 85771235786780) (lf 6493974564656153624584) (lf 106507)) (node (lf 58827831861283) (lf 810733700471226396) (lf 999906875724660804) (lf 58827831861283)) (node (lf 5302214727) (lf 1117018059967332410) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 1130512367248523272) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 15436144698) (lf 675616915288408076) (lf 10403094675)) (node (lf 106114751766673) (lf 1053928083168247836) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950537) (lf 1080969472141819968) (lf 16711950537) (lf 16711950537)) (node (lf 3227913) (lf 1130493676490096662) (lf 3227913) (lf 3227913))) (node (node (lf 10805780617) (lf 9060728916) (lf 7010555462912068419604) (lf 10805780617)) (node (lf 69823350956063) (lf 1026915281496997932) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668512) (lf 1117015860944044108) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522869) (lf 134701181108260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3473785) (lf 16442523728) (lf 1204363)) (node (lf 11476967587) (lf 864774699795087384) (lf 7010528450110397169700) (lf 11476967587)) (node (lf 57729796874311) (lf 981890277923356730) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090855) (lf 1080990369439416416) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 86321394720901) (lf 94563100622859) (lf 7231889363602151653384) (lf 86321394720901)) (node (lf 24741897609229) (lf 1053928081825677340) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 8265042170506912530496) (lf 62127843418185) (lf 62127843418185)) (node (lf 136356019618006) (lf 1130491476795719692) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 46732801155093) (lf 105562445086784) (lf 7010528436916257636364) (lf 46732801155093)) (node (lf 12148170899) (lf 94563637608492) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 126457259655240) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 1103512760656707606) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1071938082557263892) (lf 1286173)) (node (lf 175926222913568) (lf 1026919677798334516) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139264549) (lf 981902372551442516) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178821) (lf 1130525563401519142) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 774702708119928856) (lf 7010393326728413020168) (lf 4630683653)) (node (lf 15369281699) (lf 1008889885857841176) (lf 7305703380186586021930) (lf 15369281699)) (node (lf 50033081294923) (lf 123151745384506) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856716849) (lf 1117021365884354666) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 98961147199499) (lf 882780299124572168) (lf 1433745)) (node (lf 8707709976289488486540) (lf 8265042150715703230492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1026926274868314176) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 137998105182220) (lf 2007277) (lf 2007277))) (node (node (lf 2080579607) (lf 109960223506504) (lf 7010438369321756573716) (lf 2080579607)) (node (lf 1396149972701069334) (lf 94563637755948) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 696349) (lf 9150639012831959007304) (lf 696349) (lf 696349)) (node (lf 3178785) (lf 137999044902938) (lf 3178785) (lf 3178785))) (node (node (lf 720662262378037388) (lf 128651317035019) (lf 738672807629848598) (lf 720662262378037388)) (node (lf 13356277955) (lf 1035937877538177076) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 1053965465221333076) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 1130534359763107882) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 1053925885017407512) (lf 6493929528659879837704) (lf 581639)) (node (lf 15503581351) (lf 1080990364607578136) (lf 7305793463174249873470) (lf 15503581351)) (node (lf 1053962173398212746) (lf 981902372551442490) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 811091) (lf 1130488177992351752) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 109955995090951) (lf 6272559594774731063308) (lf 3288604689)) (node (lf 62126769446957) (lf 1053928081825890332) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038151) (lf 8412724209487914467392) (lf 14967038151) (lf 14967038151)) (node (lf 3195139) (lf 1103486372243030036) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685128) (lf 117653516222471) (lf 7305631310497920057364) (lf 1261025489527685128)) (node (lf 1414164371814629418) (lf 1116987273641623596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 126458199195724) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 134700912672800) (lf 3195179) (lf 3195179))) (node (node (lf 35736342749209) (lf 774702702684110872) (lf 855766399552307222) (lf 35736342749209)) (node (lf 55531042021381) (lf 1008905279020630068) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 1117024657037197396) (lf 1925227) (lf 1925227)) (node (lf 3277151) (lf 1130511271360757822) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 1130525565549002822) (lf 548883)) (node (lf 864779649611399312) (lf 981868287690752024) (lf 855768596964950042) (lf 864779649611399312)) (node (lf 127007486173379) (lf 1026919679543509044) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177901) (lf 8634085152666482901082) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155211) (lf 1008892087766876188) (lf 8191075019440519381000) (lf 1155211)) (node (lf 96218878664867) (lf 8412526031313100505116) (lf 108858631127110) (lf 96218878664867)) (node (lf 7449731143) (lf 136354877866042) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 137997836746760) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 128649974464523) (lf 6272586616372495335436) (lf 12013723795)) (node (lf 16174817457) (lf 7084360466799689891884) (lf 16174817457) (lf 16174817457)) (node (lf 136354475983048) (lf 981894675969966152) (lf 136354475983048) (lf 136354475983048)) (node (lf 3178765) (lf 1130496975025029142) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 117656804900950) (lf 7305766418486741418004) (lf 50031738724379)) (node (lf 8523341855) (lf 126455380951084) (lf 8523341855) (lf 8523341855)) (node (lf 7181459491) (lf 1080989262411497548) (lf 7181459491) (lf 7181459491)) (node (lf 3522871) (lf 1130496976098770982) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3219847) (lf 134705073422430) (lf 1597587)) (node (lf 12013887651) (lf 83568521478168) (lf 7305703376888051138596) (lf 12013887651)) (node (lf 44535120437257) (lf 1053947873035026490) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 1117015861346893920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6346382602072256233604) (lf 963864887586111532) (lf 7010555456314998652936) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 864776895462899740) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 963875879145537600) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 1130494775330652172) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321931657363) (lf 1053947875249963072) (lf 7305703363693911605260) (lf 86321931657363)) (node (lf 169328347856916) (lf 94566456180780) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126021967331868874) (lf 109959619182664) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 1103473178505953306) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 7010456384819777716246) (lf 15944730714125)) (node (lf 106115691323553) (lf 98964502691892) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 1080981565829988436) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1130534359494672422) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 900803497418096664) (lf 630578719991365640) (lf 11074084997)) (node (lf 15369347237) (lf 1080947480969510936) (lf 7453340383171314171946) (lf 15369347237)) (node (lf 58829979639883) (lf 131948912148538) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792661942320) (lf 136354877915256) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433735) (lf 98961684070411) (lf 891787499989942280) (lf 1433735)) (node (lf 11879702695) (lf 1008892084881031196) (lf 11879702695) (lf 11879702695)) (node (lf 981902380672499858) (lf 1116998268757901376) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 69826438225983) (lf 1130534357749841932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118207768879251) (lf 117657073008716) (lf 5903651739295679725588) (lf 118207768879251)) (node (lf 1396180759831953430) (lf 1026915279751970860) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 53332690034775) (lf 1117002667207360584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 1103473178908606496) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413179532) (lf 136348771008632) (lf 6494019608349008805910) (lf 846764701413179532)) (node (lf 13624729795) (lf 98961684267060) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 126459138834516) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342675) (lf 1103490772168654896) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1630343) (lf 1116976279800709144) (lf 675614716265152520) (lf 1630343)) (node (lf 11208532105) (lf 9150638986443679940632) (lf 891817185193279550) (lf 11208532105)) (node (lf 5436448843) (lf 1026940568519524410) (lf 5436448843) (lf 5436448843)) (node (lf 2023669) (lf 1130493675550572552) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 9328754746) (lf 7305577262904345001996) (lf 10805715085)) (node (lf 1369155862660481040) (lf 8265123215508996046876) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430036119) (lf 8634103152771341254720) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 1130514567077117972) (lf 3260675) (lf 3260675))) (node (node (lf 10268893333) (lf 123154362794068) (lf 6272631656766815633428) (lf 10268893333)) (node (lf 12953559213) (lf 963864886713696300) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099727) (lf 117656200593484) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391789) (lf 1130494776941264932) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 8633850929201975492632) (lf 882787997316579350) (lf 53330676293661)) (node (lf 125907571875973) (lf 1080962874132299828) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 8855419057754612645974) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391845) (lf 1130525565012131902) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1130534361642156102) (lf 1138821)) (node (lf 1335331) (lf 1116976278525132824) (lf 84669375315994) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1053941277307781172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574827) (lf 1080990369036763226) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 7010501413119470108680) (lf 1155085)) (node (lf 783720904639398026) (lf 810733703289798684) (lf 122052770775120) (lf 783720904639398026)) (node (lf 16040714443) (lf 128651317035066) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 137997836943368) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 136348770959418) (lf 6272613637970259607564) (lf 7748434236364146507923)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 1117015867253129368) (lf 1053952271081635912) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3326221) (lf 1103490770423824406) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 1053962166686400519) (lf 7453367392674450538516) (lf 85232590957989897477251082)) (node (lf 12886466734) (lf 9150666019036560490540) (lf 12886466734) (lf 12886466734)) (node (lf 15369789603) (lf 131956831289420) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 1130507971215212582) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3408255) (lf 134706147213416) (lf 872488965)) (node (lf 55528894275619) (lf 1026904284635693080) (lf 7453340379872779288612) (lf 55528894275619)) (node (lf 12101532530700077023240) (lf 109956263641146) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1080995317913796782) (lf 126459139047524) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 1053936880133685292) (lf 7305766411889671651336) (lf 774704907278172292)) (node (lf 130303739125901) (lf 8412580074508629049372) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298487312) (lf 126456722718784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056427) (lf 1130500272888872972) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 109956263641095) (lf 855760900383555596) (lf 99516339626117)) (node (lf 12148170901) (lf 8633941012189639344172) (lf 12148170901) (lf 12148170901)) (node (lf 794715) (lf 8634103157169387765832) (lf 794715) (lf 794715)) (node (lf 3424537) (lf 1130500273828397082) (lf 3424537) (lf 3424537))) (node (node (lf 2214830101) (lf 131956831510640) (lf 7010483406417541988374) (lf 2214830101)) (node (lf 141300197630113) (lf 8043645206227906461748) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260004) (lf 1026940568519524436) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457353) (lf 1130511270018580522) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 83567984181259) (lf 7305577260705321746440) (lf 13221601413)) (node (lf 99517413499013) (lf 9150548914451132366872) (lf 7305766433879904206896) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 119852807913530) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1153054011731837104) (lf 1117024657439916144) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187857) (lf 1026919677798285323) (lf 999873890375827464) (lf 1187857)) (node (lf 12819226795) (lf 1080949679992700956) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 963875881829974080) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018097) (lf 1130491477332590612) (lf 17249018097) (lf 17249018097))) (node (node (lf 117657878806662) (lf 15435661323) (lf 6493947549655459119124) (lf 117657878806662)) (node (lf 2039989) (lf 94566456328236) (lf 2039989) (lf 2039989)) (node (lf 53332690001951) (lf 125351037141068) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309861) (lf 1130500274231050272) (lf 3309861) (lf 3309861))) (node (node (lf 6375612447) (lf 702645109854011416) (lf 8191120063133374562326) (lf 6375612447)) (node (lf 15235375299) (lf 1026919677798481972) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 125352782102612) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 134701986218032) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 810733704162213916) (lf 6272586614173472079880) (lf 79791760533807327459983364)) (node (lf 1450149) (lf 1116976278928293912) (lf 104460584615998) (lf 1450149)) (node (lf 5436448837) (lf 119855223881786) (lf 5436448837) (lf 5436448837)) (node (lf 2007219) (lf 1130496974085505032) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 119855827861562) (lf 666609717644263436) (lf 11879587985)) (node (lf 11879702701) (lf 9150593952646429409308) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 1053968769527660608) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 137998642249748) (lf 3350935) (lf 3350935))) (node (node (lf 10268893321) (lf 125351037141003) (lf 738671709728833556) (lf 10268893321)) (node (lf 12684992669) (lf 8855419034664868462636) (lf 12684992669) (lf 12684992669)) (node (lf 122610177982670) (lf 1053962166686400588) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260721) (lf 1130500274499485732) (lf 3260721) (lf 3260721))) (node (node (lf 87045020344130017658339344) (lf 810731500911099928) (lf 6051252716781923729434) (lf 87045020344130017658339344)) (node (lf 1026930679425286276) (lf 8855401024664405458996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962059) (lf 8855464093750886432854) (lf 131407411962059) (lf 131407411962059)) (node (lf 3178857) (lf 1130534361105285182) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 138001863278660) (lf 155653)) (node (lf 106113677893785) (lf 8855247886883911794712) (lf 6272631660065350516762) (lf 106113677893785)) (node (lf 12027628456416746422278) (lf 9150566944242804670516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9224444023324234498218) (lf 9150639020528540401750) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 13490135177) (lf 85771235721244) (lf 693629114774667272) (lf 13490135177)) (node (lf 1400875) (lf 9150359765465805717532) (lf 891820485338775620) (lf 1400875)) (node (lf 5436465223) (lf 126459138834490) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 1103489669972656136) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 125351036928007) (lf 6493929530858903093260) (lf 5570207763)) (node (lf 12953460909) (lf 126454307209244) (lf 12953460909) (lf 12953460909)) (node (lf 15101255833) (lf 9150639008433912496192) (lf 15101255833) (lf 15101255833)) (node (lf 3383707) (lf 1103469879702585366) (lf 3383707) (lf 3383707))) (node (node (lf 10268876937) (lf 136348502523988) (lf 7010528441314304147476) (lf 10268876937)) (node (lf 69823350956091) (lf 8634103141776224976940) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821471) (lf 126458870366284) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 134701180911652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3408249) (lf 138002266128458) (lf 1204359)) (node (lf 3422871587) (lf 8412580072309605793816) (lf 855771895499833376) (lf 3422871587)) (node (lf 44535120453701) (lf 105558217064506) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584177088541573198) (lf 1117012562812010586) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 81000833945388945089052676) (lf 900814488306286599) (lf 7305658325498614562824) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1008892084880883740) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 900825484228100160) (lf 44535523156041) (lf 44535523156041)) (node (lf 974935) (lf 1103464381473275916) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 105558753935367) (lf 7305649320498383061004) (lf 29139004497941)) (node (lf 417827) (lf 864785690750566444) (lf 417827) (lf 417827)) (node (lf 6107586635) (lf 981894675970031688) (lf 6107586635) (lf 6107586635)) (node (lf 3293455) (lf 1130525562327777302) (lf 3293455) (lf 3293455))) (node (node (lf 119857237680266) (lf 1026943867054456843) (lf 909808493958610964) (lf 119857237680266)) (node (lf 175926223028272) (lf 98961147248692) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 1117024657037197388) (lf 15772442787) (lf 15772442787)) (node (lf 3440961) (lf 134701315129382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 136348770959367) (lf 6051162634893771505672) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 83571340050456) (lf 7231979452087373643814) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 109959619084346) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 1080989263351119972) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067841011718) (lf 900818886352863239) (lf 8781505937789120135176) (lf 9961593097067841011718)) (node (lf 6936768500368374268044) (lf 864776898818342940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 963875879145603136) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 1130512367516958732) (lf 2105589) (lf 2105589))) (node (node (lf 810733704834072708) (lf 1008916276754251848) (lf 6124994653782087483412) (lf 810733704834072708)) (node (lf 3422871575) (lf 900814489111822380) (lf 3422871575) (lf 3422871575)) (node (lf 794701) (lf 1117019164847833160) (lf 794701) (lf 794701)) (node (lf 3277083) (lf 137999044706330) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 1080992560946429963) (lf 6272631657866327261206) (lf 86322065875085)) (node (lf 5570601027) (lf 900818887158333492) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526567) (lf 119855223881812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 1130525563669954602) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 83572212531224) (lf 5903633718300100444168) (lf 73735)) (node (lf 1368103) (lf 9150611964845915668504) (lf 8781505959779352690736) (lf 1368103)) (node (lf 129207314768067) (lf 131948912214074) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 1103464381204840456) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1116991672963498036) (lf 5903624713299868942348) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1008892084881096732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419007622332438) (lf 8855419045659984740416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1157561459784024256) (lf 1103475377126588436) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143619751945) (lf 136347495530507) (lf 6272613642368306118676) (lf 18143619751945)) (node (lf 34638576115755) (lf 126455380607020) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364418591) (lf 8456405068) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 134700912476192) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 9150287705672744402968) (lf 7453340372176197894166) (lf 6375596055)) (node (lf 55530505183301) (lf 98964502839348) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621357445551784008) (lf 1080992560946430036) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3178845) (lf 138000521297968) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 134703462613062) (lf 286731)) (node (lf 123708011454621) (lf 900803493190123544) (lf 7010528444612839030810) (lf 123708011454621)) (node (lf 127007083520195) (lf 8855446060660679245876) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726117) (lf 1117010363788755030) (lf 15906726117) (lf 15906726117))) (node (node (lf 221195) (lf 963856091224653852) (lf 7010483398720960593928) (lf 221195)) (node (lf 10994520700901422022666) (lf 7896017197248293535772) (lf 107759119499332) (lf 10994520700901422022666)) (node (lf 6375989323) (lf 125352782102586) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 1103492968507588616) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 15436177466) (lf 5903651734897633214476) (lf 12013707411)) (node (lf 132504104607917) (lf 9150666010240467468316) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 1116998269160849472) (lf 15101141145) (lf 15101141145)) (node (lf 3260681) (lf 1103473178237517846) (lf 3260681) (lf 3260681))) (node (node (lf 1319065) (lf 126458199195655) (lf 792714903646765076) (lf 1319065)) (node (lf 4228341791) (lf 1053968768185483308) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 123153758814284) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 137999715991588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3506553) (lf 16845176912) (lf 1335435)) (node (lf 11476983971) (lf 900803493458673688) (lf 7305676355290286866468) (lf 11476983971)) (node (lf 44535120453641) (lf 1008911876090232890) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090831) (lf 1117019166458445920) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95117487743109) (lf 94567328743468) (lf 7305676339897124077576) (lf 95117487743109)) (node (lf 26941055082509) (lf 1080949679992553500) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1035937878343483456) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 1103472078054785036) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 963875882433953856) (lf 7305676342096147333132) (lf 46732801187861)) (node (lf 98968060313746) (lf 981879282807029804) (lf 98968060313746) (lf 98968060313746)) (node (lf 122610245066955) (lf 1053952271081701448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 1130534358420930582) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236565) (lf 126459138834439) (lf 1071938082557460500) (lf 18143888236565)) (node (lf 106115691421857) (lf 1053941275965210676) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139018789) (lf 1026938369496236116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 134701315325990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 810731504870522904) (lf 7231754255613330292744) (lf 4630814725)) (node (lf 125905692565667) (lf 1026904284635758616) (lf 792726999885283370) (lf 125905692565667)) (node (lf 58829040083011) (lf 125351037075514) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454063665) (lf 128658296520810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 98965375254580) (lf 8191237149027105013768) (lf 1695889)) (node (lf 8707709974640019669132) (lf 1035937875927564316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 126456722784320) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 1130525561656688652) (lf 2007229) (lf 2007229))) (node (node (lf 5838675991) (lf 9060384844) (lf 7231799298206673846292) (lf 5838675991)) (node (lf 1396180759832051750) (lf 963864884029259820) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 630813) (lf 1053952272424058952) (lf 630813) (lf 630813)) (node (lf 3211553) (lf 1130534358689366042) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413228692) (lf 128652189614186) (lf 7305658333195195957270) (lf 846764701413228692)) (node (lf 13624713411) (lf 8855337974269622157364) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1080987063388209236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293521) (lf 1103486374122078256) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122439) (lf 1116976278524854279) (lf 7010438362724686807048) (lf 1122439)) (node (lf 1035923583015338118) (lf 1117019161626607640) (lf 882809985938522174) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 1080981565829988410) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 811059) (lf 1103469878763061256) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 109960223064122) (lf 6493920523659648335884) (lf 5436088337)) (node (lf 62125695672337) (lf 1080949679992766492) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577716439) (lf 9150593972437638709312) (lf 16577716439) (lf 16577716439)) (node (lf 3219847) (lf 1130507970007253012) (lf 3219847) (lf 3219847))) (node (node (lf 1261025489527668744) (lf 117653516222475) (lf 7453205263087864905748) (lf 1261025489527668744)) (node (lf 1414164371814629402) (lf 94566456393772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 1053959967663112268) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 137999447556128) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293663) (lf 7084324427007554584600) (lf 8781505945485701529622) (lf 53330676293663)) (node (lf 97926090784102505085681668) (lf 1026919677798547508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801067) (lf 131949851967572) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 134703462809670) (lf 548899)) (node (lf 1008894837687255184) (lf 1026904284635545624) (lf 8191210137324945391642) (lf 1008894837687255184)) (node (lf 127008023044291) (lf 1080990366486626356) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 1008926171754922074) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 1026906486276390940) (lf 720650714149552136) (lf 1269899)) (node (lf 129204361732267) (lf 1035926880811122716) (lf 1071965570347958342) (lf 129204361732267)) (node (lf 7449862223) (lf 15436070970) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 1103503963624030216) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 128652189450298) (lf 6493947545257412608012) (lf 14161207443)) (node (lf 16174686353) (lf 7379508371979579588652) (lf 16174686353) (lf 16174686353)) (node (lf 123159665246360) (lf 1008916274136842312) (lf 123159665246360) (lf 123159665246360)) (node (lf 3195149) (lf 1103478675795738646) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1008926172627337306) (lf 7453340371076686266388) (lf 50031738740763)) (node (lf 12886466734) (lf 8855491092258906521644) (lf 12886466734) (lf 12886466734)) (node (lf 15504023779) (lf 1117018059967332428) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 1103478676869480486) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3416479) (lf 138003608305758) (lf 1597603)) (node (lf 15235113123) (lf 963853888912982040) (lf 792723701350400036) (lf 15235113123)) (node (lf 57729259970569) (lf 1080969471201902650) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 1053968771943579748) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 702640716170477700) (lf 981879282806915079) (lf 7305703361494888349704) (lf 702640716170477700)) (node (lf 97318390292621) (lf 864776895999770652) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843385361) (lf 981890277923455040) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924200) (lf 1103475376589717516) (lf 25233924200) (lf 25233924200))) (node (node (lf 99516339626131) (lf 1116998270033264704) (lf 792710507210866700) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 864785691555921964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868826) (lf 963880279876485192) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 1130494776270176282) (lf 3277079) (lf 3277079))) (node (node (lf 1946378261) (lf 128658296627306) (lf 8191048005539336503318) (lf 1946378261)) (node (lf 141300197744801) (lf 7379562419573154644020) (lf 141300197744801) (lf 141300197744801)) (node (lf 1603338648727093284) (lf 1117010363385823316) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 1103478677137915946) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 900803497686532120) (lf 8190984947447971807240) (lf 13221568645)) (node (lf 12148056197) (lf 1116976278525345816) (lf 855777394668585002) (lf 12148056197)) (node (lf 58829979607107) (lf 136347495530554) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792259289136) (lf 9150666053121420951658) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1695879) (lf 98965375320116) (lf 909801896888844296) (lf 1695879)) (node (lf 12819243183) (lf 1026906483658948636) (lf 12819243183) (lf 12819243183)) (node (lf 5704933445) (lf 105561572671552) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884563640414) (lf 1103464382010146836) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 83573018345606) (lf 119856096297036) (lf 6051225691885624573972) (lf 83573018345606)) (node (lf 1581237) (lf 126455380541484) (lf 1581237) (lf 1581237)) (node (lf 53332690034767) (lf 117653516222540) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 1130494776672829472) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 6346382606463792283672) (lf 7010528442413815775254) (lf 2214846491)) (node (lf 14161600707) (lf 963869282075770932) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 1053967664244621396) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391829) (lf 1130512369932877872) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 83571944439832) (lf 8191029983444245594120) (lf 1122313)) (node (lf 1450151) (lf 1053925884144992280) (lf 891817186803892286) (lf 1450151)) (node (lf 44535388921869) (lf 126458467663930) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 1103473177297993736) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 5637619723) (lf 7453151215494289850380) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 9150566931048665137180) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976631495) (lf 8855464081656258527296) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 134700107169812) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929289) (lf 123151745449995) (lf 6493992585651732906004) (lf 88520954929289)) (node (lf 12953559197) (lf 8265123224305089069100) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373654) (lf 1008926169741606988) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178801) (lf 1103475378200330276) (lf 3178801) (lf 3178801))) (node (node (lf 35736342700049) (lf 8855211858086892765208) (lf 909809593470238742) (lf 35736342700049)) (node (lf 125357748953282) (lf 1116991671688134708) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630363545429098538) (lf 981902374967394390) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424613) (lf 134702925938750) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 134703731048522) (lf 1204357)) (node (lf 2617548835) (lf 83571339903000) (lf 7010501426313609642016) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929871) (lf 126458467958874) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 42333143965709) (lf 85771236130844) (lf 7305649318299359805448) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 864776894657544220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 1117024657037197370) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 1103512759717183496) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 9060728890) (lf 7010483400919983849484) (lf 1220629)) (node (lf 434227) (lf 8043591158634331406380) (lf 434227) (lf 434227)) (node (lf 136354475868312) (lf 1080973869248512072) (lf 136354475868312) (lf 136354475868312)) (node (lf 3162383) (lf 1130512368188047382) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1080983766665396314) (lf 882786896194338836) (lf 85232590957989897410068490)) (node (lf 1564846) (lf 1080958477025542188) (lf 1564846) (lf 1564846)) (node (lf 15772475619) (lf 136354877866060) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 1103489671985922086) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 138004682096744) (lf 1409359877)) (node (lf 55528894341157) (lf 126454038364184) (lf 855774094523088932) (lf 55528894341157)) (node (lf 12101532530700077006856) (lf 109956800512058) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8855513644349823500462) (lf 8855491123045232099428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 139271) (lf 1116987274648551468) (lf 7453340364479616499720) (lf 139271)) (node (lf 97318390243469) (lf 1035933477880987676) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 1053947873035124800) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056411) (lf 1103486371706159116) (lf 2056411) (lf 2056411))) (node (node (lf 6641530511650192507012) (lf 109960223096904) (lf 855760901994168332) (lf 6641530511650192507012)) (node (lf 12685058213) (lf 8855301941074556616748) (lf 12685058213) (lf 12685058213)) (node (lf 745557) (lf 9150611991234194735176) (lf 745557) (lf 745557)) (node (lf 3490073) (lf 1130507970409906202) (lf 3490073) (lf 3490073))) (node (node (lf 1946329101) (lf 136354878021752) (lf 7305631311597431685142) (lf 1946329101)) (node (lf 9445602264933595480224) (lf 8412580087702768582708) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099004218327990436) (lf 126458467663956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490121) (lf 1130512369530224682) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 83572212465688) (lf 666607517010395144) (lf 11074183301)) (node (lf 125906229502117) (lf 9150566928849641881624) (lf 7453340386469849055280) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 123151745450042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 1103458883646619656) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1140957193) (lf 1026919680415924276) (lf 74773770665992) (lf 1140957193)) (node (lf 16040452267) (lf 1116978477548535836) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 8265123235300205346880) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 1103472078591655956) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 128652189450316) (lf 7010456383720266088468) (lf 1253401)) (node (lf 1581209) (lf 963864884029325356) (lf 1581209) (lf 1581209)) (node (lf 69825498701855) (lf 15435726924) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 1103486373048336416) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 702645110390882328) (lf 7010555464011580047382) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 126455917412404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 128658296356948) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359063) (lf 138000521101360) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 85771235573788) (lf 7010456377123196321800) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 6641602571436743295004) (lf 1071961172301447230) (lf 11879620745)) (node (lf 44535388872717) (lf 1026943867054456890) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 1103478674856214536) (lf 2056439) (lf 2056439))) (node (node (lf 792721505079361672) (lf 119856096297018) (lf 8781316788803793485836) (lf 792721505079361672)) (node (lf 106114751783085) (lf 1008892086894460956) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116066455) (lf 1080990367291932736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 1103512760522489876) (lf 3449251) (lf 3449251))) (node (node (lf 1253527) (lf 15436144724) (lf 6272640663966070390804) (lf 1253527)) (node (lf 864795044384964764) (lf 8634085127377715462188) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 1080983764853276748) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 1130507971080994852) (lf 3309873) (lf 3309873))) (node (node (lf 87046200935750735069642768) (lf 810731501447970840) (lf 6272613645666841002010) (lf 87046200935750735069642768)) (node (lf 125357547602052) (lf 8265123228703135580212) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411962027) (lf 1026938371241181270) (lf 131407411962027) (lf 131407411962027)) (node (lf 3228009) (lf 1103490773510832196) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 134703328591940) (lf 286725)) (node (lf 123705863938201) (lf 9150395792063801491480) (lf 6493992588950267789338) (lf 123705863938201)) (node (lf 12027664485213765386246) (lf 981883683269722164) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9224435015574619766954) (lf 1053959969005453398) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7379382255801213173892) (lf 85770967351324) (lf 8191047997842755108872) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 7379508363183486566428) (lf 909834882237677636) (lf 32438613270563)) (node (lf 6376005711) (lf 1053967664244621370) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 125351036928011) (lf 7231799293808627335180) (lf 1812127763)) (node (lf 11879686289) (lf 8855491083462813499420) (lf 11879686289) (lf 11879686289)) (node (lf 16711868617) (lf 1053947874377547840) (lf 16711868617) (lf 16711868617)) (node (lf 3178761) (lf 1130491477466808342) (lf 3178761) (lf 3178761))) (node (node (lf 1253525) (lf 136347495596043) (lf 7305676346494193844244) (lf 1253525)) (node (lf 4362592287) (lf 8855464070661142249516) (lf 4362592287) (lf 4362592287)) (node (lf 15101321377) (lf 1053965465221333068) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 137999715794980) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3424633) (lf 1130534361910591562) (lf 1335431)) (node (lf 6644097059) (lf 8633941001194523066392) (lf 855771897110446112) (lf 6644097059)) (node (lf 57729259987013) (lf 105558753935418) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740367253582) (lf 1035953273653985376) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 81000834017446539126980612) (lf 94563100622855) (lf 6494019600652427411464) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1026906483658801180) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 7896107289032050409536) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 1130485979237498892) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 105562176651328) (lf 738667311682322444) (lf 46731190542357)) (node (lf 417811) (lf 900814488306401324) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 1008916274136907848) (lf 6107586587) (lf 6107586587)) (node (lf 3326223) (lf 134700241584150) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 1117015860944044039) (lf 999880487445594132) (lf 981870491076804746)) (node (lf 175926223028256) (lf 98961684119604) (lf 175926223028256) (lf 175926223028256)) (node (lf 8634112179769926238370) (lf 131949851967564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 137999850012710) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 702645113813434392) (lf 6272523563778688778248) (lf 4630618117)) (node (lf 11611185315) (lf 963853888913047576) (lf 855775195645329446) (lf 11611185315)) (node (lf 110514207752328) (lf 5637767226) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856913489) (lf 1117018060370149476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187979) (lf 900818890580885556) (lf 7305793433487435923464) (lf 1187979)) (node (lf 8707709976289488486564) (lf 900805692481929244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102157552558725185994768402) (lf 981890277923520576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105581) (lf 1130514566540247052) (lf 2105581) (lf 2105581))) (node (node (lf 810733705035423876) (lf 126457260073032) (lf 6272568606372032331796) (lf 810733705035423876)) (node (lf 4228177943) (lf 1035937877001306156) (lf 4228177943) (lf 4228177943)) (node (lf 794653) (lf 126457259999304) (lf 794653) (lf 794653)) (node (lf 3293467) (lf 1130525562596212762) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 1117021359777448042) (lf 6493992586751244533782) (lf 88521223348365)) (node (lf 5033746499) (lf 8265042163909842763828) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1026943867054456916) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 134701583761450) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 1008889888743620632) (lf 6124994647185017716744) (lf 188423)) (node (lf 161630826807302) (lf 1026904286380720152) (lf 882802289357127728) (lf 161630826807302)) (node (lf 981897982089117834) (lf 136347495596090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 1130485978969063432) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 98965375664180) (lf 6051198665889813790732) (lf 3288473609)) (node (lf 1450033) (lf 1026906483659014172) (lf 1450033) (lf 1450033)) (node (lf 14430134471) (lf 9150566950839874437184) (lf 14430134471) (lf 14430134471)) (node (lf 3162371) (lf 1130496974890811412) (lf 3162371) (lf 3162371))) (node (node (lf 1261025489527685140) (lf 136348770959436) (lf 6493974571253223391252) (lf 1261025489527685140)) (node (lf 34638576050203) (lf 1053936877918912556) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 981902372551442508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 137999447359520) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 702645113209454616) (lf 855766397941694486) (lf 6375858207)) (node (lf 55531042054213) (lf 963869282075836468) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843598295112) (lf 1117021358502264916) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3162463) (lf 1103512762401538096) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 138001997496390) (lf 548875)) (node (lf 106113677861009) (lf 83567984459800) (lf 765696606027989018) (lf 106113677861009)) (node (lf 127007486189767) (lf 1035953270701195316) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726061) (lf 8412724223781565628506) (lf 15906726061) (lf 15906726061))) (node (node (lf 352267) (lf 963856091493089308) (lf 7305631303900850290696) (lf 352267)) (node (lf 10994736873683535806474) (lf 8043591149838238384156) (lf 999906876395864132) (lf 10994736873683535806474)) (node (lf 7449731147) (lf 128658296356922) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 1130514566271811592) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 128649974464519) (lf 6051225687487578062860) (lf 14161191059)) (node (lf 132503030833297) (lf 1116978477951549468) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950489) (lf 109956800544840) (lf 16711950489) (lf 16711950489)) (node (lf 3293449) (lf 1130494776001740822) (lf 3293449) (lf 3293449))) (node (node (lf 1253513) (lf 126458199597142) (lf 792714905257377812) (lf 1253513)) (node (lf 8523341883) (lf 1080990365949755436) (lf 8523341883) (lf 8523341883)) (node (lf 7181475939) (lf 126459138834508) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 1130534359360454692) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3539321) (lf 134706147213392) (lf 1597579)) (node (lf 12013854883) (lf 900803493995544600) (lf 765702103586127908) (lf 12013854883)) (node (lf 57729259986953) (lf 1026926274868150330) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 8855491120846208843872) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293082253) (lf 94563637493767) (lf 7453250292487068925960) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 1116978477548388380) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418129) (lf 900825487046672448) (lf 62127843418129) (lf 62127843418129)) (node (lf 206716307161192) (lf 1130493675819008012) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 83417800140907063963435012) (lf 1008911878976176192) (lf 765688909446594572) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 126455380394028) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 1080973869248577608) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 1130491477735243802) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1080989262411497479) (lf 5903651740395191353366) (lf 18143888236557)) (node (lf 12953575601) (lf 1080962874132086836) (lf 12953575601) (lf 12953575601)) (node (lf 1603338648727339076) (lf 126458199195732) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 137999850209318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 810731505138958360) (lf 7305541231908302716936) (lf 9463472261)) (node (lf 12148121765) (lf 126454038429720) (lf 7231979454286396899370) (lf 12148121765)) (node (lf 58829979623499) (lf 15435661370) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662138960) (lf 1117024664419238000) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1433739) (lf 98961684070407) (lf 882780300735184904) (lf 1433739)) (node (lf 8707709976289488437388) (lf 85767544733724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1053947873035190336) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 134699570495500) (lf 1941693) (lf 1941693))) (node (node (lf 5838725143) (lf 5637767179) (lf 675621313334919188) (lf 5838725143)) (node (lf 1396180759832051734) (lf 981879282807177260) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 12839366270349736509468) (lf 9150666034429723279432) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3244321) (lf 1103472079396962336) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413228684) (lf 1117024658312331376) (lf 747680006884605974) (lf 846764701413228684)) (node (lf 14161584323) (lf 9150485879449511854132) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1117015860944044116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 1130507971886301232) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 1116976279532273688) (lf 7305586267904576503816) (lf 1237127)) (node (lf 11879637157) (lf 126454038773784) (lf 882809987549134910) (lf 11879637157)) (node (lf 8634058124478159274122) (lf 117656200593466) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 1130491476527284232) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 109960491499578) (lf 7010429357724455305228) (lf 5436219409)) (node (lf 62126769446929) (lf 1116978477548601372) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967038103) (lf 1008911878103760960) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 1103489670777962516) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929301) (lf 117657073008724) (lf 720657309608706068) (lf 88520954929301)) (node (lf 1414164371814563866) (lf 8043744281021662281772) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 1080981565829988428) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 1130534359092019232) (lf 3260715) (lf 3260715))) (node (node (lf 35736342732825) (lf 774702703892070424) (lf 7453367393773962166294) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 126455917477940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 136347898544212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 1130514569895690302) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 138001997692998) (lf 77978150488493595035746308)) (node (lf 1008911880453062808) (lf 1053925882802421784) (lf 882790194729222170) (lf 1008911880453062808)) (node (lf 127008023109831) (lf 1117019163505655860) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080994218402152620) (lf 1035953273251332186) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1400971) (lf 1053928084040663068) (lf 6272631650169745866760) (lf 1400971)) (node (lf 129204227498147) (lf 8855247889082935050268) (lf 8781650087062056714310) (lf 129204227498147)) (node (lf 13893198023) (lf 1080992560946430010) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 1130525561388253192) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 131948912001031) (lf 7010456379322219577356) (lf 12013756563)) (node (lf 132504104607889) (lf 810742496027377708) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354475983000) (lf 1026930672914759752) (lf 136354475983000) (lf 136354475983000)) (node (lf 3244301) (lf 1130500273559961622) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524359) (lf 855765298430066708) (lf 85231410240267290920763402)) (node (lf 1573055) (lf 9150638997438796218412) (lf 1573055) (lf 1573055)) (node (lf 15772459235) (lf 125352782102604) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 1130500274633703462) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 1103512765488545886) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 981868287690899480) (lf 7231979450987862016036) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 1116998268757737530) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994799) (lf 1080990369707851876) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774698310208405636) (lf 1026915282369413164) (lf 7453277314084833198088) (lf 774698310208405636)) (node (lf 103915460059301) (lf 8043645193033766928412) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553310987325458780586000) (lf 1008911876090331200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 1130496974353940492) (lf 2040055) (lf 2040055))) (node (node (lf 86321931657349) (lf 105561572507655) (lf 7231979437793722482700) (lf 86321931657349)) (node (lf 169328347742228) (lf 864785692092792876) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331803290) (lf 981894678385999944) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326231) (lf 1130496975293464602) (lf 3326231) (lf 3326231))) (node (node (lf 1946378253) (lf 131956831289351) (lf 6125039690877872898070) (lf 1946378253)) (node (lf 106115557105825) (lf 864790089602433076) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 117656200593492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 1130500274902138922) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 83567984181255) (lf 6493920521460625080328) (lf 10000375941)) (node (lf 15369412773) (lf 83571340115992) (lf 8781505956480817807402) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 8456339514) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303419363505) (lf 1080992561886003306) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695919) (lf 963869285364187188) (lf 8191264170624869285896) (lf 1695919)) (node (lf 16040468655) (lf 126454306799644) (lf 16040468655) (lf 16040468655)) (node (lf 5704933397) (lf 8634040102376557953088) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884563640382) (lf 1130485979774369812) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963853893275631750) (lf 123154362794060) (lf 6125012668180596998164) (lf 963853893275631750)) (node (lf 12953493657) (lf 1080958476085723180) (lf 12953493657) (lf 12953493657)) (node (lf 69825498701915) (lf 119852807913548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 1130496975696117792) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 702645108646051864) (lf 7453250300183650320406) (lf 2214846487)) (node (lf 15235342531) (lf 981883680853688372) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 1080989262411497556) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473749) (lf 1103492971191943216) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 774704907143184412) (lf 675614717875765256) (lf 40133852274697)) (node (lf 11879637129) (lf 9150666008041444212760) (lf 909831583702794302) (lf 11879637129)) (node (lf 42336231399437) (lf 1053962166686400570) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1130494775062216712) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 9328820282) (lf 666609716033650700) (lf 10805715081)) (node (lf 1369155863667154960) (lf 981870489130188828) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 118211661586583) (lf 9150611986836148224064) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 137998642053140) (lf 3318163) (lf 3318163))) (node (node (lf 10805780631) (lf 123154631229524) (lf 7453223277486374420500) (lf 10805780631)) (node (lf 12685058221) (lf 8412697176895033917484) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373646) (lf 1026940568519524428) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211569) (lf 1130496975964553252) (lf 3211569) (lf 3211569))) (node (node (lf 53328528744465) (lf 9150359763266782461976) (lf 82470352060438) (lf 53328528744465)) (node (lf 109964384813188) (lf 98964502904884) (lf 109964384813188) (lf 109964384813188)) (node (lf 1630363545428901930) (lf 8634085150467459645526) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457381) (lf 138001460822078) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 138002265931850) (lf 1335429)) (node (lf 2885984291) (lf 7379562404179991855128) (lf 7010555469509138186272) (lf 2885984291)) (node (lf 8486466157489772093574) (lf 1080962875072053300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574799) (lf 8855491117547673960538) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42333143932933) (lf 810742500255236140) (lf 7453223270889304653832) (lf 42333143932933)) (node (lf 1053937981860438154) (lf 85767007715356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714439) (lf 131949851967546) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 1130534357481406472) (lf 991351) (lf 991351))) (node (node (lf 29138736029715) (lf 900825487919087680) (lf 7305631306099873546252) (lf 29138736029715)) (node (lf 3959857203) (lf 8412526040109193527340) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1117002666804346952) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1130514567211335702) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 882786897804951572) (lf 120407060603027)) (node (lf 1581121) (lf 1116987274044571692) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 15436070988) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 1130512369261789222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 5460866824533992112136) (lf 2483101701)) (node (lf 55528894275589) (lf 1053925882802569240) (lf 855774096133701668) (lf 55528894275589)) (node (lf 13490512069) (lf 981894675969933370) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317913600174) (lf 9150639028225121796196) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253969) (lf 1116987274916986924) (lf 855758701360300040) (lf 253969)) (node (lf 130304007577741) (lf 8633941003393546321948) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1080969471202000960) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1130507969470382092) (lf 2105595) (lf 2105595))) (node (node (lf 702645114753925252) (lf 109960491532360) (lf 5682272796012252938260) (lf 702645114753925252)) (node (lf 12685058197) (lf 9150449846254446313516) (lf 12685058197) (lf 12685058197)) (node (lf 745549) (lf 1026930674659786824) (lf 745549) (lf 745549)) (node (lf 3522841) (lf 1130511268944838682) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 15436070923) (lf 720658409120333846) (lf 88521223397525)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1053962166686400596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539273) (lf 1130514568553513002) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13221666949) (lf 83568521052167) (lf 8191020976244990836744) (lf 13221666949)) (node (lf 125905692565637) (lf 9150593950447406153752) (lf 855780691592855600) (lf 125905692565637)) (node (lf 120410416439491) (lf 125351037141050) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153054011731837104) (lf 1130480481410842632) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731789) (lf 1053941278180196404) (lf 999873891047030792) (lf 2214731789)) (node (lf 12819226791) (lf 85770363306012) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 8412697187890150195264) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248952545) (lf 1130493676355878932) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619768341) (lf 131950724382796) (lf 7305604288900155785236) (lf 18143619768341)) (node (lf 2040001) (lf 981879282807242796) (lf 2040001) (lf 2040001)) (node (lf 69825364451415) (lf 128649974677580) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 1130507970812559392) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 8043483061248158040088) (lf 792716003158392854) (lf 4228112411)) (node (lf 1613893) (lf 1053941275965358132) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 131956831289428) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408215) (lf 1103503966308384816) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143287027277830) (lf 864776894657298439) (lf 7231817306008113594376) (lf 9740205143287027277830)) (node (lf 1351817) (lf 774704903452196892) (lf 999903577860980798) (lf 1351817)) (node (lf 5436448781) (lf 1080987063388209210) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 1130500272620437512) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 123151745236999) (lf 5682272791614206427148) (lf 1204243)) (node (lf 12953460911) (lf 1035953269090582556) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 1117019164310962240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 1130534358286712852) (lf 3482023) (lf 3482023))) (node (node (lf 88520954912905) (lf 15435726859) (lf 747678907372978196) (lf 88520954912905)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1117012562409111628) (lf 6510338129) (lf 6510338129)) (node (lf 3326257) (lf 1103489671851704356) (lf 3326257) (lf 3326257))) (node (node (lf 87046201075363972919820304) (lf 8043591147639215128600) (lf 6493974574551758274586) (lf 87046201075363972919820304)) (node (lf 125357748953220) (lf 8412697181293080428596) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411765419) (lf 1080990368768327766) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309929) (lf 1130512371275055172) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p39383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c205532d81261af435d846a88b34cb422c8e7f01ca4f1e9988f5aa78b071c109445988b24dfc99680db009e024c9dfc6c30d8209fc9df53c3851232429dfc2c7016d4e1e1e384e108154cb622c809327123e5c99993c326fe3edc1ce80d7265a4e1c9df532d844601a49968266a75b1af49de532da75e3cec9d880690ec21bc439080c5265a07847ad93ad1fc14f0e35d808d011e3cec7db931905b64f0601882a2a77f4ec403480c50e421bc43b0839d05b63edc9ddc22304cd4e1e049932d270e4ed69a68f5a88b34ccc9d893891f2e01a435e936d1d764cdc0458fb7072e4ed49dd80c5073a033c06b932d1eb6116478b938703ca4d6c7f0820d0aed11661118069275e3cec0f08fe104ce11647ee532d83aa075c79d932d1e2d4ef627c857aa777088c03493b98e424ede378876104cd4ed61cb8ebb01be0ec47ad53b380aa021a9d8c6bd0d76123c2498fd925c23f529d7c0952659116604584890ebe1bb43e093ad093212747ec8fd50bde11d41e38458a75b1af49d5c5870aed4ea62c38218a74f192c324902ca74b4b8480953a39e824b847a142f581de122417a5395a72a122474953a181460bc49cfc715273b20cc3bb539b90421cca9ccc6c10d7e196a9cbc73310421c829cad38d1d260bd6062864b0e4a0bd43bec6f70ef94e4e004840480171af435d82f126561dd4005806700d61ba47898f1d0ed24b8414793918bde3c7a9c7c08d011e3cda9c6c0ef01ce3a4a9c5c093016d4e2616f839ca70f3cec0ee8f16a70b3cdc0ee8f12a643024c0e39320a70720c4397535380ce4d4a9c0c067007e03940b1937180f20314992d3250e0d4dae4068744a66b1aec9b553338d861b0435d933526e2024c999932f05be4d64163936b845a0a8a997d333266a1b0c360936b265e3dbc1d982c726ff0b6c1ce536ba66a4dac7f482d5060a0e629b5d3331f664dc40499335054a1b0c36086bb05ce0b1c16d82a300624c647a6808d26d64df407593551edd4dae16d86bb26e2024c151802726d6120406c537d80d24dee9959379873e0e5a999d371266606ac02c936b26a3024c05a5349a6921d729a6c1c126b54cce999935126e24cd415c8fcb073a0b7c7d9822301a60af47f48397073e4d329bbc8310eb94dd61d78398a6e720cc3a15371a66a4db416a8399266a0ebc9b6c6c30d821aec16582cf012e0b6c9b6536ba66a1b0c36086bb018e032c1cc830b26d60b2c9b7c2cf26db08ac151536ba66a032c1cc830b1fd20e7c06680c7054a1af435d80f301e211ac8188f6f1d3e409c997806501224c8a9b4c8310f5d4d9e0cc9365818a4d8e3a1936190661c7a1d9c2d507660e629afc74b03f94d7606293250e954d6e35e809503494cd699a80d307394d661d78396a6af1ba43838078a6ab0ec41cc5335a66a0e729a9c107018a1c7438f87210dd21bb4378874b0e861ccc0fe81990aa6054299ad335266e3f2c06580cf05be0b547d98fe904460a9c1548f8f1da6016405981ab072e0e7c1d88f6f269a4d4613f8e9ea69b4d340ae816502c63bfc796934f821205529a6c0eb265e01a40fd874b0dd21d74133534b8e6a20343b1534990621c1a3a6c74d268f20cc3945335a66e4cd47e553378d76025c99b5335872e0e7c99a808f073a0b7c16a8fb31fd201a49a0534581264d0e02780b6a6834c8c81852cd81324b3299fc6f70ec94cf6106858aa67720ec401c83510054ce63b280c50dee1c92996c6bd26594cde16d829ea66b4cbc999cf6f26630ec41cb532f8d7a07540eb8f4d1e5a0254996c11103514cae1789329818a4c9e3ba932590621c72991c6bd0d7603bc17887750dd21c740628483090a4c72990c05701654c7e35e86bb0922123498ed01b25c2409a40ac0cb07391bfe37f8814a6374aa435753198d7a4c5e04a81a8a55b1a6c956479385c60e62381c7030f254bde97b8794846308bc11886908e031c044165315a6061c163828836a6271a6c36c52efa5de1e52988c31f261f1acc986c333261720943c1c8350f051bf641386fd26131e941d247058e0a208c35953078d361aca982c7050f414c0e35186d8a60307e41d352ff8e0a1e841d352fd874e0d3c97dc7a10f1b20e43c647858f0a0e9c37e87a4a5f320dc97bc8390f014bd618e8332a5e705341a7481d903a19c2978c119022e1a4239ec7010e794bbe41c8822a5db1bf43c8834e8fbb20e43ee431790521e12181c317060603622d3c0310066169a975c2db05354ba617781f507554b9e16c829ca5cb1a8c1c4834ca5c7007401983f6856f08ac15b829a89eb13e427a811aa57b0f4c95e52e18132125c1e9846ea5bf363c6cd85dd1b394b766268c550bba314a000c0070002099c96dc2f325b31d7496bc8310ee94b561b986d082ff01b407b817f010d4b4e4068734a5a3034406a8036a59f01cc24b8418a59b126423752cb8cb2198c16b92c989420362269c10f09a512ee24184baa58f03dc036818b088a021a3f3c8310fcd4b1635d8c9aa58703ec18c52c18f5e4afe41887c6a57b026424b8466a5773a3c2958e96a5730dd436852b785ba0a7a95ac22d05354ace35885b1256320943f9c8350fe54abe087811903994ab635892ab8dae4aa641192a7907220da952c69d0d65068e08c81a2a5471a7c35952a185d6195294fc32307020daa94ec22d05b209b2157c2eb055d) (ReplayFast.packedGroup 6 0x50241d886c10d7e1aec342867d0cb6174ca0682eb1c91503635d8cfaa6f3088c14787690dd21dd49bc82f0a8170d741cb54098d821afc35d86850cfa196c2e994031ed94f9e0349385818a1c84378c6f10ec24eea9b6d30b0d614d16a03937b00d24ccc247809108b24db499b934526623d5c0eb80c50e421bc43b0937d1cf609fc7bb821d04cd4df603481d7018a1c8437887610e3a1ba4383816327ce01e29a2d33701b6039c0708e7b268a3ada9b6d40726f601a4999848f012202f422c86c30d820a949b6937d058e09fc7e48e7b0c92039c4e181d7270a4d347ab537da6da024c152940726f64ccc247809108b24e2436086bf0d7a1aec342867d05b60a8c9aa8031263250249be80eb0cb6174c7b686491c3639242278d9aa813075c0ee8f2ea80f4dec999848f012202f422c93890d76501c789809705b60a7c1519355054a00c4783931901d63c0c0ea937ca80f17bc79454058ed64e741794f298d821afc35d86850cfa196c2e98f2928071924724540183560662757c2a71d5d05fe028817ea79b00f403c537ba7124dec9e653f5863e4c3698686b0a6f74ccc9c48459017a3c3c033848f012203ac0eb80c50e3a1ba43ba8faf0c924de417b532990661c524e1d32905e5266e0778fa68ddb403c996902885db3b149968ecc817b4ebc999845927121af435d80bd25c24cb4176937f1f263f1479b8fbf092a02444cd8069265a3f140f0937b265a3f1429581e1012201a437680c5133703bc7e146ed854a0244034871f0e421bb437887430f821d841338011002a20541ce819908ae033c0d580a101723ada176c0bd265a4ebc999845927120bb44cd85ef27ae3cd44e18faaa7af023c034822327760a3c3af939390661daa4e1d3332712116405e82ed133617bc35e86bb0d0a19f429585d31c31266e047932d0d761af497093af1e863e8c81081e1092a4e4c9be42ed811e4cb435d86bd25c24ebc4e1864b0c920bb44cd8f431f4640840f093ad80d24eec24a933893371af435d85ef20524eb403493d713354eb62479029011e4eb4378876127763eba9d6c721018a07847a249c3a65a4ebc9d6848f0bde188c40586f10ec2270c7d593eb80d24eea4e1c6c10d7e196c35e86bb1386387c9dd93d78a563cd29d6c08f265a1aec35e92e1275e3d0c7d1902100d24eec24a81e10ec21bc439080c5272703bc80f532d893a4eb205ed3af266611649c486c10d7e1a1433e85db265a02f49c9865f27654e4e35e86bb0c964fdc1768289272638629e1c059016d4e4e04793cf1f4e403c7a293bb09264e4c3b053b38d764f0c72440bda65a4e249e7867d0d0a176c9d7933308b21b0435f80bd1e6a4eec3ae86e90eea197c7a280ef0c964f5a05ec6c1265a02f49c4867d0d0a176c99984590d7e197c9d993f527d54ff630d8e1ca7eb024c35e86bb08d64fce06b839ca7d7023c35e901f27d23e8c077864b26fa386c0ca8c90a7671af435d85ef0a52386296dcfa31d1e4eec07392daa00b026423540bd88b24fac40a936d265a02f49c4867d0d0a176c9d7845926661b0435f865f200a2e341548ec51d523b2c325842d27ea4fcc72f4b8d8d762e345c9861b171d4cb69c493cf266611649d9937f1f263ef473d849301ce4cb475b93fd27dd4ffe38e88310e254cb69d9937f1cf63ef499693fd885a3f0a9d9d37f27654fee07082ad05e54fe6049804f01654fde35d8c950c36323a9fac6bd1c3632440c98b00a7e701bc36193f1010e05d40b881cca7e31b0c9f6c04f00a207429d9d3331f7a02f49c4867d0d0a176c03784590d821afc32f8fc30c96350c1ce842501963eec0bd93b2817b4e2433e86850bb64ebc99984590d861b0435f86bd017a4db499b93ed1e6e197c7e1864b1c3632440c98b012662073a9f7c03b0dee01f41338707002a1ba43d78404a7db4ebc05e842327124ccc22c900527d703bc0708eca817b108c9c493af08b24ccc05e932d271a40129f4c48f0926402a9c9c6f1032a4f8a37dc7b9018a1bec39346f78eba1d9437486f70e0e1edc9c9532da7124dfc9e7933308b23e4c7de8e7b0926039c1ce80d7265a3efc1e384050f5e1edc37486f70e0e1d9403e93e7800e099a9f2c6f127c71c8406253e1a71a1af49c78f371f7a3f0c73d84930c96386c648819527b3031438e87210dd21bc438387b327274e4c03e40bd88464e249e7867d0d0a176c9d7933308b21b0435f86bd0d7602f49ec865f274e26e47248e1b192239443108445073a0b6c79b8fbd1f7606541e093df818a101439093dd90421eca9edc2b9053d4f662119004a7ab1d943f687b6a00b023c9e7867d0d0a176c36086bf0cbe40149ea93bb0eba1d8437486f10eea1c849eb864b201e3d14814849303c203129ebc6bb1c92324414482f2a7ab023c35d8fa71e6a3eac244864b03c2392464880c505121c943be82f2a79f01a40358f9ea00b023c35e86bb200a12243258e491c36324414482f30eea1ba438e875d018a4eec0ca8f34a00b1af47d3900f2776124c80240bda71202f422c50058eca1bdc3db840508120f1c26e901f093215ea05ec0ef017a013c04986bb279e40147e18fa705b64f4e133821b05454f469988f68a79f03ac05e900527764f369988f54a00b03bc07580c1017a1d9437b87b7200a4cc47b05005884610141e08f67258e40129e5cfd52793)) (q (ReplayFast.packedGroup 6 0x1c2c45d891506ba244245dc6c30d821aec04b8093059622ea488c911284a3cf41b286bb071e0d1c4e48f7a9223509479e83650d7624441a38f7b9e06055401882a327ae3cda48ad4251e7a1aec7bd891525893deea128b971e7933ee1a38f02993309c4163470b86ca1c2c1d783650e161ca6a1183988e171c2c35d8729172e0c145d6c38f17312e5e35d8381071e341a394cff70e521c2c1738323172a0db2394c6bb0d0a19d413d86c10b761ca413a867d16760c2417d86f119f52e561d28913a60a1e52394c30506be0c4c5ca8b850bba2e5a385c6bb16620c2417d86bb0d0a19f413a8c8f0de3174c2eb849f0c7d0d96a1286f106ca4b1433a86850d821aec3858f3d04f63cc42dd8c87047a2eb41aa89148e170b9c96286750d0a1b0435d827504f616ec643870b18660d7c1aa831319322eb47c68c968e174ebc1c483a51e323e6c3d183450f061ca2378c365258a1aeca1286f10e163f3c4898915871230ca489c2a51eee3edc9d78f171f9e1b0c35f83bd1ef60d1c1388f968e170a947bb86bb0d861afc3858c3306be0d541de8c99175a0c749a68eaf047250d2487d30b06611c2e962838905d20a947bb93af0d76244c4878f191f724e0415382a91f363df475f822304fe509c1488e831dda1db4a14816110421c2c03c46f19e760d9435d8915054a50f406586f11e620a9c1568f371d520a8400f80b68de30d9435d8915054a09c4a158f350d76244c48786f11e6d50f635d83651226245448782a5053e3cdc1538f3104e23cd4378c22305221bc43b653c38d42156436c4f51863e0cc21b2c36527861e5441c8781054a0c8c7a894251eee3ee43948f9b270309c413a8f7d054e3f3a394d425054a3ddc7dc808f0e520a9c1558fcf1d7e0a0474180f5275e3c6404a86bd0d7606a49a6802500663d7c0eb93810902036423782d728773fbc2478ffa9eef025435d8f768e53025415286bb1efa0cc413f827b1d063f3c3948ebf05523ee4a15c22b05411ca60739429275e3c64a138eed0202058480b872928553d461b294251e790d9615286bb06ca0c8c1c78381139a27246838f511e6e0a84018822d1e6a0d1c1ae81551e053d4635d89cd054a50dc1aa8c1b1ea23dde150803126313d4633a86850d821aec7a88f76a873086c15053c3a85a0d94191837086cb0d941bf82a50d861afc35d838f07022734683943904f63cec1de82a91d5203cc9e154398cea1a1436086bb1e620d5460d8f51847a16ec720436586ca1aec1c783811a0e50dc7a84f8d847a17747c64f518d760d7453a835518364ebc04a86750d7a1a1436081a902163dec2dd8e41047a3b7c7a84f7b850a0ee49a68eaf1d760aac7bd543784721aec1af83551cb2306ca1ac33128671e2c3d49431905e4a8aa17c3310f161ea441786b2a85b0c8c1b6542b812a1af4a138eed025e06ac0d25427812a1af4a135429812a1af401d803d1d7e3bb4a13c10b038a069aa12c39d28470b8c16a800aa8430c8c1c7836ca64303cc9904edb82c6058476d934d1d4520de41c883726251ca639488330e11507e18f836d0f2a20e441186b0a83b3cdc2f78f42a5774aec735541b8cc618faa0cc6850cfa1aeca0bc5d70c855056a06900aa82712442468458a82303c49fc540f82164c6276fcedf02be3c2aa05c06f02a95026171839ca8070b9c00553e583120ec407b8212a6870c7c9a153cd818a4d843b5537b90621da2757d37b1d5e3ada9e2c6bd0d763efc9708fbca7670e7c17b538d90421d829bec0e701c2397a9bdc2ad05523dda9a2c74f25b72084385501780d24f325c6c5ef1f4529a60b181fa8dd31af435d848f092611667d192e11f3d02f635e80bc8017002c1cb40bd89ba13842bd8faa80171ba49c493451f464ccc22c80bd26fe3e4c04786bb0d7a4b847cf84930cfa1a142ed899b1e1e29a436086bf073e0ec47aa81d70016196c7d782890c9232424dcc0ef01891ba60348a69268a02f4999845927121b0435f86850cfa502c374827f0cb6174c4dc8f1f1d1e40943248a6b02c63d8c9aa82db1f7e4ecc96d49b984fe08e403486bd06fe4e3480b8b8d049e4e9c72889b91c36324460a862113860c7c0ca934386624bdc1b6533790721e5280bc6bb0d7a4b849bf938d202e19249fb82891f91405ea0580691ca226e453593b30c4239ec7de8f131f924df40b0842f1eae3b9c9f7935507623adc06593c48dd34d1422c938926661b0c36086bf0d0a19f432d85d30dd23e349bf8649058e3ddc9d98b8c8dd31b0414186c30dd24dfc16390170c923f241538b8ca02f02645c782a7055a3adc07893428dd3087403486c30d82409480b8267171a19243ae82c70dd20b6c3ba935505e603ac7b15017854a0a9c99b8fbe94d329a41cb4f2985b60e62534c0bd1e5229a49bf8f1294d33ca49a2845927124ccc35e86bb0d0a19f480b92e10bb61aec35e92e10132019ca0583b1073a035c16d846f1f7a3d5c01983bf092603ac0eb931914d2053420587b3271e4f9280bd37f1f7d3ca60479345017a11649c493330d821afc35e86bb0d0a19f41d8865b0ba64dec79494032812075c81280eb27ce4b842499016a81b1af4a03c6bb20094dee35d94031f5d4de607580e71cdd4d1622c938926664d142f7937901d60e5c1d89408a6f34ccc9a285ef280e4dec247809108b24e249f381d726f2) (q (ReplayFast.packedGroup 6 0xb84a2a8fbd29a61beca5854a58d7a12842bd94a509d6534ea67900b0906403aa67c48b090a407aa52d4a503be023403280c50e4220843d9876129624f4c250932d297a532e7c994c5868e3c4aa5ec6bf0d821aec16e941aa7a7019435d8f9f1f7a025c16e93d2a9631af4250857b09ba01949e48f82a94b1af4250857b0d0a19f435d82d70c8613ac2eb53d18d7a1aeca52852329624b8480994bd299e532c7f994c503aa4f42a62d039298a124c04694d180ca4e12a65d4cf011a077ca6554cf81d240a2a65d03929961aec35e92e12026124c9ec54cd82ba0562a5ed4a50a4640e435d86bd29624b848098493011a3f14a5e937f1fe6077ca6654bd8a463f1407394bd05a23f82a66d4cb0d761af497093d92025532e35d86bd25c2404c2169028a9931a1433e86bb298f176c647543f85a250faa62d3891f5552fe04c86bd0d7652fca5754c387663d9aa60c403297f0efc2364ffba6663feaa5ec0e701ba03a47e18fdd287e3b2aa5dc0650d76025c60d82a31f4652e610d9338a94b1af435d94a5296152de96d876ca96b126ca0654b381ce122ca4254b18a4614a48105497890601941e39496a95f0194a4bc42d08093e2603286bb054608aca4b8f88a95b039c06e8ebaa957039c2489484a9531f1c25c49038b06240aa3ccec705960aa4a3c4553890e03a4032842d097a154c20454a7812e1aec16e82a3006a1af424d846e9f07019435d8fbf203e025c16e80e91f05529604c849b08d53e0e151842d04563e0ca4bc0c5007e525aa51d03909c23cb2a50cf2d1ff6041c1b3819ca93f3c6478f94872915514e3699452a93b1c9c062531d8d7a1aec98e549b8d7a1aec7f68ff325c214ac7f749cba71e1af4a4d8c7b033a041c4e5549ba8860d9c7898fc50da613842b55499818a525e38e88310e0e01f2a4acf57035a3b9aa49c42d02c201eaa48c16102a1523e032816302a1523617a941d1e99522e2f7845c95ef1af4369852b15ed4afe2c192bea9134b6c3e554558d765152a43c367002600540ce84550521521621793d980ca4f62a41c6d3020e14ac0cc85470ad152069709020a8ff14a463b547d8d76187430f8d06a7d34fa480d848b204d51ee38e80c4a8f30e841b38b24a8ef4e3c9c28f36a7471af435d848d09224e8a993c0c507424c9c17b547586ce31c29d2d3a5204151ce369852b1c3951c62f78c76a6734ce4133544d8d7a1aec2478493289951be41a881b0ce151b61118367054a0a32a35c6bd07020e2463d54698d7a33a41c78c2aa8cf0f2c1fb545b80ca516aa32d2db0ef1518e2758feca8c30394a2fc06500fd15d626e857d0ae951760c381cca8b700fc03c54599f96508c7c7545780ca4dc29abc06526ad51562e68642a8a717bc8105427807600f475994271dc5504e35e86bb282551461d082f6a89f160c25e531f892a4c7aa26cf6325c23d829abd3570e39512e24680c4a8933f3c1a38f16a6c3005c06293610dd51dc63f68770a88f0b5c3215443a8863d32a11c22b2845511603784ef02ad510e1b38fcaa8830424a0547b98f3e1ee2a1fc0930d760ad414f47478fda1d1aa1ed3ff018950de38f80c4a6c70d9c0629363032d4afe06284bd257e1c72a1acfb706ce3f3aa15c097183550966fb83aaa8471aec04b82b305414e069a281faa6bb0e3c72846f18d0a19f435d86f0a66b4b6c38b532586ce0a32982c08f051922ee45d80c4a5ff0e141d252d785a20a8a60dc6bb18354b1641d8f8d906a1e5a7bdc80d0edd069636180950d7a069498c810b03a6026c9d78edb1dae0594783471b8f9e1e7c38d4df7904e1e9260dc22d05b20a8a5d6c7ed0de9272e79286d31e592726062932500f524569ae81fe9177203439147018e021f62420c69b0d611e5697f8794904f20a441347e38e4a03123eacf3d275e3c623b4c7e30fe22102385c8350fa90e360af833286cb0c7c19942f586ca1c2ca1282f5275e0e3478c87691ebe075c0338fcf11761af435d81a9006200cc4e58fb913922eb47fd89150902123c2378fee922b023c0758914975b3d7c78c867d0d7e1aec3438b970942127c7f88ff30b163fb427f858309c237da5cbc6bf0d821aeca0d49c99f7222ec35e86bb01ae11bc7f789c905c24f5c7cd49c99f9e3ee404780eb13923fea4e5d3af1e32075c07580670d7a1aec15180d705ba11ac7fd8fef0122272624789159392270a3b4c8bb071a3f3c35e86bb035206949a68031021606ac75f8eed0116038402180a30e2a1c4c41988310eee1da448a82a305ba0bcc7fd89c98c963fc248acebf01163ee41478223043e3e6c1388f7c92233f3c36186bd0d7e0e7c1de81a9034a4d3408581ab1d7e3bb404580e100864e821c6c8bb0d861af4342867d0d7e1b0435d838d122a27241de835503524d3401882cb059e0a8c13882dd0ba624444e58c1b063e50da4e5c38f12231aec64742f5a84a3cf417a838d873e2e5c1c492c485eb0d94a128f3d122a1c2c79d86c30d820bd479b938f175a0b1c79a827f044639ac14780e70ed24b5c17842f58e16509479e89111e760d9435d82d905ba3cd47a680691ef60e3c4e5838d05ea3d124e4c6bb13913dee7a68f3b0d7e1b0435d8f450cbe32663258c969223509438583651932244479a4c9991764cd45d6cf3d0d861b0464c891493932e5c61949158d762eb4598491186ca) (ReplayFast.packedGroup 6 0x112c7ffc6bd0d0a19f4809901b0bb65302762c1df0902035c068808d0d76126c24f900b1f3e031438e871f106220cc38987430ed61f044e584570012521c708cfbd287e0a7c76282a5014d272e06680d1011a11c423a8fff1d8a50fc02d8fbd28da02da06ac44b011a019435e86850cfa1aec2008485085a0354a7785db13963fcc7fd81e12a1d272e20080d529de10b4242844b011a064403286bd0d76077c062871f0e421c8c4198821101a1d0c3d987eb0812137470880fb2a3e0264237802900660364168950b1395547e39088210f6619f420086850bb61214225951f295d5486a4584751f2650fc759551f8d7a0f1c810902729831b4c70e4e11880253bc39088210f661c7c41987430e3a20c438381df0cfa1a142ed86bd0d76401435f858b085a121470894aea8eb1afc2c5844b0d7a40e47b794590b0651d2708c44b011a019435e800900260f1c03d81991ec607c470840d5885a1214200844b011a019435e86850cfa1aec06a8ff303c253047fd85db2a1f031470e8e190e3a1c8430d883110421f1c3d984bd0ab21022a60c485011a019424d8fef282f1beca4b40d5885a1214200808d00ca077ca0b84a3018a1c74390883110421c1c3d994c109ba543c06a815d00f60024a5740d581aa034435e86bb02ae5476019846caa1f02340ef8065018a1c8c40687eb0e3e20cc3a180d701a2112c0c886bb13963e2415184e10436536c78754c18e4220843d980d1085a121403286bd0d765302a85c17902ad52560bc80cd07720862a0bc1df090a023403280c50936121438f8721106620843a187b31f0652ba9e8c0d527a205f40ab53d183be035c068808d0d7600c407f8109054606740cc836729293e0e0ef844b011a004c1e3819d06ce3e0a225c44b27a2039c0748ff126b23f729e8d3d12712505a9e8d3d1282e4d640055397818a4e5c0a853d1a7a2542ca7e941729871afc36086bb28370b8ca0d5417a82e4f4435e950b0af6112ca3154178896543ca0b93891fe1505ea8794c30896505c0058ff0aa2311ac7f7541988025062a0bd50f0802542c22586850cfa1aec7f882e3282d53c6062871d0e4220c441087070f6653c4201550fa9861af49e8950b0aee15f42bd84dd08960194242842d2a1e54347fd93891f9e192c960550d85c25432a87c42d090a1af49e8950b0aee15f42bd84dd08960234032951b1ff654440ca950f0189544633e84010d0a176ca88551b885a1214032950d05c60b747dc8f9b0446546c20183bf078e545c7f7551b8f6e54663f6876504cd530e13a94c2aa1b121435d863f0c8a4b02a61c4012a16112c9e8808d00ca53bc7fd84932a1a544c3d988210e4203140ea951929863d7aa8cc3b31fe1544e24986bd0af613740329513077e0f1ca8b94f70811545e35e86bb2a2b0264237551389261af42bd84dd00ca102aa86c0652a164f4435e857b09ba15dc2be844b080253bc7fd842d2a1e124c33e86850bb60234a86951189264fdc960c409258212f2a87c4930e4220843d98408aa1b0654062550ba7a2126406b844b0a520e747f75509a7ee32427b9c08d00ca3dcc7ec94eb8c96270a9f0c06500ea4f847db47c980760f1c23a80a50e2e1c5441088330f661f242ba444ba7a2112c06d80e701ba03a47ee8ecb012653aca8195050aa21bb4a83c3471f4d540e24e900ea9d7112c06e80e91d96024c0738fdd2a020d9c06d86bd0d7653aca82846b2a05541603882d301b153ae9e8849929d5540e20094ef2993407c81885ef29915406765943f1f8553be342867d0d7653baa75c44b01d214a480f54c988025322225d3d10d7a1aeca75844aa9eb1afc36086bb09124c74a67c2e12835529621984b688974f4435e94f5090215eca67844b09d6402aa2ac2e128a9112ea5294f506ce1aec225845318a153fe1d08c32a9fb1a1433e86bb05ae190ca7085d6a9eb4f4435e94f50a52537c80554fb8d7a53e42bd84eb20351bb63768f22a9f31274250901aa9ef10b480f54f58a52407c216808d03be0194062872110421ecc38e88310e0e52bca79c06529e3002403e54ef85ae505aa76c4a1206115d603286bd085a100c2ba84b6a94b4f4435e86bb294a53ae04c94d6a9cb026435e86bb29af126423554a5a7a25294a6b94e127d1535e0ef93d1011a019435e80c50e4220843d994e528563efca6b94df1f79535ea1594d6a9cb4f44a6c94e529ce14a4805932d29d30d1c78f54e78d7a537c7cf54e5812e02340ef8065018a1c8441087610f661c7441887070d763dcc7d182670436005400383470546102c03c8f1f01a61374a664f73811a0194062872110421ecc35e83c729c63dcc06b857b09ba100c2168fa69ee7025c38f88330dd61c7441887530e0e023403286bb053e0a8c152801f0062086c1158f73007e005c03c82410206057419781431dc5538e1e3809700ca031439088210f661af435d840b09ba15eca5cc0d729720a8aa70c6bd29bf1274a6ec4eb0af5536e0329338a9b302340ef8065018a1c8441087b31f7e3e4ca6b8fbd265a5312a6bd4971f85535680d932d29630d1c79653db878e4f6c2169030a7b7025c03286bd0d76100c03e84dd007600fc2bd8ed31f1e035c9ed54598e3a20c43838fcb012e306c7d986bb28b20b44a2d82a302ba009c018834702aa3cb2a52c1df011a019425094a52856)))) (q (q (ReplayFast.packedGroup 6 0x409aa45c6bd0d7611b29f0c4010cfa1a142ed86bf0d82197c9f08fcaa907035c2509483073a2662a41c0d7073a126c046806508b60312a3ad40d203d505624084850912120c98e9455282951c6a8194711f8651d47f8901329031af41b386d318f551d68189471893e403aa31c0c528b21c7aa29c4a1205150062758fbca0271af435d90131f8a40e4970836728e240827ffc42d00ca1af42bd857709ba15f4a864f8988ea25527c1c3c729153b4635e8c7b18e215646354af7a85601c404686bd0da6547c63d856909ba0d9c2be8583278a520c7ab8f1302f2055c10a80ff2801272e0ce800500f926660ef81e11fe5035613a80d488b71c8441087b30e3e20cc3a19497295e3e0c7f740d5a6b203547f880d508961af422d8481133215eca7e84eb13431af424086bb200a4fa24ccc6bd0d76266498f90390926123ca408ffe9333120435e86bb29de4b84814848d203d116e0ef80d5011a019422d899929fa031439088210f6640c4a8994e708b603544cc81df011a0194a7e80c50e4220843d990312a261544376c3470dd9266622586bd0d0a19f435d80d101ae1274250849929da407c2ed8e1918ea38742f783850c3653646708e1b061a0a7a22dc1df011a035422d89cb08961af435d899925c240c44d0836718ee514c63d49a18d761af4970840103be023481489a1278a0b44a5d49a180e6112c35e86d313422bdc06c82d11f852bde0c886c301ea03eca808f67039e06bc57b499981aa112c35e86850cfa1aec2ed90311332386463a8e1d06ce1b4c30d8fc51da2386a4e5c6bb29de0b5c31f8073061e3e9ca688fc288b7077c06a844b011a019435e86bb01a2035c22d80c50e3a20c438987070ea640a481886d318f60d9c7e1950128460a8c14f803b1f0e007c018821b054a516c12080a302ba0cbc09281ab027a3bda3d7c367290e066c2a6845688b7077c06a808d00ca126c24f901f201e0f1c062872110421ecc202842f2059035606a89cb08b6035422586bd1f1215ec2bb94fd09ba15f47fd94630d7a1a1433e86bb080210b42ba85db0f5e387470c88310c361f1c25e4f898896023424e84a109323fb47fd8fef078e525c7c4946d8f62516641987c088b7035422d89cb89021214244848329fa4c7222dc0d50d7a116c2bd84eb1395384604b82d101b1272e35e857b09ba02340ef8065018a1c8441087b30aea3e7c1a384ef1e3915d6032842d081112a61b388fc88b7077c06a844b011a019424e84a10932031438e871f0e4220c441988210f8e1f043d9845b1f3e3e8c7d983c72a4215d222dc08d03be0194062871f10661f043b5871d10621c4c24c849d01ae034422586bb095210b4a7c900b1396116c22b85ef00123842254c08d03be0194062871f10661f043b5871d10621c1c24e8499089612a480589cb274b53cc22b44a9811a077c9ec40d5811a035461f84a91fe63e6c0f08ff71d8b10dca914c3f8d7a1aec2438483274912a60ef8ec501aa112c04680650d7a30fc0628723101a1fac7ff807309523eac7d986d318f626842b483670b063e4c7aa82d11f5f03ec06c44a98d761af4970808d03be0194062871f10661f042258faf28da12a41b38c7b292a077c046844b0e3e20cc3a18367033a03fc0399475294205e47ddc4f302ad12a6391880d0fd61c7c41987c103be112c04684a928b13ebe35d86bd25c21c7c41987c10e861c74418870703be112c04680652a1e3eec1b38c7b033606740d5800500f605747d79495a916549a7d7cfaf28e93eee35d86bd25c201cc391880d0fd61c7c41987c103be112c04694592a4a1b4c2b48d371f760b44a5d830f08ae12b47114fbba78a115c21f84711f753ebe07d950a9da30b441874c3f83be112c04680650d7a1aeca7782d70c7e190c03992e10c8a0c3ca4a8ed11f563ebc7c9843706ce031463d8c3f0e3a10444188c6b0f8e156425e4ed183be112c04680650d7a031438f88330f82548c21b90251f92115c23a83671da223f407a80d8aa470194062871d10621c1c03e8007267152560ef808d00ca0024009946d1f563ebc21b949501890c3e35d8097053e0c3c06c549588960234032871d0e3e20c441987070f8e1d0c03d84bd289e06640ae857d1eaa06ac07d8214a8db00540ef808d29b53b1606a844b011a019435e86bb01a2035c2408ec51fe63fb40f092e1093e3fbc7fd80c50e3a1c7c41888330e261f047c4800928da3ee42f7847308b551b635d943f053e3afc1528475014d3e26a4584571f7211d4a1f8ebe9d8b120406a844b011a019435e86bb03be3b14062871f0e4620cc40687c10fd651b49708f892a4652542548367291631eca93c6d3204112a635e95250da615a42548d80aa4b40847e28457287e11d4766549581aa01942258ec5090202340ef80c528da1c7c41987430e4620343f586bb0d7a4b84a4a872110421d8400a8266aa471c7c419876b0e86077c046931d28b2521ca91549583be12040468fab1f463ecc36985690afa160ca418f55292a3c3a7c4c6bb0d7a4b8438f88330f82112ca8795231f121b4c69b840f1c393e260ef848101ae0344225808d1f11548e38f88330f821d0c0ef8481019a0344225808d263a516422b836708e211d40cd90091da606ac02d80b49f133e24810948b1f89547e369856aaa1f1c74418870729e5542e1dc8212a8db) (q (ReplayFast.packedGroup 6 0x386c60d844b00260a14a3886bd0d760d9c63b940d15ee2e347d94e1b80263fc44ce87250896386c7d994e700fe3eaa70dc01313960234032845b08963f0c04b80c50e3a20c43ba86bb2672086ca3582a1054a0bc260dd3bb1f35267622580d500261c9433e86850802176c35e86bf0d821aec32f9031133a386a4e5c1df1fe11c964e5872495ef01949dd49cb802602340328fa71fe2088c0ef93388e4b116c00986bb1f863fc404b82dd053e077c960445b802603547ee407f8da61af4342867d0ba63872009c0d50d7a1aec0098481090a12242418c3f263a53d4a61807f25c24cb47f78459a9d23e8a03fc485090630fca72900a80270354009800b01aa1afc36080130cbe01fc22586bd08b62bdc22c942b20361c943258c1b18f2404c1b394010af51c96009845928560234032844b00fe035435f86c10cbe116c80d81df018a1c7c41987c10ed61d0c38e88310e0e064435e89ca88b32bdc22d80d50d7e1b04009865f00fe112c35e87251ee6077c0ee845913313dce009845b01aa1afc360865f00fe112c04680650d763dcc7fd8f9b2036192c04b89c326720a94a1c4f738026023403280c50e3a20c43ba845b01aa1afc360865f08961af47b9864b1c4631e41c282f69ee73dcc04b8013011a0194062871d10621c1c225807f01aa1afc360865f08b61c940398af71f663f5403e8423086640241e5841909e652c27eac08d00ca031438f88330e86112c01c8005007606647ea8ed303560a9405d4f738026023403280c50e3e20cc3e0876b0e861aec35e844b00fe035435f86c10cbe116c39292e115ee3dcc2bd94e729f6536427c8347293d2bde22d80d50d7e1b04009865f00fe112c997942b2036077c57b501b8d7a1aec7fd8fed1f72192c97094ba95ef023403280c50e4620343f5871f10661f043b587430e3a20c4383942b019a035435f86c10026197c03f844b03221af480d849d20262bdc4e5501b8d7a406c7de864b06ce31e2997c45b01aa1afc36080130cbe01fc2258725093a266435d86bd089601fc00980d50d7e1b0432f845b0e4a4b8406b80d1011a01949978ffb1fde192c70f89c30bde0a9414f8fb8a65f112c03f801301aa1afc360865f0e4a127406b80d10d763dcc14f92c1854a3f560468065089651ac9954f73811a0194062871f10661f043b587430e3a20c438380d50d7e1b04009865f00fe112c0c886bd2026306c4e5d31d1f96510ca4389cb18f212ac22b4c1b8d7a192c3698e228e4b1a1433e901b0bb6530222dc0d50d7e1b04009865f00fe112c35e86bb1f9e3f547f494a125c23f6422d8c1b0e4a3f8260dc6bd29b91c960ef808d00ca031439287ed101e1c8c40687eb0e3e20cc3e0871d10621c1c22586d30ad2189c25884ad2749116e06a809718363e5c0ef808d00ca1aeca5c4013a81201fc06a844b011a0194009942b2916128424d849f1332402c7f68fbd018a1c7c41987430ed61f04a43847308ad004e03f86bd08b6004c0ef81dd13323fb422cd3bd1e31004e03f845b01aa02340098f9b297a53447dc401381aa1afc3608663011a019403f80c50e3e20cc3e087430e3a20c4383844b0d7a1aec7b983671396067463c8013002212aca6d845708b13dce03f845b0d7618fc16e9483086e3f2222dc08d00ca128424f8999018a1c8441087611f3e01949dd93d280ff035422586bd0d0a19f435f86c10d76100422d865f00fe4e2499785db27b626769fe8e1880ff035435f86c108b6197c7b9842d0896019435e807f285652844ce81df13323fec2bd85770c9613742be92c0933b116c03f942b0896035435f86c10cbe52847b9808d00ca1af435d80c50e3e20cc3e0941b1ff63ee43258f83133a5442a0dc45b00fe50ac0468065018a1c7c41987430e3a20c43e387070896035435f86c10cbe52847b9842d28360d9c4e5541b8d7a3f2c3258e23097a1b4c2be85771f8901fe06a86bf0d82116c32f8f730802112c04680650d0a19f42ed807f018a077c7fd94c11f9d01fe200867d0d0a176c35f86c10cbe10b435e871d0e4220c441087070f6615d426e857b28365304a51806f00fd530632593da80ff137403294a3299a01faa0dc4010cfa1a142ed86bd1f9e3fa4a608fe088b73dcc06a86bf0d821aeca0d80d51ee6522c35e845b03be26642bd857709ba15f4a8d548b8d7e1b0435d94ce88b710b4046806508b6031438e871f106220cc383874313960d9ca918f9a88b710b40468065018a520ca53845aa9070234a918f929ee7035422586bd0d7e1b0435d8f732856520c9c4865f2942522c0ef89991ff63ee424c864b29773fbc2f78e1ea917112c06a8f732856520c9c486bf0d82197ca50842d011a0194062871d0e3e1c84418883310421c1c3e387430f66522c4e583671ff6192c25e85450971272e225808d00ca272aa50c6bd0d7650d47f48c7718f6525630d8c78a9171afc360865f0d7a3ee47db8fcb0c96388c3698fc5292e12647df53e1835602d27b9c40101aa112c342867d0d7e1b04a41865f0bb63dcc0ef8ffb27b6192c9f98fcea7b71af470d4f7381aa520c00580d529063dcc200867d0d0a176c35f86c10cbe10b49ed8f9b1f660d9ca8453db811a548a7b9c0d50d76035c0688191085a520c9f0829f05460a9401a8401011a0194062871d0e4220c441087070f66522c2518f7327b6) (ReplayFast.packedGroup 6 0x115434284010bb611ac00982f50d0e15d463593af0aa613fc16894cb1f7a17bc8108f1f0da6388a7ded3af1d5131ae0098f448aeb115420093e9002623ec23582f500ca03a47de93af0aa60b44a658c6b011e031439088210f6615d475484e127213ef6074840127d2004c06a8f428aa71b0c35e85529f0f004ca46446b84ea004c2358fc901ae034422a86bd0d763ef47a293af035200c41518f8725c2403a7e4c0d701a2004c17a86bd0d7653b424c8f45203e06a42f7803105463f0a7dec67d08aa1a1420085db08d6004c34390311e8a40a49d786d31e4613fc711c4e11c0538661518f8688d709d4009846b1c3223ec22a8e229c33035c068801305ea53e4a7084991c3217bc8054e2381ae034435e86bb1c464ebc0d4803105463e1c9708f9f1f130d1c78e4f8780260bd4a658ea90bde1162754cf2d068e3eca711c0e90902035c068801305ea019435e86bb1e823d34970941d1e86508ca1f829f01223cc475482a5018a00fc23a93ff014d31d621680e90902035c068806501aa31d478f8ef3011e00f40b089c888d7115423582750947035c35d80d10d7a06a401882a3275e004c17a84a30932388c792c1e31e5a3c7c762c5ef1e25388e074848101aa1162251c4010d76034435e81a9006611b42514e1b9ede4d347694c6b9f5625a61a38f2488d703a4240801305ea01947a6896928564e3ca0e849911f611aa4b4c0131e9a10b4074848105ea3cd44b4941d093212ea4b4c01300ca50fc9f78ea88977004c7a684010cfa1a142ed80e90902019447d84a31e8e1b4c4df846b818a1c8441087b3297d115600986c30d7a0b5c76584551e7a3fc404a935b0352009408584bb00261f5479e86bd012a06a40858eed02c250a403284810936128424f8fef1fe63fb41e38f8688ab0b5c00986c30d7a11ac4b4846b08aa004c6fa8e1b0d760b5c635863e9c371aec16b846b0c7e1154a77807306062bda6fac6bd012a024c04c8ea91f123d0a635c3152a0911ae22a80130d7a19f434384a1093e386c2358f4528a64ebc79184ff09c237d41c78c6a9c37004c25088fb093e12040688ecb05ae019470c808f018a1c744188707202511ae13a846a987f1384a48446b8026126c2358fa31c463d0a235c013094223ec2408ecb01a9115676582d700261b0c35e846b1e7a3fc404a935b0352009408584bb00261f5479e86bd012a06a40858eed02c250a417a80650902126c250849f1fde3fcc22a8fec88d73b2c16b80130d861af47de846b12d33d142a9c09526b606a4012810b09773f2406c446b9d963ef400986c30d7a11ac25d94551e8202549ad81a92a0a042c7e444bb8d763b2c7de8e1b050a004c17a80650d7a53bc97084bb012a3cd47a18483089e23cc4b4839128ed12ee35d86bd1d963ef4a7792e100e611ac16b863f1c36023c009806529fa036447d8c3f01f6031438e88310f8e12ec7d18ec5204912ee3228ecb00260bd422784bb097210dc81a85831ed911ae35d82d71d963ef431f86451c36023c00980650d7a100424294ef1ffe23ec06280d50e3a1c8441888210f8e1ecc2a98f47204202542354ecb8026039406e80e91ece3b2c9a68f449f7b004c25088fb093e126c24080d11c36023c03286bd018a1c74390883110421c1c39990131f7a3d14a2993af03523c8c07f810b09c2524477b50138026019435e8f41275e06a478e810b1de2402601e8fd582c201e27dec01300ca1af406a8f4320424ebc0d48f1f01fe042c27094911de5388e9d794e89c370b5c00986c30d7a388c70d942b1f863cdca0a809526b606a40858fbd2a0a3f2607a80fb03a53ef60098f37275e3c4c35e80950352042c7738161007a0bd4032849b0942127c63a8fc51c32115622a8f87885a138403d84031ee74da43834b8d80261af435d8f3d1f7202545c64e1b9c460b5c00986bb1c3653bc31f807308020c3c9e28fc31f263f240488483086e538447d95229c37388c16b801301a2126c250849f1c3231d447d8e1a9c47037407495009c370244240801300ca031439088210f6603547a29453275e4e1c7914e1980261af435d8f41171a3ef263ac0130d7a1aec7a18fbf171b4f040d448fb83c6079c79293af1e8d03560328091282d004e00980e501ce035447d93c693430b8c9aa48fba6b20352225c6bd0d0a19f435d85db1c310356225801301ce037407480d50d7a1aec7ee8ff1206254041b3948118ee40a42f7901f093251d2376d3730f61035600980e901ba039c06d844b0d7a3f747f88ecb2a020b5c1b3809311f6036413a849f0d7a1a1433e85d718e9004e06a801300165024009c0131341066e1d08c2a8027066c240801301aa1af435d8ff129163e9c5c6900f25c2407c24686ec971b066c009848b0922407ca72902895ef51aca3449cb874251a24d0c19b00261af435d9031091e2684970901e91fb4ec47f4445b890252f20cdc0d50336002ca04819b80263fc422d819b00260354225836711f9267626e857a91fb1af463d86bb18ee1afc360865f292a40c2392c6491c45116e392942b00263f0a0cdc01313960234032845b0e4a031438f88330ed61d0c4ce8ff100260354225808d0d7a0d9c47e819d0336004408181ab051a0a9415482a71dee3b2c7c3948b00ba0334059499da8563f0a392c013139602340328725018a1c844108761133a))) (q (ReplayFast.packedGroup 6 0xcc23784a32a0e3c8a0d2c0d5002601947a68f3b1e6a124c07381a52a2e0f3479f84292a461bdc0068266834b004c24c84bb1e89035635d86bd25c2004c032849b294e545c01983cd26323cfc79d8f411e6a3cdc020842901ce01f438388310eba4eea05ec01305ea03540d2942b1f0e4ebc79280d5034a50ac7c386bd012a06a4085845513924ebc05e806508b2402c78f8ef31f7e00f40b0808f26ae0314240931f29ba408222cc0d5034a50ac7c386bd012a06a4085845513924ebc032809108b2031424093e9091a123ca6e903888b3004c17a942b0d0e019438e88310e0e11642f790091dcd116638e88310e0e01948048efe834b02f406a845500261af40d293af08b2078c47d94df1e39116622a80d5017a06949d7845901aa115405e81a50aa615d42478483206115d67bb80910d7a02540d4810b13924ebc03280c50e3a20c438385750e26509c7878fd51dc51c4e0488065018a1c744188713054a004c17a932b28d64ce42278007043a0d1c0538f0b05723a9a2bacf17068e3e5a2a9d3af1c463aa20d2c0131e9a3e1c79d8f431e823cd4048848f034a078c47d932d1e050696073801300ca031438e88310e0e1dd467d80e7012e004c35d81a500620a8415282f30c963d120d2c073012e004c03281a528b601e47988039008208ac01b83cb1e7d0696039815d1f7502f606a845500260bd405e942b1f0e4ebc4e4846b1e4a3e1c35e80950352042c9d7840127d201942a981a51f7e3c7c779808f007a0584062871d10621c1ca7b807a834b1af404a81a901fe4ebc00982f500ca024434380c50e42208439985750af615dc26e8587034a05422bac0650122031438e88310e961c1c00982f5275e1a1c35e80950352042c9ad81ab1f9215d43e485ef1db6386c1d081fa8aa73e1c35e80950352042c07f93af08024fa400982f500ca154c04880c50e42208439986870e6a17bca5194911dfd1cd60328ee7187e3f12343cec51e59154e0328fbf1e3e3bcc810808f02c213849cb446b9fb23edc2f78fe8817b035422a801308d64ebc05e88fb171a128c7e440bd88aa035423586bd012a06a401893af139210049f48553017a15ec2bb85870a0214140d28c6b085a53dc8188fa70122538c71140bd81aa11542358095275e272435e81a9006203fc085855308024fa40328687018a1c844108733017a035422a846b275e1a1c4e4840127d21cd4a248f77054a25a2343c6870cfa100427f86850bb6024478f902109c226424b4c4010cfa1a142ed80651f7a4cac4e1838127ed1cd623593af139210049f480652996023c9c245538d76035c70c446b880219f434285db27d2004c35f86c11e9a3cec7a1846b0cbe3d14a84864b07223942235c09100263cec07394851e95035622a80d5291611ac06a8455137e4ebc5c6845501aa11ac4df8095275e272435e81a902162e5c16e80ff00ca25a42bd84dd18ea3e4c7878ee31f46023c0b081510e5e1cd4418880d0e0e1c8c2a980c498eb035435e845508d626fc04a93af139206a40858b9705ba0194a6293bb011e088c3b294db0fda1c3ca7485538906154a4b4c45501aa11ac4df8095275e272435e81a902162e5c16e806512d23e4ca138f0f1dc63eac047816128264dc24b4c45501aa11ac4df93af13922e5c16e94c529d2088c04794db091a25a24dfc0130d7a3d0c7a08f3529ba004ca5e8f370446024479d80e711f63d1c9d194da88d7035422a948b01aa26fc9d78b8d08aa2724a0c82dd08d611625c6c0130d7a078c0ec88fb27563c1a4e4c0e501ce4ed4a56446b878e122c04886bd012a06a408580ff275e0194062871d0e3e1c84418883310421c1c375873308d6272405ecf0f1dc602f4a4849c98d7a02540d4810b01fe4ebc0328223002e00f41a38ed688d71af404a81a902164ebc7738f1308d63e4a4dfc0d508aa004c7a1948b08aa004c79d86bd1e6a26fc2bd84ef19f526fe009809111f63d1ca558f4a81ab004c03286bd01a21204250849f1d9623ec06a93af0352042c4df900b1e3a3bc4048803d02c24dc24dfc45501ae1aec06886bd01aa06a401882a302164ebc00984a111f631d48168fc3203e3f7404794b28aeb3b2c0328ee71e263f0c01e94928aa73b2c7d38f231dee11ae0b0901681ab004c25088fb1d96127c2408f431e8a03547a0445580260bd403286bd0d7611542358f3d0faa3fec04a81a9285200cc0858eed02c2154c04785ef1fde4b842378fed090212647658ff11fe610b40f289c88aa711ac5c682d11f7111ae22a86bd0d7611ac2ba942b05a6154c8028f868aeb11ac00986bd0d7615d44df809925c211bc7a08033035126fe2ba845508d626fc2a982d1275e3ef422c8e23a75e004c17a85ef299526fe00986bb1e823e1c039809705a20a7c18380d88aeb1154235801300ca1af435d85750af613744df809908de00d401983bf26323d3479a849308161edc3f6876525ae004c03293bb1e6d26fe23586bd0aea15ec26e857708aa004c17a89bf0aa60b4428285010b0e06947de8c6b085a53dc2f78fc298d728c41c78a0c937f10049f4801300ca3cd47a18f87078e508c2058f310f6e0874a8c45758cfa115434284010bb611ac00980650d7a1aec47d8575013211bc01983bf079a4c6479f8f4d1e8e10a424986d3080a26fc3d988210e423b2c06245758cfa) (q (ReplayFast.packedGroup 6 0x23435e86bb1f6e3adc7ab81af01c20e8445dc1ff157e2adc3a884531175265639180c4932314ac57b41f38d861b0416581cf03e50c3e35e8c2b165a0e841548eaa8337004c35e8e7b1cfe39bc95d83670335035605e86c30d8203544ca8f9306ce0c3c4c880b7816e09fc16349919f2e3e4c7d386c30d820b2c759847505522ca2187c9951f260d9c05e8f9701aa01b436186bd0d7e0ef41878f5501e2013c1d08c2b0a5626447d54995817a035435e8995137e272625093aa9373120c4dc40b7809e024c07b80b6937f26fc027809301ee4efa4dfc6c30d7a1b0416589c906ce26fc5098fdd20520aa42958b2c937f1b0c36082cb0d7a3aec766852b137e2cb2509c6bd08ea2ca462482a90a563f824e4c6c30d820b2c35e8fb71d6e3f147e1852b08ea2d3c4dfc27f1d5d265605e80d500da1b0c35e86bf077a0c3c078804f1206264625085770af625a62828501010d240e03481df011a15d41b382230f821c7c419876b051a1f26152875c8f831ebc7ee8f67205203aca2547af8906031407780ed1eb51d7602780f1271515d635f858b0d7a3edc7ab8fc51f86128e1d0852b0b063372187c6bf0d8602f41de86bd039e128c250857b09de0c3a251c6c30d820b2c0f9c6bd0d7e162c2ba8367094614ac5518c4918e230ac59680a103e63aaa2bac6bf0b163edc75b8f571f8a3f0c23a83a10b0632da06ac1df011a004c73b8e931cf639fc03480ef09060d9c11180c50e3e20cc3a1876b051a0a9415482a71cbe39cc049805901aa4c840798e630166040c0d5819681ab0d9c00986bd01aa12842bd834709de399a254c52b290212a2187c6c3039e532c1b38575068e3e9c7aa830f1d6515d67838f23061e3a9a251cecd1ed240a4187c1af08ea2a7a06ac6bf0b16004c35e92bb1d2e3a4c737858318e102f605e80130ae902f6251808d01aa02f435d809705a20a7c152943f2846077c14080131d1e004c74f848f1cee01a43ae40d5802615d405e830f093e0352187c6bb012e0b441518027061e18fa06ac08d01aa1aec05e809705a20a7c152943f28464f3ca69828100263a3c3aec0131d2639cc72f804508ea038c225d43d014d02f6342867d0d7602f406a948d03be07744cc8fef1f723fec78c932d0bde176c2258195191d03563ae8f3d03c623ec06a8f028ebb077c0ee89991e32035699680d48e6b0e2454e472f802639dc259c3471ccd02f605e84b289770d1c7d144b38502004c73b8e67068e3a0a05ec4bb017a12cca46472d9fe63d7c35e86bf0d76162c7f885831c2512a681c86bf09511c4e17f80d88d0f0c0406c44a98b1612a481844b3850207da254c6bd06ce520463885831edd07de00986bd0d0a19f435d8e831d1e3a7c1b385ef18ee4aec99694c6817b12ec037801305ae02f407d81f729de036499682811cd6004c35e92bb09523a0a0fbc0130aea128400984b303ee0a0474b44b380260a0474741f7893e4f3c24080bd09764e3c0fb88330e3e1ec43f480c5050212ca2a9c5d70c7512ce295849f279e120403780130d7a3a0c7498e8b06ce0f1c63d84b30ace13740bc81588967156425941f78a56127c24087c103ee154c7f88fed078e115c23a84711d7e3fac02792c68aa7120434341f78f821dac3a1852b00261ebc74140bd85ae01bc00986bf03ee0bd47a18e6b1e8a3cbc07c80ed017a53bc06c932d1bea162c7a3844f0b0625620fbc4bb271e07dca77932d0aa63eac8108f69205201a411184830de303b499c45538d7e4cb42c5840105ae01bc00985532576526c29580f906ce407c7b1890301b1154e35f932d0b160b5c03780130d7a154c1b38e831fe23d7c07c8583132a03622a9c4f31da107de25d938f0902128424f80bd0de2154c0fb8f6901da514a2a9d01f01da3d8a0fbc3670aa64f3c35f858b0d7a14ac3438c7b18e220cc2ac87b102f6284c0fb8f611ece0f1c259c4b308051bc67f880ed1ebd1a1e3e0876b0e8614ac3d74553802639bc0768e928977004c1408e7a817b127c9e784a109024e3c06280bd0976154a2bac2811cd5154e240849f279e031439088210ec2128460d801315ee0a0495d44bb85ae1aec18986f10c75128e00981a585023a0a05ec723101a1fac38f88330e8612047dc8fbf1e6e3f0c7e28f570a56160c2b384dd27a1004e05e8013034a002a22ac80d0e590696a04801281ab1284a7740bda6b2004e00986bd0d7602f479e8095035200cc06a846d1fdd035600980bd0faa3cf435e80950352042c776816108aa2724a1482f5012203547cd942b1f7217bc7fd81a528ae07947f9846f8942522a0d2c481091651547f640d58122004c05e87d51e7a1af404a81a902163bb40b0935b035611544e49429202e1c24419871501aa075c7af8ff1269a3afc23a80a481ab115405e80130faa3cf435e80950352042c77681611392405c38388310e5e1c7404880ff00ca03140a88481091a13742bd8ff2817b115400986bd0d7602f404c80d5285652d40d294d711f5069635d86bd25c2026400981a508de3d020d2c6bb0d7a02640d2846faa3a06a222cc64b0971069600980651e764e3c7a680e70926031439088210f66004c7a68493297e3d1206ac6bd017a004c06a88fb093215ec2778b8c81ab1aec35e80bd25c2004c06a8f411f3e4ebc7c440d588aa02f406a86bb0d7a02640d293af0352) (ReplayFast.packedGroup 6 0xbb607b806d042608649f8857d061d03569d98fd880ff02f405b801100fe035422d82ed091e1afc360865f03be0234009846b094639dc4cd8fa700da03dc0c4864b042608649f8857d010e108c25e87cf0f3e1c9c4dc8917070a2742251c0bd016e004403f86bf0d82197c06a845b05da11ac25180f703124ea2251c0131d26192c25180f3096605dc9d444a380263a4c72f847518a60e146d3446b8d0a19f42e993a719f9116e0ef808d1fd23ecc8188069090603bc062871d10621f1c07780131d3e03dc03681890426086481e93f10afa1934187c087084612f206ac6bf0d82197c0ef808d0d0a19f406a82ed0ba64e9c25142ed8d7e1b0432f86850cfa3f742e98fe50c8e14a49ed41f780261aec73d8e9306ce17bc64c41f3893a176a06ac39f0d7a004c74f8fe91f6640c407b827f090603bc7c782ed01aa3b4c15282a727f23f2c106845b0aed01fe05b80bd00fe409c81086d3204e3f64342867d0d7e1b04187407f83e602dc05e846b03ee01fc342867d0d7e1b0432d85d3206a192467e9509070a3942235c991207107ce05b80bd0d0a19f435f86c103e63f6481390210da60c3e32d85d3204a192472841f3817a004405b81f3061e07dc342867d0d7e1b0432d85d308d640d432484a3a6ba5422235c6bd28e50c3e0fb839f03be02340098e9f1f66062403483471e5a004c74f806d012e1aec0aa803105420a949a042ed9f1e038415680d483ef3fa47f0807f8a5601fa0f9c0bd002207cc4df872e83e7004405b80bd03e626fc0fb41f3802626fc73d419b854e2cb206acfb300d24caa008c6bf0d8602f41de80b703be023400986bd00223a3c7d18fd9204e3d8c03483a101d6066c04b81f320420354176857708d61d4440687230ef60314a3e945085db12042a940d59fb23d8c075808d0d861af435d8ec7039e03540d780d7158a2afc2bb86210afa24520f9cf63204e077c04686bd263e1b4c0628ce918721c740c988310e9607fc2c1901e83373f647b183a1204e1afc36183bd0d821aec7df8367186630e430d865f1869004635f86c3017a0ef405b81df011a004c35e8011033607cc176830f1eaa39bc7b7804f01e2128c4b444a98b5a38da251c069289a025c35d80d7053e3d9c15280ef29d50c3e04b81df011a004c35e83a101d6128c7d98e770dd20c3c2bb846b0ea2203439180c500ce4f3c9968f0e861f3ecc342867d0d7e1b0424e865f1f4e176c18744a381d60e8404b81df011a1af403484a3091e031438e88310e9612a42a9846b0aed154e03480970d76035c14f82a5265512a60ef808d01d601a424780c50e4220843d983a100261af4254857b09ba0d1c733932d27923a2a254c09700261aec06b829f054a4e52251c06901d60e8404b81df011a004c35e8e9f08b615dc2358751101a1c8c062848b29a911ae2be80f1009e4f840ff445b80d2025c35d80d729da0a7c152932285db15440ef808d0d861af40e780d501ae15dc2bd857d09ba0bb47aa8f6f289a3aac03480e1018a0d1c3908f0710424cb43d993c91ec10bb60ef808d074203ac1768eb3035e21fc22d42ed83be0234034845b035e3b4c2478347018a3a9c39082ed10420f1c3d9840a88b71af435d88ba83e702f405b81f30d7e1af43608f6f1ed214ac369865b0e4a3db20f9c6bf0d860ef435e86bb074207cc2948ce319d2186c9cc8ce483e740e429589ca83371afc36183bd03be023400986bd1cfe3e5c7ad88fd13223f840cd804f01e207cc4b4428d80d2099a0f9c0691eb6025c35d80d705463f7410d86f0833701a40ef808d0d7a3aec06f80c50e4220843d980d501ae15ec26e83471e2e4cb49e540d5812e1b0c36086bb26de0a7a008c6bf0d8602f41de80b703be0234342867d0d820b9414680d5033601b40f9809301e2036424e865f279e176c235836708b626e438f88330e861dac25180110a520672251c2910bde3dbc1d08c350c9a40f2235cfcb1eae3f0c1d0830f8c9633f20f9c0bd016e1afc36183bd051a073c0f983670d820b2c294830e88b7532480741f38d7a3e4c7ab8eb700d20e840d78a130a762ada0cdc0130d763a7c73d8e6f0bde0d9ca7f40d5817a02dc35f86c3077a03540f9819b120612a47d5428d8d7a1aec235943528fd02de05e86c30d821aec05b809705ba0a7c151802704560b3c14680f301b2127c342867d0d7e1b0435d86630aa50a3605b82dd0d76025c14f82a5017a077c046828d1f463f647b18069074203ac22d932a851b02f405b86c10d861aec04b82dd053e0a8c11582cf0436009c15281df011a004c22d828d0942036407885751cfd0a3635f86c3077a077c04686bd051a15d407880d9093e162c9e787c11f4e3d542518faa8f8302340ef93b90f8115d60098e771cde4de403483a126550a3635e86bf1eb63f84295858b1fba160c66e8c71070a385206ac6bf0d8602f41de8574816f02f40ef808d00261b0c36080d51d1e3e8c7df806904460d9c5a780b705191296077848701890a367df8fd900263a3c36186c105963b1c15480e1051a1dac419871f018a407c2428b292016129423e8b27088240025a7cfbf06ce004c7478fd90d861af435f83bd1ec60e845a780f1009e2e3425089698aee15ec0368968971b1af46158c3900263a3c03690210abe155c614896918592d3e7df8fd90d861b04a3c4a1383be))))) (q (q (q (ReplayFast.packedGroup 6 0x29a147c08f051d06660468198833b02340ce440780d6101a202c06b0809028e04580a2880701ac201440b80d6102a204c06b08110546033815088af024422b40a581160292054c08b01510a46047829088bb024422e478b905220723b9c8290fc11dae41487908e7720a439d476590521fd23b0c8350ee51b9e41086e68eb720843fe475790421d5a395c8210e551d56418947a8d7f20c435f4751906220223a7c7a90f4d1d2e3d4879c8e8f1ea43c5473f8f521cfa3a2c7f10fb11d0e3f887bc8e83205c4034733902e1eea397c8170fed1bc641c86f0898f1e7c263472d8f3e2042393c79f10011c963cf87ee8e471e7c3e747218fda203a38fc7ed0ffd1c763f6875a8ddf20343774715901a1faa37cc80d0ea11b0e41986c28deb20cc3d646f390661d52338c81f0ce11bc640c86708a9f1f942a744c78fa6131a377c7d1098d005e37c80168dd71bd400b46e98de6005a373c6ef002d1b0e37580168d7f1b9c00b44a381ca01942514181868201740c0813c8cfb025c9734675812e4baa15bc097056d119e04c84668177024c05d45bb8d2a16ea1a1c697068511a604c846888db026423646058d761812136c07104d90a8e04b82a28537025c14d429d812e0a7214fc097053d182604b92b48543025c15045358d7a14d2303c6bb0c0d14de35e85368a731af429c45338d7a14ca20dc07308350566037815882b701bc0ad408780da021a059c093016502e604980b882af01bc0ab45b98d2a16e22e0c6950b8116f634a85bc8b7f1a542df46038d7618222f8c6bb0c05068e04a81a2834302540d041a7812a069a20ec0730839107e039841e883301cc20c45db87a64b3a2bac055258d154e038929c8027004c74344bb802639fa259c0131d0512960098e9a816b071c05a415580de0552251d38100f105560bb815482df01bc0b7934e82e705cca20446f8b4600da0bac06f02ea0552235c46b035e06b487a446ba24206cc8b6445381d60e84178445190421d841464421a73a1daa1c8c2a727ad0bd602780f126a102d604980f301690bb62c3821484cf01cc21041fb8aee15e4264853883ef3dec3a241a98e8e1d9206ac79f0f89031641887408023035400893af002603147478fef1e3e09e425d419b811603841568045014503169d780950d8619d435e86890d8202440fb806d04f209fc0cd80c5269a03dc0c4935b03520b3c0d581bf003a3ddc1a1808703f60e447578267073e083448880910d7a078c176932b090212342bb83471f550bb607083471d65099e10c850b06c507ee0cd8f0f1e2e3c2c7538ed71d5e0874070804301464edc38b40c5a75e066c0c880c50faa3e6c7af8fcf1efa075c0759319043a02440c882f501fe042c77680492672099c22881fa818b1afc36183bd0122064417a8af708a64ebc0cd82ed018a0d1c7aa41fb802e2eb43b240c58d7a02540d4810b26b606ac0f193af03360e4407583a1018a4cac38e82a510623ddc3a581fb02be3b7c1538ee6872351247cb42eda75e3c1c78b8f0b03b203ac1d0932b054a0a9c7bb8f1283ef004c74181f701224d6c0df81ab269a4ebc0098e7f1cce4df472f8e6300ce078c02182ed01461c54419871f13723a4a176c013054a0aa47bb8e7a83ef4ebc0098e7f26f2399c73781e30742503c731810102be004c9d78e6700ce024435e935b035607ec3a7875110422034399872302a2031426e8481091a15ec74b40d584ea03520d2c03307f9035600981a500220a0406a419b80ce01a478740d5a75e1cba008c0130022035413c8e6a81ab004400980d5002209e41c8836705da0044a1581f708d609c40098e7f0d861af43608e73058e066a235c01308de4aea0fbc0131cfe3a3c35f86c11d3e197c0fb4391802250ac00982791cf50bb613a8010832b00d41fe40d584f23a0a05ec42b27bd01fe9e6829080231afc36080bd00223cf47a18f3b0122035403f8f45090603bc0ca8f4d0cbe192c7a68f3500d2004c73586850cfa09fc79885d3043a394499c83912a11065635e89c880ff03540088f43012202f47a393a31e7a23ec79a80691e76004c7358f4501de129438e88310f8e01fc0c48f4b0c9a0bb203fcf3d11f63cec0348f47094a1c74418877501de0e7c03f82f681ab00447a180bd1e761b0c35f83bd1e5e3cf479a82f501aa114c4e540d58122035403f8f4481ab03ac0ec8069264d02de04b92b680ff19347a54011817a1afc360808d00223fbc7cd8fcf00fe02dca1d80d51fe2197c077846b1ff61a1433e81dd1e324cb42ed94c1032a5422235c0131d0609fc7be845b843a0c3e034933881ab035405bc6bd13923e6c04689991fe612347e780131d0609fc7be821d00d23fc4077933880ff004405e8fef00fe14a405b40d59fe614ac05bcffb1f9e1a1433e86bf0d82196c2e98ff70c924f6a03fcf9b00fe12847e78f5f01d607547cd8069011a3fc424187af0e3a20c43e380b71fe21af42bb857b0afa12f42758fed08563fda05bc64d1fed01fe7af81d5011a3f3c07580691fe612340628723101a1fac38e88310fca14ac30c86bf0d860ef435e8ff10b161cb42c18cdd18e238542b386a10dae20ec41a879710364a7c2f883690ce206c423984c10a9d004604680bd0026077c05b801100fe3a3c7d18fd9204e407c034848901de192c062871d10621dd43e380d50312) (ReplayFast.packedGroup 6 0x2547db8289201e402480590ff221a057c435884f11fa098c434823d221d403e1ae83550056006c09e8fb7019e024c1b3839d1f45402e15482ab037247fc13d91faa013024c04a90e305520aac8ad827b22a940161c792aca00344f4155923e9fff43fc8888347222d3fee0498097225206cc8c14ff785560a9c8984ff3904a1e0c7a84fef8126025415582a722293fb689182a924613fa62c785b09f6f025c7db8fe9035e06cc8b24fe99f6e024c04b90eb035a446a7f2c20d039d3f864ac854312a13f6608e81d09fab3f547ec83b122953f767ee8fe1109e04b44324fe1824e049446a4fdd909221ec095888a9fb344fc87081af22813f568a38367227d3f3e35292f29f973f147e4c89b0a9626227e2c375012600ac00d809506ba0d540a181d08bf3163c144844f0bf13f0e0498097012a443c90282a9240d3efe1ba8093012e025416283b9039d3ef637f864e9f77184c1654fb98e821e6a7dbc093012e025488991fd0372456270cc48b1c313ece2c785dd0b613dde7d18f769f5700ac7d3c17d28153e5e34f8f969f4708d48b481b322393e7e7c6878e9f374bb441e4f779eee48027c9cf93069d3e5e1a786b31f271c0c4174f8f813202547c4c4c90a713e1e1ba8205039d3e0e0498095040e073a7bec69f06460e0497e4f7b812602540e74f77a2ba06e488b4235835a06bc8774233846608d43484f6f811e1f8a7b6c48b078e102ca36845c9ed3161c2bc4f67820e3c0a7b1c1472a293d86048848d0ea93d7e0f393e29eb708741204f5580ae3d527abc47108fa44e27aac0f5056a4e2a159c2d105663d36115829a86d30da4a37405380a6021a7a5c5e10bba350a710c53d1c4120de41b88229e8f163c9594f458bba16d47a1d2b10d613d062a48da89e7f163c2d94f3d88ea11c48784f3b8a7e357a6bfc5491afd3cde9518f358ca23cc637f882a9e5f3a0c9514f2d88ce180a67dc0f321ed0d4e242842d19f610221a5c34b0cd20d4a792c64b100317bc4004f23807611d40524f1f80ba050a78ec5cd04d9065e0ee8107032d3c6699a80a28c4b17bc3124f17812e0b6c06c4f138202041c8714f0f822e4c5a785c3cb00b64e2c30a83fc9e0f1b0c3844f0380ce4e5a77fc21f05564c1277bc0f70316021a779c0cd019618fa210c2f108424c12778c21f054e0a3a776c49308093b9e9cf82f29dc7192c17b4edf8222056a76dc4eb093a107a763c4971d8d0afe15f80f527153b5e18b87a49da70a2430d925685870b0c0e383429da30e3c98a4147899214d20a0c147003a0502766c61b0dad0ade16e82b69d97182c3684ec787a6106a3b2c5af0eca2012762c6db0da13afe19a866d0b650ffe308866287eb0fd401083fe9d770f341fb4eb78e8e0cc2158c38506dd022e045808f05613ace12e83429d5f1b7c3684eab863a0e241a74ea98d1616ec2dc8061079e0fda753c799062e0d9274fc5510a6917de30d85f69d37165c2f84e97904a1aca749c6e10da13a3e2cd8599006d3a2e048808f0bed3a1e4bf858a9d0737dc1d3497f84160362158c2eb0561256e4ad854912fd39fe33b86049cf7165c2dd4e77863e0dc2739c091011e39aa737c8270d6539ae2c785f89ccf01a43db93dd267e4f8c006828c9cc7024424787549cbf024c07980d89c470f2c21f84189c37388c0ee8e1a9c47388c8d981e52429388e0f181df03ce46d270dc1e103be47a270cc3c7085e37d62028cfb9ee601f2674c04101ce10d403e4c998b3a17c263dc11102e915ce2b984c90a65068e29781a298eb191c31144a3874207642514c6b899215b429948fd8c1a23f2400c2a7043e200261fc05b271530ae01f807c91f7190447d863e88df16942374c1b8b8617243484bad85aa0c621ebc3d707aa1a425cbc08f26c501fe047836700fd2e360c68218969f016c1ddc7e107ed0ede1dd83b70da12cb610e828c964f13cc0ab4af78886021a55fc4870ea9284e01d843308fa01ec99a80a493a31c4439184bc939705dc10949c9a5f60e924dfc5970b710af607a8059057a4e2a4dcc36703be065a3e9c21f051e1f4c121499b8b3a181a4ccc62d01b12646084815a92d3055c0198418922b0a3400a84049033128440c49118c92188a481c2e3259123f62cb86068e571cac38b48fb8b3a175a45dd34503f921fe24e841890730c7c1b5483588fa0292419c3310f061e8c1d248318e0e20a69bb828c8733032c1cc42c185860b04368482189d61062228c64908a1207e3aa935e903b1d54a54445185e611443bc481b8062098a40cc2e30c8113be2778158902f04c422a86e89023181c2cb85a504c5203e96d807c901b127c1e5841a90131a5c3498362900f1f149f542c98c1e0b1a162c2c90d9e0b12400d405051d1ffe3e384b68ffb03cc9c547f785c603623fac39f07291fc638186708fdf0f2c1fd47ed80ae02ea3f5d4b700f91f963a783a68fc30f441e786908fb307843aa47d58f1a1e023e9c7570ed91f4602e87d08f7b038402282ad0f7902d602b80b48fa30d040a147cf89e610623e2d3d508091f060f093528f7b022c9d0444b8116112a3ddc69f283d1ece04894b28def01ac37b47af811e4c923d6c0e929491ea6243944e8f4f02447c1479f892a547a3cec48d270d1e5e0eb948e8f231214a57407d80ca01f203cc06500f101ee032807a832f02340cb40a78116)) (q (ReplayFast.packedGroup 6 0x1e9a3cfc1e70f3d1e76035879c8787120c1e14f1d85c23c72991c38926053a6e3068e9a9f870ddc7e1460985b2182298fc08d011e39da98ec4a126370b7406c5319893a13ac71152fd85ce0ef297dc8cb0a92234a976c68d0bad4bae2cb860d0b754b9e07386f6a5af059401e84a28c7b126c16e85ff0c791bde6fa86f695a314f456852d587d23cfa967c4c109c92b462a5854915a14b2634e86a11ca538e62ef85e31c714b1e21692069a8b177c2ee8d44a56b00ec95a502582324092960c6910fc24aee2d08036a56f1a6c98d86d487870f0c23884568cfb08b433e52b581ba3c6403c43ef809a10c42d683ee8aef12642988576a3b70444a05463b86f61b7c8ed46398c72035c31d52b1811a041c0ee93608cf319e433984fea53b14d4a8a47058e0a1b52942c75f051922ee0eb80e5007a22ea7adc52303311ef615687bd250a0e7c38b87571eb60cbc1b15285855a028a430c8610a922162941c2eb0755481e9038433086a4a4a0e4c1c90da1495e21a8ffca463075c07288ba8373023c11186c28087010c06f81b8a3ff399c2059185801e434600a830e805347fc014807300da461486390d10862434a8c2c06d230a447c8675185884e10948c2521588624342906c07300e21aa42eb511f8856447a904cf310c9d22ee0b188bb00f147fe9048435086647fc0399292a4170ab40535209a3fe00a40399207a50610dc94252058c223f82901c82b0d6947fe217842d085200a494651fd8e16136a8fdc289253d47a6039806f0d1619fc27f47438e8610e241bc8371081476e30986d0a3af0e5485d444b808a112a8dac69f23634db497a518580da4372829d0d508ee414a8bec4dd0a3145b645d945a844f20943c192f48053108c014801907ed089611382250de1447e21390caa23316542dd47438e8620b22ecc783066d17562ec867f0ba91cae007840a837306e439541ad835a480c0d9911e835b06e40d69118a2b71a6c36a515981220f1ca318456a2ab0e149895141878e115a7b3c1dd1ecd44fe3c18330a25308f42da472b814a1cac0984df5802a001c6fa5121829605249b0511d8c2a1b42419c31d1065446ea3282f2a22f41cc0af905ca22b0d6c0a1511387124c0c888c3a5221f1d3c421510d8f060cca883c16302ca453a4a2c9410a86251287fc5950bad18062ff86010ba11bde37b828ca07b07740ef92fca073045c08681cca06b13cc0bd8156901f12dc078c80f0f95013e02780f1010d40c62ce8602a05b18d42ce85d0a05303340658642a04f0f3423350258a5e4c5a810c52b0339407e03381e50fc5406e1ed8690a02f14c495e466180be0ff232ec65d0d8e198227bc11509ee056a176c2ed0c453a0e74186b4a02731942a48c52a01f0dec0e781d302164c5a805c49b0bf60f6c2344ebf9d7e14fc29e8d609d7f37042a48d7c93c306441b648c391863afc4f0812b15cd3afe092812d1499230e5008a93024e2fb23edc6e325a91f5e1f387d709b619ac33785b311860cca3ebc7d70fb61cbc3a38ebea0130f9c7ffc58f0b5d3fee1f285e10b5d3fbe2f9933b0da93f9635d933305c618ea15bc59711fa0adc2f84fe18b2a16e275dc5bb0b72018475d47658b1e1d942f94fd987e20fcc01b41a5803a06927eac389074d3f2e02d80ba9337026404b899a9f8b0b9c3284eb78b1e16c43fcceb70ff13f0e04980970c2a09741664fbf8126025c18289ab849e0b12418c83100f923764d585431311224e46e88929f6712ac3274f878132025429b495d92ba442c238910692bb11d423b91f09213152c2a689509117222c2a4888491c315247f048df8c221b4246ec5431115227e04980951f0d224630c86d690d718ac32d421586be3f2c10a889110d60d5444f835d10960c8c34f88b1113b04ac987486b860a22741b98093012e0b2c162860f0c2a08e446e835510d6238246ec23906aa1a7c35988250fe61e0c7a888df1f662372461c72f0f0d224610a835f1f96024c04b88a10d3e227448c8891104a1ac42ee83051212225e12982c491230854450835f1f96224443e8783112d22761b98093012e0c347dd489786ba0d5442888c3063a049419948919f7e08e4448811d0682230c19ac31d28660cd2448c373109f024c04a81d0842b0d7c7e58215109d21a61ba8093012a3f92427c35d06aa2144461831d109e21f409294330665213e461831d012602541ba92a3104a1e0c7ec8332842b3f1410a42ed8e421f8a10ac35506ba0a947d580990126006c04b802d012a213c1dc83b1042a0bb414488691fde3f0c13882631ffe23f4050895c90d300ac00d813d01260d9c7ee90ef0552462a176c3b1077200ac00d813d0126025c04a82ed1ff63f7487582ad1faa46148b9834704e245f2176d1132362482c9068347055a48241389204842b024c04b809510f60c8c10a82ed06e2444c9058799055a0c5c7a842ed854a026400d8097005a0a247f788971f8623f413142159092031c10a8099012e2274447814d05da0a241b3889711fa21a2176c0c70132025c04a91d705da14dc8ed852b1121227604c809718d62274448838f10d223f444b82890a52494a434c87b054a024c00d8097005a098c44a823d1fda48aa427c35d06aa0d7c7e5884f10d121aea198f5090d321ec7ee943306c9213e015835d00360d5409e82a51f5602640498097005a) (q (ReplayFast.packedGroup 6 0x511aa84c48f08ad541ea5180d8aa070fa41f38d1caa031f5419954ff8a92360aa7ec3892837186ca0d4d498666352427154fb932a1c542b347d782561f5a888c2eb222153e618e812b066553de0c881cc9037017440d54f58a76150c5af54f3a6464be49fb535ba6b653be2c785f49d6f0c7411e8eb6a6034c04a76ced7066553ae2a28d5aa9d329340a68daca9cf185c36854e5839a073ca71c05702854aae95586b2a91f523c6e554e1822a055aa6fc2570b79526e30d949a84c304ec1308342a9bb1ff4a6dc05b03a1536630d93a8a9af0bac328545d87e616f2a20c18d28b93746a208dd09b1315246c44dcf825628e25f5c5430a8a2f4a5eccbeb0a922f626c5cd8b0a8615146b14d8b9b9e15246c554d5893211a2a69c69b0c361c12a68c5451abd533e2ca94c8a9871aa4a6154cd84d2175aa65c5950b79532620893c8a98f184488c54c58c221702a61c4110bad1ff60e687fd03a135d600f803507ed35666ba8d58a983343c2a28d26a97f09642e054bd85d61bf2a5dc31d0d3e0d32429c02910a552e620c85d493ff27fc29e89fca96f166c12585be928b00a44a254b58932529aa59c5d70ba209ac31f54ad8a8a2f825fed4ad17f952c630d92b6a95f4e2c0e954ad8a8a14ec5eb4f7b818e08647bd54ab839a07440798218a9530bac1d2474d82621d340fe54a7879a11a2a52c69b261d456e30d915aa74b4e9423454a384120ef2a50c6111d89527e88886d69f7b20ac25585e31f79526e79a8840a92b175c2e99209893e1062258c4b10bc648244205493a7520e248884b7596ea14fc5a852b3847a1774894c69b225135263c187de9a7735242ee85e31a75352671e85e11a9144fe175823d106544a642092b3104a19b489f4669847a17747a291290cd21fe2a48d40b09fd523e2a2853b1af5523630c865aa917151429d8d76a90f0e249e15399824a07bc9cc548384ee17525fecbd90a7e2ff26c6cd8d0a7615146c04e15863a4c3a6c6cd8d0a7e385266ed483196e14fc66e54838a76151465a548180be0fe2a3fc59b049616eaa3ec6a90d212bee13485a1046d2b76a3e8add0a8a2beaa3ec54d0a8e362aa3dc49b0cb951e6075845aa8ef0e24a3ad2a32772208c2c09473a54e4c0a57ccaf90a8a151c56a4ab9a8e632dc2a68ab8a8e715142a38ab295f3360c2a68af895fb51cc6c6854d15f951ce2a2854715bd51c6a388a9197b2153454854718a8a151c5444a9397b6153454953a58c224e929f8c61127e136e629f8ace95cb36e429d854115c936e66dc854715c51bf637e86b0a8db14fc658546b9b7a14fc6ae54699b8a14fc6b254639b7614fc6ad5457871220caa2acf431ffd514629f8d629ab3514429f853b1ab1514e6ae85451b9151466ab85451b71513e5f4853f17a5339e29e8ce69577152c55d4af38a962bcaa26c53d0a9235daa25c53d0a9235ea709c53d0a86384a579c53d0a862bcaa21c53d2885512629e85491b01511e18e946f1d2d510e2a48bd69aeb14f42a485431ae951062a48d8c9413049c504543f8ce619dc2e8543d8a9a2d2aa1dcbd30a9a2a2aa1cc54915b950d62a48b58a867150c5a8542f8a922b62a15c71f0f6d50a62a48b52a84f15242a58a88a84715245ed541f8a922f92a0ec3150cc5506e88893a8a833511c33154178b1e0c7435193f70f0e1e0439786f109aa3cfaa0ac23d121f243c9515413863a50ba675c54319d50cde35988250fe61e0c79f84d9066d503e2a18a908d0f0c54343540d8bc24022a02c54d1ab550062a48ad4a7ff0c4c99340bb80b202ea9fec2e70cb94fe611e93f7863a0cc280dc3d920354fc636d8658a7df08f419b53e984ea196a9f0c49b01b14f7e56993db159e151457253db8a8e15346ac4ad38a92150c2a58ad2a7ab2bbc2a68d62a7a732c42a68ab4a7a3357c2a68aeaa79f0b9c16353c586124f129ccc38927314f3624d865ea7970c2433153c98d5217429e3c3d3092e11a23f2c7e510854f1612982c6921f0c7448745d98bb21aca5e6c5dd0bc22f329e0c3090cb9352e2ee85df1a954efe3cc93bd8d3639ba9ddc3811e5d25260148948a7730e2479753b7806600840a153b583d20e9a9d9c6930dba1b429d8c4cb006d4ebea1286b2a7570c2416753a98d460e2436b52f7a5ee20e29d3c38510824bbc41c530b86ca4c2c42053a587b60f342dc53a3a5f21b5a9d0c5e30d5d4e7648786b4a7331e1497a5397893618fa9cac59527214d36182934ca7231a9c2e8538f87122ed29c4c61b1bbd279e096812b13cd4e1e30d8c148bb3176441244cd899a1a429c2c37f106d2766096812b13b14e0697a8ed707554df62f08836a6f303bc40e4ec58d263b129b7c6df0b154d8e18582cea6bf0f9c937535d8c364ab2113c22725454d6e3a0883f0dad4aa695492a2a6af00a4463535384a617029a7c2530b754d3612982cea68b00a44a05341845a0b64151444188820a0a99cc61b20094cd61c7942126674b1436b532f85ba18fa407c0e9101d3b463518ed0964f05f45934b9783be2e5a03fc1df00fd3fb67fb8fec85870dec1614ee381de3b8a7afc0691ebd0d4e074835298eb124c63a52cf8d3a4b3a905c045241506e603481b8a23f10bc88f42b78d9e0ada810c1e1204120d60718834a65b0b547d753278dbe198a509c0e314251ea607687a8a64b03aca2847a78916) (ReplayFast.packedGroup 6 0xed624583c708050eb61da83ad0da157662ff932ea29305940b19148abaf165c30255c7ab8e1e8aae7c69f2b9e504aaeac0e700f9574e34e9310a94b0c7ca5255d18702570aae7c2390505278619189e0925b0e2449655cd892608743e255cb8bfe11a2ae4c37f2629571e7c695c2ab8b150c2a38886a96f0c74a5b55c3863e0db24c5c9570a86262aae0c19128414a36214928cab7f255c4a6c5430a8a2532adec54312ad3cc679886b0ab77057c1d3509582c2057c84a55b981d203b40b555b7892215a2783cf0700f956d61918381069956cea778239050a0b1a4b9c6130dc20c3432d495792ae15244b955ad84660a8a9a6c373269956660af95aca7b7182cacc426186f2098299ec6e326792bce2a593da95cb2bcc57253538c2a4d4a905c0e12415093630a824c8f7b03743de512180ce448281ec1d520791f0604687c0a2db03948b647c58f8a0a32ad6c1d72afd01ee219804100f556ae3b1870d00f20c2e003828c85fb0c2c17e80d8ab07017c971813eaae316e4a3f8fd8aab70ddc368554580be0fdaa76c31f296f04949875419a9da55da9b1d4190cb125160579362862b1a54308831506f2095c2dd835506b21a143468eaf04c23dec4a29560a8db0e14a4f53a5812a026429c52c18d92198a5a7c095013207ec7c34301860218cc32e43158c221a5418a837b04a60c242e085bb059e1a14346867f169d41aea368ebb996a15246634e7b851220e24aac53d0a9225522ccc5c10b7616641fb44ed82ca057c83543158c223aa4ac18315296e52fc2e085b90b3239ec11c932709d939ee308831504f61702276d5b31ab255ccab895ad25a215e218ac31509da195e36f83fe8b6f172c348459b86ea08340e9431584f60c5461f8301062613b497186110d2a16ec342868d0cfe0eec00d801900be0d8c10381cb262e03642b7936e89db4b8c3088ea90d2a195c80583970b3608e412c85b7049656cc1fb8ebb065a00bc73d801109da4b04aad93a51ab113b630886570b3616dc75d8e7b1d521a54805839700224b8c125832d0d221aac6ac84ed2749166e34a8611223216ec342868d0cfe166c1dd8055050609b4170865ca0171b84331465784f6195a2b9c57301b1195eac18315187e0c4c18086111d521a5488c85bb0d0a1a3433f83bb00be551480586572b5614cc6ac554586c619643649544a98353042a185491a2956ce9ab890f129109362cd824d0b7556c60e981cf02163c7aad7c05f028556b67c79573006d56ae32c84a10c8555e6abc8d0cab5313c41eb55a789960f72964d2c91c05565e1bc81d3039e04d4acb53a3870a4e8c7a842b185120ac2ad2c54917ed568e2b68146a8db14f4a3655a1974e15245d2559f854e0e92acecbb90a922edaacdd59b18e214fc625559b8a76151462455998c561812266c6a90999565e04a8036aac71824ac74e7baac639eaacac6c903a5560630885ba826f04dc0314ce799ce334aa89cfed249244ac156922a9ba3544c6e8547b813256029d2c6111d5214cca3d93a4ab270e141b655918a861514658558f8baa54e42ed558d8a9231a2aa1c19f2a85562e168829ea97354e4a5c558985a20b5c3025583ab0639eaac3c2d1053520d60238834ab0b08ac15055838c22165c75d9562ab030f3401b446d88da16641e685be9cf7184473d557f82020542a8bd51700210f661ec84668f0b1e14198557d85c6190aab2d565173d55ee3518eaa9ecf13847b3557987023282abbc385074d558e2cb86111d36181c1159562aaeb119474d557389a2067cab894d50a7155c6299853508d2067c96847d5a7ee1f547554f938d363e4c983556f807e0d4aab6c28925ed55661c49558aad70e0464d556987965572ab3c6110542558c74d55659cb20a2465055638c0e18bc14d55618b761a342cc859b0686557e09a8036aabb0ca41958036a5571a6c955555b8af2128432e47058d361c12aacc38f186d555e1c286d9258a0dbaaaad31703a1554e6348f5117ed55461c2836aaa9f0e0450e554d8d561a42aa5c38f184d55263b5883c821b04340878690aa8f033410c5545831a074a101c20301b14bde7a8838525ed4d3e2cb860f269d3fce7f9884080ff088c03f500f92fe0364057900eaa87134429a4ba1871e2e82aa0c60f0d761f6aa9fc5dd2a7554f630d953b87124ab2a96c02b2a5954e635485d29ff7163c7fd4c158bba3052a9bc53f17c954d61e5841c979f30742ef8bceaa67163c2f955318d3e1aba97ed35d29360dfc97e5129847a44a29cec23d24074e743369202aa5f370429f8d60aa3b0e241d24bf187d254725efcbdf0a922fc2a27d443289d54b600d8143109d54ae5cd823d183954a6351952587125492a34c23d0d464fe4a79831d0e8e14843384f3b8a9236926d5cd7b0a7a3cea6bdcd7b0a9236fa6b3cdab0a92359aa24d44928d1549ea248dc4aa4b186c175949eaa43154499e551fa21e1b5a3f2c3890fca4ea2a28c0cd0af535fe6bf853d28a135fe6bf8dc2aa3b0f9c68f551b8d521a4495dc59f257553362d094cc866f08f419b53c38d42053499187698ed2138a960c6a925814c5634d9314a407480c2d853bda7864ef441e47f98ff23cfaa8cc24904aa00daa89c5430a8a3592a88c6190ba953fea7f8dc6aa1f150ca75550d8e3612daa5ec5dd2979542e20885d4a4071cbc90154478d3e)))) (q (q (ReplayFast.packedGroup 6 0x4fac851827104ea426c7f68045043e0902831c09901260254831904b217a41f483690a321360f1c0838223008a06e2831c09506ce41e41a39062a09f4cdcae146ed812e025483d906921621e7437690209097411c84b82ad214d1ebe3d7884a91670d9c85d484b819e0e7404a9081012e42b485d836712351ebe04b90ad01260d7c1b0835b0f5e09d413888b3216a0b1484e82a710951ebe04a9081012e42b4067801b005a429411193eb0ebe4e4c827909d04c60a943d7504f812e42b411180952102024c82780cf05561ebe3d791d6916700ac1b0940b20de0d6c04b90ad018e024c13a8271216a0b1484e82a7029a22cc28196670432423ab33c02b0036057c0a1905aaccb00bc00d83fcacc700d4019832c9d8b184c7624aa5acc62a942a18aa0acc7151c2a58c5cacc3068429c565f8bc2586217ec37b05f95976b2e85410a7a2a82b2ecaa30a96316ab2dc5450a9a2a9247ec097013223f2b2cc2cd2caf03d49a8551f86ee093c1634321870a547cabb41218642048419956558d4205341c483a50ee61e92b19c3852b8e55da9b6ce9926da40aa60ec6930d2e3074b198deaaa0f10b42199506ac7f1b143658662aa0f58fc80a536d885a405260acc15181d1eae07480e71fb50e8e76b83a2898f1a7c9b693f687db19b419842fd85fa541a00bc3c50d7e005c3d584c70a7e0fb2b29c3f5200d59462a68a32ac9f0f341fe563fa00e0184b1f564d87ea3ff2b25d3290149592634a86cd079a409c1fe853129b5591e074807aac8b2bd429e8aeeac871a541fa56419f1a50823f7c0550fdd58fe34a87eeac7b0fd4742563b9a5217746974a9995de04ac54c5639823a1b3434b884f1fb958de2a28d5caba33e34ae854eba9d6371ab1ac5dd1ba558ce0958a76ac630c7c1b8c28906e158be307962d8b3a18129e7c381253e0e9414293ceac5713ac2ed4a4b8d5a147251cca390a92292ab14c2530c2a16eab13c283010a0d8ab12c4a1093232620e4c6950392185461f562383ba0754832562181ce193417b561f8d9e073a8d9d1b328b5587635e86d08ed31a843b486d88e9b04040eb874cac37545c1e68010ac333d0ca065617871e0c8c1b556158c3617d2b00c4a12c014f6e2ce93daac27153490556118216043c29a560f8c563262b06c6cd0399483e047808d241d582e35494cd2bd600da618cd01071e30c2b04c4930ded581e15584770b55581606e807ca2d70b741514b95a53e0e045ca45af87ca16ba3b9c76b0ee60d3c33784e4a2c7443c7ea41af835e43ca8abd15721d106be8b581af22bd455e8ab81af22c51f1624987c49e633cc432a5603936622fc11e88e48e3b225445b82ab1f6d1c6638e8718ac030b8c31f477b83fe1be43bd55ffa6e60662afec10702a157ee0838198abeb0dd40e755f384660a6aa32c499204d069e28f81a6a3675194178514983b246ca82bc3c709161012276d14909da415a210c21f054e1082af6c055088a021aaebc37b0c1e4ecaa5ac11102ad46160288142a23703dc10c510d892e0f4c1334eab965a1d9c39385e49ccf399c8c2840496a757a429c8535296a16f25a6c60d2bad22ae033806906a10f0e32783c32a6506e60dc9284915304240ab4701825644322d5ceab16b216ac5ab85dd16a62d5438085950b7a08e4454890f162d1c067558b590b562d5c2f18701168516ae7558b592bda2d3434e88a9162e16ac5a185e116a657cc5aa48a781ce446c03e45ab91522c5c7558b592bf657b45a685ab16a618442e082392bea4a922d5d5fd13de22a458b95ff047e08ec2d595ed169a05344548b17063a3aac5ac869d1156229c95288230f1a0d44146875f288e130c26286c2abff22a458b8eab121e2d62afed5fd06ba2cd2afed5ed169a3aac5ac850d16a24a9441192a7290e2d6aafdceab16b21c065a583df2bda2d344548b170e0227bc2a1850d16a11c06260812b09b61c0495255f98982511c2d5890eabef01840ca8262abeb20943c18f51165157b6af688a9162e3aac5ac8b430bc62d5c2f08b5316aa2d6c34d95f3a98e504e11c9412abe308e448755ef890612e2af6c5012bd9540603082629d573aac5a6850316a222a458b836106be27bc59a831d16b60e24980812b16953aae4548b1716960d844f7812b0d4a2d6c18e836106be27bc59a814d2a023aaaaf6cb51115b150c5a548a991520d6c5ac48a996aa22a45a985dd0bc22d5c4568b42a86709ec32e52a987124aaa456c8ad06aa2cd2456c8ad25522d6c1c486a9169a50cc99194870aa22d4436f92a30cba162c41782e703d21d3c1d448ad8d3e22b49518823254e1e34a1985d304ca56d459454338c324ea45ad48ad969616349518825115a2d342809432915b1a7c260946f06462ca2454c697115222b412b85950b7a531c2dd83df16ae1b0436785e316860fcc1f8955d16960d0c08e92a3104a1c2c26d84bf09821a443548b4cabd7167c20a85d6abd31a2c29a853907b65352af3c49908cd1fa62b3819926e61fa2af2c59d0ba54f369e6862d0be11d0e3a186aeabc7119429955e183ce5782805c313201557860778487265556ce2c7872f0e8256cc2d855df80c251eaaeec6a30fa93e6e3518f9b260502a61e3848b00d602440ee949d286e03549c9932908ae4c140c980a888b303bc22c549980ca52621f7c47107dd576e04b82d901b1) (q (ReplayFast.packedGroup 6 0xe940a295d10f450e8e1c088e5063a02541d1814524210e8e049809705d622fc1628239268606c43c24181813a02240d7893512360e04067839501be273c0c0815d11ca024c44d83a307f20bac32692b522750fe60498097249220cc8988ff725690e8e06780c706320dec7c18d8a81bf027404488e5035e24d4067801b005a0fe4184891b072a0e041d186110c16098c06f89c687470c2445f82e70132025c1d1899f0a0e0a244e388fd0c0e26cc2c6946913a5141e1738b948747026404b80950a721a2c30389c7046b0a245ca414587022394049802b003606ac4c48145025a08d41d192f487f30fe423cc6cf25810fe604e8089035e24d447280cf003600b423588bf12360e541c083f90472098c9fb88fd0f02271c99b8e7a88d7024c04b8fba835f060404e8089113e3f220c0c09d011208541b1408980560d840c0835f019e031c00d8395035e04f41098fdd0132024c044809521c645848ae915f22a6037401d81d9085e122ca4c41af80560d84049801b012a06ba0c0c361012600ac00d8095030206be0d78143039506be1af81ae889f0c7ca0c41af805e006c0638219013202542c3850b0a6e0fdc0d68955128506b6217920683030d7c06382131fba006c015813d0132024c04a81ad030211ac21781af10aa142c432854310cd06be1af842f035e247c285892b0a8624ba0d7c09303de439406e803b1c3106b600d802b027a0d7c43e80cf0056502c1ca81ad06ce06ba0d6c0971f6e45940d69146835f024c7d19169229606b60b18848813f0a2448d409d813a027c0d682150b2a58a406780c7063209eca6341ad813e027447e8281035a085405e8097121a24c44da88b905120e0485441ad813a185404f828111fa033c049934d06120e543768930830306b40d7409f817a027a054c84b01524114153904881530aa41559098813f027447e80990126022404b8095042a06042838845138e24d47d5891b08f20e0483e90a9209642f4859906d05120a2c070848b078e077408380a9132a4d84227936b013e0662283c09d042a1c7428389308e3b02740c088fd01a2033c28386430dda1b6c308865a8ddb033c0688643137627044da861b07124312283c8fd01a2033c9ca81fb0c2218fa23cc097012a42b4459908083f7165435385d704e244620c0c1fb08f2141c3768385030209fc1fcc093012e544a0c0c0c70056006c1ad81811162063c1fc8087230a1b3c285884f15a51bb6376818111811bb61c088fd139a024c04b8289253e44ac9248799055a0c5c91593f704ae239a283c18108f222841fc861112320bac7d580c70126006c04b836104fe021c283885111f205348e391d30556441223cc21511d2085447e89330302228c144892308f20e3c49c456b84f2175a23cc0990126025c895845788f2494a1fcc0c700360d8413f8087088a17020c0c093012e225a04ec09d03020a0405e81fb842a24d41fc8093012e09fc0fd43f98702246a0fdc2c52a2622fa0f8c68325d906061b0835b030200ac140835f03e2461404980950396446c99386cf109d07c604b8281012609fc162835f04f2060400d80c7010e141c211864504263f7400d802b027a502c0f8889510f621dc424888f047a05348a141f1812602547db915727d617a439387668303031c049802b0036025c04a818f010e0d7c140827f06b6142c22282c5223646140e58fdd07f206040fd895f12462564442885d119a19340f8938087f3024c04a81cb013245dc8cd85ad0e3a43d20fdc0931e7a06020d9c2a721d9065e87385ad21e10606049809722f2462487b96072339037e049809701be0c2416240df812e22fcb0182892455027604e80bd819e0e7204ec7af0132024c04480950faa3eac06f8e1b013a410483a907109220f1c839806b01c602f206fcfab08ae034401795170132025406f818103f6025c04c90af0126411c017801b0a160fec0cb90aa83030264049802f003602541b390432106060428583fb20fe065e88f88728303025404c80d103f5037e068802f2a2e026404a81fb005e006c28583fb223e23ba04ecfab08ae078c0358099012602240158097012a027486b9055210e42c4245836707f21ec49ee939326e64f8c77f819701be42840d581b32126060482f43f98132435c1e3848b005e006c2028423084e0fe4866409d83c60264017801b012e025424884e1013a420c85783670ad6102c20483c108460fec864456b8132025c857809320a2124403580890f624f749c993e31dfe038484f827b216d027604980950f3a1ec49b9856b013a410c1b38107204115ae3ce87b50e2a138424881e3012e025483d81070a561bb41c7856a813b1e749ee849103c601ac0448095013a4f8c071908488af02640498089012e025482590bd20fa42a422b906d013a430222bc099217a024c825802f0036115c28583fb223e42e4439c477127d115e04c80d1005e545c04a81fa813b077408383c709161384295879d1eda1ec43da937328b24b4c810819908ae0544145809d013e44823eac9d30f5e1a8c04c80930112025410a89350712412c85e907d091621cc4728363063a05747f682390f0a53cc3ea80df1ecd3fb643980972152024c84d9603058a246c7d5827520c521ce04c90bd078e122c04b90a90126412c19783591f5621cc836814d08161ec43db86f3267e) (ReplayFast.packedGroup 6 0x4afa4b7c48921ed259e13890e692bf09fc873495980da03e406c4955885a43da4a9c1ab0341201e0ec87548eff030406184850906121c24490f321ea43e487e877f2219146e03680f7031615d42c390f12236146c87990f70782121421290fb011209f425080d905ba0b84875880721d1146e22184eb06be146a4a8c17b2889250e21590fa927f087424280ef0942126c87c90f5012224fc87281db061d24fe048848500d6156c49f93dd27c607940f090e118f6438a49fc3c70809083e2ad806b21da03bc01f807d0e0e4da410790e908a243f4250849b21f243d47b083b503ca078426e90e11dbe438a107c55b21da03bc01f807d0e221c8c3839369090203bca4b90f5093643f4325820f097924f601f892a927300fc70c493582b64382495c0e900f909f62ba90f1078243f4004864721da09f44954933850243b2498c0ef0c9a12f2497c00921f5156e2168425207e15d48784459854e0bca107c42d09261e44a4b840908b243d42ad820f21f124ae8788197084e3bb4a1585e4924701a4a4e830f01aa005422e491f811e4f9a418c83108a303bc2169608801b192448c808f001a43ac228828d05b60a943b3829f0e5a17ac311491980d20c3c4e1821b04460a9433a90ea921b202ca914909892e01cc3248f1721d64fac3b3872d0c4617ac9e3483184fe40fa2acd0f71016022403a82e71d463a84a9184850912121c87990fd21f201cc3bf80fd120643bc1a390e109f215642ed480b80060034418477f893a01cc2e690e921f602243bf80d921ee03dc81f843711ee43d4405962a91ef024424195228ab310442ac480b882212747b4477f8b9a43a416e863721d6023c111830f21ee120c9e390f48ab3056c27b81131835083e242820f10164f7420283c10ab243c2107c499013201c432580ef090a188c2f5877f080a4f743e584bd0afa53542bb803321c6077c0ea81dd21de439487082df01b20e6c107940a8eff0efca6a4559a8ca14c487181dd11de438222cc00f0c9603bc242806b293a207439188f6801310ac32580ef090a002420293dd08b1002632580ef0856121400484598f961162004c0150012192c077855905e60a94215848525b64e3403e828d207e43a413990e7054e43ac33e85eb18ea1d443e384588ab310ac32580ef090a1de43ba877f27ba1d443918eed081231d431384bd077e0f1c2ac85eb21ea535487c48f9a1da03bc216960921d209c4876842d0c96121407790e7007e01f4388872308b3116447bc545097923ce0be84ee91df23bc87281550222438c0ef933121dd23be0ea90e311d305f48ed477b9d4e570a229c453074207643bd48e78b0e13fa472c37b015e074a470c6130612547a46ec9dd0a7a277a466cc3107023252460ccf90702323245cc389071e30ba459c389186113c627884e70d2122c64588b25071e2d02458c38907022cca451d54f14552286aac9578913f0e3c616489b9e120aac752489781ca29a244ac89505560a9c8824895a2020aa48e3489390aa295a447c4fd0d21222e445888f14fe04ac53e488f824a049c58c488b93e2275409689e8910b3cf48ce487d90fa469423b90f690fb11f423890f481e303a4078886690f728ec0958bda8eb30f04776445588aa1d6243bc06107f921ce02d86952c9d219e23895ee832b1a5400f81948e371c6c25c48658d4e18acaf2485d93c62ba40958a9490ab279c5048a9a90a30e341d3484b98d20e0466a484998de0e0466d48459a46152468847d59a661ed62a48d208e3b10b421290ce8ddb0a04331450780524d142a4893c8517152c2a68d5c81130224145850706f204e442740898132025438e811d07f23e243ea87b50112574c376854912dd1f5647b854911e51ed646a854911991c7638e87b511c225dc2a289508f6b0a2c10385068e3b024c04a871c8f630bac5ca428b8516008a3d7d2a325de4a7a3cec257298d008e049809500461c760e585068ddb23ccae989528a0f2424445445781de1082145c28b07f325544b8853f12a10a2e7c3858705150e8e8b193228517031c10a82188047008c049802f0056006c016813f2b2e050a05ec023012600bc00d802d2b2d022605e808911b9037e35e80d1169d022606f80bd0112031c145801b06be034401784190a1208640498095039600ac88a428b81be03440178089083202f404c80951f122b9206fc35f06b6144405e80c7012600ac00d80950432050c0e58af31125037615582a922e902f604480d1005e02f4281850b083102f64b3854913110276307899a8113022404e835b13790276044835b0112027404980971236037c2ea81af042a22fc05e893507020a1c4e3828901ba44aa143c099012e40c206ec03b01ba026404b92531c3249420d7c093012e093c0c0c27505890516341868d0ba1037e04e808912360cbc06780990126025c06f82a51f7e0ddc1278fc3126a0e5416282cd13660e04184860f139e271c4b385df030205141458456830326cc04991232cca16b489b414581ba00ecb0287090de6090491c8e192475037e7d5891b00ca033c06380990126025c04a8215117e02f449a838101be273c18c82eb2422492492d913124ba4774143848b078e037401d92b081bf186404b93db138e274c1449617258a4ea2044c09d011206bc49a80df139e2394067891b072a0e040c083a305ce))) (q (ReplayFast.packedGroup 6 0x2349f193dd0fc64cfc0a990f3051a0054003840b26e213740ae815882a71014034811121c602349f192db00fe035c0a9890d084613cc4b44153806605740a9945f08461062202c07f01ae032c08890e3004a00ac06181e103aa077c87c90e521de240c0cb932d05be43f481f90ed21d209dc879845121ed09de20290fa8423156cb04903e80ff01fc1ce90ee80ff171487480690222438c04680ff0062077c10889550b9e4dac03f8481093e128424d949d21e643e487a80d50a5640841e3836709ea117203fc5cf26d608444aa811121c6077c2e290e9011a045408980311d463a8403f8c1b21e613ec87582a304ee17ac2ff90f921ea1244295892289f7077c07f803304460d9c48f93eb033a122c3af851f21ea4e4ca8a85eb052109de15185fd0bfe1a4429c84fa80ff173c9b5821112aa044487181df0b8a43a408a811301fe00cc018871504ee01fc87a876705464b34875851f0f9d01fe019821104ee13e487989550222438c04681df0b8a43a40348113022a1c54a4e80d50b9e4dac07f8031078e01fc15190eb06ce14a40ce407f80d23a8c75085eb08ba147c27d86910bfa01fa27dc4fb0af509de10889550222438c04681df0b8a43a403480330226045438a949d01aa173c9b580ff00623a8c75090f90ede43d4295902106ce43ac15185fd0bd61a4422e83c721e613f413b476fa1c64a743b3c0690bd617fc03fc07f21d51c567518ea10e2a43e4248848d21e643d413ec27704fa223a38ac4f921e618a624290f689f313e413b45cf8422255408890e303be17148748069011a04540898ea31d4226542e790f921ee121424190f321ea13e460d910c8b9f121c87b421192aa084227ac5eb054643aa108d0fd0222438c0ef85c521d201a4046821109ea26549f1871527ba173c26e862921e64344205462989ba044487184f921f21e7c28f852b257a43d22e7c17d02b113d60898111092a124c24790f921e643d427a910c842343f42e290e900d204443b3867f0d5205642e7896f0bd643f487181df011a00c43f189950e424dac37c86290da643e410884992c4a180c307829a842305740ef80ff004a00ac06c857b0af2147c2be8211033a43941c282008b9f044487181df0b8a43a403480310b9d1d9e87e811121c6077c2e290e900d2045408980311d463a84348859d0b9f0a8c875822306ce173c14885ef21ea247c019848108d1173e04680ff0ede4e4c9b59437033a124c247851f21e64b8487a45c5822a044c0188ea31d4209b42e290f30b8f171c2e786908b8b3a847518115022600c413685b721fa044487184010ece09e481f89551272078487c849921ea43dc2e288f892ab273487b49399d423a8c2db8279207e43f4249808d12711d9e7508ea3022a044c018826d0b6e43f43b3903f036643da3b3c02b004a036406d8ea11d460454089803104da16dc87e84930222438c0468767127325549ec47678056009406c81d521ca33ec7d788f88b8b43cc136826f2906439c81f893921f516de2e285b68bf7137471190f289ef09d4874427d893617ec7b1423183b625c210dc28d0ece1c8c396827c804f168430c803500623a8c750802721c2056c27b84170d52104411894b8804f009c13490e8804f29f44e6821b005a009c54d808f012243ac87a82d10456125c873895901b240fc07d90e5051a058c9bb870728b52a6e24489cd04360c3a53ec02d004e07940eb81e321f24394877849d26591e462e6879121e51bd624493e28acf065c872844307df03ac0eb821d051a1d7c3b1933f0dea1c541f790f9090e407c2c1891f012243ac87a85ff0bb64b8426e851f0acd0fbe24f84eb2c564c6420c90f521e20efc1f790fa94d310dc87d49cd81d203b44e64a09856643aa4f4c59d0bfe174a4f3d0f50bfe0a8a49fc437127d278e07580e7139b43940cb903e927f121ca4c490984f240fa2aec27521d9146e32482f6880b01cc04480d91e2e0b7c16a90eb21d243b4111828d0ece1cb448885ef121243d213ec481093a125c31390f921ee43d421b80e911ee157425e4277893e099a0d9c277125e43b20cbc27921f603dc874827d031615d420290f30886273477b805321d600e48738197044606ca202d0e921f615d487884270782146c87c8491080a1edc99f93eb21d609f413f828121ce24fc87641b3a7d61d7c3798243050206ca13ec57521fa279c87890fb21d209f44f1843121ed09f60c590fb01ee014c22190f704fa43ca4f3d0fb0c9224ca4f1d0e7032e3aaa4eac423086a106c1e590f0939b127c07b806d012e4c6a49fc2dd012e03dc03690f7127e03624dac2d921d6023c16990ed05c243f403380d701de1224325949d286e1cb49b986230c4e17bc36990f521f215ec28f853121c63c4c3e7c36703390bb687e864b091203bc06b84110f9e438403381e3068e43a416c90eb1ede1c8431186270bde1b4c87a90f905da4af2418c64b01de0b7c16d90e921d620c487393eb25b211623e7c4150f9d0bb620a89b521fa023c27c853121c2438c03381dd138243b4a6a90f70bd6192c07782ec93830b4c16a90e9137b0d1c87749bb8c964de24dad0fd0926125487989b389d643e24cfd34900f926261d7879292ef05740b1940b21c11fd615387f5236524d626e84e11269083e0f281e103b6438487190e518f6083c81f4971890e) (q (ReplayFast.packedGroup 6 0x9d4876864d01e105de4f188f721ea156487d415382f2055a05fd03f01ca439405f817702a30054a0540bfa1c2278c4e090ec80ff183c167402b80e2576c875870f0efa1c1c3a8806501120364a8282e105be43b487e90ef13c619242478e630a360e2c3124015806602fc879801521c600ac2408491091609dc87c402ba1ee255401581b321d202fc879807f21c2054487281d723fd05460a9821121fa09f44aa802b017e43cc03f90e100ce065c2ad903f29e205443dc87110296517a0a8c0bf21e6156c10890fd02a243e401584a1002a438c01983b504ef09dc87a4211a1ee02fc87981b321d22554015807f21c247fc0eb90e5032e08420a9c1b321d202fc879807f21c2054c87e834721de0b54876883121ed054e0d981528057255403f90e1029e06cc87482d321de00ac16d891f21d500ae26e802b05a643bc0d990e900fe43840338031123e0c3c875821d0cea3ca487382b3054a0e7c99590ec85a701fc87081b3033900ae0a890f9002a438c012802b012243d424c853128a203620d9c15121f206cc16c90eb05c243f404782d321da278c03f90e100ce0b7c87781e3293a03541d093e32736035c07f836721ca26743cb89088743005487180bf21e6147c29887a721e90d9e0cb903f03660b4c17090fd017e43cc47c90f6836700548718119022e00c47518ea106ce43dc0d9903f017e43cc13a88f886cf43f42db826c836702fc0d990f28523126413bc53108cd05460a890e900fe43840f280bf21e6138413a90ed13c609e41388277207e439c01f807d0e2252643dc872a84ef09e487d842f207d054613b90ed052201fc0a890e0852301fc87082d5137909f6018808f0122279c875427793c601fc87081e5017e43cc27091fe84cf0d1c87040c1868e2624877401580fe438406090e9068e43bc1ce801521fa03040a9d0e900fe438417189bc802b0304874807f21c2077405f90f3092600541a3827721dd005606090e900fe438400a89e321da05461a3937521dd005605f90f309260304874807f21c2077404680670fc6527499f87b902a243b4228828d207e0054003840b029a4dc20a8c07f21c2030487480bf21e6124c0ee808d00ce1f8c99f827b165a439a060d0fb017e43cc314895500fe43840ee808d017e43cc13c9485207d02fe03f90e100ce3a8c7508153018202fc87485cd21fa43ec0a890e3011a07744aa87e30efa1c8413390ef04ea43b4324851b0712189a133c153017e43a4135839c82a3045c08c85c6817f099c81f807f21c200cc1a3815121de02fc0f281d7029643e4872849d07623ca487593eb26ee1c1ca2f84231041054603f90e1068e43bc060827702a24dd4876415180fe43841a390ef04ce40fc06080ff0066278c13e849f05220ec487281632b564b4c0a884dd0832108c4864291818201fc870834721de09dc1ca427d93c6030403f90e1068e43bc87e800d21f509de16a82db04ee43b2133c07f21c2099c0d48153018201fc870819721ca075c87b89cd1d463a84140827f21da439c87d845b001a023487e90e30b92170c9784277a1d609ce4f1891e84cf43bc1a381a984f243a208ad0f7090e43e2060c0c1207e065c872807f21c2110c140827904fe25bc87690e921ce43dc1f790fc818301fc87080310182058c4b790e521fa3c748748347134243ba060c1150182030c240815300fe438407f803328be108c20c84dd02a24b4cad590e90b9a25bc87e411580ea030c240807f21c203fc383938326ee054426e90f709121dfc87e811521d20d1c0d490ef131203f20d4c07f21c200941a393eb21de3c5c875415382a643da0cec34721d1054e019815304ce26cc4e6803302a6106c03f90e103ca121c0ce8443207d067601981530836108c21f90f1008206a40ce90e88353154c875808f2931054e03f90e101fe007401880d7019a120424e849704da43e487a90f721d2079404889cd068e43bc0a98f0302ba06740439331207e058c872419d8846110c486903e82a743dc4e6807f21c2019c240849d21f2079424b90f501221d54383803309ba053420e843f088643c403d903e822b00c42448f1d21f9044613b90fc80ff03fc0198ea31d420444089811521c6023403f840502a643f416b82e305ba0b8487690ef21d643a44f1836700d206a40ce90f309f243e413e90f5204212349b2419d80fe054c87e82e121d2067416e8420833b01fc0a990fd05c243a4034811121c60b8c87782dd21d60d9c11182d721da278c20280d7011a03fc019875f271a4e4c9b993e30522067424585eb04e506a603f815321fa0b8487482dd21d6088c16b90ed13c60b8c87780d70222438c08a81131d463a8460d90f309f606a4146415387421d7c03f815321da0b4c87482d108434fac87543a18222438c03f815321da0b5487782d121d60d9c16990e90446101406b80ff00664e4c9b98291033a17ac2f782738a3e545487a415384e643cc0a990e900fe035c019826b09e6099a139c15321d209cc81f80650222438c03f82df21de0b6487589e3080a032c04680ff09261f8c5cb877d035610841cf83a113964392210c9e30a3643ea139c11121c601fc0a990e905be43bc16c90eb06ce43bc0cb90e50742278c210827321cd054e4f184050222438c04688f321f212540a9903f08a3278c22d895e82a71014034811121c6) (ReplayFast.packedGroup 6 0x3481f8487091243e487e85cd02f1000e007802b21c20024065800d207e000c0b1935521c9000e01590e1012204540048091005643840ee90e3001e000c874807b000a43b406d80cb001a40fc00a80c321d61fd44b340c3834208247944091801e000c874807b000a43b400480db001a40fc03293710072010401f80f121e101ee00480cb002a3a8c750808f011a43ac871822d034219d49a0860f11ca0eb41ca4003801e003481f802b21c2000c0b190e50762030a001c00f0056438400480db001a40fc088839f00061c341d886f921ca075c44b85470401000e00480db001a40fc03c807b00060242088c00f01870e64004407b801200ac87081d721ca33ec0f290f901b6003481f807b28be43c42ad931921e5024600480db001a40fc03293e326e24e3418540058056438400480fb21ca075c87b80db019a003481f80650eaa4dc438380050082517c78190f1085a17ea007c02b21c243bc0ce855d00564384877819d0056438487781e3001a40fc032800901b6003c3aa8707018643c40488039007e03c6873822900120324063800d207e005401b947b079643d487987b321f5024601590e121de078c006903f00ca002406d800f0eaa1c1c00a937112ee43940488cfa8187003481f80410185003e877802b21c2003c873834704e243a2061c00901b6003481f801502ee01e467d821a801f0b9c00682390506002487780c321ca33ec006903f011e43ac007800301b6154c87d864d086e01f4383870f26d21d443be871f0f220bdc2f490fd2772189a061c00d207e023487180030056438400a816312a6128a048c00d207e002406d8a6900f900ae00a8fa6801300ac87980090122127413b90f8812300ac879800902b643840f190ef01860774871809500e6079487c89030221009e1e58418801343dc0618027001243a4006903f13c6024487880410866202ca4c4091836643ac04b90f7018600ac8798073004e0024874800d207e278c03283cb01e24f8c04890f5092e3c5c06c90ef05ba256c176880b0846176a078c1b321d6025c87b802b21e601cc01381a901e2106c78b80d9083243bc16e82ec81e343dc061802b21e6009c00490e913c6127c24b90fd21ea192c04880f1123243ba0d9c0c3004e002413990e88353003481f90f725b605dc878802b087e43ca0bbc041086624aa08ac1d721c903c60618027001243a4006903f13c6019400a830f000e0d1c9b880f121c1030e08a802b21e64c6427590f121ee003481f80c3005643cc013800921d2120c21990f502ee44320adc02b21e60054593402ba1ee009c00490e9001a40fc4f1842d090a1bda004c02705ce003481f800905c243f487b802b11f243ca015c15b00120b8487e802721ee0b7c87782d921d6278c006903f21f610dc0d9826b21ce3b1c015415b80120b8487e802721ee192c24482d921d6023c16f90ef019e01c44f1800d207e005421181b321ce08a449790f321f606a487c81790822056c87081e3136906a6006903f00ca00540f3893f0eaa00e43e381a88367023c032803f054e087c03e87070e1e4dec3be8ef1260a116417883830c3a1d52015c229004e003481f800905b243ac17090fd01ae033c038801521ea17bc0158ce921e2018401b83cb07a243cc301842f04d63502004d0f700e2009c17390fb011203640d9821121e60024107826c8367003481f90fb004e278c00a827d21e6173424e8497082e43f487c90f504d2056c13381b284fb1204006903f086e009c32689e3001243f4250849b21f243d4a4b87b727ba1ee43be87cb0e2224c43d4945f0afa43940ae8219073e588213bc8ef04cf07948704027a1da009c87d421b92ee43920a8c9d1125502fe01f899e804f009c05f80d326e902fe03890e900de26f4870402784ee43f4044800d207e09f401390e90baa086c70880d921d602fc16a808f27d643bc9c693770e0e0b4ca2f815d02a2099a169c00d207e10d4878931912de3d7c87c402784fa09dc87e80892a0a009c879826f21ce255416940f182ba502a013c015092e104c20790f721ea03c401c802725a103c6006903f21ee10dc323892b01e21c3c878871f0bca16a41fa427d84fa13da169c00d207e10bc01f8481002a386403e90f50e0e12649b490f9126a102213ec27721fa0224006903f0436384406c90eb017e4fac9bb870705a643cc249827c85a7003481f89d5001a40fc03e804121e20f2c21f841a8437003481f848112aa09f487990f70c8e086c11190eb05660874873427d885e1bda13bc089001a40fc16b90f701b2273424f849b21e643d4a4b87b7267e386401f90e704de43a49f58a08835300dc1e583d321e243d42188866801b24cc87b81a921f6005400690e104ee065c81a90f2832f121421589310f964f749c68914801b278c87d819721ca075c00690f3090a10ac733400d832e43940eb806921f619344f1827d08860b4c3f1877d264a43bc006827f21fa159c87342d38906121c87a962b21f109f604790eb068e4dfc8774277832e439400a858312a243e2107c2e721fa126c87a84a121f2250c1e3809100d6273424080150452439c10793e327ba24d42014211a1da19344f1849f092e43f487a826d045208b4873880121d506ce21b8065012212044dd94991e7a00e41e592d082f34c6453484eb21e2443402090f521f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f524ccc54d1ac926562a594389313134409f40dd81ba000a047c08f27c5173e2e78e5284bf185412f824d1fb125de341868d0ba525c614b823692df0c2436483fe8f2b0e043ca893e92d312b432a4967a4164e7c9fd455d87123112139c2730aba0dec5724959ab8e0e9a495c30907fd224e1d38df71081097e12f85b890ab21544498af1024a2fda491ca550a96279248ac53d15e91706142962e84bf3a3c12f85c084e71414139473591ba1cd2484c24704a200da46ec381071e2b1213bc42300f909ce2ae837b06ee140c48a827312462564b2288dd2cba1a6c35988250f060d9449589090a4609da491c273122a140c1bb855d06f6248c4ff81ef12ce25a429e8ba892d307bc2a0876f1809259e5fa876f174d248e49181ef024a113cb2e492392ce251409689231256064c52449678a962954a528a1084e71574139854b0a8237124afc5411b8509ce2ae837b06ee09cc4acca8f0a7a2a2a139c3770a060dec2ae827312ab36e457142738a7a2bd44ef8aa30d3e09cc98849158a0615741bd8373122a25542a58cd4922b0dcc1bb837b122a255655b853d156924562a58a231772309c48a8cd292a3334c2a58ac292732bc42a48ade8abb24e42ae850506ee0dcc1b14945928a2a64093812517e9251652a89e5025a281a2b3c381176515764a289510aba0dcc1bd8ab88abb15741bd837728e115761bd85670a8e15722b3c4c90ace14d42a8890906f6596c625455d8a8a157454f456786f624e42b38adc92a72c3c2a58dee8acf0dec1bb8373032225145528ab90ace24ac548495192720dec56e494586f62bf24a1d24727ae495249fc381285924f65e68bce9273140c1bd93de926b152ca074933a2e242548e049319816151c54a492f9616152c6f4492ba77e23e2491c923154204ac4eb4923825a04945084919a8424b1498149158d3653b2484c385262923060d095a2917322e446048f9870a570a47bc54b154d23cea16836b0f224d2c9f548ef8d1a1a0c344868f04664d048b585d291bf0e3c98147438bc61d0a451c1f90edd1c76215871c912f0dd4a51489581ce517a448c6112015223e30593cc90cf07847ad47a980621ea242ec3751289122e2459140881710dc49e42d58cee102a0c2c6a905a900560c2801490631aecaeb482180765812405c6a92bd51fd624d95d88f9f01c4aed47a78d5a1e9a3e5c60d137d1f1e305960e8f6f0de4ab047a9803a55ca3d3c69b25911e7e30a93c48f2f17c4303849f26351e460ee95fc8eff038477380a2881719fc346868508151dbeabb8df7260d1d9e1c086fa8eb31dac1a642d9829a0b623a8c69511bd1cae1bd8ec48e2b165487f85d105c2190237dc3231f9d1bde79a86b08c83128431f4629823a53da313c6952239189630987da8bf756d49eb929e8beb092c1e945cf9c9e186c72545738ebe4ca4b09819a83b3076c0ec883688c715cc23180d88b8b16742d082a289ef13dc44a91028b8703ec10c45bfacc60f5a2d8c14d06a1088e02f92e3028506e611181b88b070c8ca3743ed847a1fcc3c183ed0b6116062c68665112218122b3c385260e4c5441785810acd15761c2855d2629159e3a795768abb15442c08147032258ca1f7c06b07dd156e18186e1005515662ef85dd1aa514c6a818d2f07ca3582294c4a110321024abe41fd83ae07f228dc12502562ad227ec0732ad113ee8658475219113e64ae91ee87f7017c9db83fa89ef026c44a91c5055a474a27ac3d70831128e00f8031027d124e0658212891f2f24246cbc307d22f1223bc13b026a4aea07cc50b0d4e1b74027817f00a2021c28180cd01f209e41ad8141276e4614a4a8419021616742ea961f0cc63bca233c47d08ee49da22ec85d08ba049c0968a0288bb293c0928bee88b303cc05c44518c3653ba210c381071e32ba20ec1cf00ae0732209c10f276109762fa8fb906d5086e747825d0435102e1eb841c88131b7c1e344058d2e5574a8b86908013002471c84050bc238da202ce391c9d100e2ee92ac87df1d6424986fa87a73a3c2de43d18c2609449d5436787020d9a1e3c6bb1d950ed6ab8947f1d1e3f64a5f43ada7ee4be49d443a18dc2184c1868662872b18bc4cc438b86ee55741a143838b2a51721b3c1ef1d050bb61bd81cc85b31ad40b3873d10590b562cf84150ba10b4e20890fe851f1524692427d8a9235e213bc27315c604945f44273824e04ac5474267813201c417093e0801f003c89a9127054e44ba116c377065604d475942298d2e556a10dc6150b7d08466e886811ab2084462e9307104a3e340d442119ba24c1c41192a704364c0c1c78210843715446ac86810a6a06446e8820f04231524625420fa60e5904412420181d6270a0fbd61728420a3c0fb819883670e3c191814d1f2506a6a10838f03223a7c98a419d8512585a0bcd307071220bc955874f0c32056e9fe83a4822b183cb1782c70c323f12088c58f288d03f618e8701104a4a92078c61504a64462061c48703ce1d52060c3751d25024607593e280f7228c1c4838f141500ae1ba83bc802b014457b400f801e49341559234801f0ab4154922e801b03b455f40099a723d2c6a28d4e800b18e4320849b0c0d000e00480030c5243cc0028cfb0efe121c4d94005801a001407e8008800b000c01590e112de43dc87e8005018243a2002c62921e6) (ReplayFast.packedGroup 6 0x18647c6878d0e9e2bf42a48af51a5a34ac2e0961695fb1a6c65196172a3a56d417593d695ef20ec766486783561a8c1c783230d663e5c768882510463e343c6942d06d60d3408393eb0ebe4dcc43345599a7e15646a84af59a6634bc6528b4505d65472569c6350c6e03622aec03f246110862ae84211845125e31a902d092e32622aec3810ab908ce11982a095970a24a774ac7958e15342a38d14958f2b2c2a28ac6957f0bec55bc30701b12ad60668212804b0094829847108fa4142558d3172be91f9e35287e6954f2f1c2a28bc29547476ca554a9bacc613d23ecc3110e2502e607a80b8803300643ec495d80322572268c01909a1242600c890884bf006412f479780321e5a231c01908c51a1e00c868687a700641e9438b80320e2a10dc0190435104e00c8412953300647434a9580324aea4cfc0192a3511de00c8476880b0064202455b8032156a1cac0190729264e00c95de8fef00643fb42fd80320bf2389c0190e25263e00c960a876b00641da42038032080a3dbc0190f6d262e00c947a930b0064acb497f803255724bec019201d258e00c951892af00647ec494d803238424a5c0191f5d252600c8e5e928f00644bf49038032240a181c0190605250600c92ca81b3006406c4037803200da496cac90a9a343a490c35d0a3124762a48ca29103152c44048ed8d2e0de41e34847908e34ba2a7c323127e0e047cb903d074e041c0d88199018a153a471c5491a3d235e69488d18a92345a45ec78f1f9d22661428604911b30ec2a48c3c851f0a3c689853d1a1d0a3e29f828e910f4a3c944852b243122062a48ac690f350545a4486fab1203d418c48478a9234722facd3117e234f2283c01909a2578c01b446f803211ba27dc3e9194904f630786d0819300642fa406f803204ecaaf406d8dbe1962014cfbd2741009627d904c803300641af806e803301bc00c8507004a00a41aa8142805301bc036837500520c140648019295e01bc036820d2b7d01b603695c512ae140444040b38bba4e72036c507108e02cc34f806d027a2234a5b88d6827b04f443c80fd110d04f6a5b854b11a102ce00c80250a0e01b409e80c9005201bc18280b310de22f444c88e3024a000c0508962918f0f04ae648538ada5122014c06d0051213637083fe80db0d540374029930a00a4037806d0d3e1acc41187dd06ba213446895bd00de1b8c34f850111a2235c260854b029a21e4a9084e280e31b8c106839d005501b64c2807100da573a014c94900de00a49a2835d06aa214c463869f02564c444764881805225042a58880921b04ac988490b8982160a430c14b03ce3e5a407c16302be39823f3c14d063a3522069c487133d01ce0c8893e80df01bc283886080df24b4adf850101a6263c0a6807100de01b4485906700e647340698507005203243f38947236e20b410c873d0afa473c0b3897d090a00f440747e781a601c4037806d1216419c03991cd124224744968507005200940fc81f503d605944ab91450a021f444c7897d23864a9434e84c1007e208c29e807d0f1a1f74383834b09c61f9c1c495b69217248448e892d01a6243448581f912ae14044c7897d254a1a7426088230fba4b3c24884e29217034c490891d1efa242a4a3d2a3123924364a3891d0a0e00a4064807300de24344a58219237a4b9c95194251241252e4a3890d01a6248448e892d005214044c7897d254a1a7441187dd259e4b9c9d7490d924200a40fa81eb1219251e490891d125a034c039806f00da41bc4a581f912ae14044c7897d254a1a7426088230fba138c24889469297247449680d30a0e0324037806d02d6419439f8219105e1404952898e928f01bc036807320de00a449081f503d6399a48ec91d125b034c014894681a701cc03880d30baa1864496894906b64d5c01489210a0e214c4a587e5863a1a8c1c493a9107620f43f287830ed60e341a7492d81a624764a689570a162612069c0d3005201cc03885d50c32247490691e90aa21c144a585011315247603880730baa18644c9892d255521d60f78f2e81a701c403985d50c32248406992a9123a2482069c07100e6175430c8921254a20bc3a788230fba1e3434e85070052034c037806d255621d41cd814d1f9e41b41a591e30cde138c24892e707492a460a691ea951f095c9754a7d8702567c94f4a69863a1fe2505c615279d21661bd86152765211e42c854d108d141eadf850d0a0d24761c0891c930b26142a48962924f1b7c493480f8a92203a504c5dd1e6d249e30982289243249c2a48920940f017ca6d471d8e3a437494692929407173c940471da58e1c7486949ff829a5772253c61d094e193a2f7d28124f217bc92a49e79c520a2463e49e3a6820b1a4efcc9d0bbe310a4eacd3b1c7e352c72a49d1891e2fb41f18bda87b314b424c83d8939b184c99349cb87d23d124e0c40d0289257635e869109a313444ae49bf840e0bb24aec4cf006d13e64ae84f9221211f48fa49bd8a9a358225ec4890c9612f24ddc54b1bd5169630785a5052e18120f1c9bb03ba075c0f19200937726ec0ea81df237526ee8a491ae936b154c30249b38936572a08dc4d102351f6604b931c811b02343ec49a1811a4d9a4cfc03f101d23760738001114d1cd639a88dd1561072e033806923a104ce09981ca933b05345464995932a)) (q (ReplayFast.packedGroup 6 0x28c648285d906ae09cc309824f141b0c2447082cf009e4d0414149078dbe196a482c3590bb11ed6951882f0e9e4aa424a93b92a3a076c10045d98bb21ed463a8ca71462227634f889c8f6b1a6c2ec83570d5a28043da888d0bc63a8243cc3e31b251ed643c9307104a1e0c411878d0d3629345f694b715ce1ed446d8a1490f30c243098645074221e45de92a90c32196c36f9477178d21e6983882f0e9e208c3c692a7104a1e0c15284dd172e4c8ca7c887891b74bd4abd815f27711ed6044830312e517663da8c75194e2d3c2f08d4d0b1e1a7c2ec84d7288d1ed60ae8357054a13743568a0106ba4c1c4128823105e1e0c953878d0e9e1ed444685e311b633d23daca0106ae4c1c417874f10461e3495388250f06057415284dd0c8a1ed446dd32310f34aa424a93b92a3a076c07582f30ef24e6c43c88db11b2270a43cd2f52afe55ea3daca0106ba0e365cb8cca86af0e341ab8a0117163904646828906aa3a4a1abc357071a1374500835511723a7c43c857d0f6a2bf45cb47b5985e2834483890525524ee43da931486af1ab42ac85e106ae39045c58c8d05120d74749c7af19f10d5e1c683571d263a7e35685590bc2317c57e8a149d271ab42ac85e10a0a21e2675cafd190d21e66758afd28ee31f21c6c38d18ea329c5a785e110f132a6189865c94031ab42f08558871b1ab41c6888c8ec71ab42ac438d9d2613742f093071d3e208c953838d1952280446d88d9177a4aa49dc932328ee1ed21c6c4dd0d360c74987930710461e34412878311724c547cb8763071a04ac9dc8a149d3f17842f1869b1d3e3a866088dd7113a298a74fd307104a3e3474f8ba397be2c7c0ce8ba29d3f0c74189869b01124c3c46183030cb93a4e356888d09ba3a3e2f0815d260e209441187830f1a0d7445c93150ec63a3c5d14763921e52ec18e92f5165a3e5c3b181e525a655fa747cafd17793a1e54a85d2913b0c7444e4e7b86f6189a731c0cd06312dd6a7a8b749cbf016402e81d29c9f165487f83cb2929392e0c896309c7315246274e2ba5565122708c5491ad537de2a48da69b9b15246cd4dc98dc64ae26c4c6150fb534c65298a418a922902694cd311a51310e62185431b11371612c824b006d370e78f95af0b7931166228dde9b731e9c01986df26c612846dc858b0f5207a49d7906a9b73084c2c54d8586f23aba1dbc3b70b1535e62a68a868c5b18b481345a78b4e04326a9c3090c26198a6a8cbcf1a9f50145734d4b8a92367a6a4c549147935166668d3d8a9232ea56bc54915ad34ee1458ae89a73374c69bc5491b1d346669585491a3134d62f08e2697bb2f742a48bee9a63150cb1b4d299b0a15246e44d27803a4e2a691c5510e09225e0958c128c6710749c595f486071b8430c86310c664aac18180d906fe225a638c53d0a8631c268fc06f03a5285665285e11995283650685e114292e8e5d185e11755347635685189a2f509ca1d4d15a83e2fda562ccd50a962b12689cb4f1bb5273618489cc9a2359444ee4cfb81060362655cdb70a9235ca5e3cbc70bc23022654cbc50bc22fb2653cbd10bc2304a63dc545198531d669985e11bb528c653385e1146131162a18e2a988737342a28d608bb31acc2ec930f104a16b433791fc98632fcc606c54917c1302e16b80d8980b52b46064bf18d16174a5e7c54b28012f367a88ed725fd2f262a48a3a972f152465c4b4f8a92365a593c56f26792c96a8794fe8237067c08d4b0ba60e20bc3a792ab15ff19241d24af5952a2572516ccf31d9a33e250fcdd313c3152c57f493da72e569a496c41328f9132e265899e88af115c32748f3a5ea2f7a3a6c15f0e99234611c83ac911b22042acc1f710cd083e13286192a7107dea60820f03ee15644468ed11147154499e476f8a922f0a2accc451a660d74518855906460d545e880fd0a7a04ac69a8d370666568c3c08191209d15661bf8313051d083e34f84210faa2234107855919563b4435993bd0aa2155c4128ca719523e344f081468ab306ac2ac88d11a4d15660d5832325463b44954876f1f2e1564412849503b6228c0d981491f1a14f43f4959291a3228c2ac420f911a07dc21087d5041e1eee48e8ca4841f083c0d5836302ba156619192a31da24aa43b78f97104a20bc24a8f8d0e9e564c2ac92fe841f15f419181ab041e1eec50f8ca503664a8c76892ab1f2e21844128495029214f47c687e92859083e1bc820e8f83152451647bb9da21dbc2a881e926dd083e1038139039a064410747b583b612540fa853d29f51706144935a8b07170441c455981d61f02147c6e3041a00aa0fbc88110ce22342ac81ab051e34cc6948d2f2c762f141c788410f76480c959930b200a20dc41281e10a4608ec081861b1f1a07da147c88d0ab21ed4468828f0b0624f41c783230d361acc9878f93104a208c0958f8d0f1a57e447994ba8b071ed41c7869b1082152441b8825104615447c6878d2842585c0c88535097e160c2c78bc3282a238e9eb94ba8ab31564440c8e31a6115662ac8867910224b22acc88d15ea219c2ac4afd871e0c8c34d92a925464eec4128823105e3b440ed8f8d0f1a1d3c24a9617069a4bfc075891e95eb22341478af50faa210441192a7104a3e341c79421260606442a8814706ae146257ac88d0842211c3ea884126ba4ab44128823105e) (q (ReplayFast.packedGroup 6 0x518a566cc5f0a923132294cc5f075337545b191fb19950cde04482570f6d01c603883a9066e2b342948b931c9a34044828c948a531b7c1ba820d267a0c4c015963f0a5219721d4c337159a2b5436f807111664c1c9559315104a20bc30c85511f1a1d3c32e858b05ce07a41d4896f109b15244264ad5a67a0c4c2a895c9051d2b360388d28866f07dc03893df0dbe0cdc1ff861100da143481482e701120ed418985011b710cde49c833702f226ba19bc35500e20cdc69d48f7a3f6320a060c6110d2a0302181cbeb17b101c60fb83030a1a140434f807106aa23dc3598ab3904a208c7c6878d1533280450f8a890a922db46f491fb18d12a265228d730ece315a50fccdb18721bec5154a0190961524661838118ad23de47b830300e20d54180869f01121acc5448825105e19747c6874f05ce280498a83a50aa241ac13a855a940322c40bc8a0080e323dc181830100e2287a544c6df0c3218c438285511531287e0fb850d14610c0e1818dd11ab24c1c4128f8d143e4aac98a86190aa2156c13a865c943f374450f88b095031324aa1949094631ab41b1430391ee02246e883031951156e2ea93c70ab501c61898070943f0e24500d54b0a9224c24f0c40d00dd156e299868117e1082606580cd04120e742ad48f791ee26bc0bc8939927226662a58998935f4f4c2a58549156525be59b8c27033a333a498cc25033a32f247bc35511ee531c169c23905a523de19b943b11ee2b9ca0a8a7e91ef15342d594151ab50cde34f854b0a9216ac56a8ad9066e2a22169c2d311ee243c54548f78a9a243c5e942d38a9615244878a88846b1aa416941f7846a346411a81f70bc61e7e6cd85491bbd07de49888f70f3e1ab4044896f03ed24c643388f78f3e022447b893112df184412b87b72b021a341304931846a178469c492b86ee184c470824f0612154c167828306b2013a47bc23505170a2c56b8ae8909b36645aa8cbb120a313a3cfc2350d5a23dc3cf884d111a34ac129854b159a24ac1738305046a1a7c6a18d41195a26bc6a3492b86f61854498484d8f3e21343568b8e909b1e7c47b884d0dbe24ac3b1484d958e1e7e47b82a5046a17842f1895b0f3e38dc6ef89b70d2a1854b148685188a152c5808dc919fa2804728479f91ee08d4356879f109a25bc18a85e1046a34da426c6df0bc221344958dd2909b1b7c49585e113c11e7e47b82350f3e21344b7c37b0c2617846e9830904a624c616780b10b3121363568315046a2e5a3cfc8f7046a1ab450f896f0612094c3cf855305062134518476f8ede2f1247bc8f7046a2f2c47b8931170608d46208a81046a1a7c10683751a822ce45a34b8f862a15625c1c8f710cd2a066a08b471882241465648f791ee08d45ee48f78bc624c411a8a810d3e23dc6488b8f1c92241467e820d06ea2ce247bc6ad11ee0c542f08235170638d4642890519e124c6a60823512622e8c2f18235188a2f1e3568314974717846e98b978a8634d2498c23512622a0611a8b9717461a7c113890f0d6604b4412882f15022aa455e8f8d0e9e29f25d1c2351bba33345b2890518c12e5e113835d08b9287e2f08a1e971718c406c4b879c7a2e1c644890519e92d3e07a807096734c44359811d104a07347c68e4a96431acc977961695772f7c5908baf033a307a0d6c1ad223e48548634a31831e0d8a49acb3919e6067461749218a7e2ffa47bc31306af1a7c35988230f1a0a3c1bf94bb04ca243c70a8239023a0a0c3ae859a84e71a6c36b423584e603c41ab88f7146234b45a28d2f124232941758235187924861aa88f714622f14af888f714622d14696827329962484652890518792486a608867126a0f3468786ad0a7e24846924a3191ee0d5c2f18a311bca2da41aa8abb19a128c61ab88f70bc637945188cd115db2da455dc90518c928c61ab88f70bc62fcc34f82731462504ca658c43126a0f346b086ad0a7e3704490cc6b124128c61ab88f70bc626f64de8aec8777281ca6e833b077528564828c52935f0e24a8e910f1d9924d61fb954500b6166a483c141000523de1ab890711ee152468d8d210c364aac1c78c3a920f0d5c2f188f78d3e1acc2a488251b4e2d5c6d08f8d033a314a3a8c54b0a922b6a1abc27301e20d5a1bec7810f1a4b921abc273298e095c13994c706ae08e434f86b3104a1e0c7c6890f2aa62f7c58c819d174d0d5e139879d04e60d5c36f86ad062a531c11c890f12690d5e3568273062a0d5c1be8397240a184432c86312c361d421abc6e104e60c4c1ff427384e61ab447b888d0bc2178c7228dfb1bae26c44d78357054a241c67a8a0187121ed498a490786aa304407e835d14c523de50083570c2609cc1d088f718ea36b450a830907124aa49de8619120e371a47bca01169e0d5c50083a10c260a94322869f06121acc41192a70a86152465c92a92646186432d86df134a268c3da4111898204421abca0111ae09cc1ab8d1c8bb32aec57e88f686af0d6413986ad0a3228041ab85d9141b33e47208b8b191a241614487ae8bb31a7c1ab86b310461e344128f8d140222e474792ab262a3a7c26085490c3215442af8ba32976511c132858d0ba6563c34085331aed0d5e13986ad124109ce2ec835704e62414518824f140234fc2f18e450c262832518c6ad111a28042ec85e3146232241aa8afd19e9) (ReplayFast.packedGroup 6 0x4a9c4f383ab1166115c66d858f121630e21d5c0710d5e20bc3a788230fba20ac37f88250ec2241417582bf0756022c95094d718de287450681eb01da0534a2a83ef259d279e10d82bf170514ee4d285010d521044a6682a1072e01c435686e513ce363429d925511720e241c784571865279e1bc86970d7a539a4eec3cf088d14ee5ba853b1c260a24638453ba91e0a2462d853b18b9115e34f86af10561bfc41288031e8e163c9ae861b293658541c78456934b0d5449649a3871e1bea4c1d51d0c964aa24bdcdb1029a29424bccaab0a96318a496c071137a26bca9e89388ad715ac22348b3917228b23a9cae515722a9434f851f07020c8c3588e83104a208c7c6878d253e24fc45995b4888309a422082368d7f08342cd810b2be9110605b958b088217521e9c31d1f9d0d5eaa48ecc83ef09ac087c641292101c61ab89dd0356043c03885dd03ee53ac34f853d0a8630244d189a51c52243c11386b30092135c0918825288e3e342c985910dd21afc9b58753048631f44f396311072077c0cc41f783ee14341ab810f0d3e01c42ee81f70d66208c1e9897b17da29344bc8dd5063a243c1138049023e24b42808dac925b1e340a68351043a0a343af86c30b22130c37843d380e21774087854914761524038810f0bba22745ed435786ae043c03885dd29d617742a485431b050d5e0fb850d00e2043c2ee83571baa15246c843578d3e17740fb83550d66208c3c68357199629342808dad0ece317a1abc5dd06aa152465c8d97057f186c954410f86ae07dc15f810f060603c49ef83830d3e1acc113890f104a047411c8f8d22321b3c3fe819107a6150c2a48d8716a258c462543d387a6228ea688dca87a70f4c2a285ab2c62311a1e9cb612c6231721b8c5430a92373a1abc1f7057e03c42ca808906b2095c58394df22320d543678343023a281411acb0704ae446436783430d820e0c2ca8695046a09a449642bf9a52043e0fb850d021d086e6f48c6919aa47ec5b6410f83ee043c4ee821b0a020f4c1b8838301e2243c11c9119057e1a7c03886b310461e344128f8d14810afe113811d0b360afc1ab43d386e2043c4ee821b01e21a7c0388549113a16ac51f8a450d66186c41292a90e0a3e34451893086e307dc08789dd043614041c180f10d3e02245ef86b3104a208c7c687dd06e22f9c4fe8bf703662e9a1b8c54928862c5c4fd8bd5029a130427185512a860ed40a186cf0ffa2e940c8832306e1086e0fb850d021e07dc5ee821b1bba1404527831d12b61a7c48782270d66012441288230f1a22ac6d7811f029a0d4410e828d0ebe1b0c2c884c328dd086e2a4889d1479043e08781f704ae02245838379068604d413083d312ae0f7c08e821b06aa0d644c18269046a281634f80710d6620944118f8d0e161e345028a4197062a641c48b0a940b0f7c34f80710a92136c2d584c1196635b4a928d72930707dc280869f0d66208c3c688250e16260c6d78ccd149e1d9c63049838a92136c2608d6a821f02240fb8b0706aa095c1ac828b070644643678343027e26bc087810b16a6597457e8938843709341168957043501c65d181f70a1a01c2088cde51bda2da40ce8c6480e32e8c575807103ee04446ef89830d5210444e2952e930704440388b8f1bae37942c78a531302260c34f8db3029a28145f9831d254a089ca23890f104604a408f84c304761e34361928506a1281603881111b66294c95288230f1a0d545c58cd0822304445c7807103ee2bac356853d0a924b7c6be86a9082227162b68a8082232e3c0388a41138a29c45318a59022228124e2ca41172d26c64e28e73136129060388b8f06aa290403886ad2546208c3c685491ade32fc3b392dc971f01c45c78c42974701c46214b8f83ee14040388b8f1746294c6d98ded036631925d1c07114822e5e038889d18192e3e575808903ee2c1c130825706f20d0c09a83d307be04741aa8b8f0a0207da5c7c0710d3e1acc41288230e161e345568a5319a236cc5c5c76718c92c1e34683290656255ca6f4ac1829a55ea556c4db0a9213046b74a83960e2a0c56091fb15592b66206844693bb345c1458ad903ee4f7c038850d063a1a7c113890f0d6608e4411878d17162e3c4ee8acf0a7e2b8ca658501087e1114570814d06a2099487f85d505061a0416b93970c8214ca5c7c12b0a92276a5c5c69f0a9652dc6884b8392de33521c1c25907052bae038875092ab2b444aa854d0a82355a4dec9bd285e2baa4dec54b0a9a357a4aacad112a91d463a889bc924324845ed4b478c3638ea59cc82f0e9e0e944d74b01983e28145fd81b3175d2b660388ad795ae353c2ee89bc95af1d442ee8bce91674fac1a781dd0362041caff875e80e301c41d08b0115b22b5c1bd86130612093c12d88e10cba0cdc14286190d3e1acc412882f1f1a200c3a788b3167253bc7264b39991a4f3c67c4b0180e22c0431893c0960301c456c8ad706f6184c0fb80890612093c1808cfb13c52ba6208898e95b301c456b837b0c260c2456c80cb015e0b3c165824705452b660388ad703ee0c241bd86130d5a0e8432e861915d22b6411c88b3121e3062574c07106121974044830117152b66b1383d18aa60b1a12dc37b01620f42056c25b015a0b3a56bc071139a4f7a459c8b32555278e4f18282919b22cc4664ad5a89a)))) (q (q (ReplayFast.packedGroup 6 0xfac95188230f1a176227ec4c1029a4a8c416873d104a1c2c34f84db02d2010427e43518d3e053495188230fba138c248878d10561bfc412946f06a221842c885930f8a399c177865087d71a7c0a692a310461f7426084e3259e1244416873d28aa0fac26c867a82a31a7c0a692a310461f7416c84c109c615449678491105a1cf4211807102a11cce2a48a9e82a3191435685170dbe054216cc3012546208c3c687671462021463041518afa05342c581e905b205ac0ac803d23ee56e40a847158a9227ea37bc2610f6d0c061808d448de31a5c6c2425f998a1524659422d9f8608b412f43bb87762e1233dc14d05b205a40f581f5293113f6357882d0e7a208c3ee814d05b213940b481f5078213f22ecca611bf21d9c64240ad86ee02b225ec0ef0979156633d88ee87ef108c1fb453b80661ea227ec0651e0d129601d87bc89331a943b9445383c21fa2220c0eb100d00360ed800c87f303ac22943f7886e541a0e4c0f303910fc624c964887bb3fecb2f8bd2877729f46434301810a28c2149cbe1176e0afc5f2408586b202120f1c3dd0d02175a0d9c269046d06be93a90c3085249ba0bcc2cf059a0bec151409198d64f1c4e2408586aa05e40d98501010a1aa420894cd0122238418082a2812301c4048821a82f3021434f81790366093c1bb80710d5a145c35789cd10464a9c10d83bb068622a409d81af012a00b40178093013203441fc85371ed226120d7c085139a086c1dd81af049e0ddc1a181350276078c1f8803705260fdc221840f156e0a0a1fbd4cd0baa1a0430c89b30c8214cca2493a920d50fc601a840d07c345ac2ea41e3849e0ddc4e6821b07760d0c23b8397035e01c411b806f081a175c2ea86810c320f749cb82fb2a3e26ac05a86c7038a162c0f1920f0aa24adc5009263247e49d493d9247244e1214a3c41af849e0ddc1a18269035e09e456c806e8777093c1bb869706520cac477833b109e0eec0f8840d088600dc058806287770cec346868f049e09ac13a89ab01620e2c20683dd272e0512161c947039905e604286ad02f2273428b4179810a06cc078824f06ee05e41a1805f07fa0f3420683cf023a01c434f86ad0d62209438583df0a2e111416185d50506186417382fb0dee190455685332a5d0b0e12783770686086c038934104ea547c4d586c7058607142c585390aa251248358389106d05e610d83770d2e23bc19d884f02f23bcc30c868d0d061a3c038843f03e252cc13384a10a665124a9d906a846b0f9c1f28a32836702140788377049e08d41fa86ad0d2e086c28c86a907c20d0c09d813503660fe423b83bb006e09a411b94cd2a72105c99743e1849e0ddc34b868d11de0cec42783bb12fe02c4031828113550eee4058415030a09ac49e42358c260c244f1804f059d05e634686830ba6174413a84fd016226aa042c35906aa021412b86ad298e1654a6f81790436146488c86cf0d82531c34b86a9077602548ed8235079e0f2c38a84fe846b35d4971954507ee0d0c02d868f2aaa347c52588e7278e31aa0bcc08504ae531c03881790d3e1ac4559821b046a025404b80930132031c06783f90a6e0c642a8800f116220da11ac59529be0fc412b91190d9e2c1c1a1844100dd086e496875082f3095ca638235299e033c068863e810b0d641aa8084822353a42a48d69029a28ea042c0850222086c34f80710d5e20947c68ab302f214ea10dc5010d5a15641fa839700e21a7c35788251f1a086c1f084a50a7725bc2a481a8894b0e2457e926f07df0f9c1f28c4687c314ec566421b872e01c45068a0126be086a0d4c9311669044603886ad0ea6145c356851d00e21044048c6a91ab237442648a81134a15440a28619256d008e0638219004502161ac808503520d54038869f0d5e209440189b11f1a04445c380710d5e208c3c683ef0122325c57e8d0281231abc417874f1046515422b83eb07c20c8c1928327186a245c37392a92772547431081d90121115e2c7945509aa1bc21f7ca791a16382c3b38c9e83530d54042869f00e21ac44128f8d0d521ab422b81110a9614f45418b8707de13244e28411111a586472b81a9192d115e34f80710d6220947c6845716fe38bc718819d18fd115e2a1843999a22bb46f243ef9c3e339463c890516f506ce35e8f8f0992267a042c3590366129428284a50d520214356888d06aa115c03885d9108220bc3a7882b0e6620947c688b3126a0fbc29e83e71216568c4e281910802508421c89831865242e6718afd18ed22ce038884110464a9c34d88b911664d7467545d9941a01c434f86af104a20bc49a874f1732242c683445780e21ad441284572b4606444978f8d284217644bc89359f1a1fcca0689e68bb3176462f445780e21ad44128f8d2cba24bc57e89351da2508422b852319c524be34f8f8d04362834b2f892e894b0d6425249a58d7a0de47bd86970d22167c23b83431546046c4b1453b95fa24d2252c085149506ce68e808586aa26941bc869700e21ab40d98085094a143437294e68367108c29d81b287570bac97f41b38d3e01c41d588b10d5e208c3c68a0526ba2dc459881b313e528165a08b3313f21d9c5b943ab8d3e01c41d586af105e1d3c4858c33144e335c0d98d0692170bac1d2951d2ad50fbe6f48c6315fa333a1d5c69f00e21abc41288231f1a) (q (ReplayFast.packedGroup 6 0x29f409c40178f7a005a0d4cb7d0a862d9a00bc08b002e06a45ef8071098e1a7c358882f0e9e20947c683bb0d3e01c435888251f1a208c3c6939d0bf62cc209cc69f0d6220947c684c7063a4c3402487d3253d005e00b808b1379005e0458293002e086c0d4869f00e21ac44128783027226fc7c68191127e3142149c1a90d3e01c43588825002e086c0458783027226fc34f80710d6220947c68191127e022c2a48c628273047409c88f28437086c04583010a92086e04588a28353022c0114131812e024c166412187ca13ea045c01706b2022c68b808b043601c4263823901160484a63828a8117005c0d48121070e022c098829307ba0afcad243dd8a922fca098c6ad0a1a0c52045c387002e06ac2be81210b5206a4038815d0a1a2f1c1ee8439057e022c098854916b5022e34f86b110461e3418e88ab105e1d3c41586ff104a1d84045928329ae0bac95080ed0c3a146c37e4131835604c221cc4390a9228545ab43dd8d3e1ac441284c7047220bc3a78823254e3e34152861506f64f3c07886ef1bbe19ec6fb4387870e06a462182bf1ba10ea62a48b50826304c459543878606048403884c70472531c694421f8a8a311a098c4c70d3e1ac4412878325ea012418e88230f1a3e344828381127e1ebc1a78107043e090c22a8130824306a400b84c50752345c038815d0afa354434f86b1104a1e0c97a84c70092208c3c6831d115620bc3a788031f1a163ca2a8e73070e3adc11d8457288e153409085410a4a130c2a786e70eda1f0c98294ef2a1239aa1d4c3a907ba149ea118bec87bb0ea426280170a1a0f72247c54916310f7634f80710d6220943f9945507ba123a1d4c017098a1a7c0d480710d6220943c192f5023a05740d58387002e1a7c0d480710d6220947c683a9137e01cc56643a98d3e06a403886b1104a3e34566890528520ea2262c4c528e213140d48071002e057457c8af3070d131659281ab035201c400b815d06060e1e34f8f4728aa01343588825100639cc2c788230f1a3e343c1831d25ea08eca2384571156149c26184c5102d053e1c3814f069d14a630d8fb2835326bc00b83590f6e005c29480710fd21a7c35788250f8a201c7c685490351201e7c689bf03221524661942118491f1634f86b1023a1f123f4c69f0a1a2f1c6588ca519a2335430d80288a5314a403880170f6e143434f86af104a1fcc1c6900912391f16412878325ea5672294c071002e1edc34f850d1e8614a466547bd86b2005a3dbd5911992152465b42d985b234423d4c54b13e11d4e35e89268a370e1c40f44ad988e12b462e415193b2146c51140858c36526c9ae915b2bc2193a00bc085002e26f2042c151010a005c3a9477391461524180c5431b0d0546038869f002e1abc412878306022f7c97a81511f1a1dcc6d595a301220644354893f191d1dce1b888a28ea73774374c5491b31176650b94f918c50d462ec8c62804732f42a48cce802f28c4042828b002e1a7c0a8807100461abc4128f8d06a228c404286e90ea60afc6f185430a7a1dcc70e95a3032224fc64a477391ee2e023a9c017004601c41a88a31010a1ba43a9877195fa32423a9cc9f120a2e72374c25706f21a7c357882f0e9e208c95388251f1a18549e786e90ddf0afc6f186eb8a92315a374c2a5193e19ee99192a92772547431081db12b626dc100435180e21a7c01186af104a3e3400b8a31010a19ec1a88b3d1a16067461a467b84ae13f21a8cd01119a4d72011c0170c2228c412b95810d0a1a3437880230ded005e00b83511462021442641a98352330a1a8ca31010a0d4469b801686a319ec00b807114620214518869f0a920d446cf82bf1b35115e95188230d3e115a33dc67b010a34f400b435186a21aba33dc0710cf6005a22bc31d08ad19ee34f8549176e288409593f5184919464cc8af08b2714049ef4529994a3fec6584017802e02142948d2b1ba64a8c41287f31ff63572294c017010a0544280945286a320ac1bb83090c2656cc30c865c802f1a7c0a880710d5e20943c18f8d002e0d4429480710d3e1abc411878d104a200c7c687830fe613747ff8fe90a4e2c648fd8ba68a4f4fe4292435199962cdc9fc8bb8802f01c434f86af104a1e0c0a88593002e0d445f692f51186356c2a28ad51b8e02443548dd286a3137434f86af104a1fcc7f48fff054a208c3c688031f1a1e0c1a88525809a39cc2c7869f063a4bd411d944711560f1408286eb0dd21dc437785250a4e39ac49f9304802f005ca8785011b8d005e211869f0d5e208c3c6882510061e0c3f984dd0b1e39cc7ff8fe9002e14041814017809a1a7c18e92f50476511c4558105002d164e34f86af104a1fcc6658cb11ff632942808545199105460a885930cf636c22c9c15100e21a7c35788230f1a164c3a9859100e21a7c32886ae8ea7152465e459394a2164c667467b8a9235b2328c8230f1a1d9c2ecc54918a1164e3b38c628b23152451f44fd9f8618542dd868d0ded054635681510a310fae249894886a30f745e2415182a228c404283279c2236ba0a8ca31010a05446a48a4e85b315242a589da82a328c404283012546208c3c6876705b2152c554815106024a8c41187dd029a0b6496784c114620214211807106f2256c1f582571b9a0d4418d8327064a0d0c08e84fc87d701c4180808512b6) (ReplayFast.packedGroup 6 0xd0c427820b15a625da11ac1af04fe0d541ad8359050209e4477804f046a01fe1bb807e846b1aec34b8a050d1e1a0c4bb81f10c6e57cc3f7804f111a0e5c2f588f3046a0d9c922438b8676281215dc8f7148506be1fa82bb06f214741ac835b06aa06bc12784e706860e5c446832b0716005c450891d098a49bc8c890b913ca058421b815523e10e2e307837906861a2442781ad0a32245c20a81d301620e2a273c2bb06b20d6c1aa86970676285400b8397111a17bc45084b308ee2832202c59d04d225c20d7c1af06aa101400b835906b61a5c1cb888d1142239c2628519137613cc35484e709f6275430e86ee835f0aec1aa8405002e0d641ad8697067604ec09a8397111a033c45084b3035e1464273899e880b0aec1bc835b06aa223450a884f072e167435d835906b60d5434b8a0d035a1a3c34183290672146420a8417080a018c0558a2d050626944bb4a2d882e10542ce826b0c123c742318f2c944f212c2a48a1793c6280250ac33b06b622342ce86bb06b21a5c50649fb99ee0e2472344f784d20a0a054c4f702c202a2301c6032b0e0a0a30ec4b304661c64144861c85770d6c15d899489f713ec0b090c2898b13144fd926e9183058c85c42bb87ea28541aa835b111a14741ac869711e6146450b868f06520cac19c8355072e23cc0d78415082e1aa400b859d057609d4a9c82d70f9e0c6404e8abe8f9f031c07a806308090aee0d78415082e1aa41aa80170b3a0a0c78e8287080a018c4608609057602b43e748c191823cb250bc397035e005c2ce86bb09e1172e2ce82690c12172c4c58602942b1a5c1ad835906aa223400b859d0676017c35d8a0d835a13c428c4a058d2e133428c49e5a32242e40b2922090fb21f47214905920a29da261c14d1c09064e52d86a514f6279450d8a2914ba130c0c99556940729cc53b861b14f527ee53283e714a918768ea81612151146e30e851b20c115ce8618573244d14761ad83590a3927ce8469225243a55bc91141af93e606ba021d199227a010c91349f393e642e4217926a93e710d421390ba93cf400492a49d980aa021a4a1c055283a021a493c017173e005c72c8ca123f6343248ac639002e0e5c493476d872e23cc47340cf802e033c068876c87df24544a1436793b24f5c9274235923a354411a83e507de0f9c2f08cb106ce2b3a4f1c38f07123092158cb09155e2b0c54282b1161d249e450892693bf3e1c268853493bb27bc2a489f093b7075c40f49d393a635fa4ecd24f246e0aac89b49d3936238aa426c32b109917065398a1b14ca29ec2e089f68b6f27742db49cf9de6269231fcebf0bba2b522f7c0d1019e005c31f85ee9177430c91391eb1176466248dc0171afd1db631f891a830b00bc20a81848a6314c43b6439b81ae0e6a2f7c0890132025c1cb89c7114217ba48dc097072e271c45f891b13a6273c4508ed2857f379c15f8c66938b378c9c48ddc9377465c82c84332321242e93885ad2481239e48588e724d610c4939490ba4ea242c93d49b7a27a49ec23e926e9363212c2a4853d196a31241c28d808f67462c8cc919320b21ecc8ca41e38b3e078a4d2c2d70631263e8f28f6d23c525be4b78dd092bf25bc500489f909637442a18389113d21264af8848930b005c6c54983804200d404c901b12ba501a4bcc5ff054125be38288a08eb31a8c36b87591079257e1c783891851256e861927b085a49d24a4cdeb0c3637ba49ed659058d249e0048a02923b24744938dd88dcb1b94114493598be1ebc665493398ca2e5466849318c1618ac036484b909624be1c4954a925b005c2e78e53275233fa493c3e307ce365248ec3e507ce358a04fc09f117d245e2c482288273254c10d86a31d9a04e243cc8791ca5245692a9263055244f22d1c6bb0b462184aa6490b884a49ba473c42b084e49b2262c8e7098924160a68e0891ef36946b88b591b523304175965491e726bc1c48a0091df005c4ca48e78bc6178453148b381ae398a451d3db0b3a1f1c3159562910b487c326922490fb391c30d8e3e90f339442ee8e3a90c32b4c2ea484da62e1ff23e2c5cf1fc9104e2d1860283ef1f146d141858826263c35484cb03ee0612403cf411bdd1fa679d8dea8fa738846f547c58a92379a3e0ca430a9229521b6c36d193d1ef6010868d0d061a3cad384ff0aee1ff23b6c8791bad1c761f283e716951c665c485df17351bbe4ef8c8a8a9f266c26544bbab0606b21a9c28f09765024a01409186861a0c0488f0e86a302a427b854f06a20d4c0b080dd230d19ee29590d88c3b24cc2b9c16502c6454227dc4fb20ed132e35d859d0995133635d86a90b3a13c42eb44cb899a132c01b454f8a9e0584001918d055246222a7d10b23b20aa48ef454190fa22148cd4525a452433c0b191f2848b0114156819b0e32091228dd09520ed13ee8fb843323e5131653b85df14c9130e52d8a5d0abe29ea230c7c1145d11562ed92090c0510e6569826b1932118406c43dd800a18121ddc033004204fa1c3d351019656b21a8c03d0076000a0d6c1ad0e390c061389494859b08742b9828c857f0a245b542938526152c48a429392be2bba10dc9bb1619017e02f9481006604fa09ccb090a96379a045c6bd0c4d008ea1e8a7e802f1ef40458bdf00e2005c2d4802306a21a7c35888250f064fdc417874f1f1a))) (q (ReplayFast.packedGroup 6 0x3cc04e40ab872e25bc02fc9f3131e075c3d9815f020256643988737268e1ee40978407009248e202dd40b0f79010e00a803506f2213c1a1804b06b60d6402f86370c6a016c28b89470086074a02dc03506f200541a1832906b60d64025805f0c6e0a6c30c86830b3a0d5426e84110a02175c13a844700b62a8c04ec09d11620d4403d409d9b164aac6e8405f8d06213c2ce85d3028a09ac207843f00c6010e05580d8806b00d4307824f002a0ddc1a1832b0d1e0d541cb86bb06b60d6402f8619013a145c0ab8917015a09d413c8235050a1fd4b3088f3008602e43e981930ae6221432680bba20e42fa05cd2ab127102b601a835b06b20274127801506ee0d0c02f861900960d540f8844305060b9c47980438086265204ec5930095017e01a860f0096093c00a837706861a0c24b832b065202742ce962f0ba6270414a8275006e02b406c40438d3e034a01ac5eb06b60d541cb80430c6e23cc01a827b04e202ec7a682ba806b0d541ad83590096010c479803504ca09e430485cd03963f2c223403586b6012c021863706aa0e5c2ce85eb006a0a04a088445088615ac34082bb0fea0a6c018966112a900d61ad83590096005402186190c6a164c28b863706aa167414182e7258600d421f85d70d32034c4ca4035934a031c0ac80b90afa0e5c2238063081a17243e7897f06861b242c581a30069010e1aa839706b600542ce85eb00960d6414394c90a2e15f402f827f04f609c405d88f30baa103421f8963057603fc05d839711e63d342498159132a2b5c4db851b1176152c021405f80960d6c1ac859d2992145c1438355002a017c30286c70d9e0d0c0a289c112fe10fc221806308b2162c2a888f3132a4c5449c405f80960d6c1ac859d2992145c2be8355002a18244bb85d50686110c367828301725624ac392c302b200c40d088f3006b0e5c7bb80cd117500be34b840d183604644b140258a8200940b084f8802b0d0419d8015005e183c04e840500de00d413a807f015e10e201ac01506b60d6434b833b02760d0401784050c1e153c28b809d026a1aec11485850a0e012c037840d0baa18dc31a897c805f0d6c2ce804b06aa00bc0418279088a110c2b585d50d0218644e993a510c100be00a813502760cec35d804b0d2e00bc13482d105ea111a017c35b002a04d409d81ab067e0cec1a086bb00960d541ac869705061334173805f1152145c2be80bd07fa0f3c3f083cd087e00d401785a30d32175410580f50c32073c98b85070aa204444508367027e11fc239913882231c1450080d2817b00541ad83590d2e012c19d84cd0a2e15f41a0828306aa111c2068111035e01bc7c385870179044620088a900be0b9c0d5833f06760d042ce823705320a147aa92c3039e06440888619144e0c64120838b07760e943d187a11f1a4a9c1b78ca10d4a1b5a1ddccd30a9233021c5cd710a9236d2120c69f048104462e98699144e0c6412083670222191c7048e5b14ee59546844111921604448f64367a47a42fc8f3855d2449090635988251f1a090218cd0c3244e48fc2ae91ea848309041b7854925b90bd61fe85cb0fc10b462068f1d050e01ba048d27b0c96498a00ac09104f20a04025808306820d641ad835505ea01fc17a84a30bd600542ea8637072e0a6c47982bb819a0fba0e5c9950d3e23cc35988230f1a0e5c49c89af15ae2bf4449834b2186279c0b189ea827f36a48898cc081230d641dd86610121034e3598823105e1e343a792ab074a287a048c35907760d6c1aa833f06760d0402584230d2e111c20885170afa024430781cb2c3a1614b08813f00ae03340694241926a177449940d3872e23cc93d923f218626dc069927e83971aec26992bd18363262048c35b019a012c1ac844708220d6c3f6840106aa0e5c04888a1136e0aea048c69700960d0419d83590776128c2238411035e0d5435d81cb0b8e0a0c173809083970e5c4c48057012223cc49c8751135e0bac4db8afd165106be2ce86bb09a64af42e38c1b0c05033656b8994812323cc59c86b480bf0e645d6404b86b60d5404889150a3a012c1bc81ab06b60244004835906aa0cbc02f804f050209fc13c807f019a22340e9820b072e021c02a88cd247e49bc9319247227a0ab410e871d0489033635d8697067604ec09a888d010e0fd406380cd073211bc46688e709e2107a02fc35b111a0fd41ad809100120d541cb88cd035d012e1ad809106aa24541ad809100120d641aa832f00be072c027828104fe09e41fa839711e648fc8cc913d24c6491c937804b055a038410e82410eae1c5c0de80a283970fd41ad888d06b602441aa8009072e23cc0d7d0c324de10cc93d405f86b602441ac8355035e014404380cd111a017c3b683bb083506be1ad809106b2072c0d742358c1e547a0e5c88d09760eec251841b01ae09b20d7c341050606bc02b9656835f0d6c048834105060cec28e835906aa06bc02f860f054a1aec48b888d035a3b6c1cb800907761464479841b09e648fc91389b7227a49ec93f8481039603b40ed844a835f1a5c44684bb0d7606bc066841b2b52107a0d7cec7134a0c6406b82d10826106a048c51d06b20d6c0d7804f04fe09e411a837906ce0e2c0e981d10686082c341868d010e008404894948717014404380c71de611dca9c851886cf0de4027838b03a6) (q (ReplayFast.packedGroup 6 0x30b434d8b20817339bc3cc40ab86b6362c037801511c20a5c142837706aa0d64184846b015651d479787af03f22872055cc7b262a154455c8cdd04b6550c283406f86aa227c1ad8d8b00de34a204ec10708a501be1aa801506b24f6c3e3862b0b3a228c30489e929921a6410886b3104620bc3c6874f02b6287c9de85451965012e1ad8994802b0d641ad8355002a095c025801700de395453b8d091cb61a8c64e809d0b9e4ea4190883b108607bc7c6874f161a06741bc8a0b1735027664e86a30b2a03c45cd819d0f321d2c3b588430ece56d49d4820f1c11020612b869706ee185411693532c5209341f9868b0cfe05e41c3893c80df0d541ad804b002a095c055806f09fa0272037c355002a095c1ad804b017202ac27e8017114201bc04040b9802a0d541ad804b002e2284078809d010207dc05c82eb283502e6a1a8b6a8157012c1ad835511dd020600b8d050122186c351933280df005c4968b910712444202fc35b12a5012e547801586aa0d6c025801711420e5c00a85cf0c72017c43c928080bf00541aa804b002e0d6c1ac805f002e173c5368c93125a1a8c190883b107a07e47c6876b1c5a24fc3b381911c02568c6bf405f86b60d5467f404b802a0d6c02d804b0c1e0ddc127835b002a0d5434f805f10f21ac4412882f1f1a1d3c037407f8dd631a2037cd01279e325202fc355002a012c12783770c1e1a7c466805f0d6220944178f8d0e9e35149e78e3918c1012e1ad80150096016e6f085491b39012e1ad801506aa1a7c02588790d6220bc3a78d011726394446694a88097016c025805f80be1dc467e405f8bba2c2c678405b909615244f1404b8d3e1e7c358882f0e9e35141d282eb15fa2cba021c35b1afd00be522854914ad00561aa835b002a005c403835506b60054025805f0bde00bc00b80430d1e1a0c34683290656156402d81f1028a52cc7798267094214cc6bf405b881a103c01b80b100fd010e1ad86a306aa005402f85ef005e093c1bb805b0172005c4508397068602ac09d8477123607dc2c78043036601bc26880810892117c55f82c5038a02bc4ef80d90aa209ac17286191fdd02e600b80ad9bb215246ca40ab86aa012c1ad801500be17bc017824f06ee0d0c23b840d081e110c0378269046e0a0c183894c810314cc29c856f038a01fe55f89aa80b70d6c1aa80151309010e14293412a224d6a01ad34107c100be1aa8015002e012c1ad8359005e00d41cb80cf11420274021807f00b60d541ad835904fe561435184b30472005c28b80810c321b5c41d883d10861fcc7c6876b0e9e0244055844707be16cc79f866d1f9e3812055c339067a1a5c2068c1b12c64ed49574091802e341459f819d186d020619e827104f609fc1a08355002e0d641ad85d505ca103420789630586251c8ed819f0a3602443e9407f806a09fc13882550096104440583fd088d010e1aa835b002a00d413d827f04aa09241a0804b06b2010c00b88a100b60e5c06785170272086c41d8f8d0526134403f853503220ac42a58de716d6319c8fd8cd280ff161c27780910a35010e1aa801706b6010a01ac35506b60054017801700960d641cb80cf1142017c01a826904ea09e4135807f00b6020428b837906860cac0ab868f015605142238ef304ce19042998c3f2aa902ae2be81ab081e10fc4a389e5063216b404889052391020600b88a1072e12cc1bc81ab019e1a5c19d813b026a11dc03788a90a2e10342db857d0ba21a04223898b0c2e1b442c4858506320d9c29987d30c9a191c932407f86f20d64354841100fe0d0c347832b021e051203fc3590d2e0cec09d8135030a01ba01ac35506b6005404e805f06f2005c45080cf005e012c1ac8035068601fc08e813b026a11dc1418ae900ea1114221805b0d46175430c80b70dae08dc040806f0892078a04ec017173e328472d8d0d2aca1ec2040c83b107a200c39d9533098605a203fc379068611dcac589cf046e27842ea405b9406016a02fc35506b60054477405b8b821a8c53d40438a022b7201ac35512ee07c4779840d134a25fc0408282805f005c43e89fb1c862e247238cf722224ea200ac04b006a00541bc884f005e093c1a180430c6e1a0c307849706b60d6435d805b0a2e245c47280d880b7012c01783550c1e0d6c35d85010dc9010e19583290d06093c2ce85d3138209d401b80b100fd00be34b804304920ce400a803506f2213c12a84cb04e209ec13f81ab0b3a1aec025835506b60d6428b857d02b21ff40c8805b0c3218dc31a802f128e175c34c8447034a4c5c283855112be0e5c45d805f0f821fa4048c885015602ea02fc6b3255620944118f8d0f1a287ca16958d1511016e01a837906b60d6434b804304920ce400a884f04aa132c0ac827104f6012c1aa85d5081a258c08d89b11afe0e5c31f928101223afa021c03506f200541a1804b008609e422181f08087005401a8379109e0d0c19583290d060c6c025859d035617ac211835506b60d64197804312fe0efc20689c10bae40b430c863704ea182402d81570a2e15f41618947109a064428f84650a0e15444af839700be0d9c18c86a5013a1f043f480ab910a1934276409da5564a9406988250c9a3e341b6405b86f20d0c4bf83bf06561a0c0d585eb08460cbc26e850100b60f344268aa30a3e118c54085510156) (ReplayFast.packedGroup 6 0xe2499192e50c3e0794a3c8e8283f3012c00b8931051507de305886a80df182c16d806e8097012c9ef41b381563542025c1b301562b5c02541f1829a2c6a025c35d015607c40258d51002a345c901823b047e26f434f831d0b1e1ac48d8895528aa209441588230a3e200ca3786ff0f1a39cc08283c511561b9c3e183c30c3624e2025c0ab1aa207c409d939d002a0a2c34f86b123622094415888b1f1a1bfc1b98115050a012cb0b893883e306cc3a841e386220bfc10a80d883670c4c0d980710397182c99341b3939a0d7400a80ab127206cc6a8402d803e00b20dbc6e3076d03b6076823081933e1c283402d805a03220d9c1b30d3e222c8d88d16836700548948d168363182c32d41af891e2c5a0d1c869164e03620d0d39d0325027624a809c83272d6c2a48b6c82b7056c09c408b86f6022a09bc0b1026d06162cb860d0c0e18b45a6417980361a1a0add3171a4e030209cc20d06ea18ca097c6950b761a14368401188da0042060c20d0d7e2ac2055c12f0242005405592eb0272005c35e853b042a056c1da86c701820dd434f86b11056208c62183030ee6374437f92a723623b3430d92fd071e193c10283710959056e09080ab25d604e400b86bd01821a7c358882b10461bfc953869f18861dcc6e894c11d9a186c294838f0962312a097cd5901571a540558615025e056c00b846d0fb60044a04800b860a002a0add34f015504be055813906f6185434a812f269e005a0a2c53d169502ae09c92eb002e083437183750156048434f86af104a3e343c18015028a3afc0ad92f502f20474a2495c1039905e61ba944925fa512c631415b86ea2f7c0ad92fd2a6d0516090801501561a7c35792eb0272005c1ba86e3041a20940c28179028a21a47c6878325ea04742cd81cd0322064cae1837f051e03d499e856f0e25064e09c8017041a1b8c1ba88250f060484a65835d0bb24bf464a41859f1a2aec7c6878325ea04740e681912026508473b8e5705122e720a2c017041a1b8c1ba869f0d5e20947c68783028a166c08e818525ea05e65ef817925fa507a0c2d2f51575051661f80cb169d02ae09c814506ea02aa0bccbf325fa2fda0adcc0325fa301a0a4d2fd17a1051630886951d5e1a14ac0413f9aca585c6234139a7be04e405586150d2a0dcc0978954827302ac44893df0ea204ec2be813908464bac0558015024224e44de869b1082526ca58935d0c360c744878227104a20ac411839310061bfc3c6835d1d16193c455888b01de121ca4e82a70e4617dc23984b68277005468b4139a7be1d44055857d25d6005409086ad12aa147c68b8939137a219c34d884129624d7430d831d104a20ac411839310061bfc3c6835d1d16129c32788ab096a45f4a7d41359ac2152c56d412f8dc65872090d2eb00e102860508b6a82371514456411185d60332087c7f10ecd041e4a18282818f031c04340d3923a17d2067d107222d03362769167211605848dc40aba5d6005a048c0dd22e50206394801080df0e54302405fa8d614f413e404b80962a842a68c468097152c39940438a92317200ac04b0086095c00a95810d0a4bac3ce80811255012e1aa835b002a010c12b92eb002e2284ac0868d0c2251fc3ce94c5072e0d64150804b1f96017c0378b9f161e55946d480a1225501be4918c93019e2c0a02fc01719fd012e12b86f704c20cdc04989e7117d010e1aa8043002a01bc1ad88a1002e182c35d86f111e5010e0378355072e00541ad80ab0086184c3a980d30525010e055801500de1b7c1aa835906b6010c6508a7b1c8e2e7c02f88ed2aca249c72c8da90f321e6c3b587410df639ac2fc8e0d089231ac7124043802a01bc025835b015606ac06680910afa041c191810f03d2010c9b785510ada3e6c0a6838a821f0c8c35183a70f2a0e8c19087a50a4612543b586fb069e0524229410781560d6c62a854918cd034e36f86f10dda12ca025c0ab0095033e0f783a70f463e342a582bf2c2d033604880ab00de15f400a835906b61a5c50d89f710e221b419186a3019a06ac1bc840914e617040ce82890c421e647c68b950ed61e8c174834f13b60e9a066c35906b6248c055c01500de0d5400b860b0d761bc40488359126202ac5378875160902ae1aa8359002a01bc04880170c161aec378893115fa02aa05ec2e7291902ae0558f2f03de2aa2055c9d70a9a283a048c06f002a0d6c1aa80ab01221d4c673409180de005404886bb0c161bc405e409186aa0d6c0558cf7167e30dc1918d0d0d460d6451483970d2e3414048858f05121e643cd825d0ed61e2c3a086190df60d3425f8e6b19fe336413284490baa1aa40088411046633041fa8121249d02f6055835506b62542055c06f002a0d5400b86bb0c161bc45628355002a01bc055875320d502ae1aa801500de005c35d860b0de224c455e8355002a01bc00b86bb0c1602ac37893bf285a0e5c34b81b1036a06dc204833f22d202ee22c800281571bc454e854b184d01be1aa835b130a0d5444f801500de238414282a506b60d543228359015602ec7198c81134e33b452f89a90d464a7c1918b950f321d2c7c6876b10861e8c1a7930327520e9c0a58495040102ee055801500de23841428355017602f43d78c82817b0d5400a806f11c20a1405580bb054a191498a87af11fe24043da40bb99de))))) (q (q (q (ReplayFast.packedGroup 6 0x8be15686490efd087e242847d084a02920ccc52b0331080eb239489049105c625080d880a3042402881710405081618e837d25e90296071871b0149080e00a8142811f01940ed8487011e4b6ca30411588fa543441a40df9df63be43684043802a0c0c06f81150f6e080c59293f90f024cdc3c187a30f1a4a9c1528205063a3744021838928ae4c0c1d692e52aee4bdc98f82e903b64eb2101c0150606080c0c08d8a8407037c08a87b7043e080c1758c4305ce1b6c1ff421f822a227a101c015060604543db80df10660e9411c87a325d63e343b991fb0085045600a8303022a017c592818184c2243a08dc2890c360dac12e874b0cca210c766411586be362a06fc0df02360d7c6c5805f0301037e06f8d8b022a1eda0c0c263164904560218afd1ba1037e08d8d5905b6037a021c21f0086312a06fcd290d4e045406f9341026e1a2c2d0859f0b8a00d406b818109d615e20c0c2570a6504de2e985d7093e4cba06fc115002a4f7c09b954301be1a3cb31832d0a6608bc12b40dfa7be045409b954301be1a9c34982950302094457a4181852a4f7c08a813701be03c435380150d7a1a4c3b98b2518860c0c6e8858f0d460c7430d81810d22257425f80b128de1e2c162881310762014173865329b21b54a99857f08e632da0c0d5430d16167c54a85330162060412b4137840604dc14ac24715f504de06f86a70d2604dc2cf95e9033e00dc48480b1058a0bec55f8641093a09d42ea413786f61af4348895d204a02c41288a0727da107416281370b85080e06f8015040614ec19642038d1a1a9c00f8247045e53342e981f31de62afc2bc8283082214240434115802a4f7c1bd86bd0d26183c9a780df1a521a9c2ce849705c6154414a86050c0e2c946218dd10c3218dc2bb83d90d461b54348883f04061bfc0188247022a0b242ef894b29821444a7242958c1e00541bd86bd052a0a5c101895d04a20b92101c32d022e40e4086820329550b961bd801d01620cb41678691129640940e742e381be4f7c1718abf03410b8e128824700dd0686307837b059e0b2405881a085b7046c9ef872b0d7a3562169c23902410b4617594568587030c3ff42bb831a085a0c2c1850f9508b634a822c856718e4170855307b90ac69c78bd081bb00543b740a98152024606e809085371ab402f83628533266c56942938942162a096c12d1645016602c9580850f01c4956427d863a0e24980426b8b2a1a9c180426784c2131a131c2530155098611c80aa84b71a8c1ab834c818f01c4a4d401b8036031a12bc4690936156a115c0990c221b7c1ff865909361a1a0e9c701117906c60e981cf0216461205bc05f002d01762338f572275016605b825500b20174115829b0362032c36f86e1171a565210fc543043d02de11582b3016e19720d8c22b05360accac2862f03610956115801504c504d633681350b01093e54d8418849b08f418f87f88493120c23887ac848303bc3e489c2846f10dc21590ba846b05348f04233a2de42440b091be83e712840f9423180620074131409f813e271a116c6bb0c1a372205bc0b70bfa25e4ab342298556492a113c2d52a6a16e2096cb6b025a2a1206ec00301ba0ab48c1421187ce2f4a107cb49047a2f42104cda907d237ba102c303047a046a0d9cad30ba506a69c38bde83430a5c037413d8d7604f209fc3e707ca32c2064c7831f1a04fa042c2630456204202fc01500bd01beaa180c880bf017c0388089040202140d0806f040202140d0805f0b5217843b185dd06ba0c14147837f0d3e0dd4106850116021acc41287831f1a04fc6328a1901fa31b20d0c08500be01c40d985a9010a017c2f081a90bba068461841a98a1a1d8a042c05f00e202241008085035225cc10483948353017c2ee8c42810b017c038820f00be177460285dd282a02142d541a18bba50541138b69025627d20adc10929c904fe1b286292b8502162a28b7e80bf017c6e881a102b606a402f835d1082208c3c688251f1a0a941cf8085188615142a1813f188e0e3c99c88e2810b2104411878d254e20ac37f88251f1a1e0c34d831d1156310c97a837112ea3174042838f11c6585a0d0c05f0605056e02f8303273a046e08d83a916c1017e0ad835d03420804182828f06fe08341ba93f3040a154441b839d1a2a0b6c17182df042208a42bd950b00bd08a62a888370a7615b4a72869f03221abc41288231f1a1e34ae18a1d07a631ba108c60f1cfe5502102d33d04010686100815b060a0a3c1ae81a082e705cc8ed81cc83471aa427f868b279106861bf82010d5a4cf42a8883710a614620adc201267a15440ad8201051e4e140d0415b86220bfc0d1815a83530e840d4406f86ba1aec309830d0dc20dd4106828f0c7619dc447806f10ba02bcad8406f80de03620d4c20f035234540c98eb7040906a6107821103520c0c22b939d02362d820d4cbdf225206a210dd39d1655084610083130cba5024147420f8c16402a0d0c1a11a2908169ce8b9884030054169804a8367182c9ff404b809606ca0fcc6192c5d04d6142955080974f7c0fc82050096177409a404b8096081409d8751135e1a7c3588823105e4a9c3c6874f0402253c2a58882840b02ac56b8015009615342a48751135e345c444869f0d62208c41792a70f1a1d3c100c939098e0c74a9f957b2a3a) (ReplayFast.packedGroup 6 0x152469943158a9202ca158c315002a220442383f3083602ac11c869f0d660e7c412882f0f061d3c9fb82b12951106e440801507e6211c055823904a62c545a484c7075a1924a2b43f3910200541f988250f06106c055823927ee2a9a20dc0ab04724fdc5da8bc3045a35e21f9d2a311010af6371808b1cf60a3c15e8010878f1a8c1c780c915ed0db607082ad05e1096612c80aa8343017c56a402b83c600aa0c2c5f317bd016602c818482a307941f9413fa7524c8c24a8389063a1d3c3a38703074a0e9c9fb92e501d6076c202411b931a380c99183891faa4ea424a83a501d6076c20840b3999a02cc652815119a2046c669841b199604fc0d08b370cd20db20d0c15119a2106c66580b3194a046c66985e30d3e32c42558f3105ce04fc7a28239040233543588823254e005c1e38551034241aa20dc36d0236334c0a88cd1016632942f182668237010c08d815119a2143c20d411b8236010c281831a823700540788b37199e33540a88cd117720c74613884b023502ce05982e319a502ce05980ab047200544878bb88167005466582e319a633540a88cd10bba1a7c3588823254e2ee405983c790964c4a059cccb05c6334c05b815119a202cc59b860f19aa33342ee869f0d6220ac37f88251f1a0f1c32786190da658b41428839184d0f1e1718cd31996054466880b3063a02dc66a8ccd0b3a177434f86b110461e346588043124a121c257850d14460f1c2018fcf0c32532466243c787261b4c1e38a0882a333340a88cd3008624c400b415180860ca428580150a1e140c6678a23198a05345dc831d194a1a4c0368ccb19620fd409f853f198e1af40ac87f9047a2cdc31d814102a2453220ec2790631106e6658a230a0633140ac814d0a1632942ef8ca519960fd409f91f286df29f49fb421b98be086c5d3410586de0412161c36f058509461b7825084830dbc120441586de207a209c36f28f100361b7800c81870dbc061441186de53ea206c36f0de903b61b780ec88130dbc9b0440786de5262202c36f08b50ffe1b7901e87fb0dbc7af43f386de3c0a1f7c36f10390fae1b786c287c30dbca4e43d986de50da1e9c36f0ea90f3e1b787e2861f0dbc18743c986de270a1e3c36f26550f16b16805a8023185435d8010842312341f28210878700545fe43bf8bba480a1ddce6f0f490ede2878042876b0ed424a848725290ed69488489252d0ea627494e087470aa4156922c87170e2c15582ad1f690e2e7ba82a91ef10e1e36286cd077a20221bed4e502810d06349851882fb1f441a0881a822705f408986b704dd044e0be880902250de6337876886ef1a8c99a436f86ee2094951836e86ef00547c6837711ea4c7c46943779f1a1524465931f11e10dc648992fe86df0dc41b7804284fb04ac13e436f86ee0054281850f25f60dbc494886312da23d498f87990ed61d9a1bbc35f06e10dbe1b7854910b50dbe095836f0a9223c21b8c9870a9225921b7cea7263d0db600a8bb884673bd4774864b1df9033e067823286cf26cc2ea43638a02010a089d4e102261a421adc6fb01921e3a1acd37f05890d5e00a8c3086a30d5c2ee835086af05346fc4351829a37fa1a1c33f002a0a5c0958ddf2c6a378219fca6b14c2177402d433d8db6354a11bc23703822ad209ec37b02790c5e19e8a0e85a71a7c18b882727ee0b4c358433d8a92284219dc57d00850ce64ee86130dba4f2a18cc5950631041630d838929b20c74351883b10861e0c401946f0e9e4bd42f983c9020a0e9c26b81bb102d0b0e2f580711082186c063882b0a8e4ab495b854d0dfe0b0c32743298c560ca2063c5eb018d055e0718f228227044c0ab41dd83ba57ea016c03100590cde1c4937c829f1a940a7421f808e087a157c761169a0a141574135870a04d2196c69f28ae0e2411c832c84c309847f94315862a01b4563432d82421bf2161c0ef090e0b0a195cf8d0b050ca636d88650c164fa218dc6a70c1a125c0fd43198d4e393c2de430d871e046a183d0150852401a08ac0e302290c0e6e280aa860327dc591812b16d50b5600a818d06c50ade100894484df00541b1423783820faa115c5a500dd05e62818042825f010c036c22b0cae05e4a638595240a10fc036868104de175a036c12f00da195c36f858b0ade4e94343422b80da1844754822b0a6615bc9d286df0d0e0ffa0bcc06d025e0adc30886df0b1615bc9b140d18a922922036c06d0dbe04bc2c5406d856e184436f817900da195c25082d70c86531c2ca826f298608dc068857a82f31b7c30886590942198c13d81790b3108dea288940825f1b7c308866304f604ba0dbc2711c9d04be30886950dbe04bcac0850f0b0e1a1433181b701f6084c09795810d0a1b7c30894a10a06142c2c386630d2a06dc17393f10c3253142ba94c705aa1a2c0e18535046e1a94a24825720d508de1cb8845109208da097c12f040e02ac4ca412f8c221b7c32b83b9025e03ec10981c32b021a2c2c38535015635fa15bc6df25d61a541e3822b056d0bfe2ce889885f7251448341b18eba06c217ac04f036108de4ad823724e610bc85f42e58d2a3622171c50b008507ee2ca85b91c4607ea16dc71513f90a5e60a8c16852b039c778803f0fd50a267f0911903f60184a33425d8ece3e7c8fd42578712527a128d32508821dd2124c51f2a29)) (q (ReplayFast.packedGroup 6 0x17920eac75b0e4e1de438882f7112a0e7c0ae826e839f09c47c240978d2a03740988437012d071634a81c501ba04c4b1e41c58d2e3a443268c3101de1a5421181c50d3e07342f28e450eb61acc3bc8823105e4a9c09f82f6839b017c021850d101107162118e910c9a022434a86cd0d261b2c34b85e91c861fec9b482711ce20714a95843f059e3a2443990571d1904b633b86cb00e20acc4da404b809617ac33986930d2e0a54156812d1722180477241c59ce216b474241bb83a609ba0adc08907163ae475682a71d69052616f828281c725246f3409f81120a0a049c42307e90226071808901ba056c0dd81490126127c013828102623a12049c1490112024c04f414982b605220ddc28102b619dc36581c5039a17c474c815b01c602242ed8e8901ba1a541fa81ba839b056c0388e98838b056c04486950d260fd40698e8482b71a5404483f501c607142ed807501ba1a4c0ad815d0a2615f40e684370262400a0e6d0232056080c80341c58112037434a83f500ea0c1c0dd92571d1106ee213842f1d09056e04480e3068104c621a84311d21027e06e8695201a10c4b2640938112037404f842f0852024c803409f813e0522085c0dd0d2a40ac05bc4252ca5027e04480dd0d2a109c215809787ea400a049d6430113042c04b86cb0cee026430386cd0112024c34a869304f63f1c7678f8b0262027c15580b7116d042e21186930d2e074c133827504f60a040858141056e3b747708ed91cc200fc072807d022b1c1c9bb8b2c8217074c13382810376108c07186c50d261a5c0d581cd1cda056ca5a8e65101e042c0e285172b5e39742be8e85088e3a442c58115202e120c746415b850209d40e6826703a606ec07186770ce61b3436286932c1a073c0ad80f51cca145c2c581d50ba607cc60541d5829a0c9a0e6c1d304ce06ec13a80e303aa3d4c0e6815b03fe3c12158c35100b507fe34983471eba0ebc13741cd8d9a3b640e68161296a3c120eac1d304ce06ec07186cd02c605940ea81cd296a3b520eac1d304ce06ec0b180e5035609ec21180e30d261a5c0ad8f090a2e00fc615857d0e121c3499486f903aa042c0e281431d4a007c05182a51136561c78841d581ca06ac3498f0103aa07fc107c39f04dd056e3668697296a056a0ddc2810d2e038c36686c50d960ac41078f6b1d320ad40d581410376037a15ac1e30afa00fc918916d1e4e0754a5a8f4885631a4c3e082750d2a19dc33986cb00e220241898311067e0a642e9426783a61a4c1dc826e83c71a4c28b41d38a1a010a0a4c2811d31038e13a80e30cee19cc0e981e30291074e20b85d681c7074c15a814901c61b3436286930d961a5c1d783b91fea3dac13a828106ba3eb474c87c1068e059479380df0212476c1be40e383a61e7c0e98267061254c441586ff104a3e3433b86cb2b120f741f982b11d9e09d47d682e70caa1084071820f008a2cb42a5875f0a92592a210c2851bc6585c63043f383a60c2417386951c6e54c441586ff07e6389c4b48d8e87e71a5471d869b1ba61a5c607850514c22434642430983a60ad634a869306c60022158c2b50cee1b2c02f886e84cf074c0388639207627143748695016e2d1c71b420f84f63e2a0e9c3130293052440441b7a0563a6406e936d101a10cc80341498a0a010a06ec01504ce0372082c6a1071e4bca06ec0dd18460524021810508c20fcc06e8c3d0ede04ac06e82b1008615f4475841e81bb083c68c814905621dbc0218421070a140c422850f08c206dc46b80dd108e074c89f830883a71dbc18f81d286130ac43b7804302922b245a2823b106234b206ec0430292143c23082b10a062114350876f0dba15f406e80bd047a10e41848b45114a04ac20f44398086052436e80dd0cc510860a480430a1e11843b7831f0842010c0a48503108a074c652420f841e152c059420f856205243b780432732083a20fc389063a0ccc3c187a3074e152c20d42b18ede0524021835f0a060d8442284611a6653e418e87810f1a0ac20dbc1490d4e010c28180dd223206dc7f040bd979a02f49d1441b87121e3c3d1883b1f9e053c1d2932301d6158c20a43f38a06211218ac2eb28d90ac62108fce820b0edc0a440dd81ba099c3dd86cf0d82041446b86c70c4e0ac42a48b45056215243ea86cf0d82041446b81492942211c30682eb29fa34b2158c7d50d9e1b1c360810511ae189c0a494a1108e183468d95291685083e2878460820b04141588b4904ce32bc1078847084244fa107c10505622d249fc87870e5e0cbc107860b1a42353496a8d328563099c1588ca30562041418a8847168608f43058d1b2ada30ea18ac2b1020a2d0c11e82d08563041413381490a920edc2308149168a010c059823d0a0657740a68844820b0414021423b829a0b0a082c6cf02921b0476288470c1e099c1588d211a3624ec651831d0c36163ca6c8389075a0b0c41d8843047e08ec3c1874f10a20412158c6cf02921b0476288470562140c287884508c20fcc133814d062a0b0ea6c95492af50ac630785491a59099e1af814991020ac40a480b711ad052644082b1008605240388266829301b44238015118a2f7c0a48a8705862f420a4c01517be01b4423807108361b8c1ba820d0291106e00a8263162a2f7c0368847176a0bac0638bd085632204158876287e7) (q (ReplayFast.packedGroup 6 0x3c9a020c0890d2a1b3436286930d961a5c0a0817d038e54b416582dd05fa09ba01cc047011200043d5804b0032001401c8041073e0bdc3bc92db271a0c2c03e4041810a202201cc0890f563e947a98041014200f401c81871dc1028603e870f0e221df439193251f321e4c7d88489097a3b8c0f6840680830e7c1ae803900fa1c3c3be82f680731a5434b8039007a01047708f9d034a050a023c08900021eac0258019000a011c1cf835d0762028415280a505ee1de496d882100fa00f404940a58d2a1a5c17b877925b630ac410807d007a025c76e8eeb04620d1c0aa8ed4814302243d582f90ef24b6c410807d007a237404940978d2e05040b781c71d4a0d1c75e40938d2e3ac404f8ee0807700f401d803f1dba02d4756406180763c6441040478d260b52000c0010126061c73040018126398403080011d0a00640028e7500d23a44077804b0d2e4edc0a081ab008e3a540508e9d0912025c238847d1d1a3974af3829129c6071c28f8e6901fe0424b1189a0814302840258e91000a39d4034801900023a1403080931cc21a5c0a080471d2a06ac06e86770ce63a242b58485043e206472e8e81038e094473640a180963a440028e7500d200640008e8500c2024c73086970282011c74a81ab01121a5434984eb0506145c0be857d0b0e0a9473683f928123a0204bc06100323a44077804b09721f343be82f7073e2022023c1ab090e03b473681c71cba11f402380a481271a5c0308c3100023a1400c80051cea01a474880ef0096021460e80970126121c05092ab03ce11ec1f740a1810a001434a86770ce61a4c30c85d30141024e34980850d2a024c050c3431d31025e53c812b1bd9024e0308085183a001434a86770ce61a5c2e986190e0a0a6c72240618032018474840858096025a000ce9100320004030c64d1d31000602b80851cba3a4434a80a1048e000423a81a513263a32000c0851d22006407780571cba018404980051cea0bcc3bb93290002029a050c6970d2a57da049c695054a0aa412a8e78810b3a640428e9110e63a3402b801901de012c34a864d05e61de443b93dd0796415c744408590e6015c03086950d961a5c152808500ae08e41ef8e9100321a5434986971d3219340388c311caa29a4721404b8d2a108c025963d00963a442188e988097024c0259003026240aa04fc1c70281024e1fb8057800a027a00cc0891fb639f400c84371fc500660448fdb1cfa1eac0028093003204740c382830d261f0434b82db04720cd200cc0891fb639f40028f950f56024c34986971dd2006402b8097056d015e0448eb900ae1c2499492db0d2a06ac95a8a1302ae0a947e88fd7079a06541f888771fbe0e2c24383fd0cea3f3200cc0891fb639f40028f950f56006404bc1d301b900660448ee901261a4c34b82b701123ba402b870d0df21c1c062938325b6019400c8f15068e3f3404b87912b323ce40e08f58812f02240d586930f82137434e85170afa07f47ac93af03820ec42c38a2b1e723f7c2af81dc803323a40d580891dd2031479c960d020603cc9988fcd03be030c4dc840d1fbe3ed400c8fe68127015c38493290e0e0194044815d01263ba40b281611eb23c549988fcd018613bc7ef409382ba022434a8697276e05040d580931d7220d43308fd08127057434b81410112538c0e381091eb2058c78a405781121a5434b81771fa2015c03e945f007a057477493b70cc1015e04481771fa2012e34a8092806300140448e911f4a3e143d580bf165900160258089000a3f6c0e78031054e154c7e040318112012c002902b04e21b3436583d10141001604b804b04e200141528609054a1a54349815b01d2002401881d30d2a1a4c34b833f06863b74990805702863d3c08481631e1100c6044812d0d261a5434b8297047a390c32686471fce0b84004826d0062074c04486950d261a5c1a194e31dd103a60448fe31f160a9c7e340058096154c1388089012e1eac02586cd0d960b1c0508fe31f163f1c002842326da06dc763903b1e4a408a002c08900961b343658271058e0284002809681431a4c0968b90800b022433b86cb1fc63e2c0f9903b05c2001204bc27100963a6409686930d2a022473e8e910c9a390c34b86cd0d9639c41e8952a8097012c74c8089012e028402586cd0d9640ac0ff903b0b9a40549b681c504e203a204bc0a10096075404b85cd205640ec0ffc1ff04e23e2a0ffc69503e6108c219965283e700fc34b864b18621a5445395d5047a1c446eb87230a8612f204bc08903aa1eac13480a100961a5434b902b202a50fc9b681c5090a18641ef95011bea3e2c01f95d50e0e1c249b486f320ae408c43980971f8e003c14a8765048507560258e98838b4db422380dc81d30b3c7c58873007e57548118f73292d028602580891fc5012e13880a10112012c73e8fdb086e03747bc840b0e1e1c7c0f940a18112012c73e8fdb086e037407486cd0d261b2c3238fe70b9a3f4c223848504e237d47bc840b007e1c2470c93290de63f5c4398eb9059e025c0ad8243014e028c2ee854b0141025e2ff867c8097071404b86490c9a40bc2e6900d085e037422380890f561a5436686cb04e2073c01f8c2b1c321c2480e932909360f344398ec9059e066c0d586610096529a04bc1c5012e108c04487ab0d2607540f9c5e9039a) (ReplayFast.packedGroup 6 0x1a7c131801500ae0cb458e94a904ae02ac3d1861904720aba02bcd7f04c600541758b1d05a602ac41e82392752192426340418082015c02c8e0f00720834020805718e600545ff8d7f2a4e1a6c1ba838f01923a5a02cc04100ae522a01ec841104a3e34802803d2c2d015e02f8d7e808300e4020822d0085010602c8d7f00e200e413185a9002a549c1ba805700da08346018b7b1c3e010442088251f1a4c2c314963080b3010c6bf80712a4e00e400a83750dc6083497e8bdf04c231da02bcd7f00e2549c055823907863fccacd40558d460e3c46f810528421b5c04e834e80a3165c02c404d8c320f12025c4ab01b9011e1f380dc808331e40368c72807b186417f403b9be204bc6f9403995a2355c2a68ae28063005460940198e5a1c841f083ff00d20d2a006c7810f064a9c3d18aff0dad001634d85eb000a33c400493d7017220e2004d4bb0eb21e3c30c832a800b00149eb94bb0eb21dac3249308800b20e45ca874b0c92210c1394001801a022436286cb0cb60014004800104fe00042218445084600340188019207500c60068001088650fc222817b01121a54349834300a208cc76e84a91ddd00660009015200e3e2c13c88c71f590026002800d00021a54349817b0a3213cca1f8008800b001400680890d2a1b1434986cb0032196ca1f80310846074c021857d0a02161c01c833f0076022434a869305623c5201dc00100763c6c7908279032e3c3201dc6930d2a0ac419f4039801a022481d8f271fc640ac80a8f6b00ce075c25e80ef090a1c8c1f04031801a50fc04486cb0d8a196c34a869300130374004902b016e405200cc00500021a4c22184eb031e1462002c031001a000433b86730072006433c800504f2174a002c00501ba003404486c50d96197c34a8693001240ec7f1902b200e192c2984039801a02240008423088a110c7fe90151fa6406478d9011201a0ed4324806703ca03bc1f7847d04823b0a018c4010cf200043498031031e145a018c4010cf20064362858b08020034a1f86790d26016c19387a70d6620b439e80391e4e1384819401980021b1434985190a26062c2c5400d8002003400c86770ce61a4c22184450ad6016a006c001031e00ec06e80190002022434a86cd0d8a1a4c365869704fe013c17a82cf128a003417d8edd1dd20ab413c803101be041c38c403b81ba006400080890d2a19dc36686930d961a5c07b818904fe05fc043801b009e007c02a82cf00620c040ad82dd053a17fc3cb839505322474004810b1ff900c636580890d9a0b3c34a86c50d26037c76e8ee91dde000c2d682ad17110066000801903d20624018800100ea1a5434b829b1bb6299c609812b02da1cfca1840318032186438292ab006200ec0f3800104fe022413c8fe31f163eb42ba844300d20874803902b202a0134077848707820f641f5834701fe05d4793403b80624c1c416873d003200e60008575000206240f4807501121a5433b86730d8a1a4c36584430cc615ac1a1816d067d00c630c92ab0002006413f818901ee03740bf8087009e007402a827902ea00e42f1803100763dfc2188f848077022401d8f15068e3e5201dc03b1f3a3ac41f1896680770874146938d0ef24fec76084d9000500e60238fac80631a542f180710bc2375c3158dd2803300040c7808928120e1a006c0010d2e060c0a0400580021a543f7400180020224b1f4001809603740e98039011200043d5804b01ba00640028031007600f403e87070506019434a86930d2e08e4020864d0c963dac0b287c105b6003495b920314cd010634a86930d2e3d9481581650c920adc3e081ab039a4b5c9558a66807700c401c808900021eac0258019000a1a4c34b805700763e947b28ef51e3e042479083450692058c3e0930f05b500ee34a86cd0d8a1b2c34b864d0c963dac06f8fad2076050478f817d2a5a56c408482b9015e3c9c7e3834702c6023c7fa8903206500c6000804b00320014349869700763e940188ef5028201040d581c71f0a12947644031806200ec34a8693068640aa018c0050076000402580dd0cee1a4ca61803100823bd40428516808302243d586950d2e05040be81ab038e0a940308ec8807700e402580dd0032001404486770ce61b3436286cb0d2e193401d94c30ba6175c20781e30506021406f81412a5a082c3fb8040810b1a4c34b826f041a0ada01dc0190072192c326808900021eac032804b000a1a4c042803b00fa1c1c0468fb104de0ec47fc80c3068e40dc2778f2a811b02243d5807d0e124ca438380c50d2e02347b8809701263b840cd81ab0281025e7b89639012e06ac0cd8eb101e60704799810301363e4414a85eb0c71026e16e863d02e23e847d481e10331025e34b845c811b02243d5807d0e1e1df4046809701121eac349826f073e0bc4152809b041a010a04dc6930d2e0adc05d409780fa1c3c3be870926521a4c04b820f06d9025e76e81bd0136028c0ab809702b5023603e8709265202243498697028206ac04684a501460e2c0ab80978c7a3e02046c69304de0ec404b40858d9a1b1436586971f5a40ec0428707104201f4767803d013e037a042c065010a40cc243808d07a63d240f291db1e4d021636686c50d9620642508ff50082037c01e807d0e1e1df434a86930d2e09bc1cf82f1054a08c4a058047868e)))) (q (q (ReplayFast.packedGroup 6 0x5cc1af8015073e000401e83f505ea034c009809b06ea005410682f507ea0d7c06980ad0f8203743f485df0a49000699e8551060a0a3c1bf801506ba00ec0008071106e017c6ed8a67182603f42808dfc80030834371835d002a0c140008353010a0a3c1ac80af267a21a4005856f02920362005c35f1afd000699e827904fe27341ae8305051e0d7c01d85512c02002c04195ed06fe0054211850108861754355800100b601c441b805f00d2376c44b8a66800300048c240b98442102205bc9c91f9d02d61b888f881635204ad785970119029e24f809c814b41fc29590c8810b0dec04295b0814706b406e40018002169a050c0010b7d027e000813c813b0004127409b8002189204bc0011305024e000863a811f000427a408d80020432044c00107ad021600082c080fb000434840738d4a16c2034d19f2302468c8bd88c72359003600a86ad00d200341374069807a0374034800d02ba01f408e8089010a010c2be8201035617844208823105e4a9c3a780732a3a46d419b838927522c6446783a7092a0ba40ed841480e7010c2be8201035617842a492a9066e12540394089801a005c03480dd007a01f4152811d0bc217ac044869b1082209441187831f1a1e3497a85fb2b410226034808581ba178434f86b1104a1e0c97a8d1480fb00040218201040e178400b807d027a0bb4aca819101621a7c3588825104620bc7c692a7127e02142a48ba5027e315a042c201002e31a42f0869f0d62208c953882f066e4ea404285510c3208aa042c13f289d01f62f080170bd61a7c3588825104620bc3f98f8d0f1a1d3c03e83e50b5e16d433685491096086c1d2834d07224a7a03ec5e10d3e1ac4417874f10464a9c4128f8d0fe601f41f385b5010a2c5c53e8ba4810b0fb409f8b5a80fb2f4c1f68b4a80e70e2434f86b1105e1d3c41192a7027e23247ea83a503b203ac20a403d81ba01a400680b30d3e08042f080170d5a1abc2a4882519863e341378cbb184a508401e81910d9e510202bc057254501a60068069002a08041c681ab02ba01f446c8c1307124a8c797931525562094411882f0aa2076c24a8f8d254e1d3ca8e80eb082a521c2ab8bf9000a051c0398baa80fb4a8c411882f254e04fc6894075892a1052034c00d00a2019600a852680a34a8c411878d104a1e0c0328051113a236c0594051a54620bc41192a7027e2892006c355001a0d7402f805100cb299c44e8dda80a3017c028805597922932028c1a100be4a8c412878300a206ac411878d254e3e3428f80430afa227418e805518bd014646192f480770004aa040298a7a0012006c04306aa003402f869f01ba30449d088230f1a20ac37f85e318261b8c01d8375041a2f6c25580290caa303c30c82e706ba0ef416d837f02e620dc2a8805117f2068c5f6840107c61d0a028c6fb175500ee1aa805f15250036000835500be003458f804300761aec3058dc9152500ee1aa8c1300e22f7c42088251f1a06745d5400d86aa0004370805f06e6184cb0e8920800b00140068eba800b0d7c002403986460c32006c015289e00341db8004801b0cec00680652a4e00140218039025e265c6dd812b083e014201cc075000a010c00680650072549c1c4807d025653e4102878300d21e8c281841f074a0bac01d407d800a36ec6e082eb29fa140c18d8dbe80eb010c6de8005001a04aca9394f9040a1e043c18069254e1e8c281841f023501960218065000a00e411e9527001a142c06e87d705a23702032c039047a549c006800500ca142c19480dd0fae316cab68dbe80cb001401c823d001a142c06e87d71b79010618e83890f0900e60219527007222d42be800d0082001201cc001000a1b7401c813d067a019475f9527001a359c11d8d7a80cb140c00240518a0637c2020cb5f0256107c2818b6e801b034451b400981d61042002d527000a01046bf8039002e019400482a500a2003470b406185ce072a006cd7f00ca010400b8009054a00e4002805118e60c8c66f838927b60a149df836a801301940048c7300c201d2004c07500ca01f40048061001901f60328d7f0082098c66f407580ca35fc0208017000a00e40288b76801300240328d7f16f2098c70b4009870a0c7c0328d7f0082005c00293db050a55449d392f70e963e3411c88430f4604848aa827325fe55dc5bb849503b6104c0044065800200146bf8041002e1aec01c80430c7601944988b7880cb00e40028d7f0082005c35d860b00861bc40328931180101960328d7f0082005c00280430dbe182c34d823d017a24c467040659afe010400b80050072010c35d860b0de250545d4406184c635fa006c01517fd00166bf8041002e01040028ce51afe549c57e8c78800b010475d8d7f000a0034a93884100af208c953813f105d00360028d7f2a4e2104417874f104a3e340068015008200e45dd805706f6183c9e78ba880af010400a8bbb1afe2104417874f163a0bac97f8ba8800b35fc02b80410bba337ca93869f071200145bb8059877652a2002cd7f00ae177400a8bff0082337ca938389063a0a940028c72801b08e402b80151afe549c34d8059001a01845ff8be913962f5a030d20315a900366bf869b0bba2ffc1c4800d27ed01666bf8057002a010466f83bf1775015e020906b2a4e35fc00a80570302300a02bc3891afe) (q (ReplayFast.packedGroup 6 0x49cc80b28067000400a86a101660b6c1c4814d03de03d47ea85630aca1e9439d876b02d60d3c1a58077064a0c3a013c0270bb6106401083d51dee00cc01d40598a9a010c6aa80578a06002a016cd750059013610889d0809320a43fd40338bb6106401c8033034d00e601c8049009a014408d809b21090146943852b242d0136099812d014901260248133025a4332024d0db02364a2a01cc157110e04e407b402980f6212c39a88b1024e0242000c0010085002e0218001018203cc0d58051063a05cc05f80650052016405986a3008615f401c837b00c2015c17382ef00920a14026806f00160f1c0f483208093554497b87991f1a01243b587a32af61d34abb404d8c1e0b2402688d080af53f45ca949300de0a140fc805a807301a41688039227e015a032c05102da0144079817300ca021419781030d461524055807500721ec418a80ad00de0a14306804c80cb021405f805102e603cc18e816d06f606ac02185430a92019403f8061023a04ac09180c7040e26fc06481910f1e20ec07680b506ee55ec99182ef0c3e0542030c6a306f60a941b2844f0f0207a43c69337078e17ea02bc0ad047201bc306808280a3010c030805100d202bc060405180c2016400a807100da02b436f80bb00ae08f4028824d179a01bc17381f700b5018600a80ef0176015c03087870f021cbc953933702e201b40568549018214f407f809300ca02ac11e824d0b6601bc305813480c305c4060806d015a3d4411e853d01fe024c0b7405781760054060805700e202bc0308068815f02bc021853f01fe024a030c05900a20a9409780ad047a4bdc5e6804300c2030a02bc15b0182015c062c043012614f407f4057819605bc09780ad018a010c1f48177018e04ac9f787870e8205ec1738bcd00ad05ee0e5865d00de1864565805681970f7c11c94c5015a0fa4065417780da14340bb4175a9ba532a079c01501e5040e2a48064810b152404240f7a4364a6c295929881a341748d481312341026e86a852b21b5020e88c805a80eb020c042809b01a20b4202fc61b1d9a4ceca99403d8752004a000c175267a0d7c00a81030aa20304000828f06fe205407b819100be00f448c807480bf4bd43bd878128e6017a081c10304ea0ee410a86e30fb20a4c2ea849d0b1505de02380ac82eb0d7c060417380a205c62a4805682df1524055416d8a92020a0adc01501dd040e1af805a80030d7c00080c081eb0de47cd402b820600ea000c6e3041a162c08e820d06ea00042cd86e306ba056c1de802b06be0a0407a849d0ae205b428c415b823a0834000859b075e0dd40ad416d987e111a0adc75d102a0e749c582df1cbe0a0a0abd0df0cf642220aac24b09ed02f621180bc81bb10ec06e4149887a03720a3c42501b9050e21580dc827b10a406e413b885a037209cc43301b901de03b80dc826710dc06e4131885e0372096c43101b9048621380dc823710d406e410f8bbe0372086c51f262d001629b8004821714e400241098a5a0012083c52f0009041626780048207132400240ff8d7a001207ec045045d03de0008138812f0f6c04b40f380e203be2a4809a81db0e243d1841b074d036606c80ed225a0a9c89940ed874608a2074d25d242214ac93040bb810a152405d40e387ca037206fc0910a8216aa06cd22d224a0aa491940d38d4a043a068c09b019708f4055408b833e0012037c06f0a92022a005c00b01c502b600580ac809b002c02640c780161f0202dc00b00b5031600582088187002c15f40c18016265205fc00b114102f600585e68177002c66940af8016358a055c00b16b1026e0058be28117002c6d1408580163302041c00b1b4901fe005896080eb002c5d8407180162fd2037c00b1bcd01a60058b6a80cb002c6d4405f8016328202cc00b1bdd015e0058c5480a3002c633403d80163082014c00b1bd5004e29a80048023550c002400d81d601d2005c00d0302002a006c00b001a00446ed801300ae332a009c043001a004462f8ddb0d36002c1c79311260e20947c69421036a2b9c1ba820d01910046005800d00260144008804280270d74006800b113a2f22005c13b002a3454021801500b2098c0098b19007a30c40058bdf0c36031c14382e705d60dfc14780b28017005401e8c3100b2004c11680b30016513a009c0290086016400a803d1862004c2a894d317be017c30c95751d360a4402c88fd2aea02ac6e28b4d04b208b413186ad1e9a032c9c5826f040e04ca02fc059008600f46918013802a30c402f801317bd017e12c806f049602aa009d307105e1d3c41192a70d36098c00a80c71d9a0b9c1bf828f0a92004a02cc015001a149a01ec00d008601b4032403b8a660012006c05f0019005e0958b2a801b16a435681bb0019004e58b8bb7174a0eac5f240118a1a0032005c00b15fa005c00583890d3e004436b8257080620f41758acd002a098c1698b1080231a7c30c80110c921ac4411882f254e04fc00a95a080231a7ca8e91130f4a15444138f872a861ac42ee8acd2aea0c0a005c0170bd61a7c03f838100161774a5e86b1104a208c7c6878d0bf5002e689807f07021a7c13180590325000600082e500160d74371808b0182013c15e83af06a5002e371800101160b941d086150076142c005911901561f14008400b84a600061ba835d041a) (ReplayFast.packedGroup 6 0x430a00dd0bf023649ea007c18d0166010c02d85870072006c02b8159002a005c01f806d001e020400f80a3013a127c06b829f000a06fc0e180bf03820094014861700ba1974a19827500c63a1c008814513ce04b408d90be805349b485c813324dd009603d80250245007e0078081008601b401f8039031a015c0ac85870166016c00a8017009e039c13c828104fe3bdc00f801d00420a84a4a868b0076043470d8035110e00a406f8143008a0274240805100f601a4032c12b019d01460749245226e48dc0708404806b01b4028805d2a260512007c04300da00fc01c858700ae02cc02d8017031a176c06a80a3006a013c13c828104fe3bdc2ea85d70042126c3458249001e01440328147025a49d2007c06d00ae0114007814300ca49649219267054e0342007c06d001e0344937404580da0364068926a807f0634021805b0b0e00e400d820b00ae00fa00dc0950132006c002403f8b3a1aec00a80b315a604642e886090142115201cc04300b6005c1fa4037831a041c0278039014500b604b9516802f0634059859501e2005c02d83630706045406381030d821b3c061802d01920e0c03b815512ae2b6401b402d811a01f43fe4017825e06342ca80b30086015c2c3810b002e03dc01394b2802f03f40218057021600b407882a1002a082c03a8071031a04bc0ac800703d21b04367803f024e028c13282710446072400b94dc807f1b3c360802d01e20a8400a807500e2165409780b3014e02842e980fb04ca532caa281751e16005e0c8806f0152034401f83a70f461e0c7c681af2b86005c97a403f80f20114041803f063a096a037c06d05b601ec18b951312b201ba08cc0b30b3a06ca006c04129e657741d6945703b6019c00640398bb6388c002c039000901662a58058822f015c021407d8232045c03e4127816643fa034c0690ace021206ac0b329990146067804701a900a6028928a8003000401441238002285a08ac0010575002e194800a82270004089408180020202085c31b0015042619e800a820f000411b41058672002a081c1fb001503f6144800a81f709ac00540f98002278a07bc001156903ce395800a81df216400540e781f2002a06dc0010925035600088b880f7000403d40d1800222c2067c0011095032e418800a8193000488d40c78002551a061c0011ef503069c8800a817f4ecc00540bd8a1e002a05dc6dd001502d635b800a81671a9c00540af8db6002a056c001198502ae000825e814b0004059409b80022eda048c0011971023e000821681170004510408980022efa043c001177902160008bc081070004589407980022d02037c00113d901160008b3c807f000459d402b800224da003c6b90015000e00581790086002c003850b001609e48bf827f22f20874015918d23520d840278003165a0114156875f271a1bcc3bc8243021e4fea003c007001500ae005802b0a060a04003d05d2352001c285811b07ea4672015c27522fe09ec8bc811500560004005828120ba0d8407285c322dd00ae005827b22f20a0482e803f06c209dc03c80d10a2a13cc06780fb00dd001e097802b231a16a48d4905d0106034405e80e70ff61c9c9bb871104ee001c01f828d22f209c48bf408380164174097802b231a039c8d486b70106046c2ed919d234a54d472780f10b9a0c6c138867d235645e48c486491001020e097802b231a16a48d4905d087e4674674870f0e3e02f2024c2e3001500ae0058001235201243538595010609d42e990ff22fe0b5c24f828120ba046c8ce8e4f2632140c28484f3234e453c0f2827b01e24bac6ba89a52586529c14e80db019e00ac51c91890aaa247a041c04900ef002c353827504f643fc21f94ca809316a48d4807704ea09ec8bf9179043a012405e407f800222ca03bc281001646a482e80d1023646740bc953480eb002c13f841c80e3002c13a827b063101be000821880670054019804280d300040344033800200cc034c3891741014e000892e8067002c281800b06c20b6c019805b00d214f4036803d23ce01bc045805300ca161c912816302be42fc8c2919680cb002c36e858b007601942ed927280a7002c36e868f020e014a037c00b06c201a416d803300b614f4036803d23ce15240d586dd242607743a480d500de1a3c03880538b16082c0294071820a042443f9277091649ca037c00b06c201a416d803300b614f4036803d23ce49ec07f86b70d46004c08585510b0e11242ed86d9244a49cc41d816302be04843858803217e465c93684db05020bd407c93b7016219ac23c81a9030900f6005836111d213bc01e406d80020e5a034c00b00020d840a0805b00660b6c034815907320e6c10980cf0502013c13f8279010e2764010841900da01bc8d4919d02424682037c2db024e2672036d14f23be442c8e591cf23e2049c10e8047048901a6005836102820b6c0199197024e2a340a6815923cd014e005806524e649ec7f886b70356023c044849f24fa014c85f81610236465caa2926c80a749ec140804f00a6497c89d80fd2479019693d8121026249b42ba90be8067016c005800106c20b6c5f3814d11aa1b740198a8b01ea15442af858b0022054c10591f723ce0e6c3fb83b323f2477c32e864917e501861db800a80b3010c4cc800b0a1e016402dc50b0015016602c803305b2))) (q (ReplayFast.packedGroup 6 0x15240088ade803719445678d1127a2038c18e87e50ff2186411e93c10045002620f800880330124021801907ea02940238057015601b403080a50a7a152401e80ad011603e411a4019814a152404840178086345c5ee800300da01a40978049009a0fd400b805700c20b6c000922100321b3c0ac81b11182478200cc003025e0124026806d07ea01a402b80b51fd649bc0578659014e007a00bc9cd0005003e097800380c2000c0178017008615f400c8003002a0b6c00d800f04720b443d4800c801f000c0078019002e006c97580252a522772012c59114a1006e0078043000658a434280ef05b100660018018801f005c0078003002a0b6c00c804300ae00bc02a857d0356006c5198a3510ae0c741c486a3098203b489f946f13de163c0658a3e803715f40d5854910be291c18e83890d460034076913f047e1e0c40189f125ea032c52882c304b6017c228844d020206e200cc0a50a92022a00bc0031a6100461c492f5040a1e043c192a70f1a1e8c9d493232af60e941d3849503ca03ac2098019282e188a007c2d9000700540078003025604740ae80171bda215418e811700361e3c3c1833100860094000805b004e376c11e810f00222db2013c001014a03c407e859500ea01c45b686c102260442012c0030256378a00dc003001e04ac00b81171b6e02943b38c68802f003c001812b014a005c00d80251582045c6d940258006003c09580a5003a4ea49818495063a26043c7876b0f063e343d28331074e0e940f581f5079229f4632401b802e003c001812b014a047c09481250092010c02b801b02be05940f581f5063a0074a6c93a90d4655ec98195dd027e12543b587bf0f4a0e9432482eb0c9603740a4802700d6137c1e080b90ce1006e001800f0256029400b804300ae02ec1d387a50f421dac95380250002006c981402795c236c40658b5c804b04ac0528ac1064d005e00780650005003e034804300b6010c05d800f002e05340138025183d009e00b80272a6e00f4042814d176601b419191eb016e19348f34027802e0534021800f0176009607a801b8aa2162a00bc04300ae003c001811d17f62f9c00b853d0079005e19380ab002e043c5fc807501e201c406682eb1635005e0ae851b050209fc13c804f00da006a008c37b05ea056428d400f80022f72001c04300ae0054012800f17be01a468a86a300062fcc5f38ecd107a1dac4d18ba68007010c02b8015004a000c0078bdf00d2345400a86a30a922f5429e80ff0a9213040a687690ac6159468b8be1013623240778ecd29fa2f6c41e82ef00be456424c400f8086005401280030196345a001c02506ae0124021801126b201fc14082e7002a003c012815d00ae05640018031010e2fe41c4814d2caa47ac098906c8007009402b8027008e043c00b919f1c46000a00bc15d276e0fec20c8016804f2fdc0298bed17ce043c5484011801e0054012815d0022029458c8bf700a600b45f686a305d6527c5ef810f17de010c30c9263231e167402b93f3276e10640604011801e00540129423004a0054007815d021e009c1fd918f0a7a010c01e805700224542013c10f008e00948cf9269022e00544c891f30023004417581f080230534055400f802a01240128d15004a0044013804300ae0574019804b001e00ac5ef400f8d761f2c30692eb01fa09fc113800f016a4edc0584033804a00ca016d529163100aea948b16804f00940528549013500460218057004a057400a8c1f17e62fec0448baf09820e14036814d0a7a4f0c2a5832301a600f42a88a970b1a452c0088dc2804b0c7401280a5004e00ac08b80ab029a1a9426087010e721f7c0b3816909c613940ed80e509220f84392853d0a8615a2013c025014a009c3c094f8804f1a8c01280a5063a1e343ee804300ae02ac0a68fcf00e6130438084e30726089439c856302ce05a4072830e804b009497a87810f1a010c02b8027029a1d9cabd8c6880534bd43c4873d029a059c0fa831d0f021e340a780730d4a1f7411287e709ca12441874027808615f497a87830f461e043c692a71b6e36cc4b5957b040a1a8c99192e90012052c2b08521044a0c3a012d2f50f121d143c0878d063a14f4021854300ae009426d8667098222ac6558009a5ea1e0c3d187810f1a4a9cabd932327520e240a58495074a00241d340258086015c97a8781254e1d1c18e84d5016a016c0128027040a1a8c9d482650ce218642c685d3064d009e0218057195500963c4873d0f021f740a686a509ca04f40b440138aa21a8c7c688f92c2e064429185ed002612fc1b440218f1e1dac3c18f8d0f4a0dba00ec31d107620f442187830ed61d3c19995bb2af5005e22380a2800b1a2401680808003005c0c68005011e016c1fa80008007000c007c00f028604cc82d400fa0c204ec8d1400181660634002808f00b603dc02b8587004e035400a814101b600dc0518279050209fc9f285d50bae23ec2ce82a3021200040124005831a001c059804300b6015c007809f0212001402780e704f20a0413f8ef7058a008409b868b003a176c1b3401d831a013c1bd81d11dee00742c3810d0075009600d801f803e04b40909272803f49b40a1926a8037491c89e923f059a498a002c18d0086016c2c3803900ae056405185db000a06fc0e0806d004a00a400d812d0272) (q (ReplayFast.packedGroup 4 0x3c0218001000602f402b85490032005c43d8a3b001235a2001c0030002006c0628019000a000c00d80010356005c02186450afa001c11e801102560032003c0610c8a04140958010800b001c001800b0002011c00b8019008602f402b800513f22dcc0958009898200a2002c31d047a1fe464d8a751c0e0e040108fce8003001c000801b0032005c03080030016001452b8de90086015c6db80cf18d209741ad837b16d90016001800b002e006400480430166000c0058061035615f402b80cf00da007c00993c1012618c4002401393e222bc5958b6716ba0c743f2801d11be004c076401f80c208f400f956d12f6577200fc061062e27fc62c40098032018400b8a4d1baa1f9430c93c116c6010c02b8dad04ba317a003c009000e018452740078012006c6f18dd30032005c3f28619000e4f045b2823d2bba010c0a68057064d001e00c8de30712374c00b8ddf138a44fc0038b648013018400b80191a96007c4d6800914c1007e0238d4b002e006400f94f328ae0eb402094172bba4fdc0ed849501d6019c3c383cf0e5e1c8448885b4803f005c11e801f0a922d5200fc3f50032352c1c48047003601b47f580f300050026095827d0a7a002200dc0610035001e003809e80370164001828b1aa2006400b800b00360b6432280170256) (ReplayFast.packedGroup 0 0x49002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39383 : (runProg 6 (evenMask 217) (s39383,get4 s39383 0) p39383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h23 h27 h28 h30 h46 h51 h64 h79 h84 h92 h93 h102 h104 h106 h108 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z6608,(R u1 Z3 1)⟩,⟨Z783,Z4793,Z7298,Z783⟩,⟨Z1765,(R Z5392 u51 51),Z1765,Z1765⟩,⟨Z2764,(R Z5809 u51 51),Z2764,Z2764⟩⟩,⟨⟨(R u84 Z183 84),Z4074,Z6772,(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4932 u51 51),(R Z7796 u116 116),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1977,(R Z5570 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z5994,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4395 u93 93),Z6903,(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R Z5048 u51 51),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2273 108),(R (R Z5646 u51 51) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3337,Z6170,Z3337,Z3337⟩⟩,⟨⟨(R u92 Z584 92),(R Z4577 u106 106),(R Z7105 u116 116),(R u92 Z584 92)⟩,⟨(R u27 Z1554 27),(R Z5297 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u46 Z2458 46),(R (R Z5731 u102 102) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3563,Z6378,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,Z6664,(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R Z4827 u102 102),Z7453,(R u1 Z821 1)⟩,⟨Z1817,(R Z5417 u127 127),Z1817,Z1817⟩,⟨Z2839,Z5835,Z2839,Z2839⟩⟩,⟨⟨Z267,(R Z4200 u93 93),Z6803,Z267⟩,⟨(R Z1074 u93 93),(R (R Z4969 u93 93) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z6030,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z446,(R Z4426 u102 102),Z6940,Z446⟩,⟨(R u57 Z1245 57),Z5205,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2296 46),(R (R Z5662 u102 102) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3385,(R Z6214 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4648 u127 127),(R Z7153 u104 104),(R (R Z646 u79 79) u93 93)⟩,⟨Z1614,(R Z5327 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z5747 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z6426,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z6714,(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z4856 u102 102),Z7538,(R Z885 u20 20)⟩,⟨Z1848,(R (R Z5527 u51 51) u93 93),Z1848,Z1848⟩,⟨(R Z2876 u127 127),(R Z5859 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4252 u127 127),Z6853,(R u7 Z306 7)⟩,⟨Z1119,Z4988,Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R Z5606 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6070,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4474 u106 106),Z7038,(R Z489 u106 106)⟩,⟨(R u92 Z1328 92),(R Z5246 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5698 u51 51),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3441,Z6268,Z3441,Z3441⟩⟩,⟨⟨Z680,(R (R Z4708 u51 51) u127 127),(R Z7200 u116 116),Z680⟩,⟨(R u1 Z1663 1),(R Z5351 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R Z5765 u106 106),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R Z6474 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u106 106),(R Z6746 u116 116),(R u65 Z71 65)⟩,⟨Z910,(R Z4889 u51 51),Z7702,Z910⟩,⟨Z1909,(R (R (R Z5546 u51 51) u93 93) u106 106),Z1909,Z1909⟩,⟨(R (R Z2929 u104 104) u116 116),Z5958,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4304,Z6884,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5012 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z5627 u51 51),Z2207,Z2207⟩,⟨(R u126 Z3305 126),Z6118,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z548,(R Z4545 u102 102),Z7062,Z548⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5270 u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2415,(R (R Z5714 u102 102) u106 106),Z2415,Z2415⟩,⟨Z3501,Z6324,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),Z4745,Z7257,(R u7 Z720 7)⟩,⟨Z1720,(R Z5370 u102 102),Z1720,Z1720⟩,⟨Z2680,(R (R Z5781 u51 51) u106 106),Z2680,Z2680⟩,⟨Z3719,Z6524,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3818,Z6628,(R u1 Z7 1)⟩,⟨Z798,(R Z4798 u127 127),Z7320,Z798⟩,⟨(R Z1790 u51 51),Z5397,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2771,Z5814,Z2771,Z2771⟩⟩,⟨⟨Z194,(R Z4083 u106 106),(R Z6777 u116 116),Z194⟩,⟨Z1032,(R Z4941 u102 102),(R Z7806 u116 116),Z1032⟩,⟨(R u7 Z1987 7),(R Z5574 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6002,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u93 93),Z6911,(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5052,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2278 108),Z5650,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3352,Z6178,Z3352,Z3352⟩⟩,⟨⟨(R u92 Z589 92),(R Z4584 u106 106),(R Z7113 u104 104),(R u92 Z589 92)⟩,⟨(R u27 Z1560 27),Z5301,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2499 108),(R Z5735 u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3569,Z6392,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R Z6680 u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4836,(R Z7466 u116 116),(R u65 Z840 65)⟩,⟨Z1822,(R Z5512 u93 93),Z1822,Z1822⟩,⟨(R (R Z2851 u23 23) u51 51),Z5839,(R (R Z2851 u23 23) u51 51),(R (R Z2851 u23 23) u51 51)⟩⟩,⟨⟨Z271,(R Z4210 u102 102),Z6820,Z271⟩,⟨Z1079,(R (R Z4974 u51 51) u93 93),Z1079,Z1079⟩,⟨Z2041,Z5590,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6040,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z454,(R Z4431 u106 106),Z6971,Z454⟩,⟨(R u121 Z1270 121),(R (R Z5224 u93 93) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2304 46),(R Z5666 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,(R Z6228 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4667,(R (R Z7165 u104 104) u116 116),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5332 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,(R (R Z5752 u102 102) u127 127),Z2560,Z2560⟩,⟨Z3620,Z6438,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3976,Z6720,(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R Z4860 u106 106),Z7634,(R u84 Z892 84)⟩,⟨Z1871,(R (R Z5534 u93 93) u102 102),Z1871,Z1871⟩,⟨Z2885,(R Z5863 u51 51),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),(R Z4269 u102 102),Z6857,(R u71 Z319 71)⟩,⟨Z1125,(R Z4992 u106 106),Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z5610 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R Z6082 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u27 Z496 27),Z4506,Z7042,(R u27 Z496 27)⟩,⟨(R u27 Z1361 27),(R Z5257 u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5702,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3449,(R Z6286 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z692,(R Z4718 u127 127),Z7206,Z692⟩,⟨(R u1 Z1677 1),Z5357,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2656,(R (R Z5769 u51 51) u106 106),Z2656,Z2656⟩,⟨Z3690,(R Z6488 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,Z6752,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z4894 u51 51),(R Z7710 u116 116),(R u84 Z947 84)⟩,⟨(R Z1920 u102 102),(R (R (R Z5550 u93 93) u106 106) u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2941 57),Z5966,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4372 u93 93),Z6888,(R u7 Z341 7)⟩,⟨Z1196,(R (R Z5016 u51 51) u106 106),Z1196,Z1196⟩,⟨(R u108 Z2219 108),(R Z5631 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3318,Z6126,Z3318,Z3318⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4552 u102 102) u127 127),Z7073,(R (R Z570 u28 28) u44 44)⟩,⟨Z1464,(R Z5274 u106 106),Z1464,Z1464⟩,⟨Z2425,(R Z5719 u102 102),Z2425,Z2425⟩,⟨Z3517,Z6340,Z3517,Z3517⟩⟩,⟨⟨Z758,Z4768,Z7262,Z758⟩,⟨Z1729,(R Z5374 u106 106),Z1729,Z1729⟩,⟨(R (R Z2691 u20 20) u51 51),(R (R Z5785 u106 106) u127 127),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3752,Z6532,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z6642,(R u1 Z15 1)⟩,⟨Z802,(R (R Z4816 u93 93) u106 106),Z7344,Z802⟩,⟨Z1799,Z5405,Z1799,Z1799⟩,⟨(R u126 Z2809 126),(R Z5818 u51 51),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R Z6788 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u23 23),Z4945,(R Z7824 u104 104),(R Z1049 u23 23)⟩,⟨(R u7 Z1995 7),(R (R Z5578 u51 51) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),(R Z6010 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4406 u93 93),Z6919,(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R Z5194 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2288 108),(R Z5654 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3359,Z6186,Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4603 u51 51),Z7137,Z599⟩,⟨Z1569,(R Z5305 u51 51),Z1569,Z1569⟩,⟨(R u57 Z2524 57),(R Z5739 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,Z6402,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z6688 u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4848 u127 127),Z7513,(R u65 Z853 65)⟩,⟨Z1830,(R (R Z5516 u51 51) u93 93),Z1830,Z1830⟩,⟨Z2857,(R Z5851 u127 127),Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4216 u106 106),Z6826,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4978 u93 93) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,(R (R Z5598 u102 102) u106 106),Z2047,Z2047⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6050,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R Z4452 u51 51),Z6983,Z462⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5231 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z5670 u106 106),Z2336,Z2336⟩,⟨Z3424,Z6240,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z656 46),Z4683,Z7176,(R u46 Z656 46)⟩,⟨(R u92 Z1638 92),(R Z5338 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5757 u106 106),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,Z6446,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u93 93),Z6725,(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4864 u106 106),Z7653,(R u84 Z902 84)⟩,⟨Z1883,(R (R Z5538 u93 93) u102 102),Z1883,Z1883⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5867 u51 51) u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4274 u106 106),(R Z6864 u104 104),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5004 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5614 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6096 u116 116),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z515,(R (R Z4516 u102 102) u106 106),(R Z7051 u116 116),Z515⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5261 u102 102),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2401,(R Z5706 u127 127),Z2401,Z2401⟩,⟨Z3472,Z6296,Z3472,Z3472⟩⟩,⟨⟨(R Z703 u110 110),(R Z4725 u127 127),(R Z7225 u116 116),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5362 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R (R Z5773 u106 106) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3703,Z6502,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4043,Z6758,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4898,Z7775,(R u92 (R u84 Z998 84) 92)⟩,⟨Z1925,(R Z5559 u93 93),Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5974,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4379 u93 93) u102 102),Z6893,(R u71 Z361 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5020 u106 106) u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 Z2223 108),(R Z5638 u51 51),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3322,Z6144,Z3322,Z3322⟩⟩,⟨⟨Z574,(R Z4560 u106 106),(R Z7080 u116 116),Z574⟩,⟨(R (R Z1472 u30 30) u61 61),Z5281,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,(R Z5723 u102 102),Z2432,Z2432⟩,⟨Z3524,Z6350,Z3524,Z3524⟩⟩,⟨⟨Z771,(R Z4774 u106 106),(R Z7267 u104 104),Z771⟩,⟨Z1741,(R Z5378 u106 106),Z1741,Z1741⟩,⟨Z2738,Z5790,Z2738,Z2738⟩,⟨Z3763,(R Z6584 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z6650,(R u65 Z19 65)⟩,⟨(R Z809 u79 79),(R Z4823 u93 93),(R Z7375 u116 116),(R Z809 u79 79)⟩,⟨Z1813,(R (R Z5411 u51 51) u127 127),Z1813,Z1813⟩,⟨Z2825,(R Z5828 u51 51),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,Z6795,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,Z4950,(R (R Z7835 u104 104) u116 116),Z1062⟩,⟨(R u71 Z2018 71),(R Z5582 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6022 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4412 u93 93),Z6925,(R u65 Z431 65)⟩,⟨Z1232,(R Z5198 u106 106),Z1232,Z1232⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5658 u51 51) u102 102),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3378,Z6200,Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4630 u51 51),(R Z7143 u116 116),Z621⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5309 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z5743 u51 51) u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z6414,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z6708,Z35⟩,⟨Z864,(R Z4852 u102 102),Z7532,Z864⟩,⟨(R Z1839 u44 44),(R (R Z5520 u93 93) u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2872 u127 127),(R Z5855 u51 51),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4236 u51 51),Z6848,(R Z297 u102 102)⟩,⟨Z1108,Z4984,Z1108,Z1108⟩,⟨Z2053,(R Z5602 u102 102),Z2053,Z2053⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6058,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z478,(R Z4468 u127 127),Z7003,Z478⟩,⟨(R u92 Z1316 92),Z5241,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2346 u110 110),(R Z5693 u51 51),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3433,Z6250,Z3433,Z3433⟩⟩,⟨⟨Z663,(R Z4699 u51 51),Z7191,Z663⟩,⟨(R u92 Z1649 92),(R Z5342 u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2607 u116 116),(R Z5761 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,Z6460,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u102 102),Z6739,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4873,(R Z7662 u104 104),(R u84 Z906 84)⟩,⟨Z1894,(R (R Z5542 u93 93) u106 106),Z1894,Z1894⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z5871 u127 127),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4289,(R Z6872 u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1167 71),(R Z5008 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2154 46),Z5623,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6110,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4528 u102 102),Z7056,(R (R Z544 u79 79) u91 91)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5266 u102 102),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2407,(R (R Z5710 u102 102) u106 106),Z2407,Z2407⟩,⟨Z3493,Z6306,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z713 7),Z4738,(R Z7233 u104 104),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5366 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z5777 u106 106),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3713,Z6512,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4058,Z6766,(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4902 u127 127),(R Z7785 u116 116),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u46 Z1933 46),(R Z5563 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2952 121),Z5982,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4388 u93 93),Z6898,(R u71 Z366 71)⟩,⟨(R Z1208 u20 20),Z5036,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2233,(R Z5642 u127 127),Z2233,Z2233⟩,⟨Z3327,(R Z6162 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z579 108),(R Z4565 u106 106),(R Z7090 u104 104),(R u108 Z579 108)⟩,⟨(R u126 Z1545 126),(R Z5287 u51 51),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5727 u51 51) u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3547,Z6358,Z3547,Z3547⟩⟩,⟨⟨Z777,(R Z4783 u127 127),(R Z7286 u104 104),Z777⟩,⟨(R Z1761 u102 102),Z5384,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5802 u51 51),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,Z6598,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R Z6610 u104 104),(R u1 Z4 1)⟩,⟨Z795,(R Z4794 u51 51),Z7300,Z795⟩,⟨Z1787,Z5394,Z1787,Z1787⟩,⟨Z2766,(R (R Z5810 u51 51) u127 127),Z2766,Z2766⟩⟩,⟨⟨(R u84 Z186 84),(R Z4079 u102 102),Z6773,(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4934,(R Z7798 u104 104),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z5996,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u93 93),Z6905,(R u1 Z392 1)⟩,⟨Z1217,(R Z5049 u51 51),Z1217,Z1217⟩,⟨(R u108 Z2274 108),Z5647,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3339,Z6172,Z3339,Z3339⟩⟩,⟨⟨(R u92 Z586 92),(R Z4579 u106 106),Z7107,(R u92 Z586 92)⟩,⟨Z1556,(R Z5298 u51 51),Z1556,Z1556⟩,⟨Z2463,(R Z5732 u102 102),Z2463,Z2463⟩,⟨Z3564,Z6380,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,(R Z6666 u116 116),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z4828 u106 106),Z7454,(R u1 Z823 1)⟩,⟨Z1818,(R Z5509 u93 93),Z1818,Z1818⟩,⟨(R (R Z2848 u23 23) u51 51),(R Z5836 u127 127),(R (R Z2848 u23 23) u51 51),(R (R Z2848 u23 23) u51 51)⟩⟩,⟨⟨Z268,Z4204,Z6809,Z268⟩,⟨(R Z1075 u93 93),(R Z4971 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2024 u104 104),(R Z5587 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6032,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z450,(R Z4428 u102 102),Z6950,Z450⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5206,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u46 Z2299 46),(R Z5663 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3386,(R Z6216 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z647 u79 79),Z4649,(R Z7156 u116 116),(R Z647 u79 79)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5328 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2550 121),(R Z5748 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,Z6428,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z6715,(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z4857 u102 102),(R Z7541 u104 104),(R Z887 u20 20)⟩,⟨(R u108 Z1853 108),(R Z5530 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2877 u127 127),Z5860,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4260 u93 93),(R Z6854 u116 116),(R u7 Z315 7)⟩,⟨Z1121,Z4989,Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R (R Z5607 u102 102) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3199 126),Z6074,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4476 u106 106),Z7039,(R Z490 u106 106)⟩,⟨Z1339,(R Z5247 u102 102),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5699 u51 51),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3443,Z6272,Z3443,Z3443⟩⟩,⟨⟨Z681,Z4709,Z7202,Z681⟩,⟨(R u1 Z1666 1),(R Z5352 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R Z5766 u106 106),Z2651,Z2651⟩,⟨Z3665,(R Z6476 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,(R Z4011 u106 106),Z6748,Z87⟩,⟨Z915,Z4891,(R Z7703 u116 116),Z915⟩,⟨Z1911,(R (R Z5547 u93 93) u106 106),Z1911,Z1911⟩,⟨(R (R Z2930 u104 104) u116 116),Z5960,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,Z6885,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5013 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),Z5628,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),Z6120,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z551,(R Z4546 u102 102),Z7069,Z551⟩,⟨(R u92 (R Z1443 u91 91) 92),(R Z5271 u106 106),(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨Z2418,(R (R Z5715 u102 102) u106 106),Z2418,Z2418⟩,⟨Z3503,Z6328,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u51 51),Z7258,(R u7 Z722 7)⟩,⟨Z1723,(R Z5371 u102 102),Z1723,Z1723⟩,⟨Z2683,(R (R (R Z5782 u51 51) u106 106) u127 127),Z2683,Z2683⟩,⟨Z3722,(R Z6526 u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,Z6632,(R u1 Z10 1)⟩,⟨Z799,(R Z4813 u93 93),Z7332,Z799⟩,⟨(R Z1791 u51 51),(R Z5398 u51 51),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u126 Z2800 126),(R Z5815 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4084 u106 106),Z6782,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R Z4942 u106 106),(R Z7809 u104 104),Z1041⟩,⟨(R u7 Z1990 7),(R Z5575 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6004,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4402 u51 51) u93 93),(R Z6912 u104 104),(R u65 Z418 65)⟩,⟨Z1222,(R Z5053 u127 127),Z1222,Z1222⟩,⟨(R u108 Z2285 108),(R Z5651 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3353,Z6180,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4586 u106 106) u127 127),Z7119,(R u108 Z590 108)⟩,⟨Z1563,(R Z5302 u127 127),Z1563,Z1563⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5736 u102 102),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3570,(R Z6394 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R (R Z6682 u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4837 u127 127),Z7503,(R u65 Z843 65)⟩,⟨Z1824,(R Z5513 u93 93),Z1824,Z1824⟩,⟨Z2852,(R Z5844 u51 51),Z2852,Z2852⟩⟩,⟨⟨Z284,(R Z4211 u102 102),Z6821,Z284⟩,⟨Z1082,(R Z4975 u93 93),Z1082,Z1082⟩,⟨Z2042,Z5591,Z2042,Z2042⟩,⟨(R (R Z3069 u91 91) u127 127),Z6044,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z456,(R Z4432 u106 106),Z6973,Z456⟩,⟨(R u121 Z1271 121),(R (R Z5225 u93 93) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R (R Z5667 u51 51) u106 106),Z2310,Z2310⟩,⟨Z3415,Z6230,Z3415,Z3415⟩⟩,⟨⟨Z652,Z4668,(R Z7166 u104 104),Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5334 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2564,(R Z5753 u106 106),Z2564,Z2564⟩,⟨Z3632,Z6440,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,Z6722,(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R Z4861 u106 106),Z7636,(R u84 Z894 84)⟩,⟨Z1873,(R (R Z5535 u93 93) u102 102),Z1873,Z1873⟩,⟨Z2888,(R Z5864 u51 51),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u102 102),(R Z6858 u104 104),(R u71 Z321 71)⟩,⟨Z1126,Z4995,Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R Z5611 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),(R Z6084 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4510 u127 127),Z7044,(R u27 Z499 27)⟩,⟨(R (R u27 Z1362 27) u28 28),(R (R Z5258 u102 102) u106 106),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5703,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3469,(R Z6288 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z700 u110 110),(R Z4719 u127 127),(R Z7210 u104 104),(R Z700 u110 110)⟩,⟨(R u65 Z1689 65),(R Z5358 u51 51),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z5770 u106 106),Z2657,Z2657⟩,⟨Z3691,Z6492,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4036,Z6753,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z4895 u51 51),Z7769,(R u84 Z950 84)⟩,⟨(R Z1921 u102 102),(R Z5551 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2945 57),Z5968,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4373 u93 93),Z6889,(R u7 Z342 7)⟩,⟨Z1197,(R Z5017 u106 106),Z1197,Z1197⟩,⟨(R u108 Z2220 108),Z5632,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3319,Z6134,Z3319,Z3319⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4553 u106 106),Z7075,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5275 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,(R (R Z5720 u51 51) u102 102),Z2427,Z2427⟩,⟨Z3519,(R Z6342 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z764,(R Z4770 u93 93),(R Z7263 u116 116),Z764⟩,⟨Z1732,(R Z5375 u106 106),Z1732,Z1732⟩,⟨Z2719,(R Z5786 u106 106),Z2719,Z2719⟩,⟨Z3754,Z6572,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z6644,(R u1 Z16 1)⟩,⟨(R Z805 u79 79),(R Z4818 u93 93),(R Z7365 u104 104),(R Z805 u79 79)⟩,⟨Z1803,(R Z5407 u127 127),Z1803,Z1803⟩,⟨(R u126 Z2813 126),Z5819,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4096,Z6790,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,Z4946,(R (R Z7825 u104 104) u116 116),Z1050⟩,⟨(R u7 Z1996 7),(R (R Z5579 u51 51) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6012 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4407 u93 93),Z6920,(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5195,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5655 u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3372,Z6188,Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4618 u127 127),Z7138,Z609⟩,⟨(R u27 Z1572 27),(R (R Z5306 u51 51) u127 127),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2525 57),(R Z5740 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3579,Z6404,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z6702 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z4849 u102 102) u106 106),Z7515,(R u65 Z854 65)⟩,⟨Z1831,(R Z5517 u93 93),Z1831,Z1831⟩,⟨Z2858,(R Z5852 u127 127),Z2858,Z2858⟩⟩,⟨⟨Z294,Z4220,Z6830,Z294⟩,⟨Z1103,(R Z4980 u102 102),Z1103,Z1103⟩,⟨Z2048,(R Z5599 u102 102),Z2048,Z2048⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6052,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z467,Z4456,Z6985,Z467⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5234 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R (R Z5671 u106 106) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3425,Z6242,Z3425,Z3425⟩⟩,⟨⟨Z657,Z4688,Z7179,Z657⟩,⟨Z1640,(R (R Z5339 u93 93) u127 127),Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5758 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z6448,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R Z6726 u104 104),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z4865 u106 106),Z7654,(R u84 Z903 84)⟩,⟨Z1885,(R (R Z5539 u93 93) u102 102),Z1885,Z1885⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z5868 u51 51) u127 127),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4275 u106 106),(R Z6867 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5005 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u106 106),(R Z5615 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3231,Z6100,Z3231,Z3231⟩⟩,⟨⟨Z523,(R Z4520 u102 102),Z7053,Z523⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z5262 u102 102),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2402,(R Z5707 u127 127),Z2402,Z2402⟩,⟨Z3488,Z6298,Z3488,Z3488⟩⟩,⟨⟨(R Z704 u110 110),(R Z4732 u127 127),Z7227,(R Z704 u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5363 u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R (R Z5774 u51 51) u106 106),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3706,Z6506,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R Z6759 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),Z4899,(R Z7777 u104 104),(R u84 Z999 84)⟩,⟨(R u46 Z1926 46),(R Z5560 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2949 121),Z5976,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4380 u93 93) u102 102),Z6894,(R u71 Z362 71)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5029,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u108 Z2224 108),Z5639,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3323,Z6148,Z3323,Z3323⟩⟩,⟨⟨(R u92 Z575 92),(R Z4562 u106 106),Z7083,(R u92 Z575 92)⟩,⟨(R u126 Z1541 126),(R Z5284 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2438,(R (R Z5724 u102 102) u127 127),Z2438,Z2438⟩,⟨Z3528,Z6352,Z3528,Z3528⟩⟩,⟨⟨Z774,Z4780,(R Z7270 u116 116),Z774⟩,⟨Z1754,(R Z5379 u106 106),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),Z5793,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3776,Z6592,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z6652,(R u65 Z20 65)⟩,⟨Z811,(R Z4824 u93 93),(R (R Z7390 u104 104) u116 116),Z811⟩,⟨Z1814,(R Z5414 u127 127),Z1814,Z1814⟩,⟨Z2827,(R Z5829 u51 51),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4116,Z6797,Z247⟩,⟨(R Z1070 u93 93),(R Z4951 u127 127),(R (R Z7846 u104 104) u116 116),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R (R Z5583 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z6024 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R Z4416 u93 93),Z6934,Z436⟩,⟨Z1235,Z5199,Z1235,Z1235⟩,⟨(R u108 Z2293 108),(R Z5659 u102 102),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3380,Z6206,Z3380,Z3380⟩⟩,⟨⟨Z623,Z4633,Z7146,Z623⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z5310,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z5744 u51 51) u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z6416,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R Z6710 u116 116),(R u1 Z36 1)⟩,⟨Z873,(R Z4853 u102 102),Z7533,Z873⟩,⟨(R Z1843 u44 44),(R (R Z5521 u93 93) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2873 u127 127),(R (R Z5856 u51 51) u127 127),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4240,Z6849,(R Z298 u102 102)⟩,⟨Z1112,Z4985,Z1112,Z1112⟩,⟨Z2054,(R (R Z5603 u51 51) u102 102),Z2054,Z2054⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6060,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z483,(R Z4469 u102 102),(R Z7004 u104 104),Z483⟩,⟨(R u92 Z1317 92),Z5243,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5694,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3434,Z6252,Z3434,Z3434⟩⟩,⟨⟨(R u46 Z665 46),(R Z4700 u51 51),Z7193,(R u46 Z665 46)⟩,⟨Z1652,Z5344,Z1652,Z1652⟩,⟨(R Z2608 u116 116),(R Z5762 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3656,Z6464,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4007 u102 102),Z6741,(R u65 Z68 65)⟩,⟨Z907,Z4874,Z7698,Z907⟩,⟨Z1895,(R (R Z5543 u93 93) u106 106),Z1895,Z1895⟩,⟨(R Z2926 u116 116),(R Z5872 u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z334,Z4291,(R Z6875 u104 104),Z334⟩,⟨(R u71 Z1169 71),(R Z5009 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5624 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3301 126),Z6112,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4535 u51 51) u102 102),Z7057,(R (R Z545 u79 79) u91 91)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5267 u102 102) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2408,(R (R Z5711 u102 102) u106 106),Z2408,Z2408⟩,⟨Z3495,Z6308,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z714 7),(R Z4740 u102 102),Z7235,(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5367 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R (R Z5778 u106 106) u127 127),Z2665,Z2665⟩,⟨Z3715,(R Z6514 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,Z4060,Z6767,Z163⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4903 u127 127),(R (R Z7789 u104 104) u116 116),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u46 Z1935 46),(R (R Z5565 u93 93) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2953 121),Z5984,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4390 u93 93),(R Z6899 u116 116),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z5040,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2234,(R Z5643 u51 51),Z2234,Z2234⟩,⟨Z3328,(R Z6164 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z581 108),(R Z4567 u106 106),(R Z7093 u116 116),(R u108 Z581 108)⟩,⟨(R u126 Z1546 126),Z5289,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5728 u102 102),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3548,Z6360,Z3548,Z3548⟩⟩,⟨⟨Z779,(R Z4788 u102 102),Z7293,Z779⟩,⟨(R Z1762 u106 106),Z5387,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2757,Z5804,Z2757,Z2757⟩,⟨Z3793,Z6600,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R Z6612 u104 104),(R u1 Z5 1)⟩,⟨Z796,Z4796,Z7308,Z796⟩,⟨(R Z1788 u51 51),Z5395,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2767,Z5812,Z2767,Z2767⟩⟩,⟨⟨(R u84 Z187 84),(R Z4080 u102 102),(R Z6774 u104 104),(R u84 Z187 84)⟩,⟨Z1023,Z4935,(R Z7801 u116 116),Z1023⟩,⟨(R u7 Z1984 7),(R (R Z5572 u51 51) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z5998,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4397 u93 93),Z6906,(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R (R Z5050 u51 51) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2275 108),Z5648,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3341,Z6174,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z587 108),(R Z4582 u106 106),Z7109,(R u108 Z587 108)⟩,⟨Z1557,Z5299,Z1557,Z1557⟩,⟨(R u108 Z2486 108),(R (R Z5733 u51 51) u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3566,(R Z6382 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R Z6668 u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4832,(R Z7456 u104 104),(R u1 Z825 1)⟩,⟨Z1819,(R (R Z5510 u93 93) u102 102),Z1819,Z1819⟩,⟨(R Z2849 u23 23),(R Z5837 u127 127),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z269,Z4205,Z6811,Z269⟩,⟨Z1076,(R Z4972 u93 93),Z1076,Z1076⟩,⟨Z2031,(R Z5588 u106 106),Z2031,Z2031⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6034,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z452,(R Z4429 u106 106),Z6952,Z452⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5222 u93 93),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u46 Z2300 46),(R Z5664 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3388,Z6224,Z3388,Z3388⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4651,(R Z7158 u104 104),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5329 u93 93) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z5750 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3616,(R Z6430 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3966,Z6717,(R u1 Z41 1)⟩,⟨Z889,(R (R Z4858 u102 102) u127 127),Z7597,Z889⟩,⟨(R u108 Z1859 108),(R (R Z5531 u93 93) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2878,(R Z5861 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4265,Z6855,(R (R u7 Z317 7) u23 23)⟩,⟨Z1123,(R Z4990 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z5608 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),Z6076,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z491 u106 106),Z4486,Z7040,(R Z491 u106 106)⟩,⟨(R u27 Z1355 27),(R Z5248 u106 106),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5700 u51 51),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3446,(R Z6276 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z683,Z4711,Z7203,Z683⟩,⟨(R u1 Z1668 1),(R Z5353 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2652,(R (R Z5767 u106 106) u127 127),Z2652,Z2652⟩,⟨Z3670,Z6484,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u106 106),Z6749,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4892,Z7704,Z917⟩,⟨Z1914,(R (R Z5548 u93 93) u106 106),Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z5962,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4308,Z6886,(R u7 Z339 7)⟩,⟨Z1177,(R Z5014 u106 106),Z1177,Z1177⟩,⟨(R Z2213 u44 44),Z5629,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3315 u127 127),Z6122,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z557,(R Z4547 u102 102),Z7070,Z557⟩,⟨Z1458,(R (R Z5272 u51 51) u106 106),Z1458,Z1458⟩,⟨Z2420,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2420,Z2420⟩,⟨Z3505,(R Z6330 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z4749,Z7259,(R u7 Z723 7)⟩,⟨Z1724,(R (R Z5372 u102 102) u127 127),Z1724,Z1724⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z5783 u106 106),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3742,(R Z6528 u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z6634 u104 104),(R u1 Z13 1)⟩,⟨Z800,(R Z4814 u93 93),Z7334,Z800⟩,⟨Z1794,Z5400,Z1794,Z1794⟩,⟨(R u126 Z2803 126),(R Z5816 u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4086,Z6784,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u23 23),Z4943,(R (R Z7810 u104 104) u116 116),(R Z1044 u23 23)⟩,⟨(R u7 Z1992 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6006,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4404 u51 51) u93 93),Z6917,(R u65 Z421 65)⟩,⟨Z1223,Z5054,Z1223,Z1223⟩,⟨(R u108 Z2286 108),(R Z5652 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3355,Z6182,Z3355,Z3355⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z4601 u51 51),(R Z7123 u104 104),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u27 Z1565 27),(R Z5303 u51 51),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2507,(R (R Z5737 u102 102) u127 127),Z2507,Z2507⟩,⟨Z3572,(R Z6396 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R (R Z6684 u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4838 u102 102),Z7505,(R u65 Z849 65)⟩,⟨Z1825,(R Z5514 u93 93),Z1825,Z1825⟩,⟨Z2854,(R Z5845 u51 51),Z2854,Z2854⟩⟩,⟨⟨Z285,(R Z4212 u102 102),Z6822,Z285⟩,⟨Z1088,(R Z4976 u93 93),Z1088,Z1088⟩,⟨Z2044,(R Z5593 u51 51),Z2044,Z2044⟩,⟨Z3071,Z6046,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4434,Z6975,Z459⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5227 u93 93),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2332,(R Z5668 u106 106),Z2332,Z2332⟩,⟨Z3417,Z6232,Z3417,Z3417⟩⟩,⟨⟨Z653,(R Z4673 u51 51),(R Z7172 u116 116),Z653⟩,⟨Z1635,(R Z5336 u93 93),Z1635,Z1635⟩,⟨Z2576,(R Z5755 u106 106),Z2576,Z2576⟩,⟨Z3633,(R Z6442 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,Z6723,(R u1 Z45 1)⟩,⟨Z897,(R Z4862 u106 106),(R Z7641 u116 116),Z897⟩,⟨Z1877,(R (R Z5536 u93 93) u102 102),Z1877,Z1877⟩,⟨Z2897,(R (R Z5865 u51 51) u127 127),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z322 71),(R Z4272 u102 102),Z6860,(R u71 Z322 71)⟩,⟨Z1127,(R Z4997 u51 51),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R (R Z5612 u51 51) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z6092,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4514 u102 102) u106 106),Z7045,(R u27 Z503 27)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5259 u102 102),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5704 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3470,Z6292,Z3470,Z3470⟩⟩,⟨⟨(R Z701 u110 110),(R Z4720 u127 127),Z7220,(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),Z5360,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z5771 u106 106),Z2658,Z2658⟩,⟨Z3694,Z6498,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4041,Z6755,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u91 91),(R Z4896 u51 51),(R Z7771 u104 104),(R Z969 u91 91)⟩,⟨(R Z1922 u102 102),(R Z5556 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2946 57),Z5970,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4374 u93 93),Z6890,(R u7 Z343 7)⟩,⟨Z1198,(R Z5018 u106 106),Z1198,Z1198⟩,⟨(R u108 Z2221 108),Z5636,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3320,Z6136,Z3320,Z3320⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4555 u106 106),Z7076,(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5276 u106 106) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R Z5721 u102 102),Z2428,Z2428⟩,⟨Z3521,(R Z6344 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z768,Z4771,Z7264,Z768⟩,⟨Z1734,(R Z5376 u106 106),Z1734,Z1734⟩,⟨Z2732,(R (R Z5787 u106 106) u127 127),Z2732,Z2732⟩,⟨Z3756,Z6576,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R Z6646 u116 116),(R u1 Z17 1)⟩,⟨(R Z806 u79 79),(R Z4820 u93 93),Z7367,(R Z806 u79 79)⟩,⟨Z1805,(R Z5409 u51 51),Z1805,Z1805⟩,⟨(R u126 Z2816 126),(R Z5822 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,(R Z6791 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R Z4947 u51 51),(R Z7826 u104 104),Z1053⟩,⟨(R u7 Z1997 7),(R (R (R Z5580 u51 51) u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6018,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u93 93),Z6921,(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z5196,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5656 u102 102),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3373,Z6190,Z3373,Z3373⟩⟩,⟨⟨Z615,Z4624,Z7139,Z615⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),Z5307,(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨(R u121 Z2535 121),(R Z5741 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6406,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z6704 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4850 u102 102),(R Z7520 u116 116),(R u65 Z856 65)⟩,⟨Z1834,(R Z5518 u93 93),Z1834,Z1834⟩,⟨Z2863,(R Z5853 u51 51),Z2863,Z2863⟩⟩,⟨⟨(R Z295 u102 102),Z4221,Z6832,(R Z295 u102 102)⟩,⟨Z1105,(R Z4981 u106 106),Z1105,Z1105⟩,⟨Z2049,(R Z5600 u102 102),Z2049,Z2049⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6054,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z472,Z4464,(R Z6990 u116 116),Z472⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5236 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u110 110),(R Z5679 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,Z6244,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z659 46),(R Z4696 u51 51),Z7185,(R u46 Z659 46)⟩,⟨Z1642,Z5340,Z1642,Z1642⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5759 u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,Z6450,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,Z6728,(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z4866 u106 106),(R Z7658 u116 116),(R u84 Z904 84)⟩,⟨Z1888,(R (R Z5540 u93 93) u102 102),Z1888,Z1888⟩,⟨(R (R Z2904 u54 54) u64 64),Z5869,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4276 u106 106),(R Z6869 u104 104),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5006 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2141 46),(R (R Z5616 u106 106) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6102,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4524 u102 102),Z7054,(R (R Z540 u79 79) u91 91)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5263 u51 51) u102 102),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2403,(R (R Z5708 u102 102) u106 106),Z2403,Z2403⟩,⟨Z3489,Z6300,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),Z4734,Z7229,(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5364 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R Z5775 u106 106),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3708,Z6508,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4046 u127 127),Z6761,Z141⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4900 u127 127),(R Z7780 u116 116),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1928,(R (R Z5561 u51 51) u93 93),Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z5978,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4383 u93 93) u106 106),Z6895,(R u71 Z363 71)⟩,⟨(R Z1206 u23 23),Z5034,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2226,Z5640,Z2226,Z2226⟩,⟨Z3325,(R Z6150 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z577,(R Z4563 u106 106),Z7084,Z577⟩,⟨(R u126 Z1542 126),Z5285,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5725 u102 102),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3545,Z6354,Z3545,Z3545⟩⟩,⟨⟨Z775,Z4781,(R Z7278 u104 104),Z775⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5380 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5795 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3778,(R Z6594 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R Z6654 u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z4825 u93 93) u127 127),Z7402,(R u1 Z814 1)⟩,⟨Z1815,Z5415,Z1815,Z1815⟩,⟨Z2828,(R (R Z5831 u51 51) u127 127),Z2828,Z2828⟩⟩,⟨⟨Z262,(R Z4120 u127 127),Z6799,Z262⟩,⟨Z1072,(R Z4966 u93 93),Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R Z5584 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6026,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R (R Z4418 u93 93) u127 127),Z6937,Z440⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5200,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5660 u102 102),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3382,Z6208,Z3382,Z3382⟩⟩,⟨⟨Z625,Z4640,(R Z7147 u104 104),Z625⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R Z5311 u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2544 121),(R (R Z5745 u51 51) u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z6418,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R Z6712 u116 116),(R u1 Z37 1)⟩,⟨Z882,(R (R Z4854 u51 51) u102 102),(R Z7534 u104 104),Z882⟩,⟨(R Z1844 u44 44),(R (R Z5522 u93 93) u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2874,Z5857,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z303 7),Z4246,Z6850,(R u7 Z303 7)⟩,⟨Z1114,(R Z4986 u51 51),Z1114,Z1114⟩,⟨Z2055,(R Z5604 u102 102),Z2055,Z2055⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6066,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z487,(R Z4470 u102 102),(R Z7007 u116 116),Z487⟩,⟨(R u92 Z1325 92),Z5244,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5696,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3437,Z6260,Z3437,Z3437⟩⟩,⟨⟨(R u46 Z670 46),(R Z4704 u51 51),Z7195,(R u46 Z670 46)⟩,⟨Z1656,Z5346,Z1656,Z1656⟩,⟨(R Z2610 u116 116),(R (R Z5763 u51 51) u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3658,Z6468,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4008 u102 102),(R Z6743 u104 104),(R u65 Z69 65)⟩,⟨Z908,Z4881,Z7699,Z908⟩,⟨Z1897,(R (R Z5544 u93 93) u106 106),Z1897,Z1897⟩,⟨(R (R Z2927 u104 104) u116 116),Z5954,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4292,(R (R Z6876 u104 104) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5010 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5625,Z2189,Z2189⟩,⟨(R u126 Z3302 126),Z6114,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,(R Z4540 u102 102),Z7059,Z546⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5268 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2411,(R (R (R Z5712 u51 51) u102 102) u106 106),Z2411,Z2411⟩,⟨Z3498,Z6314,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z4741 u106 106),Z7239,(R u7 Z716 7)⟩,⟨Z1706,(R (R Z5368 u51 51) u102 102),Z1706,Z1706⟩,⟨Z2677,(R (R Z5779 u51 51) u106 106),Z2677,Z2677⟩,⟨Z3716,(R Z6516 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4068 u93 93),Z6770,(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),Z4921,(R Z7790 u104 104),(R u84 Z1008 84)⟩,⟨Z1937,(R Z5566 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z5986,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4392 u93 93),Z6900,(R Z386 u104 104)⟩,⟨Z1210,(R Z5041 u127 127),Z1210,Z1210⟩,⟨Z2235,(R Z5644 u51 51),Z2235,Z2235⟩,⟨Z3333,Z6166,Z3333,Z3333⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R (R Z4570 u51 51) u106 106),Z7095,(R u108 (R u92 Z582 92) 108)⟩,⟨(R Z1547 u93 93),Z5294,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2454,(R Z5729 u102 102),Z2454,Z2454⟩,⟨Z3550,Z6368,Z3550,Z3550⟩⟩,⟨⟨Z780,(R Z4789 u106 106),Z7295,Z780⟩,⟨(R (R Z1763 u102 102) u106 106),Z5390,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2758,(R Z5806 u127 127),Z2758,Z2758⟩,⟨Z3795,Z6602,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R Z6622 u116 116),(R u1 Z6 1)⟩,⟨Z797,Z4797,Z7309,Z797⟩,⟨(R Z1789 u51 51),(R Z5396 u127 127),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2770,(R Z5813 u127 127),Z2770,Z2770⟩⟩,⟨⟨Z189,(R Z4082 u106 106),Z6776,Z189⟩,⟨Z1028,Z4940,(R Z7803 u104 104),Z1028⟩,⟨(R u7 Z1986 7),(R Z5573 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6000,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4399 u93 93),Z6909,(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5051,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2276 108),(R Z5649 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3351,Z6176,Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4583 u106 106),Z7111,(R u108 (R u92 Z588 92) 108)⟩,⟨(R u27 Z1559 27),Z5300,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2487 108),(R Z5734 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3568,(R Z6384 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,Z6672,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4834,(R Z7459 u116 116),(R u1 Z827 1)⟩,⟨Z1821,(R (R Z5511 u93 93) u106 106),Z1821,Z1821⟩,⟨(R (R Z2850 u23 23) u51 51),(R Z5838 u51 51),(R (R Z2850 u23 23) u51 51),(R (R Z2850 u23 23) u51 51)⟩⟩,⟨⟨Z270,(R Z4209 u102 102),Z6818,Z270⟩,⟨Z1077,(R Z4973 u93 93),Z1077,Z1077⟩,⟨Z2036,Z5589,Z2036,Z2036⟩,⟨(R u121 Z3046 121),Z6036,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,(R Z4430 u106 106),(R Z6957 u116 116),Z453⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5223 u93 93),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u46 Z2302 46),(R Z5665 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3390,(R Z6226 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),Z4665,(R Z7164 u104 104),(R Z650 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5330 u93 93) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R (R Z5751 u102 102) u127 127),Z2556,Z2556⟩,⟨Z3619,(R Z6432 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,Z6719,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z4859 u106 106),(R Z7603 u116 116),(R u84 Z891 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z5532 u93 93) u102 102) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2884,(R Z5862 u127 127),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z318 71),Z4266,Z6856,(R u71 Z318 71)⟩,⟨Z1124,(R Z4991 u102 102),Z1124,Z1124⟩,⟨Z2105,(R Z5609 u106 106),Z2105,Z2105⟩,⟨(R u126 Z3201 126),Z6080,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4494 u51 51),Z7041,(R Z492 u106 106)⟩,⟨(R u27 Z1358 27),(R Z5253 u51 51),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5701 u51 51) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3447,Z6284,Z3447,Z3447⟩⟩,⟨⟨Z689,Z4716,Z7204,Z689⟩,⟨(R u1 Z1672 1),Z5356,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z5768 u106 106),Z2655,Z2655⟩,⟨Z3689,(R Z6486 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4024,Z6751,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R Z4893 u127 127),(R Z7707 u104 104),(R (R (R Z940 u20 20) u23 23) u51 51)⟩,⟨(R Z1919 u102 102),(R (R Z5549 u93 93) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2940 57),Z5964,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4312 u127 127),Z6887,(R u7 Z340 7)⟩,⟨Z1182,(R Z5015 u106 106),Z1182,Z1182⟩,⟨(R u108 Z2217 108),Z5630,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3317,Z6124,Z3317,Z3317⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4548 u102 102),Z7071,(R (R Z569 u28 28) u44 44)⟩,⟨Z1461,(R Z5273 u106 106),Z1461,Z1461⟩,⟨Z2423,(R Z5717 u102 102),Z2423,Z2423⟩,⟨Z3506,(R Z6332 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R Z4750 u127 127),(R Z7260 u104 104),(R u7 Z725 7)⟩,⟨Z1726,(R Z5373 u106 106),Z1726,Z1726⟩,⟨(R (R Z2690 u20 20) u51 51),(R Z5784 u106 106),(R (R Z2690 u20 20) u51 51),(R (R Z2690 u20 20) u51 51)⟩,⟨Z3750,Z6530,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z6636 u104 104),(R u1 Z14 1)⟩,⟨Z801,(R (R Z4815 u93 93) u102 102),(R Z7341 u116 116),Z801⟩,⟨Z1797,(R Z5403 u51 51),Z1797,Z1797⟩,⟨(R u126 Z2807 126),Z5817,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4088,Z6786,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u23 23),Z4944,(R Z7815 u116 116),(R Z1046 u23 23)⟩,⟨(R u7 Z1993 7),(R (R Z5577 u51 51) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6008,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4405 u93 93),Z6918,(R u65 Z422 65)⟩,⟨Z1224,(R Z5056 u127 127),Z1224,Z1224⟩,⟨(R u108 Z2287 108),(R (R Z5653 u102 102) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3357,Z6184,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z4602 u51 51),(R Z7126 u116 116),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u27 Z1566 27),(R Z5304 u51 51),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2512 57),(R (R Z5738 u51 51) u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z6400,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R Z6686 u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4839 u106 106),(R Z7510 u116 116),(R u65 Z851 65)⟩,⟨Z1828,(R Z5515 u93 93),Z1828,Z1828⟩,⟨Z2855,Z5847,Z2855,Z2855⟩⟩,⟨⟨Z287,(R Z4213 u106 106),Z6823,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4977 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2046,(R Z5597 u127 127),Z2046,Z2046⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6048,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z461,Z4444,(R Z6980 u116 116),Z461⟩,⟨Z1288,(R (R Z5230 u51 51) u93 93),Z1288,Z1288⟩,⟨Z2334,(R Z5669 u106 106),Z2334,Z2334⟩,⟨Z3422,Z6236,Z3422,Z3422⟩⟩,⟨⟨Z654,Z4681,Z7173,Z654⟩,⟨(R u92 Z1637 92),(R Z5337 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5756 u51 51) u106 106),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,(R Z6444 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,Z6724,(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R (R Z4863 u51 51) u106 106),Z7652,(R u84 Z901 84)⟩,⟨Z1879,(R (R (R Z5537 u51 51) u93 93) u102 102),Z1879,Z1879⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5866 u51 51),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4273 u106 106),(R Z6861 u116 116),(R u71 Z325 71)⟩,⟨Z1128,(R (R Z5002 u102 102) u106 106),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R Z5613 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z6094 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4515 u102 102) u106 106),(R Z7048 u104 104),(R u27 Z512 27)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5260 u102 102),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u46 Z2370 46),Z5705,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3471,Z6294,Z3471,Z3471⟩⟩,⟨⟨(R Z702 u110 110),Z4724,(R Z7222 u104 104),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),Z5361,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z5772 u106 106),Z2659,Z2659⟩,⟨Z3696,Z6500,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4042,Z6757,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z4897 u51 51) u127 127),(R Z7774 u116 116),(R u84 Z997 84)⟩,⟨Z1923,(R (R Z5558 u93 93) u127 127),Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z5972,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4376 u93 93),Z6892,(R u7 Z344 7)⟩,⟨Z1202,(R Z5019 u106 106),Z1202,Z1202⟩,⟨(R u108 Z2222 108),(R Z5637 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3321,Z6138,Z3321,Z3321⟩⟩,⟨⟨Z573,(R Z4556 u106 106),(R Z7077 u104 104),Z573⟩,⟨(R (R Z1471 u30 30) u61 61),Z5277,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,(R Z5722 u102 102),Z2429,Z2429⟩,⟨Z3522,Z6348,Z3522,Z3522⟩⟩,⟨⟨Z770,(R Z4773 u102 102),Z7266,Z770⟩,⟨Z1735,(R (R Z5377 u51 51) u106 106),Z1735,Z1735⟩,⟨Z2735,(R (R Z5788 u106 106) u127 127),Z2735,Z2735⟩,⟨Z3757,Z6580,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z6648 u116 116),(R u1 Z18 1)⟩,⟨(R Z807 u79 79),(R Z4822 u93 93),(R Z7372 u104 104),(R Z807 u79 79)⟩,⟨Z1808,(R Z5410 u51 51),Z1808,Z1808⟩,⟨(R Z2821 u102 102),(R Z5823 u51 51),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4108,Z6794,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z4949,Z7831,Z1056⟩,⟨(R u71 Z2016 71),(R Z5581 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6020,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4409 u93 93),Z6923,(R u65 Z430 65)⟩,⟨Z1228,(R Z5197 u102 102),Z1228,Z1228⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5657 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3375,Z6192,Z3375,Z3375⟩⟩,⟨⟨Z620,Z4625,(R Z7140 u104 104),Z620⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),Z5308,(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2538 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z6408,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z6706,(R u65 Z34 65)⟩,⟨Z859,(R Z4851 u102 102),Z7531,Z859⟩,⟨Z1837,(R Z5519 u93 93),Z1837,Z1837⟩,⟨Z2864,(R Z5854 u51 51),Z2864,Z2864⟩⟩,⟨⟨(R Z296 u102 102),Z4232,Z6833,(R Z296 u102 102)⟩,⟨Z1107,Z4983,Z1107,Z1107⟩,⟨Z2052,(R Z5601 u102 102),Z2052,Z2052⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6056,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z477,(R Z4465 u127 127),Z7001,Z477⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5237 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R Z5686 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3430,Z6248,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z661 46),(R Z4697 u51 51),Z7189,(R u46 Z661 46)⟩,⟨Z1646,(R Z5341 u102 102),Z1646,Z1646⟩,⟨Z2596,(R (R Z5760 u106 106) u127 127),Z2596,Z2596⟩,⟨Z3649,Z6452,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4005 u102 102),Z6737,(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R (R Z4867 u106 106) u127 127),Z7659,(R u84 Z905 84)⟩,⟨Z1893,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1893,Z1893⟩,⟨Z2913,(R Z5870 u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z332 71),Z4278,Z6871,(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5007 u51 51) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2143 46),Z5621,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6104,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4526 u102 102),Z7055,(R Z541 u79 79)⟩,⟨(R u92 Z1432 92),(R Z5265 u102 102),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2404,(R (R Z5709 u102 102) u106 106),Z2404,Z2404⟩,⟨Z3491,Z6304,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),(R Z4737 u93 93),Z7232,(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5365 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z5776 u106 106),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3712,Z6510,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4056,(R Z6762 u116 116),Z159⟩,⟨(R u84 Z1002 84),Z4901,(R Z7782 u104 104),(R u84 Z1002 84)⟩,⟨Z1931,(R Z5562 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z5980,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4384 u93 93) u106 106),(R Z6896 u104 104),(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5035 u127 127),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2230,Z5641,Z2230,Z2230⟩,⟨Z3326,(R Z6152 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z578 92),(R Z4564 u106 106),Z7089,(R u92 Z578 92)⟩,⟨(R u126 Z1544 126),Z5286,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5726 u102 102),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3546,Z6356,Z3546,Z3546⟩⟩,⟨⟨Z776,Z4782,(R (R Z7285 u104 104) u116 116),Z776⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5381 u106 106) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5798,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3780,(R Z6596 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R Z6656 u104 104),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4826,Z7435,(R u1 Z817 1)⟩,⟨Z1816,(R Z5416 u127 127),Z1816,Z1816⟩,⟨Z2833,Z5832,Z2833,Z2833⟩⟩,⟨⟨Z265,Z4192,Z6800,Z265⟩,⟨(R Z1073 u93 93),(R (R Z4968 u93 93) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2022 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6028,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z443,Z4424,Z6939,Z443⟩,⟨(R u57 Z1242 57),Z5202,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z5661 u102 102),Z2295,Z2295⟩,⟨Z3384,Z6212,Z3384,Z3384⟩⟩,⟨⟨Z632,Z4644,(R Z7150 u116 116),Z632⟩,⟨Z1606,(R Z5312 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R (R (R Z5746 u51 51) u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6424,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,Z6713,(R u1 Z38 1)⟩,⟨Z884,(R Z4855 u102 102),(R Z7537 u116 116),Z884⟩,⟨(R u108 Z1846 108),(R Z5524 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2875 u127 127),Z5858,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R Z6851 u104 104),(R u7 Z304 7)⟩,⟨Z1118,Z4987,Z1118,Z1118⟩,⟨Z2083,(R Z5605 u102 102),Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6068,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4472 u102 102),Z7037,(R Z488 u106 106)⟩,⟨(R u92 Z1326 92),Z5245,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5697 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3439,Z6264,Z3439,Z3439⟩⟩,⟨⟨Z679,(R (R Z4707 u51 51) u127 127),(R Z7197 u104 104),Z679⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨Z2611,(R Z5764 u106 106),Z2611,Z2611⟩,⟨Z3660,Z6472,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4009 u106 106),Z6745,(R u65 Z70 65)⟩,⟨Z909,Z4887,(R Z7700 u104 104),Z909⟩,⟨Z1908,(R (R Z5545 u93 93) u106 106),Z1908,Z1908⟩,⟨(R Z2928 u104 104),Z5956,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z336 7),Z4300,(R Z6881 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5011 u102 102) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,Z5626,Z2200,Z2200⟩,⟨(R u126 Z3304 126),Z6116,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z547,(R Z4544 u102 102),Z7061,Z547⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5269 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2413,(R (R Z5713 u102 102) u106 106),Z2413,Z2413⟩,⟨Z3500,Z6316,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),Z4743,(R Z7243 u104 104),(R u7 Z719 7)⟩,⟨Z1712,(R Z5369 u102 102),Z1712,Z1712⟩,⟨Z2678,(R (R Z5780 u51 51) u106 106),Z2678,Z2678⟩,⟨Z3718,Z6522,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4069,Z6771,(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4927 u106 106),(R Z7794 u116 116),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u46 Z1939 46),(R Z5569 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2955 121),Z5988,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4393 u93 93),Z6901,Z387⟩,⟨(R u84 Z1213 84),(R Z5042 u51 51),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2241,(R Z5645 u51 51),Z2241,Z2241⟩,⟨Z3335,Z6168,Z3335,Z3335⟩⟩,⟨⟨Z583,(R (R Z4571 u51 51) u106 106),(R Z7102 u104 104),Z583⟩,⟨Z1553,Z5295,Z1553,Z1553⟩,⟨(R u46 Z2456 46),(R Z5730 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3551,Z6370,Z3551,Z3551⟩⟩,⟨⟨Z782,Z4791,Z7296,Z782⟩,⟨(R (R Z1764 u102 102) u106 106),Z5391,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2761,(R Z5808 u51 51),Z2761,Z2761⟩,⟨Z3799,Z6604,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39383 ok39383)
