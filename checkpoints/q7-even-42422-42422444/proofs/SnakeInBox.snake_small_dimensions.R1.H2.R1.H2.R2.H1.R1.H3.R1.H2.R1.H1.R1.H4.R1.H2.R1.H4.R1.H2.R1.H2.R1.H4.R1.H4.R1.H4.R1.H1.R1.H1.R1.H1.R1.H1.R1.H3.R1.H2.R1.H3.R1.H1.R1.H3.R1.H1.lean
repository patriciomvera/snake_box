import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 7453367401470543560740) (lf 90117)) (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 134699570495500) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1071975467697684488) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 13490004101) (lf 3449251) (lf 7305766433879904206896) (lf 13490004101)) (node (lf 125355869642884) (lf 11543167020) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614601) (lf 1103490771497566246) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 972870987395973132) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 1035922481624170540) (lf 118760544206918) (lf 14026940557)) (node (lf 103915460010125) (lf 123159530176596) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 5903588682303826657288) (lf 15101206673) (lf 15101206673)) (node (lf 208915397509228) (lf 891794097059708948) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 828750302433935496) (lf 1035937874786959432) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11585104751532957909018) (lf 1026930672914841672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253867162) (lf 7305649318299359805448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 999900282681540634) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3424599) (lf 7010555472807673069606) (lf 1138823)) (node (lf 53330676293649) (lf 94565113888808) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 1103469879702585366) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563297027211302) (lf 972858892767887372) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3020136461) (lf 9328574471) (lf 104465953521726) (lf 3020136461)) (node (lf 26940786663461) (lf 900814490588217388) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1103496269726875696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 8781532961585907662860) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 14228217940) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685304852) (lf 6493920521460625080328) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162371) (lf 6125057705276382412822) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 1117012563415990362) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 1035944469642133588) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393488019486) (lf 747672311913824264) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408169) (lf 7674593220167616217120) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 123708011454621) (lf 123151745204264) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630151028807) (lf 1103489671180615706) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 7231817308207136849932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 1035913685262712860) (lf 114361558171728) (lf 647199)) (node (lf 90067113590792198824411146) (lf 704566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1103489673596534846) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 828747003763834900) (lf 1728691) (lf 1728691))) (node (node (lf 10537312389) (lf 1106026) (lf 10537312389) (lf 10537312389)) (node (lf 35737416622121) (lf 1117002666804314166) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 7453376400973216923670) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 774704900767809564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575599) (lf 1117019159479009382) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212121) (lf 792708308187611144) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309873) (lf 972891879459389472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3457387) (lf 1071975469710950438) (lf 188423)) (node (lf 12013854883) (lf 123151745466408) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1103486373316771876) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 9060401192) (lf 972886384317087812) (lf 1695919)) (node (lf 59926403964965) (lf 12885606464) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 1103512763877933126) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 6494001592850987663380) (lf 2040055) (lf 2040055))) (node (node (lf 10805764233) (lf 123154631229494) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 1116994970223034426) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454554312) (lf 6272613635771236352008) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162391) (lf 7305631313796454940698) (lf 3162391) (lf 3162391))) (node (node (lf 121506572181645) (lf 10469687324) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 666609718919331852) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7453250307880231714852) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 972886382169604132) (lf 155659)) (node (lf 12819112095) (lf 9150539909450900865052) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1103469879568367636) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 5682263784414951669772) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 106507) (lf 3187075) (lf 882802290967740464) (lf 106507)) (node (lf 30239724199971) (lf 11543429164) (lf 30239724199971) (lf 30239724199971)) (node (lf 119310502109321) (lf 1103503965637296166) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 972874285930905612) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 442379) (lf 118761215295568) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 136353669906516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 6493884492663606050824) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 936830093333495828) (lf 1941725) (lf 1941725))) (node (node (lf 972878685320429704) (lf 1035944471588290644) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399648923) (lf 8486529204579442917448) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 738665112659066888) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 7674737332057157451802) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3440987) (lf 792724800862027814) (lf 1204363)) (node (lf 10625756967207516225552) (lf 12885426216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 1103478675795738646) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 5682272791614206427148) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 702640716170477700) (lf 85771235426332) (lf 118760410644548) (lf 702640716170477700)) (node (lf 57727649128487) (lf 1116987273641639980) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860593516682) (lf 134702926594110) (lf 119860593516682) (lf 119860593516682)) (node (lf 811059) (lf 972888579582279692) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 7453151213295266594824) (lf 121510330785989) (lf 121510330785989)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 123154362876000) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 1026943867054456918) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195679) (lf 7231889363602151653384) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 7305703374689027883040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 123708011454609) (lf 1116994970222805032) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 1103472079396962336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 6051252709085342334988) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 122058139566174) (lf 1187975)) (node (lf 102816082665643) (lf 15435874358) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 134702925938750) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 7453178241490100633620) (lf 958565) (lf 958565))) (node (node (lf 954848892909928580) (lf 16643981323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11215841098488869093392) (lf 123151745466422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672278) (lf 675614717875765256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260685) (lf 891795196571336726) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 954848888546983964) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 1103472077786349576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 936849886690279432) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 6494001601647080685604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7305703380186586021930) (lf 1237127)) (node (lf 8338730055520019054755) (lf 136347495612456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1103496268921569316) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 6272640659568023879692) (lf 893029) (lf 893029))) (node (node (lf 2214731789) (lf 125353654517800) (lf 936856481612562500) (lf 2214731789)) (node (lf 11068532857727317475340) (lf 12885770304) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1103503968053215306) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 747678908983590932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563860617) (lf 136348502523958) (lf 14563860617) (lf 14563860617)) (node (lf 30239992635415) (lf 9150611983537613340730) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 7231844327605877866504) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 6493992588950267789338) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615939724) (lf 10469851164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 1103473177566429196) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 972886380290555912) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 999889284209819684) (lf 548883)) (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1103486372243030036) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 3416479) (lf 8191246178216592326704) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 126455380754476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 134702523826218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906513073) (lf 936849886958714892) (lf 15906513073) (lf 15906513073))) (node (node (lf 1204243) (lf 12483387450) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 15435874390) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 7453115184498247565320) (lf 14698586323) (lf 14698586323)) (node (lf 16577847519) (lf 6125012669280108625942) (lf 16577847519) (lf 16577847519))) (node (node (lf 85231410240267290920763402) (lf 126452897726550) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 1117002666804592712) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 828753600028393480) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 6272631663363885400096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3244383) (lf 909828290939273254) (lf 1597587)) (node (lf 12953329823) (lf 14630469672) (lf 12953329823) (lf 12953329823)) (node (lf 1026930679425286276) (lf 1103496267982045206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846534) (lf 828744804203675660) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 139275) (lf 85771235541020) (lf 118760544862278) (lf 139275)) (node (lf 57727112224777) (lf 1026915280154820652) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436432397) (lf 108864000188486) (lf 5436432397) (lf 5436432397)) (node (lf 2007267) (lf 936825695286984716) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509587) (lf 15033524320) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 666607518621007880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7231916392896497319958) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 1035953267949748324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 1026940568922259546) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 972870987127537672) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 101165808025632) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3359079) (lf 891803992664358950) (lf 11074117765)) (node (lf 2885984291) (lf 1026930672914726952) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 1103490771094913056) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 7010483400919983849484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302667) (lf 1138728) (lf 882809987549134910) (lf 1302667)) (node (lf 783720904639398026) (lf 12482953274) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 134704671522884) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 6272613642368306118676) (lf 2007253) (lf 2007253))) (node (node (lf 47832447049751) (lf 109960223064118) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 1117012562409111606) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 6272586614173472079880) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 118757322981398) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 1026906483658653724) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 134702523547656) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 7231979435594699227144) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 972868789983297572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134925950981) (lf 3359091) (lf 101166479114282) (lf 40134925950981)) (node (lf 88255274378863047984037892) (lf 1026943867054456872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 1103512761596231716) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 7231871351402665394188) (lf 1941677) (lf 1941677))) (node (node (lf 3288473609) (lf 136348502523944) (lf 999906876395864132) (lf 3288473609)) (node (lf 103915460059301) (lf 119860189937736) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 1103503968455868496) (lf 6510223433) (lf 6510223433)) (node (lf 136905775325369) (lf 792714905257377812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942549) (lf 1116994971498381370) (lf 14563942549) (lf 14563942549)) (node (lf 11437512780695877238806) (lf 981890277923536960) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 972865489569316872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 85767678771228) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 101164466003980) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007331) (lf 7674755336560062316552) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 882806693040783396) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 7305676356389798494246) (lf 1138821)) (node (lf 8191210140627843104918) (lf 837764092583575592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5704851525) (lf 1103496267847827476) (lf 5704851525) (lf 5704851525)) (node (lf 108203214782563847118798918) (lf 7231790286609372577804) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3539325) (lf 936845486496284720) (lf 1155085)) (node (lf 1035923583015338118) (lf 954857684640120876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181295691) (lf 1103486374122078256) (lf 7181295691) (lf 7181295691)) (node (lf 15973613744) (lf 7674701295563557027852) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 5534689829625983565832) (lf 14698569875) (lf 14698569875)) (node (lf 16510730462) (lf 6125039690877872898070) (lf 16510730462) (lf 16510730462))) (node (node (lf 87421711769747) (lf 136348770959446) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844155546) (lf 8412724220483030745172) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 6272640670563140157472) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3375457) (lf 101166210678822) (lf 872488965)) (node (lf 12953329821) (lf 868392) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1103469879971020826) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 6272586616372495335436) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253963) (lf 85770967367708) (lf 936859785516154954) (lf 253963)) (node (lf 1400875) (lf 12482723894) (lf 1400875) (lf 1400875)) (node (lf 7315529741) (lf 16443441336) (lf 7315529741) (lf 7315529741)) (node (lf 2023635) (lf 972859992816402452) (lf 2023635) (lf 2023635))) (node (node (lf 1243039678521843716) (lf 15436144742) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16040583343) (lf 954868679756480566) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 6272568599774962565128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 101165136936982) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 126453166194790) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 8486529217773582450784) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 193520556818512) (lf 7305703361494888349704) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 882793494874718240) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 972891879862042662) (lf 13221798021)) (node (lf 11476967587) (lf 1026937269984591912) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 1103473179177041956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261609034) (lf 7674566187574735667212) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433735) (lf 109960223064104) (lf 936853183077679166) (lf 1433735)) (node (lf 1417261) (lf 12483117114) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103496271203270726) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7305631310497920057364) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 9060401206) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544912) (lf 136347495776310) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 7674539163777948139528) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 6272613645666841002010) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682645) (lf 94568469331996) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421873) (lf 1103503963624030216) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714698912) (lf 7305793433487435923464) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309887) (lf 828755800930730020) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 891806191687614506) (lf 79791760605864921497911300)) (node (lf 125355869642914) (lf 1117018059967332392) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 134702523793446) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 747674510937079820) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 94567328563244) (lf 8781560015069509140550) (lf 5436219409)) (node (lf 103915728511141) (lf 13422641224) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206735) (lf 134705073422430) (lf 15101206735) (lf 15101206735)) (node (lf 1007723) (lf 882786897804951572) (lf 1007723) (lf 1007723))) (node (node (lf 12416458889) (lf 954873081225707592) (lf 12416458889) (lf 12416458889)) (node (lf 16644571321) (lf 8265096218100487585864) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 6272631650169745866760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 7674611231267590848538) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 837755299711893532) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1103496267310956556) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 8191291192222633558024) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457353) (lf 101166076461092) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 882795693897973796) (lf 155653)) (node (lf 6375858207) (lf 954848888681562140) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 76974069186572) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 999873891047030792) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 13490069641) (lf 3473785) (lf 855780693203468336) (lf 13490069641)) (node (lf 30239321546787) (lf 105564659515436) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502125705) (lf 1103492970520854566) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 765688909446594572) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 94567328989228) (lf 1071975471858434118) (lf 10805715081)) (node (lf 130303739076749) (lf 125358553464916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 6051162634893771505672) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007277) (lf 7674755343157132083220) (lf 2007277) (lf 2007277))) (node (node (lf 972865490509791368) (lf 1117002668079775816) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104749883086422042) (lf 981894677043822664) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253801626) (lf 7453223270889304653832) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 101165405372442) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3490135) (lf 7231916401692590342182) (lf 1204359)) (node (lf 10625612834976808796176) (lf 1116987273641295912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571876035) (lf 1103472078725873686) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 105562176487435) (lf 891820490707484740) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 954857686116761644) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 134704671359024) (lf 120410416439491) (lf 120410416439491)) (node (lf 1007715) (lf 7453376395475658784780) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 1106006) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 828743704423596040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 1117012563684425818) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 1117009263874359380) (lf 12685107357) (lf 12685107357)) (node (lf 12913148743045081579550) (lf 8781397851398063046664) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522857) (lf 747685506053357600) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 972885282792177702) (lf 2483200005)) (node (lf 12953329809) (lf 864793387331960872) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 1103490770692259866) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 7305604284502109274124) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 1035913685531148316) (lf 122060287705182) (lf 647215)) (node (lf 90068884478223274941366282) (lf 14630469686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1103490773108179006) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 7010456383720266088468) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295474325) (lf 868363) (lf 14295474325) (lf 14295474325)) (node (lf 35737416605737) (lf 1035944469373550646) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907479) (lf 7674521149379438624776) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178765) (lf 7674737329858134196246) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 10469310492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575583) (lf 1103463281693196296) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 8781442887394336833544) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 936836690403262496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3506539) (lf 999890383721447462) (lf 319495)) (node (lf 15235080355) (lf 125351037157416) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 1103489671851704356) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 7674584201973245181964) (lf 7315742821) (lf 7315742821))) (node (node (lf 7600842271574581133446) (lf 119856096297000) (lf 8191246189211708604484) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1103496271471706186) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458903) (lf 126452897726518) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 981886980462428218) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 6493974564656153624584) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7453205266386399789082) (lf 3211543) (lf 3211543))) (node (node (lf 6936696433977169445004) (lf 123155772080156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171377) (lf 1103466580496564236) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 882780300735184904) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 972870989006585892) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 891802893152731172) (lf 286731)) (node (lf 14966595743) (lf 1116978477548617756) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1103472078591655956) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 5903624713299868942348) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 3219847) (lf 7453376415266868084784) (lf 221195)) (node (lf 56628540137507) (lf 119858310889516) (lf 56628540137507) (lf 56628540137507)) (node (lf 119311039013001) (lf 134701315325990) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960209) (lf 792710507210866700) (lf 16040960209) (lf 16040960209))) (node (node (lf 14027071633) (lf 1138742) (lf 122060287049822) (lf 14027071633)) (node (lf 8707709976289488486540) (lf 14630469718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 7010393326728413020168) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 118757188763668) (lf 1941693) (lf 1941693))) (node (node (lf 972878685320413320) (lf 1117009265149542484) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916399583387) (lf 1026930673317609544) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 8781388844198808289288) (lf 14832853205) (lf 14832853205)) (node (lf 3293473) (lf 972886381498515482) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335435) (lf 3473755) (lf 855785095410728998) (lf 1335435)) (node (lf 10805829789) (lf 13422362664) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 134702523662358) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 6051207673089068548108) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 774698310208405636) (lf 10470088732) (lf 999906881764573252) (lf 774698310208405636)) (node (lf 57727112241161) (lf 981879283881033772) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860392116362) (lf 134703329247300) (lf 119860392116362) (lf 119860392116362)) (node (lf 679987) (lf 909804097522712588) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 14630469643) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 15301689444) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 747680008495218710) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 123154631311456) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 1035953265466703958) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101321423) (lf 7305676339897124077576) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 792721502327144480) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 7674737338654227218470) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 105558888153128) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 1103473178908606496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 6125039685380314759180) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 94567328481320) (lf 130854232637544) (lf 1302673)) (node (lf 102815948431523) (lf 868406) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1103490773510832196) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 7674539170375017906196) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 16644137080) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 126450683002934) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 8781325793804024987656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293453) (lf 8191264178321450680342) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 85767678656540) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 118759604944904) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 828753601907441700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3309935) (lf 972874287944171562) (lf 1368199)) (node (lf 1351717) (lf 1035947767908483112) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 134704671260708) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 6494001588452941152268) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 126452897726504) (lf 999917877686157380) (lf 3288473613)) (node (lf 11068532859376786243596) (lf 136352327729216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 134703731245130) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 7010528441314304147476) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139159) (lf 136348770959414) (lf 14564139159) (lf 14564139159)) (node (lf 34638307581975) (lf 1035930175990972474) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 7305631303900850290696) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 6272640667264605274138) (lf 3326231) (lf 3326231))) (node (node (lf 8117414155484147122316) (lf 136349911810076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 1103475376589717516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 972874287541518372) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 1071946878650482724) (lf 548899)) (node (lf 12819095703) (lf 1035913683316555804) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1103489670777962516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3441021) (lf 891809490222497840) (lf 1269899)) (node (lf 88859811120685952419553286) (lf 11543593004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882211819656) (lf 1103489672254357546) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15973843152) (lf 999900281742016524) (lf 15973843152) (lf 15973843152))) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 868438) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 7674476113383164837896) (lf 14295916739) (lf 14295916739)) (node (lf 16577847487) (lf 6272586621870053474326) (lf 16577847487) (lf 16577847487))) (node (node (lf 85232590831888008332066826) (lf 126453166162006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 116555346788436) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 7010510420318724866056) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 828752502127362080) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3277151) (lf 936849888703545382) (lf 1597603)) (node (lf 15100813471) (lf 15033172008) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 134704671146006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 7231799293808627335180) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 837755296490422283) (lf 999907981276201030) (lf 253969)) (node (lf 57727649128457) (lf 9150611975841031946284) (lf 57727649128457) (lf 57727649128457)) (node (lf 5033730061) (lf 134703731900490) (lf 5033730061) (lf 5033730061)) (node (lf 2007251) (lf 8781587004781436207116) (lf 2007251) (lf 2007251))) (node (node (lf 46731190509573) (lf 15301927012) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040452267) (lf 16643981418) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 5903633718300100444168) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 855785094336987158) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 125353654567012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356211759) (lf 1035947768177016922) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 828759097586614280) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 7305766425083811184672) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 972888581327110182) (lf 13221601413)) (node (lf 2886000675) (lf 1035937872303685672) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 1103496268653133856) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757367775272) (lf 7231844329804901122060) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433739) (lf 3624206347) (lf 7674737351848366751806) (lf 1433739)) (node (lf 837765199746654346) (lf 119859250413626) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1103503967650562116) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 828750302298767380) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 109960491499574) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460909) (lf 1117015860944044086) (lf 12953460909) (lf 12953460909)) (node (lf 136903762026697) (lf 7231817306008113594376) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 999881587628425238) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 1035913683047612444) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 1103489669972656136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622460577) (lf 7305766411889671651336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162431) (lf 8191102056431446442020) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 7453340383171314171946) (lf 40134926016521)) (node (lf 125905692565667) (lf 1035951066443415592) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 1103475378334548006) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 7305658327697637818380) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 136348770959400) (lf 8781650085962545086532) (lf 5435957257)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 134704133898320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905708437720) (lf 936849887495585812) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12416360585) (lf 900825483422728203) (lf 12416360585) (lf 12416360585)) (node (lf 11437512784544503480342) (lf 1035933474257289280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350171) (lf 8191075019440519381000) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 6494019610548032061466) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1116978477548355612) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 1103489670241091596) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1035953273856082082) (lf 972888579313844232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 891813892295540772) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 7453250308979743342630) (lf 1204357)) (node (lf 1318945) (lf 94563771711528) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 1103503964429336596) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798886) (lf 7305577262904345001996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3020038157) (lf 3383707) (lf 118759067811888) (lf 3020038157)) (node (lf 126455045701766) (lf 94563771793452) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107521091) (lf 1103489672657010736) (lf 6107521091) (lf 6107521091)) (node (lf 15839396016) (lf 855760901994168332) (lf 15839396016) (lf 15839396016))) (node (node (lf 10134659219) (lf 13422362635) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 5682263782215928414216) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16510730430) (lf 7010483406417541988374) (lf 16510730430) (lf 16510730430))) (node (node (lf 102815008792731) (lf 1008926172358901850) (lf 102815008792731) (lf 102815008792731)) (node (lf 846779546229620890) (lf 1008922871877861460) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001951) (lf 7674593206973476683784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 6494001599448057430048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1071957877524906022) (lf 1409359877)) (node (lf 15100813469) (lf 16643981352) (lf 15100813469) (lf 15100813469)) (node (lf 47833655337027) (lf 1103472078994309146) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 6493947545257412608012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 85771235803164) (lf 118760813297738) (lf 385035)) (node (lf 32438747504683) (lf 12885426230) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495254455284219972) (lf 134705074077790) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2023603) (lf 6051225691885624573972) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 15435874315) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 105558888153142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 6493929528659879837704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 9150621011627589025888) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556818464) (lf 7453277314084833198088) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178801) (lf 7674737335355692335136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 936839988938145830) (lf 7231862348606289805445)) (node (lf 12013838499) (lf 1035944469373550632) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 1103475378200330276) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176133265261609002) (lf 6125057699778824273932) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695879) (lf 109955994943499) (lf 118760007335998) (lf 1695879)) (node (lf 26941055131685) (lf 136351925076026) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 134704671539270) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 7453205263087864905748) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871553228934) (lf 9328836662) (lf 86871553228934) (lf 86871553228934)) (node (lf 1466419) (lf 900822187169611834) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 972862191034384392) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 828750302701420570) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 10469425180) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 134699302060040) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976446263456) (lf 7453367386077380771848) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 118758665158698) (lf 9740205152082650513412)) (node (lf 1026915284114751620) (lf 126450951569448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 101166210834470) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648378493627121710) (lf 828755799320117260) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 9731940489) (lf 837764098019508268) (lf 972891882009526342) (lf 9731940489)) (node (lf 97318390243469) (lf 136352864600136) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 5460866824533992112136) (lf 15101206729) (lf 15101206729)) (node (lf 1007707) (lf 7674737328758622568468) (lf 1007707) (lf 1007707))) (node (node (lf 14563942537) (lf 1008916276754251848) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 8412670170690432434248) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 765696606027989018) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 134704671064076) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 936823496263729160) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490121) (lf 1071957877390688292) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 7453376408669798318116) (lf 286725)) (node (lf 10805829787) (lf 8486457122796149047324) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1103512759985618956) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1071931485487693832) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900799099506311300) (lf 3506553) (lf 7305793455477668479024) (lf 900799099506311300)) (node (lf 30239724216359) (lf 109962706092076) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013061) (lf 1103496269055787046) (lf 119311039013061) (lf 119311039013061)) (node (lf 1958095) (lf 828759097855049740) (lf 1958095) (lf 1958095))) (node (node (lf 11879456905) (lf 1116987274916986924) (lf 118760812642378) (lf 11879456905)) (node (lf 6936768500368374268044) (lf 126458065109076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 909808495569223700) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320429716) (lf 116554004594699) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105016045559979) (lf 9150566955237920948296) (lf 105016045559979) (lf 105016045559979)) (node (lf 990912328639266970) (lf 7674584199774221926408) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 7453340374375221149722) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3359067) (lf 7305703377987562766374) (lf 1335431)) (node (lf 10625756950164884652048) (lf 442408) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 1103473178237517846) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 666609717644263436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 116557292929035) (lf 909834889216999492) (lf 95118293082253)) (node (lf 57727112241189) (lf 9150539918246993887276) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 1103503966308384816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007699) (lf 7674737324360576057356) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 704523) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 15033253984) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685190164) (lf 7231790284410349322248) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195139) (lf 6493992586751244533782) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 1026943869403299936) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559213) (lf 1035947767908483158) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 6494019600652427411464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 7305676353091263610912) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 8191237165519779430438) (lf 4630683653)) (node (lf 15100813457) (lf 102260353220648) (lf 15100813457) (lf 15100813457)) (node (lf 56630687883331) (lf 1103496268250480666) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500754985) (lf 7453178237092054122508) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 85771235967004) (lf 14497022056) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 15033172022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 134704671473726) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 7231817312605183361044) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 1138794) (lf 14295408773) (lf 14295408773)) (node (lf 26941055115281) (lf 116555346772022) (lf 26941055115281) (lf 26941055115281)) (node (lf 65426780905495) (lf 972859992011096072) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 972886381230080022) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 85765531172892) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325103) (lf 1103464381204840456) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 882806691161735176) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 118757994070048) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3162479) (lf 828759099868315690) (lf 581639)) (node (lf 12013887651) (lf 126450683002920) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1103490771363348516) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 972867688861040652) (lf 893035) (lf 893035))) (node (node (lf 1187857) (lf 123154362794024) (lf 891820485338775620) (lf 1187857)) (node (lf 11068262641749675245580) (lf 125357211287616) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 134704671572042) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 7305658332095684329492) (lf 2023655) (lf 2023655))) (node (node (lf 14563942551) (lf 126453166161974) (lf 14563942551) (lf 14563942551)) (node (lf 102266595197074) (lf 9150566947541339553850) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909840411) (lf 828750301493461000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7674566195271317061658) (lf 3227927) (lf 3227927))) (node (node (lf 8117288054694580748428) (lf 125354795368476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 1103469879031496716) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 7453376393276635529224) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 765702103586127908) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 936838889426518052) (lf 548875)) (node (lf 10671579287) (lf 9150566931048665137180) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1103478675661520916) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482311) (lf 6051198665889813790732) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 352267) (lf 3375485) (lf 7674737344151785357360) (lf 352267)) (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882211819716) (lf 1103512761730449446) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040960177) (lf 882806691430170636) (lf 16040960177) (lf 16040960177))) (node (node (lf 14027202705) (lf 12483354682) (lf 130856380121192) (lf 14027202705)) (node (lf 8707709974640019669132) (lf 15033172054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151123) (lf 7231754255613330292744) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 999880488116797460) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 119856096297046) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9150611991234194735176) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (node (lf 3326241) (lf 936833391868379162) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3490139) (lf 882806693175001126) (lf 1597579)) (node (lf 106113677910173) (lf 14227767336) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276696404162) (lf 1103489670912180246) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 6272568601973985820684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907479523466) (lf 10469212171) (lf 107764488405060) (lf 774704907479523466)) (node (lf 26940786647049) (lf 9150566939844758159404) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 108864000139334) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 8781559983183671934988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 14630871130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 972858892499451912) (lf 121510599237829) (lf 121510599237829)) (node (lf 3285391) (lf 6494019608349008805910) (lf 3285391) (lf 3285391))) (node (node (lf 6862900449933387776138) (lf 1117015861950873696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 1117019159478976598) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 7453250292487068925960) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 891813892027105312) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3506533) (lf 972886382303821862) (lf 13221568645)) (node (lf 1335331) (lf 1116998268757737512) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 134702523744288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139051561) (lf 6272613637970259607564) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433745) (lf 1105960) (lf 7305793463174249873470) (lf 1433745)) (node (lf 102816082649251) (lf 16643981366) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 1103492972534120516) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 6051252713483388846100) (lf 2040053) (lf 2040053))) (node (node (lf 47830836371475) (lf 102263909990454) (lf 47830836371475) (lf 47830836371475)) (node (lf 11215908654132681310224) (lf 7114244150) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709622493385) (lf 5903651732698609958920) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 972891878788300822) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 981870486713860124) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 747672313188892680) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961617) (lf 999900281473581064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 7305658340891777351716) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3342703) (lf 792726999885283370) (lf 1630343)) (node (lf 55528357437477) (lf 119853881704488) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 1103503965503078436) (lf 57729796874309) (lf 57729796874309)) (node (lf 892973) (lf 828753600296828940) (lf 892973) (lf 892973))) (node (node (lf 5435957261) (lf 126453166161960) (lf 118760409989188) (lf 5435957261)) (node (lf 97318390292645) (lf 116561655005256) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223439) (lf 1103512764146368586) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161204) (lf 972870987932844052) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805747849) (lf 900822189384204346) (lf 10805747849) (lf 10805747849)) (node (lf 11437260579116744491030) (lf 1116994970223198266) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696388194831515674) (lf 7453205256490795139080) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 6494001596149522546714) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615890572) (lf 900805692213346332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 1103478675124649996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789603) (lf 891787499989942280) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 792723701350400036) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 828755801064947750) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 1116978477548781596) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1103490770289606676) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 828743704692031500) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 3473789) (lf 972888581998198832) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 136350985551916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211803272) (lf 1103492970789290026) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15973843120) (lf 101164465848332) (lf 15973843120) (lf 15973843120))) (node (node (lf 1812111379) (lf 12885426187) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 16643981398) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 972854494452875272) (lf 14295916691) (lf 14295916691)) (node (lf 16577716415) (lf 828747003898052630) (lf 16577716415) (lf 16577716415))) (node (node (lf 85232590957989897477251082) (lf 136348502523990) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221098) (lf 1117009263874195540) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008927827197329564) (lf 7231871349203642138632) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162407) (lf 7305649331493499338784) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 118759605190694) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 15301640232) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 1103503964563554326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071983720075411622) (lf 6051225687487578062860) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385041) (lf 900805696709787676) (lf 108864000032838) (lf 385041)) (node (lf 10920688686960707141640) (lf 1035922479409578028) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7315480589) (lf 111063023444042) (lf 7315480589) (lf 7315480589)) (node (lf 2007219) (lf 118756651892748) (lf 2007219) (lf 2007219))) (node (node (lf 1243008891726479364) (lf 15301640203) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819226791) (lf 102261695397942) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 6051207670890045292552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 891813891356016662) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1117018061242564708) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 9150621008329054142554) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 7010555456314998652936) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 909818391173873702) (lf 11074183301)) (node (lf 6644097059) (lf 109958276907048) (lf 6644097059) (lf 6644097059)) (node (lf 927851487757353094) (lf 134704671227936) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930564976683) (lf 7305631306099873546252) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695883) (lf 9328574504) (lf 972886383914434622) (lf 1695883)) (node (lf 837764100167843978) (lf 123157785346106) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 134703328591940) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7010483405318030360596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 116557292929078) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686289) (lf 1035953265466703926) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 7305604282303086018568) (lf 14564368585) (lf 14564368585)) (node (lf 3293455) (lf 6051252716781923729434) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 85769020833820) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 1103490769484300296) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764496) (lf 7674701293364533772296) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244351) (lf 747687705076613156) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 972885283060613162) (lf 9740061023700435124228)) (node (lf 125905692565637) (lf 1117015860944044072) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077023300) (lf 1103478676869480486) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 11543085067) (lf 972888583474593862) (lf 3288604689)) (node (lf 103915460059277) (lf 125357748158536) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 134705074339934) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708437688) (lf 7305793440084505690132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14563844233) (lf 1008911876090232843) (lf 14563844233) (lf 14563844233)) (node (lf 93696104730988573316399126) (lf 8486484164185122619456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 720650714149552136) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293467) (lf 7010528444612839030810) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 837755298369716252) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1103490769752735756) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 909801898499457032) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 909828290805055524) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 765703203097755686) (lf 1335429)) (node (lf 53330676293663) (lf 1026915279751708712) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042054213) (lf 134700107366420) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 7453151215494289850380) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1946263557) (lf 85771235328007) (lf 1071953475720249392) (lf 1946263557)) (node (lf 126455515504774) (lf 1116987273641377836) (lf 126455515504774) (lf 126455515504774)) (node (lf 7181262915) (lf 1103490772168654896) (lf 7181262915) (lf 7181262915)) (node (lf 974947) (lf 7305793435686459179020) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 14630600794) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 16510599358) (lf 7305631311597431685142) (lf 16510599358) (lf 16510599358))) (node (node (lf 120407194837147) (lf 1008926172627337306) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 8486529211176512684116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 972868788104249352) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 7305766428382346068006) (lf 2483101701)) (node (lf 106113677893777) (lf 105557411676200) (lf 106113677893777) (lf 106113677893777)) (node (lf 56629748359235) (lf 1103475377529241626) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 828747003226963980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385031) (lf 981870490002604060) (lf 111063023288394) (lf 385031)) (node (lf 32438613270563) (lf 13422362678) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495254454881517580) (lf 16443179112) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1859795) (lf 6125012668180596998164) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 15436177510) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 1035933474257109046) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 828744803935240200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 972885281718435862) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 9150621013826612281444) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457250336) (lf 7674638242969750470664) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 972886381901168672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3391851) (lf 999917875672891430) (lf 1105927)) (node (lf 15235063971) (lf 1117009263874179112) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1103478676735262756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261412394) (lf 6272631652368769122316) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433759) (lf 109960491499560) (lf 7453376426261984362564) (lf 1433759)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1103503967784779846) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7674566191972782178324) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 119856096297014) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 9150539925943575281722) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 6051252706886319079432) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682637) (lf 109961632350236) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 666609718516678668) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013430876934635680) (lf 7674728314962298044424) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375425) (lf 7231889378995314442276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083120300038) (lf 3408249) (lf 118759605272624) (lf 9740205152083120300038)) (node (lf 125355399856260) (lf 1117019159478976552) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1103486373450989606) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493358686254) (lf 7010528436916257636364) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10805715085) (lf 94567060389932) (lf 936857581124190278) (lf 10805715085)) (node (lf 103915728511117) (lf 14227783764) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 5534653800828964536328) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 972886381095862292) (lf 1007675) (lf 1007675))) (node (node (lf 14564139169) (lf 1026930675263766600) (lf 14564139169) (lf 14564139169)) (node (lf 34638576050203) (lf 954873079279550536) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 7453277323980437848090) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 7822320292945868685340) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 118756652048396) (lf 6644342851) (lf 6644342851)) (node (lf 107598678076771388835266596) (lf 999917873659625480) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 855774096133701668) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 7674737337554715590692) (lf 548869)) (node (lf 10805829783) (lf 954848890023739420) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1103466581033435156) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 5534689831825006821388) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 3539321) (lf 972885283463266352) (lf 1138699)) (node (lf 56628540153895) (lf 116559775957036) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 134704671277094) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958063) (lf 7305703363693911605260) (lf 1958063) (lf 1958063))) (node (node (lf 14026940553) (lf 1105974) (lf 1071967769371410506) (lf 14026940553)) (node (lf 8707709976289488486564) (lf 14227947604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 972891878654083092) (lf 2007229) (lf 2007229))) (node (node (lf 972878684649324680) (lf 1026937272333533268) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559963) (lf 9150593976835685220424) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 8191093033839028895752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 972885281986871322) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3391835) (lf 972874287675736102) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 12482723880) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 1103475377260806166) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 85770966990876) (lf 936856486981271620) (lf 6346382602072256233604)) (node (lf 26940786663433) (lf 1026915279752052780) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263322349706) (lf 134701986414640) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 891789699013197836) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1138774) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 7305577260705321746440) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 6494001593950499291158) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 1117012562409111638) (lf 12953559197) (lf 12953559197)) (node (lf 15101321435) (lf 7010528434717234380808) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 7231916398394055458848) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 882796793409601574) (lf 9463472261)) (node (lf 15101075617) (lf 102261695397928) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 1103503964831989786) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273269289) (lf 7674539165976971395084) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 130856380727406) (lf 1187979)) (node (lf 96218878664867) (lf 15301640246) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 1103503967247908926) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 7305604288900155785236) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 16644104312) (lf 117108525670533) (lf 117108525670533)) (node (lf 91880723694654925561987088) (lf 119852807929910) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104422856248672326) (lf 8191029983444245594120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 837755296490520604) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325087) (lf 1103469878763061256) (lf 12819325087) (lf 12819325087)) (node (lf 123710025179345) (lf 891813890416492552) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 6272640672762163413028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3244399) (lf 7010555475006696325162) (lf 1122439)) (node (lf 15235113123) (lf 7114244136) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 1103492970386636836) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 738667311682322444) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 125353386082344) (lf 972891881875308612) (lf 1140957193)) (node (lf 11068532859376786292772) (lf 126456722931776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 999910175803162698) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 972868788909555732) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 9329000502) (lf 12416376969) (lf 12416376969)) (node (lf 34638307680279) (lf 1026922976736215098) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844703002698) (lf 7010483398720960593928) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 6272631660065350516762) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615939732) (lf 126454307012636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 1103472078054785036) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 7674737322161552801800) (lf 6913024035) (lf 6913024035)) (node (lf 3522881) (lf 828759099465662500) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 118758262505508) (lf 286739)) (node (lf 12819095707) (lf 8486511165991677591580) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 134702523645972) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3391869) (lf 972886382974910512) (lf 614411)) (node (lf 88858040197222780681601030) (lf 125355869110316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7969930299079227113608) (lf 1103478677137915946) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040730801) (lf 909828289194442764) (lf 16040730801) (lf 16040730801))) (node (node (lf 7674638256168252833928) (lf 12482723851) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488437388) (lf 15301640278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 7305541231908302716936) (lf 6107586579) (lf 6107586579)) (node (lf 134156258083004) (lf 5903651740395191353366) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 50031738724379) (lf 123154362794070) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 9150620998433449492552) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 6125057710773940551712) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539291) (lf 891813892429758502) (lf 1335443)) (node (lf 123705863954589) (lf 704552) (lf 123705863954589) (lf 123705863954589)) (node (lf 954873085387358340) (lf 1103490770423824406) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805189808295) (lf 6493929530858903093260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907278172292) (lf 10470121500) (lf 936857586492899398) (lf 774704907278172292)) (node (lf 57727649128485) (lf 9150593961442522431532) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436432453) (lf 134703463465030) (lf 5436432453) (lf 5436432453)) (node (lf 2023669) (lf 8191291194421656813580) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 15033171979) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 15435907174) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 8191020976244990836744) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 136347495776342) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 7674611221371986198536) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 999900283084193824) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 8191246172719034187814) (lf 10000375941)) (node (lf 2617548835) (lf 954873077803057192) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1103489671583268896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 828750301761896460) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695889) (lf 327691) (lf 972885284402790462) (lf 1695889)) (node (lf 6862972516324592599178) (lf 109963645616186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1103496271069052996) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 6125039689778361270292) (lf 2007269) (lf 2007269))) (node (node (lf 47832446984211) (lf 109955995058183) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702701) (lf 136347495612470) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 6125012661583527231496) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 936831192845123606) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186389) (lf 1008892084880736284) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 1103478674856214536) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961569) (lf 101164197412872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 7674593222366639472676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3482023) (lf 909828291207708714) (lf 1122313)) (node (lf 10773096719422698307588) (lf 1117012562409111592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120437257) (lf 134701181108260) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 7010510422517748121612) (lf 1941733) (lf 1941733))) (node (node (lf 2214731785) (lf 9329000488) (lf 1071975471724216388) (lf 2214731785)) (node (lf 97318390292621) (lf 13422477384) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 134704671621200) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307144808) (lf 972874286467776532) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12416458901) (lf 102263910383674) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503578662) (lf 954868681233039424) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350227) (lf 7674566185375712411656) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 954848888547098652) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 134702523580428) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 8781442902787499622436) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 7010528451209908797478) (lf 1106053)) (node (lf 14966841503) (lf 11543085096) (lf 14966841503) (lf 14966841503)) (node (lf 4899512387) (lf 1103492969312894996) (lf 4899512387) (lf 4899512387)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3506557) (lf 972891880533131312) (lf 1663115)) (node (lf 95668720124038) (lf 900814488306368556) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 134702523875376) (lf 1663051) (lf 1663051)) (node (lf 130857723101360) (lf 7305766414088694906892) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5570207763) (lf 12886040640) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 630578721601978376) (lf 14698569923) (lf 14698569923)) (node (lf 16040845503) (lf 7010456384819777716246) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590957989897410068490) (lf 136347495612427) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 9150566961834990714964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 738678306798600224) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3342687) (lf 999900283486847014) (lf 1089541)) (node (lf 10805813393) (lf 15435874344) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276696404100) (lf 134700241584150) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108012517094375590) (lf 6125012663782550487052) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647185) (lf 954848891969896476) (lf 1071965575314260038) (lf 647185)) (node (lf 10920940892388331929636) (lf 1116987273641803820) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436383245) (lf 134704134553680) (lf 5436383245) (lf 5436383245)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 15301959780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 900825483422728246) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 6124994647185017716744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 118759605059606) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 126452897759334) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1117012562409242714) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 7231916385199915925512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 972885282389524512) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 8781559997477323096102) (lf 13221666949)) (node (lf 11208532131) (lf 1117002666804314152) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1103503965234642976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 7453205258689818394636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 105562176487464) (lf 891817186803892286) (lf 1302663)) (node (lf 837765199679471754) (lf 126456320278586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 1103512763743715396) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7231844334202947633172) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 116557561364534) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 1117019159478976566) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 7453178234893030866952) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 6125039693076896153626) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638229) (lf 1116978477548240924) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421881) (lf 134704671031304) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764448) (lf 855758702970912776) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277119) (lf 6494019616045590200356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 7674737340853250474026) (lf 9740205138888510980100)) (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532526851584983048) (lf 101166210785318) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 61030076833839) (lf 7674593209172499939340) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436088337) (lf 11543863340) (lf 909835983359918150) (lf 5436088337)) (node (lf 130303739125901) (lf 126457259802696) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 16443441256) (lf 14027448521) (lf 14027448521)) (node (lf 1121531563521802424) (lf 972885281584218132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139157) (lf 1116998269764829248) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 1116998268758081600) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 6125057697579801018376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 7453250302382673575962) (lf 3326235) (lf 3326235))) (node (node (lf 6375612447) (lf 8043618171436002656284) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1103492968776024076) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 972891877848776712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408201) (lf 118759605174308) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 828759099599880230) (lf 1597573)) (node (lf 53330676293661) (lf 1035922479140667432) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778691653) (lf 1103512760522489876) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118569510) (lf 7674512144379207122956) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3020005381) (lf 1105931) (lf 891817192172601406) (lf 3020005381)) (node (lf 1035923583015338118) (lf 837764095804915756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181393995) (lf 1103492971191943216) (lf 7181393995) (lf 7181393995)) (node (lf 974931) (lf 882782499758440460) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 14227767307) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650685304900) (lf 6124985639985762959368) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 15973728446) (lf 720658410730946582) (lf 15973728446) (lf 15973728446))) (node (node (lf 102814874558611) (lf 119856096428122) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 9150611997831264501844) (lf 12953559227) (lf 12953559227)) (node (lf 105784551419033653416149022) (lf 8191102041038283653128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 7305658338692754096160) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 855775195645329446) (lf 4630585349)) (node (lf 123705863938193) (lf 5771804712) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834058006599) (lf 134702523695130) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 7010456379322219577356) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385055) (lf 1008892087498440732) (lf 118761215950928) (lf 385055)) (node (lf 58827831877675) (lf 14227767350) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495254455284170764) (lf 134706147819630) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1859763) (lf 6272586620770541846548) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 868359) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 1116998268757737526) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 7231799291609604079624) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 882787997316579350) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 136348770959466) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 1117018059967381604) (lf 12953575611) (lf 12953575611)) (node (lf 193520556703776) (lf 972874285662470152) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244337) (lf 891800694129475616) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3441003) (lf 118758396723238) (lf 73735)) (node (lf 11476983971) (lf 119852807929896) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 134702523777060) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 828752500785184780) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695903) (lf 116557292929064) (lf 7674737355146901635140) (lf 1695903)) (node (lf 24741897609229) (lf 116561118134336) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 134703462809670) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 6272640663966070390804) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860629) (lf 123154362794038) (lf 14563860629) (lf 14563860629)) (node (lf 3691405347) (lf 102261695627322) (lf 3691405347) (lf 3691405347)) (node (lf 16711885001) (lf 6125039683181291503624) (lf 16711885001) (lf 16711885001)) (node (lf 3293461) (lf 7231844337501482516506) (lf 3293461) (lf 3293461))) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 1103463281961631756) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 972885280778911752) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7305676355290286866468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907717) (lf 3424633) (lf 101166881767472) (lf 9731907717)) (node (lf 1026915284114751620) (lf 136347495776296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 1103489671985922086) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958119) (lf 7453250294686092181516) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 999917877820375110) (lf 11879456909)) (node (lf 130304007577741) (lf 119860995244116) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399313) (lf 5682227753418909384712) (lf 14027399313) (lf 14027399313)) (node (lf 1007725) (lf 8191246162823429537812) (lf 1007725) (lf 1007725))) (node (node (lf 14564139145) (lf 1035937874518523976) (lf 14564139145) (lf 14564139145)) (node (lf 11585104751532957909034) (lf 9150539933640156676168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867210) (lf 7231862342004387381256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 792718203792261146) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 8486403079600620503068) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1103503963892465676) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 118756383457288) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7305793448880598712356) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p37702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc3f644a9812e12a2926c3ff249949be086926aa4db1fb43ffc88b0ffd49ae04a832701c51d3602f80c50e9a222439b8079000a4702934c35501c5479e06291e702a912b604b84aca4cf01ac19480e2a4cb07ec0459264a4a7017c92949fb879a27ea3cec36b0f39499608c926386d64802254c4d709511d56062875524c320d4435867ca4bf1cec3d4524981e2132c924525b8986017c1ff925aa4bb017c92dc4690895496607884d10c2649223a8c7510189495e04b84e309511d463a8873b00f149562e98502a4a7001c03b525188fe140a3abc7570189493e02f8154a49b195c250524b8b6e44ea924c2b308d61ca602f8728a48f1d34062524586fa195c2b28b62a38347041485233a4660312439c89110e61ab2921c5b509e549062008531085d48fe02f82a3007a01d291ec35307dd48ee39d87bea47316d4281523781de0a9c18a879ca46b017c01f847100ed47b61e6834ca39b16dc279479d80be47b441a879d051e003c00291cca3db017c39f876923d948ce3a987d790d21f5a8e9c0c523a608a2918c2d906b148be3b28770a3af005406291d70e491eb641a87aca3b702548ed522d84b20c2a3fac7db0fe948ae02882f304b209da3a7c74f018948a61be91d9818a47640c8513b818a13cc89d874ca44f0cb434952258076017c07781b900ee1d6e3ad8134a44703fc1ac522180be039c05180770e761d1a90fc11902a50b061be82c0a43b142c2cc8568a36f01ac8db521b811a0b0290cc34307a91f2644887c88f5721a43d5521786a609da22ac06d09b2100422a474b8f5a20d43a5521581fe0bec1ac51f7812203fc17d91f6a42721fc3f0429786520a5a375c6eb24231c0443e8891111d46de19491b6a41f45c42dd48279122209a43fc88110fd48363aa80c496cf13ec2ee4815912220523e3c63d16cd1cd61e787350f8d482e12083ee8eb71d6c4458738a4131374071473181f61cc2903c2c30f4f03148eb87a68f4b22243d2520584a6185c14a479990f21e62901c7870e7721e439d51f980c60a9c8fc520180c203148f38156a3ff226c3e351fd812e12a28fdc09101551ef63d387bd069147e601d80748e8b222c3a251bda37a0d228fbc051014d47c63cb91e591161e9a3cac06323e11cc60488047014d1cbe3fa80c50e621d5a391c7950f3a1c8c39787370fe647923f7c75101891ca6062874d0ea21c8c39487370fde47968f28078a3eb21e43f751f38f3a20d43f951f184a60a428f7c3ff0a82113a8f6c0750006054a3dec88b0f7947ae04b91e989ae038a396c72d01891d9643c8764a3cf1d9443c87508e5b1cb43a947c18e5e1f028f2c00708951d864448760a3c7018401e80ef237701d406291bb0e6d478603582968ecf21a43b9472d8e5a1d9c0a940a9812202a28e4d1c90f29477e0fc8152a3bb22243ca476f91161dba8edc25905ad1fae44487eaa3b31dbc8ebc88b0e9d47563c18224a3a746ec3c141b1812606c28e8c0cb06b1473e3b388690f3547360a9807523971d848e4c8890e6d471e11181350f0a4716445875a85030254140514b812e452a8e1c72f0f392176448885ca3831e74062872f0ea90a0619882d284f309e400e8280836b024c09181b4a37f0d1c8dec0c50f7646ee444874ca37301ac19a91b784ae0a5a8dac06d080211628d9c01f236300cc13b5133809a44ca446c88d0e0146be04981b4a35b19fc38d426384c2098c36151ab8dc246a636683770de9469e2ab86cd06ee1bda379c6cd0aa61bca8d2c6d50c861ba28d1c6db0886151a399c83f0e661f941e847dd84ba00d239ac7350fb91f0e44d87c2a343157c8c5519f8b722054448883aa33b087c1e85199846e46628cdc5bb043646660a181e6a32f13ac34946ed8d8e1bb28cac4f10b7121d643a86ac8efb1df440bc881102d2096412889b0ef1464e370871aa323204c8c7c89b104946360848358a3171b3437951898a8e461e409881d913620728c2c39707320d841685183a2fe1b0a8c0c35706a2038a8bfc02f006217ca8bec26706660b428bdc3a70e1d45e619882cea2ef0cbc16851758dd245ce2dc917190fe220441e516f8d96141c28f516d803600c4217516b872e0e6c8b4c09504b20cc4168516784b20bc41675165877e0e5a8b1c09709be102425651619bee119c6f4515f86921e5444487baa2bb0e841cd515b8196033c2d947d389ca08542d943b9862e0d2c1dc87bb11121f4a8acc3a50e1d455e0368454a2ab1fc48a9c8690ecd454606a80db0069453e38088491102224a12ec25b04ba1b0a8a6c06d09be11528a5c4e109594526349869b065a451e27480e2a28b048428d5143841616ca8a0c0c901ae092a89fc6cd0dc21bda89ec067020a021289dc889101544e62e8870ea26f170c38744a5812e100c252513589b201b423c840108ad44ce0338107090e0212252c4d7094944c626c848108a944be38083cf111e22443ef512d87521c3a895c6fb093e1994894c567224f1c04412889b1119449619982d2a24721f4423c891108d448638087b510de225288fc6fb093e15b227ec62d053d13d627a84fd01c5447609581aea2371af435c86370c620cdc14b51198d8e1b6437651178a26145401a51158dfa0d741d7837e853f097c197829ea2271bec2cc850b0acd4446278910e856f0a1c15b46e98d8e1ba2887c44308e9) (ReplayFast.packedGroup 6 0x48a6046831d24514c968e48290a43f0dac90f91cf051d4c8e0ee80a8a643101c21743e787ce1c3a98fc4d908ad4c7623f845aa63721a44148566a6331a1438c5317865604241f08358a62b16641125313849e48fc8e4828ea62306ec111530f898e2102986c0690426038a985c3dd06b14c261f1870ea60f1d0440884f2a60b013c8fd530387ba0f22980c32d06b14a260349288a5ff1a4438752fd863e1fba97dc0e10a054be608485030d2244e297bc5cb04954bd600b80a8a5e7085c1e442c586fa0c743b687a525de003c16252f1809e02a2974c0ff00a24ba2977c37d03f60642976c3a90ce20c32975c32b042e49fa974c2fb23f5451e10b9146a5cf0fdc22452e58236056a94dc21300d24a6a971c7450f094b86272845ca5bf0c543088678a28f0ce48a352dd89ca116a96dc75d0e8d4b668e28136a5af10042729156a5ab00e403a524180ae4902969c431006609f2968c4d922ad00568a98014a59f136428141df83be1c3a181c30306021c3a966c10103c202a2965c40122ad4b26200842ea58f00cc21852c58d9a1c3a961c70b0d35457e18a861122be0a42960c54102ad475642091d4a57f06dc0a452afa55e0f2295ec40108b94aee0128276a5730dec1e452b78c16117295ac05101514ace12e827ea563139c2008456a55f0ce438c52ad87ee112a955c1d501514aa602380a8a54f13ec34d52a586720c2627380e2860b0c243858304a527453c2fe48238a8e208c3565281a31e159a932c051020202a292ec37b07960f2292cc0a30e8e1cec03a524f820247ea926c4010865492638087e707a1491e0ed81dd0e1d101e20384050d8548de0fe8840a44b014418191faa44306dc05447bd86260b6c12887bd05851e4613787910f514816449883f0b7147ce0858502a3df47cc225459d840616728e0c063238147b60479248a3c70c5492c472f89961cba391c0650e4547360f991e285830234160489b898e473244cc31723d9225e047924c912b0c84932489180ca4812447c4cd23dd222e08a922491130224910488183e64a4a43cc06d250121d60f9924e90df07cc91b486d898a4972435c05504ed01e602f807880eb017c03a407b80be01ea03bc05f00ed01f602f807c8cbb1be432e465f8df2197a32dc6f90cb5196637c86588ad71bec2b545678df6159a2fec6c90bf906460458190851f018c14742c3811a0b0a0c9c08b0325065e04581968897019422540a38112028a224c0650891113e032844e889b019422641958116065214ac06305290a4603182908527018c149415780c2055a0aac06102a9054e03081528a4b1b2c29245238d96148a290c6cb0a410b1604682c48943023c250437f8dfa0dfa2b6c6fb0ad915a637d856887071bf41c143818dfa0e02377c6c70ddd147e365851e8bf31b242fc45fb8d9217ea434c88110e9214e440885290432204410484991022122432c891111d1ece44887b28ef722443bd472790f21c9a42bc87910ad1e4643c87908ebb21e43ae48419112491a390c8890e411ff644488648fd322243fe47e78fd21f9a3e8c7e90fa11ee63f487b88f471fa43d147818fd21e0241fc841107d20b6420882c90472104411481b9082206a404c84110111fee42087fa8eff21043bf486190de218242ac86f10a9201e43788068ff321bc3fc484b90de212a395c89b0e55216e44d885a90a3226c42847db8fb621b241bc7db106d20463ed8810906b20d44354859906a21623c9c8350f2520ce43488328f1321a43c4472591161c923c7c88b0f1d1c0644c87009127225c380488f911e1c0243bc8950e0121c644987008d5b21dc356472b90e21ab200ac72b00291c9e39380148e4b1c9400a47218e420052951c37d03f60c741db52a186620efc16b51df823201848ef51998b2646628fcc1f123f10a5e0358296a43b1bec90e517d812a45f28bbc09522ed45e604a9178a2cf02548b3513180da44c2057c091015d180e367860289fb01ac27e44a7812e129a255c09709550a6e035829a853301ac14c429d80d60a7216bc09505ad0b3e04a82ce85a3025416842d3812a0b4a16ac09505a914de368853688af01b422b415b80d2056a053c091014d02b604880ac8c031b3c30046098d9e1822302c6cf0c09181e36786068a7b1b4429e45398da214e229ac6d10a6914ee368853a810b019c04246f58d9a1bd237bc6cd0ded4476049911c835f024c0d741ad812606b20d9c09303651166036845888b701b422d529f8dc6462a8a6c40922994a76025913c853f01ac14f529b8672482294cc78704454a5e16c8276a3f3022c08a81b903211ed643787b49db703c48fc41e5874a0c1a0f1c1e50e1a078a72bce57037606e470e4e579cae06f476d5295862e03d41e68346a4670a841a4521f83f6018c1b5921e8157024416c80aa8b3b16740ab87690fb20eea2cec59d24660eea22ec06d08b91eae3b287d48ee71eac3b947d9906a1f62400c7db10011db6444876ca527044c0a94ba98bee2ea2948c03108694a3e049821124fd4a36018801b090e10ca945c11d00694a2610380e2a50f00cc21a528584ae09ea892c09522494a0e033804b01091d4e26d8696818b1d4c0625281821a1364071527f821a49f626d80e2a4f70b641a45279879a088a93bc08d240149d61b5872ca4e71fac39b472f80be023c397925aa4e3)) (q (ReplayFast.packedGroup 6 0x2440498eb71ca112663369372813f510c1bb894b0932027a44ec0d30056478404a80931e263dac7b98f751aa20dac44e4499a89e1262485c2a30542369244ec2a711a9127604880951dd6419c80b8e7d1b4e06f415388a889330f7c069802b23c222bc4858f69012202540508e691c5a0dac73e409fa8860ddc4a5944f05b200640158277289638ec61e8f6901a600ac8f080970122021c04a8be30cde2514a2a8fd718723f8472e8fc71f223c8c18a88b1113a22a424c849d0136027c0f981190506475aa25ce3b187a3da4069802b23c202541ee8be30cde51547bccfdb187222c27b4c2bf128930f671d8c3d057e0b6404880190056024c5f1866f118a23bc13d9453136530f671d82d9012e024404a8093187a38e47bb94451ece0b8c7b992ff09623de271dc091012a024c1f18f6928b6512c048809305be0b6c71d545b87ae22bc0c7945928b639327b4c3d707c622bc16c8019005609dc7b4818f18725164a2dc37d1ca15166a1b9457a0e624b2a2ac8d104da24daa19c5e30bf53b4615f8e4c9d7f025c04985a70b05393604a8ebf1c9a06ec0de8ed09c9b3afc04880951c2206e47264c398122025472e81bb1f212f8e04b80930e1e1acca198585115e24b40488093031e2f8c60381bf1871514e050826d1c6951462c8824103d1513e1d38091012608e40f181e9025e050c2c693918dfa1b1c490892d0cda4e427edcfdb1e460dac7e35449893e159a839c0970126162ca244f2f857e127c7979072a03708e40f14f2f9e5e0dac80d544d893e197aa25ce3905c63dca7b4c091012a024c71a8f6705ba3da2a24c5110b09511e11c81e8a88b006401582769d6f51041b58eb71e1e06fc714544381a200a40ad54418122024c7ab8ebd037e38daa1fd345061950f6338830a8f9b21843e64f5990ee212c2fc4ebf812202540498e391eb206fc75f535389964d4aa1dc30d28630064015827ca6ff4dfc32d51ff91ee199c4a24eed8dfa47fa728c091012638fe7288e3e9dab024404a837d1d0206f47764e51a8623b540de8e50a8731f243e24e3f9c7e3d72a1bc02900320522a1ac66712cd50ce01480190da20522723c1bf0372391a9c8c509272221c2761d3a90a3d38fe76181bf1c7d50c60dc81bb1c2d50be91a91cb02a550b61949424949f296420d8a4ea3ff199c15f888d23fe0dfaa15c26504ce1b0aa14c6c304ce0e6aa13c08d06264832a12c2570531508e92783a9015149b626583ff089e49b4250542180c6093c390541f82120fa41ac541d899e0ffc30b844ea837185c22654198232479aa0bc08f099a2102a0ac2b32071504e19082030fdd504607580f51a01503e07f82ef23f55036107940b872206b2a04c109280f082407154058212500e10580e2a803139c22d53ff864e0b429fec32705da096416753fb8bc617f29fcd3e701c6024c1cd497d883e10644be534f896212bc70c5211a4224462843d08708911a8608580fd1c3d0dce2628469269e11321b6c36d0d420dca9fbc6570f791d2e16e874aa7eb1f6c3d7474b81461d2c90d53f383f204640c853f186560f229f7c32b06b14fb641f8892a7d7172c28153e98cae19ea9f3c0950662038a9f2c58d03d54f8e08981191c114f8633891faa7bf04a48d753dd8e4a1ce28f3c06123cd48be0fc8191245e055292fd25f24354f6e16e93d984a6486a9ebc05900694f5612882df24354f4e269860f08954f46106812302b54ef626f93bca79f083c1c8833107914f361c89178a7970bfc07f91faa79317842fd53c78a0e14829e2c58f0e1d4f0e08e81aca783105428f53bf8a2214d29dec40908ad4eee424885ea77319bc34d53b78cde1c3a9dac6cd27670ea4401c6710e1d10de40184bc885b10b400f8436a763014c9d7c403085d4eb68c593ab8d6e180a9d4c81b11254e9e2c585110a6d4e963319364a747205442385f90d4e147a9d0c5110a751976446885b0cb94e7e213853ca73b04242ea820b22914e6e43b88610cbd4e6635e86030c020164202842ea72f16349c9480390b6200a9cac83b0b714e4e0d18580a723205c290538f8bda17ac01a538d8a2215fa9c5c6b90afd49a61a79268a7130e8438753878d0e1a14071822f270b14042ec52138d0e038a11fd21307a108be11f822f01c54e0e2a885d4a703050c29b537f90c221da9bec3ad07a14dee0bb81e6a6f30d4c34b537786664dd612c82d0a6cb023c0469364a6e7484437653718e2a0e5a9b7c08b01124db610f81c2a6d74874414936990fe1bb29b3c4db0a02038a9b2c5e30cbd4d8e284856ca6c3018c3f991f523864d7e3f7800b05214d7604784cf10814d6e04880fd01c54d6600d8276a6af100423d9156a5c7088c97180a2a6ab014c05452f782164bda9a9c3ff08d64d46225934fa4e601e29a6c4e5040a4cec2bd823f0b654d2e105810b24f945560308541111e45540ab5349837e028a9a3c317079a0eda9a2c6cf04f94d0e01f80f1056611c403c53418b2207b299fc03f08ca112c843d27300ed3ab623290869d473ab430b8ea2a67b083409181aca67715ec88e53398ab6176a99bc0a325c6089299ac1ff06d6054a999c1ad036204ac2bf533180a647ea997c68d0e1d4cb62b185b28c5300c408f812108ba188e31186290d854cae3478718a6531c2c349532785fa1c3a206c5930e1d102e206840b0d85) (q (ReplayFast.packedGroup 6 0x4dc28e85609ec3032497a4e439c863d840de8e549c8706fc0dc8e42a76f1b3c9db548b804e005c3378430a8db1b94a36541981b6009c2534d4d83f2506268dcd011a3a33ec0dd8d1a9a03522c68081bd1a99522e0df81b919fd4b6e96d813692a3141c4a891a2a91301b40338dc708ce373aa43c06d00ce34c42338d26a6a3004c0029350a90701b403480671a92119c6a048399072520c37084f1131e51b4a37c8e5134e51d4a37548584360602a41cfe10abe2462a38c3a328e152063378600a8ff141c8d1547d874a0d4c1f9547b88d211bc85154798ce61c3a146d23f0e6e0a34420533f87ee4cfa7e6c06d00d6019c6cb8fcd055a4092453c8a7043e3ef2700c06d00ce380430b8de8a8ef48ec1a4547592be269c14388e4907320e47f05473852a473c0ab4dc185423702a38c58d0346079aa35c06d00d611ac155904aa30f0aa46bd4fcf9abe0aa46b14f9b85560acc7cd4ef1877e34861cf83ee93131634387497f9de234841558ee092a3461c28f48d980d6019c46c895112c73f3c1558d8492a301ac03382a50562366a46cc06b00ce37ec82d82a3201920f615382a31fcd20e62ab855f0dc201b403588d9107251ac035806712a225fc4d389891322258c28386df0b7220ec41e88151042147c2a3846308ca36824a8c951124525e61d9836e92a351bc4bd897912a216e2a37c06d00d6191c4aac44320a12546283883d1042468c48c483991b251b449c828712a2257c4ac883912a951b6036806b28d719fc31c48e7854637ea46fc06d00d651a246cc06d00d6239447088d911be141c2dc883b107a2054410916f2346107447588e728d317a431b48398a0e468c2dc881d1071519e06d80c90a0550fe383943ea4a71cf43f8846924a611229a3c1f5268d519618a91c08e471c8c14854638d7a1b04134546187420e5aa2fc24f28bb0c8c148545b89ce115aa2acfab054e3e8aa29c4030959514618c80eb0fdd15ee2bd91ae8e97098c8f0474986fa0b743a481910006003c3a547498eea1d9c3d6874905820014051544f8aca065aa25c08d011636bc1c88d58a88f080c19283ba8e970c4c3a5543d83f204640ab543788221b0aa1ac57d22c5507e18d8294a75f015c21884350a62124a9c8c25f05a14c96093815aa60b07349e1489d81f602123d7c0650c2e0b0e047865704a60b0c1488345913a1e7a161c34505861ebc44ec7db0cf10d161a2889d0cf14a4611f86eea417073c9e151ad8d8641be2718411094d419e43b88610cb14076430882aa03706341c0501790fa211c2fc4825904a070a3bec0a10ef93f86370918a9faf0e7c3874fc78cfe3e4637287189ef71b543744f698cd23da27bcc41d1eeb178c2fc4f738b2217627b4c41b0c9217e27b3c70b24153bae10493e69dab4c140f34ec18bd2180273dc63f0bc219a42fc84bb1012213271dc6030c0201649d74e2990ee201c25f4d39884610a401a477d838e1df42914c3d80364a424d5c551274d267602980ae92cf36448168465205d25861439038929b354400a48fb8122024c80d42bda64a01e200ac015057a25c4363894d11f630f469c495d8cfe1a4a4abd03311f312bc81648d58dca46b200ac2bd002a252a45dc2e31cf5228618d884089371b8c37a42e98056478215ec09f02671b8437a4131a7da16ea00ac09f288623e417488bb11aa22c44b08967002a242c4ae401592ae50d445086c70dfa024404380950126063c380888d0f02463c9b180a1093638e471481c503860af40998131002a22024b3d07312ba063c0488093014238f24b2c6750e3d22ee45d89668d5b1ab4462c81b0a3d22ee6d38097012a41cc4ce89ab057e127c83742e991f2024404982e91c7622ec1d38964917723e41748e3b20e622f436386fd1d8222348c788c51176127c8894ec18cce231271dc967115d26ce20f851e92cf024404983a7047207a40f1858d025e4e424b2c593288d235646a88f892b716cc38f48d58db21b1c37e849885d323e436386fd013e0ba446a86d90dda21f443286670cd626ca46ac6c7286a219443e86ed0dae256a174c6c70dfa235471d80950d8e1bf4a1a89670e020afc3dc90710c8a259433785e90c0609ac05082e89d7f19d41d6871a9c77446443e91ff10c9235636386fd1c76219443e911911a938ee33388ee92073b4c76081bb1c29027e1bb894b013e38ec6a888f991f2240c36c86fd1d6f1b1c9b949038cca240a73ec09100320254015827d06192f8e7268e5106fa2f8a72ec091012a0c2c1828673286138ee04f88fb1aa30e94048809506a650f204fc3771296027c6a8894c9b4f0e9c048809328a1354661e86c71a73446443e886512df1be44b74c3d8cce25ba485c5891d7d238e2678754913b20d4906449d9d9a06ec706409f86ee252ca218091012a024ca27809f1ed2242c454849d1c9a50dc83988e3031e028471c449d9152034c01591e107d20f7c0bc889d031e238c2c5943702fa3b5424e490b80560b6400c82771216034c01591e105b202547e38c3d1fae0aa47f24c3d812602547b380d3005647841ee941f1ef1242e069802b23c20b6404a8c3d1aa2242c6c682b12039242e0698091012a0a8c4858d391a0e0f74a0f8da71ac20dac0dd88b09aa305e40b98e4d115d30f604a80931ed60a947bd4c39987223a431e88ec9873191432589b097c7) (ReplayFast.packedGroup 6 0x119477b48c180da1ebca5948a78c72165c45388d71b62264468e88c10baa05bc4c74d1d9a3a01b477f4d1d80d601a423490591e9a3c2c84b48d78c72165c0348f371c02235c6e28eb891af18e47c38541114e235c79b8e011dce34747838eee9dcf165c0358dc51dcd3e1e31c8f371c02165c0368dc51df93cf607882a7062a21048f38737000601d279bc8d700da229c31c806b00d242c479b903520fa3c2e2a08f07854e238246bc0671b96235c700c45f28cd235e31c88d71a3b165c6e248a780ce229c69688a71a3a11ac7854d1d80da3bf24c8c06d11ae3bf42348f0691af019c69648a78c72165c0128d1d132236c42ea94bf02de229c4c788c0914f43541f180d9019201b4a58900905460d6446b88e50752229a4c8c06d1322525c2cb845f01b603240b785d70a05264603680670d1e37a4035806d0c6a01a40338d451b3a38042a089909a3b019c68e8db11e7a2f4497f4f3d80da525a6d8c06d1b6242c423490be9a3b347431c47afa1aa1eba756d0e108e244026e6ccdb1ae3119423590ec9a3b165c22f806d02de175ca3394b321aa263e03480671ae237dc6a285b7130f15044c748c180da019c6f447af80da019c8b08dfe8c73117c68e8639130e23047de846908ca37343d78ead08be11a42328dcd226e11ac876948b0e1e430c0358025297e403c7e2905f007a0a8c07780750e6e4774347910d0c2e517a6e6cdcd21d6170c87347af91823ef42348d1d0c72261c3d78eada15642fa3d7cd1d0c72261c4608fbd2206119406c80d700d601a486185d70f5e3edc8548f3d20863ab407781f3054e0c543ce90cf07ae0f2438b8387070a43bc7c3907509a6185c045907b84a647023d7cd1d0c72261c4608fbd2206430c2eb846b01b2035c036806b00d2525c7e2905f1ea2426c07781f3054e0c543ce90db07ae0f242d38717070a1294886907b220a134c3d7548f86364f52861c5cb02de430a881c45f08ca440c89bd47b19a1440e235846508be1c3ca4590eca1ab11ac23491089f7b347431c898711823ef4036845f216243ec237913721c13ef668e8639130e2304a47845f00da01ac03485c30b963d148268fbd19b603bc0f9910108e20aac870948b0e1e440c84783150f3a435438b8694a20701b401294bf201200f4036806b209a0aac03a873723ba1a3c881861128bd1e5618d8794a97f0be4435531385464c4aa5ec33d054e3f32a47c06d21fd23064c386391a3a01b403388c11bd236c4033845f1bee11846ef91379b9a42ae0b785dc9b63019c6e548c18c72261c855806900ce172c0c486391a3a261c46090aa91fb0e840d648c180ce170c5eb88031a2a37fc2e194bd0e16172c0338d7100d636745eb806d1bd2035c30988fd22b20e841d4920b1ab606ec460929f06f123f603385c3297a1c2c2e58d7117ae036406488fd226e0d64a4748fd80d6019c6ce806d1bd203a404480691a8a07cc06c8025062a0aa447e82dd05a236c247ec05d11fa46f2a5ec06717ae01b46f4845f0e1e37fca4584631bbd200e06480172846200c92754b98f320a42a5bc3c91ba5526e1509464a91f019c6df513780ce44dc1f18dbea8f7009c00b86d10d9e10ca855c0671bf9373601380170a6610ba6e2c16f0bad261e31c8d1d00ce42ac4c385c702ee37324c3cd1d0c7242aca3d898702ee154423080671b8a117ca5a49879a3a42ac033949a91fb10fc47e497d92fa106c4c3547ba15652dc68e50ab8c723474855846508de1054036947b0b8e52e2a3dc06d02ee523a855c6391a3a117c03690ab0b8e05dc2a894b528f552ee036846908e642d2a3dd47b214d52e60bb90b2a157117c2a894b502ee42aaa5ac027002e10baa4acdcf08c6371231cd4950c723c367868443131d5256a5c8d1d292a52d40368177292552e668e9495296f01b403381771b8d525603680671bd252d422f80db019201b4870846f292952d668e845f01b603242818027002e10bc298806d2967019c77f8de8a96301b4035904c9dff43ec23991009a3b01b40338d1d1a4e3bfc77d94af88e63c0277fc6391a3a01b477f8f011dfa171c41c89ad295b190c786d46d134d347622f80db01923474234846b1e163c2478685c70a0552ae013801729531544217549d8afa514a697c72b10f534760338d231a5e34740be8d2c9a5f019c69780690436060ca5485c7293952a6033845f28ce5276a438d2a8c73117c06d80c900ce16d42788639293a140c69554a78fe247d48a987ef00120552a4ec5b5293923c614388f0a94b118c6ee54a38bc6198c2fd54a18bd2180a6e0cdc11b41527622f80db019218e4281949ca93f1fec4424977918e087c4bb549d89e2019c6fb806709e2526e0bb8dc8a9334d7439b4ef38ffe1e5a772c3210f3918e631c8ef309e2117c06d80c900da3b940bb94958a0643ea772c46b0c723bcc278845f01b603240bb8503221118e6278845f01b6032431c846b0a063c2231cc83900da01ac7728f01055618e4a3688ea8c73190c47846358c721adc31a549183e63d5a779c4f108be036c06494910a063bcaa48d49102e213c422f80db01925252a4bd0b108d64312a48c06900ce52440c454958a0642faa48c45f107215842989490a927524c23884652169524e851846b21595246036845f09e2519ca47d0af08ca429aa46c06d00d640bc15590b4a5eb)))) (q (q (ReplayFast.packedGroup 6 0x147421747a980da3954073806b1f3e00ec7a143b780da395407380691e3a044c0358f9f0076036406b80c9004606dc72181ad06f63d247d981ff06420dac99a879d0ed20a8c3ec8f95076e0f2c1ac82d905da1ea47d24f498046035c0d6837b01b2032403683dd281a3e9491887a980d601b47cf82530636039c90d87a91e871cec03a82ab1f7d3a9631c806d00d211d478e811300d63e7c23b80d700463b6c18a87370f4a1d8499a8fb31d4a06dc7a18e551c8650340d68fa506f64f6a7a1c63908ee11d40368ea5036e01ac7cf8edb0e7e1f0418a82a701e2032400b927b014d3a9603680691e3a044c0358f9f1db61ce48e2803b08be04dc28e94b508323ed274bc51d026d11d623a84f108ee11cc2378e970c7203bc01d845f00da009c00b8ea5022607cc11287870eba04dc28e842f21c93a9603680691e9111d674b847508ee18e4034806d1e86044c077803b08be009c00b90fd08e251ac86f8075085e1ce428e92d89d2f11d423b863901de035c064806d00d601a40118017036e06fc0dc8f6120963d0c7528f8903e6029c0d682d906f63a5c8fb82ef200e41dc91f824f0636497a74bc02301ae06b41bd806900da3d0c035904b211a3a5c76d82a70f3a1cdc86987a5281a4f6483b4f618c7206dc23b8473037e01b47b08ea69d2f01b4011831506420c6c840940d20d123f631c812f00d2019c0c048c781ae0324011801703a223f4053447588ea07cc034806d03ee3d1c31c8067025e38042e3818288eb117c06d80c908ea140a277c76502262204141872688eb11dc31c84ef0f0e11d439d806d00d6231c64088032099231e0778067025e01a491f85430306200e2e688028a8701b400b8025268a319223ac4770c7203bc01d87870e7601d4275812f00d2019c74b93410a86060c2a8855d116e22e446386d70c9e1ba444187f9083211d274bc4770c7203bc01d87870e7601d43c2874500da1c2c383870d1d2e4d2416c948d1e0e3d34a5e8fcd247e3fa27a6c01725753c1e06c80c926120d6274bc06d00d639cc1558ea689df16d423b863901de036406b80c900da008c1128229036e06fc1e584ef1c8606b42a183a1070e3a5c1e683591d0d150e06b81b7004601b431c847709de390c0d78589037e117c2a1948b1d3a11c4753454380da2fd438744ef836e3d8223bc06d00ce18e40348bd51b8e350408984771bd23c1c6b581f302aa1d943c384ef0a86379c2e68f8701d23d327c3c5cd0b6a019c03680691a8207cc5ea8225037e3d364018d0e8a8716d4033806d00d235040f9811302aa1d943c380c9002e03dc2a144ef80ce01b40348d410c72371c23b8f071ad607cc08981550eca1e1c22f94671bce03dc2788225036e06fc687806700da01a46a081f3022605543b487c10192005c05382d909de3d346d544ef81ee019c03680691a8207cc08981550eca1e1c3b191e500d6365c06b8023011a0c6c12991e7243613bc1bd8225035a06e46aa4f4d8192005c05382d900d601b40338d971e6e0bbc6c08db905420c5407a83489e6f032400b82f3014d3c2e04682530e493c1e036806702fa37a223bc06700da11dc6f44efda74e10ba77cc041037a04da46fc027002e163c217447788ee237c2a8845f004e005c2178d2691bf11dc033806d17aa18e4097845f01b6009c00b88df0b9a154421788031bb2343c2538ef78966379246fc8df00ce01a40c148df80ce01b42e98de88a8708940db81bf0152343a23bc45f01b60324281806700da371c6f4817d1ad6117c01380171bce3bdc2db84770de2155c693843311be51ba23bc06700da379c6e380691a8237a40be8d6b1dee16dc2a189ad08ee10546934ef780da019c6f48639025e117c06d80d71bd620e427885b30ac226b4288858b0dae14ec20a8477a95a1ba4a4f84769deb184c154831501ea4d84227800d00265192777c06d00ce35a46b784611ad5349e03680671a4e37646f3846d1bd9349e7698de308c237ea692c4611b35238668984611a19229e6db84611b7918e6470863900da019c45394951b8d229e47088a700da019c69281771a4d3b9e337897c9a7f01a40338d3f08c2350a769c467294925f622f897c9a4b18e44708d25114d36c603480671a7e118c6a44d259b62019c2318d249b63019c0bb8d309a4b05dc6924d1986d621ba470cd1908e223847698db100da3c02769c63900da524a68cc8e10c72229c03690a302ee3bd24c3c66f1d81238623584650c72229c036949302ee3be231cc8a70c72117c06d80c9004e005c4c3842f0a622384234846b1e12154428148e180ce117c0138017085e14c406d80c900d23464a438d310a8234ac281854f132a193c4704eb980d2019c0fb82011a65359606c80c926124c9c1ac498780da35944c38efb00da019ca578d269b8b072c0544987930e36c60bb88a69acb229c696c45f29563802691c0d7004646bc4c8c3a3035d261e22f8027002e10bc4c3845f114e14c44c88ed31a3b174ca33499180d2019ca42498780ce34744c38dc908d643024c3c6391a3a264403388a70b2e11a469181711aca16dc2ec806700d2261c69e45a18ed620dc2d04d1d80da42bc033806d2976371a4c8c45f114e235e01380170a5a10ba453c8a708be009c0118017118216442c7842f0292235a4c7c6d70dd9230670088c091af01b40338d2d1dfa) (ReplayFast.packedGroup 6 0x1c9c14588d511d5228e0338ddb08c637d23a7c2ff0f5e02fc141878b04e21e4c0be863902260364035806700ba00944518d6d1b32376c6dd81f307ee011407a83150e9e1dbc3a287251e16093c6d68d8311b24f341678d5706f606e49f948d985b20bcc9a48d10914b0e148b348a38f260bfc3d780bf050609c431c80c9002e132c45194230f1605f4089845f01b6032403580670a06171c2a888a51b2a36dc6f083150a8235a445bc1f301ea479a452c70b0e1a035c0118017004a25f44528d23070e15fc0d686bd0752229e13b8606914b04bc0338d0103c6106445b48a385fe1e4c3d780bf050609c422f80db0192140c0be80670b9a171c2a888a303e608046b948a391461c3c265806b00ce3b9c6ca8d691b6e37846f185411de9228e03386cf12fa2f4a401c6d10d9a15823c5c78b08be036c06480670a06154440188a508322f4a3c5c08900ce34342318d168eb7022c044808d01b2035c0338023004a0bc467f8d0707160b3c1d481ac85e3032400b9422850702fc17f80670eb60a0c044808b11c2231c6ac84611aa50a0e3ad82ff017e0a0c0338271114e0c543d7879302fa3bbc07a81f30c72044c02e874f0f16377417883f7008a3c2a178c06700ba37746d783f7008a1c941278d8505e23d323adc2ff017e0a0c0338271114e0c543d7879302fa3bbc07a81f30c72044c02e878b1bba0fdc022875b11461d7c3a782231e161c940db81bf1b5e093c4708f371b09228e0338025011a228c6d792a107dd1d6e141831501ea03640338025079a37543ad808d28960b5c6d7475b80ce377402283f703e60a0c089805d0e9e47147858daf11b2106409b474f8ec61d6c3a7478b85fe02fc141806704e2229c18a87af0f2605f477780f503e618e408980c9002e1184278878b07960f346e888fd044a06dc0df80a911c11e2e18a80f503e6019c02e802504521e1c3c5875f0eca1f04046808b266a0d2c6d48d531ba20b649e648fd83e6044c033805d0ebe02340458da9279e354a46cc067004606dc0dc940d1ab1230608988410eb24bd23afc7870f061d94420875b887e0552138c0bf0f5e1e4c17f82711a4d10f60df843b81d24b8a141c06b00ce34946ca427188be036c064828308be1a4406d80c904e21574281427180ce09c4984837884e32f6c2318bd2817f02fc3d78d2d04e10a1606d80c9004e005c77e427184e20bfc23584650f5e1e4c0be8fb8850717342814271817e0bfc23584650c721ebc22f80db0192140c0778113004e005c2da85c70aa209c421781f302260a143b28787044a06fc74f42718b6a07cc07780c9002e0a0c138828588ee43c2141d47b0ebd09c63b287872442089205fc2ff08d611a431c87af0f2605f403588fd087a02fc82d828308d611a4232803b0226117c87488d904e24032141c05d0506117c2328469118211ac064922521320bec783428383e603bc0898edb054e0c5439b873b0ec2477443a8443087e4d7a05fc46908d602fc758846b08d201ac82d81bf011203bc01d805d002e00943ad807505061d8c3a2929701450a0e0f980ef0076044c4408875050a0a0c21d843f23ad02fe077846b08d200ec089806b00ba347482d80bf20193476077846900d639dc73182a3247e1cdc3b091dd08ee21d499a8eaf08863a64a2f87171d651d6e0df803b02261d6a68ad1c5026902fe04480be887b11a42358fc2817f093c05f923f08764f72138c24f04e102fe12782a30112039c91f87370ec24774a108155087a02fc14848fd8f5e117c46b82ff08ca11a423590e891bf248c2218938918351ec66748b98a361b0a3d7c2ff0f5e18e4097806900ce060c31c88c10b9616d417f88b90226237c17f846b2215237e10084d10b4315042d08476917318e4097806900ce060c17f87af05fe18e422f80db0192140c08980d70192019c01180170b6a172c6fe820109a2150423b876b047620dc45c859f0ac606bc6ad81bd015234523c9c8fd00ce3474a448dc88ebf522c06d80c9002e140ca1188df0e1d09c60648027002e10c48fd8e970bea0b643af879304e13bf6a54850291fb0bfc235846908be036c064806d292e430492a88fc9a3b23f422f80db019249540338639025e1ea6034818688ef080420bc54102a90bfe3d4847700da105c17f845f01b6032485a847324aa42ba3d4c63900d2105c033812f030d105e17f84770c7201b420b8d1d211e34743d482ff0c723bf423b4e978192009c00b80a9085e06dc74b4efd9e8a04bc22f806d1dfe3bf407880db019201b4035805d209a43d418a8edb0e6e4fac7a490fe9dfb009c00b8efd09493d2610094169e8b01b40348f449d4b0b8c0514d1d82fa0bfa3d4c2ff08ee01b422f8ead1a3a3d0a20bcea5082e1ea2752c45f00da3a9468e948b1e873d0c237847121f93d0e86f847321c93a9622f806d29163ab23d4c06d025e117c06d80c9004e005c0be8eff1d5a140c97c842f0862174429b86bd0c060be47a6447583fe3b9220bc45f00da51ec66f83b788e2332a17fc4770c7201b403584751f5a3e7c7528fa9076e105c17f82fb1f2a0a8c0648017015201b4628845f01b635942c8850311ca13c47dd44178192005c8fd43b780da01a478e811300d63e7c01d845f00ba009c00b8e550112039c1db87a90e8e028c16c8f4d1f2a48fc12787390e4a471420b81371f6a)) (q (ReplayFast.packedGroup 6 0x478431a50eb8dc618c2872c5e520e9344e37093189a23344468950df8a124d8c8c8851ea1ab428c98c50cfa74621f2861c05904f942fe38e86bb28c142ae00f827ca1531c74851c6af0e1d351e27186969737351c0c44619888618625c9c2590c0d2dbe40d88852349281e2c086b327111f865cd8a0716de2e8c5c9919d0dae4da43f05099843e425e11f9118a11f09d4303508d90d2217a840c6c70d962c2283bc20501c541d637c939aa0d302fc48c505990fa1ba2825c3330d31410e0c284890301405e5818b0720131b247ca41c1843e0702803c3330d293f3612f832f05ad3ef623f86349f6f1b8438e4fb3823a05227d2c20504953e5637c86631f293e6e367870e9f2b178c9cd4f89965a198c5994daf843e36ba7c3c6fd0df22b6232ec6f90cb93de61bc8cb89ec3087c3a74749862e1d227a9c0e9266d3d3e10a815a9e9b07ec91442ff8c7a0bfa178c0f505e13d26381943e9e8b03cc9294f3f9f36515279dc08928a1258632289609cf7106c73d4f3781f20d32798c06328250dce07983729e4308048aa4f1f8642487a314c4e70c513be6154915e8e5f03cc3974d5b8d7e356a696c6631a59348e2758d229da7045477c4ead88d63b4a6b8cd711d593c360fe944e9e17198c7bc4f0782024f8277fc4d328353bf619594089deb04649174eef80824d22160c31d0581226e07b889a913303d444c48978996225a448c31f1121223e032888e911300e44444dfd8b1a37f26b9c58b1ae53b9e130829a9db708442774eb98cc64fea759c10128453ac610592f69d5f03f4991488180c22202752c39f22c915ee108857a914b0cc4452496f8dfa25ba44ec04711393a7e108933a9d33013c9664e639bb6398c8fd4e97a3fa129c28884030a7539de8fe84a70066103c9c982d49cc7007400f82d101c2129a719c7090e321c7c35c83910b01380630b87229bfb068c2c14df98e161c246f8c1a31bc31604360839a9bbb1c246d44ddb819a033c1688033094d36f6274833301c536ee27293569b63050c29d4daf8e021e040e14dad8d760e526d4c54d0ba936161208f729ae7068c4ec4d6d84ae47826b3c6d70dd124be3848661011e02243378943126a4d944318809105a12f420d891b1ace24bc6b6892b222624926b6c7090cc2250c337893526ca218c404808f011212f420d891b083e247c20a885f10fe144429a85531292263c4924d678116023c20a841f123e153429a85050a2215b44954d658c8209b433593c89ac70ca414e4d61805e006c13e4d5b872e0e741d0917c9ab3095c14d4d578d7e18da6a9c0f10e45352e8e580769a8f4b940c54d45820202b26a1c2db25291c8e9a887228157203418c87ef09e60874055834a9a7f094ca0f4d3380aa0522696c41f27f5349e2c785369a4b043408485da9a4711a47a14d119a22458268ec39b05da45aa689cdff1a23435477f4d019d3e378c46cc03911b115ee095857a99ff03ec9544cfd84b209ea4ecc5110b0125f636184070be200d247ec39f0735238612f917691b3039c92c48d79386276413689e4918f19c41ac48c18b224eca451c239074e0fb23c9c32905311d6e18b80f9227518e633485f885ff1b542f090170dd10a2630b945c817f0a2405f82ff00d218e42358f508c7301a40338d4485130a240348067017e0bfc22f80db019218e43ad85031a851d6e05f94828c7301a4234846b1c023d3a178c1bf1d490a2605f879305fe18e422f828905e2119423588a30e161d6a451c8a30b9a01a4387948b1e7d228e034947b18591d6e23585c70ba601a43ad88a303ee3d4a451c0691e3d1d6e23585d300d21d6c78f47af854e0c548dd478b8e6e01d23adc46508be1d6c0648069002e508ca558e328eb703bc383803b0b9a16d4034806b037e089499b878705b21cec03a8f071e9a1d6c15382ad1e411d6e232845f00d252ac79842f1851201a403380bf05fe2f143c5828305e21d6c67e806900ce02fc14485d30b8e351c75c8d330b6a18e402080e9037e35243d782d9266d1ebe03380bf00d201ac69b82ff0c2613447a68d35054a093c13891c11a760c8c3478d4a8f17117ca458db08513117c17f80bf295601a469f846508d23cea142c5090a3d09c6127949a817f1ebc138845f004e005ca54863905fe1e4c3d780bf04e2506414284f11e190a1622f8027002e10c40be811308be01ac033805d004e005c1428089008234b46f88d9b1ade132c1ff81f3037e03a4217851d0aa2155c09b88c10eb21d84390828911011d3e9f685be850b117c142874e8ebf171c996474f88be05f40338d6f1a261d3c6de88d728f6005c9e58d648e9f117c0338df10996023c0358d9b02260c5445b85411bf252ac46b947b01b6035c06480170b6620e42b085270b0a47ec463947889df15f40d74271a83209c2141c5cd0e1d09c617f87af017e0a0c3c582710f2605f431c811300d6019c02e874f1146132c1ff84ef1b2a35a46db8dd1062a07cc07a927489df044c035806700ba01142778d5f1ac6359c18a81ff266a0dac396876328221c94785824f1ac248ac6ae44ef808a044c035806700ba07cc2778db51b1e4cd41b583210ec61cb43928f0b01d2093c6d28d09245635ea277c1f3008a044c22f80db019201ac033805d01ea13bc6c983cd062e1d7c91c822889df03d40f9811300ba0c543f7872d09de) (q (ReplayFast.packedGroup 6 0x129c0198027003e154491553e189ae4e0a9edca8d27b3028425e81c5082a04bc29d4a8f81422a3a9e0c671276702742c59230a753155429b53a380b2015429d539b8cde197292bc66f0d252e4e5c982d0813b495c04e53798ce24de204ec09d095247f407080cf09c64e5634988c70d312e562858b94a727444c57e4f0b8cd62192462c41d1e16231442653698a0e2e9a92bc09d077e495c38f5365883e437a9afc6710d254d468a78f74a5cb2cac5928b2f25ca2be24d9c87d102a26ca5c9c5ed17254d2659792cd8c8a28e293ac669245f107c7614e778cce224a719c18d05720e6a6fcc5091d85351e6a391fc8aeb1abc3588630813b15d433087030e1219bc04e92f7160e3f1c37c8b03160a2afc9968b08900b1504711409d8aea19bc33884971bf2027440289e8813b15d404e922e9bf31c246fc8e7709c638ca917c7090e064bdc7e3866f0ce2198424b92750df24b349178b2ca59b1be491789e51bf20ae49665275a4ea2a526edd4190ce21c2c04b871f1b5a138c3438ddb01c54bde3708fb71a261c64253906f081e16041c786c2813b15d424b809ca44f13ec99c409d8df23f1c3378661244e48bc365837b013a4bda913cfc70d9619bc338866126922a5437087190cea489a9a4c6710cde3f1c3309274a677007414b51a98dc646a299bc5f1052d18860d483c70b021ae438e436986d2188292fc26d0c820a1c7ea5227a0ce4bda8b5c6630cce2a3a854d2270d35405e35f916a9d871b2c7614df190e241d443f82b9223237c44ed4a878dc21c622bac5752152426480b8fc7092e2a1c5838b03160a2afc33386f90d924cb492f8b08a65b1b7486ac6c90c7a1baa84cc65d0fc1405e2ba90990d96435424b89e9202e279286ac58d074637c486a8e76a13315d484c53278dc24c8e2ac918aa133125c84c8804a1530e7c85448059526277c595841f014212f4402881722de2c4a84cc37b092e027433286cb1f8e426497bc6f916522cb42f288770dc2218438c86750cb1497e370925f0e31027633286f90d96219443e809d22322b1a93aca8f24ea2a4295dc33d0d3148be20f86650d96224c4388f951012212425e82df1a5937c62c683a31be1442e20794368fc31f8425350178cc6405a32ec033003e19723f0c0e1019e1f8280bc41f0df2224c83388090cea405a872c0a10979426637c86cb1126419c4048675083e405e8cb84baa00f04341ac409d8d9602747ca479189f61a4a04ec41f0bc61be4365889310e2419c4048849063e12f469686390142027412893d50c961e42503c3a303461604359870e93bf19a43368ab0914f1ae42c0484b85a20c9c80347e186b2351a32ec4110806229a2bac3a1012e281c2ba90e50cba4b142bb839b0d7e0d843f08d13094e009c93480e3202e0c2a3f0c0cb01be129c00f840301520c34300827c8cbb19741d08a070aea43946d690a9075a0f1c42587e116121b1c37c8adf13be2c043329097843e492232ec3a1140e15d48728dad21520eb41e3884b0cba4264599465d874215d450390e51b5a0f1c425865d1f8e425c36793890aee0e6c35d86bf2632442c25350978cca27ac4f2927513cd212e04b858921aa129c01380e324d21404185935b0bb119762ba83a121523f1c50390e50cba212c3679389053a15dc1cd86bb06c20d8c98c84a7004e100c97b837915ce2aec5148add050e1064816484b8cca2bac572927515cd19761d08dad075a3f1c24b865d0d9e4e242bb839b0d760d841b19319094e009c97b86f90d96212c5938afb043e199495d484b8df21b2c4258b230daa19949b9484b8df2087c84b8ac90cca1b5475b465d87421be4365884b0cba199410f8865212e21f45638ac91ef718f47bd50e5819a03841a784a70616007c05450bf860e0c2c02880a9202f040434d465d8df21b2c59086630cb9212e37c86cb165a3e2432ec89310ee107c404884b097a3ae41358099061915d615c8a070742125c80b86cf245e3f1c2ba90a9271215dc85f83ad0cba43943f0465d8cba2ccc32e90bf075a426659289e915d24264565465d85960b2415c9295092e197297fc4a725f3135c2718692a1cb42048728b04a5ef025c69c86010c12104413a8034a5eb351c253522f8b124e226a3c4d71a8d197633286cb21ca1974917867521e148be37c86cb1126206c83a86a716624f0491752e589e239ea854c3bf21521c742bb92e38d763a9296cc4d7094d405e15c83a1092e15d480b5275883e0bfa80bcfc7202e49d4966c6cb259a4024597841f235b19a417f45758d9a1b847db92c50e320e342ba91aca59b2cac59490e58cca4392292d3a90a494aee278874ea553107c8b752a196564a5e3258a38a52b1024945c4df094d49ee37c866510c949d659690091665281e2c681a3140d36b66d6871ca4bf19d4833525986f2060292ac6f90bc6198c929d14f0bf5419e37c85e30cc6419a91cc64f0c8629da918c6d1271148be36390750bbe18028b8c5bb22e21ba2915c0970a6a14dc201928aa4534eec75c52218806155c29a521f8d8e1b2459651e58d8e251a8c8c6d726e545de4139394a2cf041c04243d5867a0f528b2c18d26c5458611580e2a2bf042c0f4515590362132881c4e30666440a89dc4ad226f1044885c4030c01099e13382590c05440e16b8033095943fe1068123035d43d62f490eaa1e3) (ReplayFast.packedGroup 6 0x19d418f8399150e0eb42cb912b0d3e143c77a837510ca20ec2dc813101ee13b410e91d886eb018c1ba894ea6f74dec56e53d58aae3f829bdc6f90d92277c6fcc893101213c420d8bb1893e12ea5c1d36b15fa277c1d18b8327aa2e2c20c8df926f62ec29eacb830d96277c37c93d515ea277c58c84f11bc14f56a568af49707277c1d194d729b64f549bd86cb17062aaa9ead4d729ba13c437c86cb1126378440d93d51fc1537637c841f1d86141c57754db93be535c1d18ae326f7068c2c6937a9c671b2424f86fb111a3e5471986a6a9b3107c8cc543f8a1650faa6bc41f1bf1277e33289dea9ab531490e54d38816117292ac6c924a91a9e8c7885b0d4d534637c86cb229e34b29bdcfe126f604ca9f6c3370e954e4e300805904ed4dae2af8fe095fb0e8c57e858d27b64e4a73bc6f91ced459636b936a95fb526ca41866f27da0e8c57e8b25162e45945804afda7263f84a4d93ed15fa2c1c58e8df90832405e2af8af895fb4e4c7f093ed202e2bfc24f8afca917037c2814afd8abe2bb4a458afca02f3f84a4d94830d96405c449881b27ab157c57894af1615405ea4185090d96526c33783a31bf2223420a918f27aa405a8b2c49f0d9637e44468415231e459480b54cf88864402a66c6750b2e2a1aa65c0e10666256aa64c4e123f9531e20c84f1233e0a12a62c829102e0a12a46c55f05fd1a9e24f911f0ad61a9c2cb86590cea2a1a5c1d48d17061f7c41d84f10b72165c7db83ad28a229b2a61c4191d8553063018601236301648d8842ea86f00bc019851aa707398c0d19382a6f705f49bd53eb960e2afc37c9210a7274fac9c94e63877e50da6f0c8651076068c2c683a30e9e16e410d859703d237847318582a7d716349f554bd89c2129aa57c41922dd4e4e9f6908129364e4c58f947ba90652ba9c9d3ed27262c2459390810a122ccca3d912aa7274fb484094bd29064fb4a6093930746526c24f866f298620a44158827102e218441d8285082a52042ef86b70cb219d4349871909d6165c2dc54c38cde4d8c0c69017082a37e29c9d49b093e224c4169392a983526ca4194bfa4222b2aa5ed49b2906464458654bb8d0a13dc34954b5866e47829ffc25927fd52ce33794a0a9631aec38d54afa4222b0aa56c509093e52ae20c84f10a3e12eca54c807103152963378608a93f45cc376549b8cca19b454954978a1215a2a4ac01d006610baa46c81510ca1bec35286f9291a147aa49c6850b65523620c8b8296871b6436a8b42a8a30d0c1e751998a0e3b0a2ded455072909a60128269059a038a0f5d4830b26050c2ab81eb10ca20ec2de821b03da4cc49e8945083d7164c0a19199266207aa9c1c6e1077e504c8c984e90b6603449c1548b89e245daa44d1fd290f13842718a86a9071bec37c8b1ca8f7166458a546f963a51ae2cc8b12a8cf2c5c88f8b24a8cb0e5c1cc809528a9517e0498095073151762749142a8ab0d841b18034a8a308dc0f680fb03054c4e1909312a86f0e641cb80950d7650da971d2e32825513e1df83eca897050c2c983a303d640248cc801d23f550fe2cc912aa70708449c15437877e46141cc942386661c6aa10c6d70db22d22a0fc0e10b65506e1ca917d0d85504e1df871ca82322348c7911ea813100c25353fb8d9e0d842f686c29b5f164c6d751778b3245dc88953f58cca19b455b53ed8b264fae1d193b6a7c308f41f753db8cde4b129ecc6b90a4e462a9eac18d223d405e30090170c114f0631b863309ce455a9c1c0dd042e4612996c25d04ed36be2ab8dae9bf31bec6fc52f9882218024bec03506c225f297bc403095542662a388211051197e02780a6838302740e0865f038247f426b84e326be4262915d32d1595426632e81c109564e6c4ef8b25092e2cac3648b1d0df622348c79113162536be0a1853c838302742c581c10a2248ac2c042ff86ee44fa0e0c09d0da2162c97b809d0b1614442c081a90da236bc04e858b0a2216040c68d730cba2ccc57489e9164a426459586691f8e2cbc7bd82ff10fa10543bd853b025e0702547c6712711197654791fd0cba1c2497c52218a16159a32eca8f013a1974255840f24412a3e04e85110b16197494a9221094e135c2719257151e37762ab8ddc951f154c9d3913f02e6124a34ec3290d29197604e8a8f0cba197e2c784a92705197634e8a8f013a125c8fe84ab01be3f1c98c86bb163e2c9c5988b150cca17942cc850b222620ac430865f0572197490f912a8cbb00c4368866f0cba45749c48593035d4ece07f86969b63164c6d8500987360e5c19882d090ef0ae483a46eb8d8e1baa34ec4970cca1b1c37c887710c2402433a86590d3a3ada918d20f0dd92a3e04e85110b1616040d48a8f0da236be6d78fd69bbb162c2888535274e100c02b84309bb713ec6ee4daf877e376a547c09d0b1636bc54750998cde426433793b29b5f19bc84c866f24612a3e04e8d73278214442c58581151e1be490f8f89152a27ac575818d24562c9c0508daea6e709b451950098d8e1c6436993729be3138c38f4a8fa78202746b9916b151e27942f186c70df2125c6f84a8fa7820274288858b0b020dec8b586c7031a1be424b922b10e2224c43f88490efe20249ed93d926da0704547812f20ce402429d8e97063e10542608f7b1d7219f49fa93d4a7b34f64541522ba7c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1624a8c55398bde455aa9bc6e10e320ce47db46898dca1a2438d55358cde54ce7ca88d4aa632054a57552f80ae10ba7e0c1b9095e3f02a96c10b24112a2638d833315120e6409481aeaa571984924552984925472a93c5511a4d08fe11f86e8a4271a1490955258d0e1c7aa91c5ab263154861f5951f865a5012a8ec3c30782038aa8dc24907dd54662d385d8a89f0e7ca275517843e16eaa62c093012e16126b8cd711bbe53146ff55158d061a62a89c6b90d7604b2a88c0fb23f5543e2f584250c011d260758748a847508c304550d8ede1ce2a85c1e327a20602a84c62b0d854d061d382412681541e2f682730c05099e13382d6aa0b08240f15503a7fa0b5c06680e10666140c34c55018bda4192a7fc46b1111403e8078dff0546417aa7ec30d061e0d3c16b54fb828608ec2a885d703c615ec29b54f987464a02a7bc21103c553963368864a0d7024c04a839aa0cb19bc3014feba9d61a5a45dd06511763f627f1c09729c93a2610b83969d033a048358e8905be3faa740cfe305b60b8c7404fe39cca0b747f154f5818e034c1ac532383424c8aa79c32705a553c69cd84a6a9d70384a7554ef857e0dfaa45c0cb291553b602c8600a3a303748e854eb819e0d62a74d39b0959539e12c82d4a7271afc12d9392a6b3083c8d75095805e4d62829cba7093e2eba6f9d0531be60a9c84a54e5880600d2a71c11302a953861a9830ea9bf0cc416b546fa8de2a52a6bc2770cde535a209c6c10d7e104aa6ec3a3250207aaa6dc3350531535e2f686009f17110c7c54fc59f8a37fc84d8f5110de417a6a6c5411a9953162318de8972f163428c81a1172e4da6a5e8584972f16349a88581094e06848a84aa395464da45cb54ad833a1602a4bc1e103ba062a7a7c03b00ed36ce7a78180907b36cc6be883d1f9551ee16c82d2824f049c361546f95b60afc599546788ce11cc6e3544b8aa21772a08c053249d36cea088db2a87f136c2815429a8521a6a841d0831bae0a9c81f5433866e0a62a14c50309ba1a52161c32305853cf60318f3ca84710bc2f58602a8431994a565411855a0a846c853eb9b9e41fc1539038a74b066409d822b03c54e0e3218a2a9b67407c41e8db2a6fb0d942035161823e04843614237846e4582972d2e5203e0aac6d9537ba17a3a5425890c0a6a316342bf496191ca19144d3495f935a23944af8961134d2eee53a828717754c8e28c8580a5cb0aa41598d9095730a1c55c52818b221c3a917c0a5061548462b08182a3b3145c253519b89ca124a32ed4c90cb946463258a2aa2d708ec2ee4413882651527fdcfd91ff6195c7fa516589f214049fc51238bc6196288fc4fb0925419e833870ea1d7156c5b35067877e0fbc346871aa03b11cc5e447b98f720baa719c6e3264535ce1d183c703360e5a5cac3c50d0e1c6a58bc5ab0e3d2bf62ae8fe0956316449c38718954714245ca4a89878a508c1ca450fa03a447a0f5cafd03d6143c59546a78d8e4642287c50f0d8e1be40f58afd158e45ac908450f95fa43ac0f5caa30d4e2ac4549866b03d62ccc56589b30d821b24287948324211a9e4d98b170d4e0e8c6b98a89151535ce58b86a723b2419a58bcab113661b04287c1a3272e16bc2c6850e8d4f26cc2c98ab10d8207ac7198b1f1ae6068c3534ab78df25042558cab1164a2ac436486f90cc626cc55b8b0d162e142ca25818d224e519a3c6c8110f192ac68918ab10d924594549866b0df652fa8b2d12323b22ac2544c59315122a042cc911922ca22140c6883f2335476636491d9287e2b028ecc6630df61b24908512393662ac455b906715152ac65588e3383d61b24599943f16292ac60f58ab103462c7a558c9b303d62ac458f4ab783462ac61d183970da214446b987151c652a9e3358663156d26ce89189b315fa476455886f90d8e2a9c4ef9190a3b3448c57e89b316561b1c37c866724222b1a891c9b315fa43ae0f58b2ca0cf19ac364947a9f2b19fc7e3869525d61a4a696c63d0c9629ca551caa328422c94546866314664dcc3258d2c954707ac59349b395fa277c5518f9520ce2b2c58991190a0e26ca833c6f90d924844a6c8ac09f2b2a8c0f58b151666141c37c922e954707ac5848f950cd6198c5514f958d924faa696c6e9224650ca419d1551a591076940884483d710740f58afd164110760f5841d1649167e06288330b3d3bd61ac8694883b4f5420e4e779f6e36bc2d9441d83d62c043648663151a1b848d08e7729ba206c20e916f16191fee3fd884c9d2f178c32d4e33a85240226fcc6f926a11ee63dc884e9bc30ccc8c94ddd850e186a6d7d19309d23eda5c1c4e10b652c3e88584ac95ff407432c430980da0c220f5c3a3270607aa4a7c4f124090dd6a62949683d72bf40f58b2b03d62e0c9b58afd15ea2c0c2c9894f06ea2c624a7c4f1093e45dc5874375834614446ee858483d72e0c9b58afd13be0e8c1ba8af903d62bf458e8b07034616342888d730b0a16bc24b9295094e4b94208867f21d507ae3648563160e13c46d7946f03d51a9e2d7850f8b0a050c74b437597064dac57e89df06ea143c27886f90d9237849ea8afe8a1f4dac5c193d515d90dd637c86c913be37e41ba44ed8b2e4df47db4375a6f61be436489df074606dc1bd888d231e1f0c42d93a5093e38cc3538f9520ce444c1ad818d0572) (ReplayFast.packedGroup 6 0x3a226c4d57f1b823622abfd57f054e0a8c7f6557f9faa0ab48144d4180be01840328d40844f16dc113557d80be03c418980c4aa931c2438581e8868f55241568346aaf71b442c5870eaaf32a1c9759192a2eb1b5c2cc9174aaef06fc02080e90cda028aabac5510a7955ae2c48591035d5446384870d061551260239510883b14242f1841f0c72127c20e5189a2de141c8c44f5b8a16512271ed56b1eb638f2ab9c11d02421602ab8c5930a7555be04a83332a5955b6383870503cd55ae0df8e3c9c6f06fc0dc8e36a13f427c309902aaad30c841494e0189a63802ab3c0e700f1559619982d690bb1b74143885ca22b136422d4735a22a0ebc39a5563aac63fe483f82a12071558eab182af054a407aab1cfe705523f2a883d51d0e3943e620d8638a0af175408585d6a0931b2c4324f5f9ebe415487b8617220d3d7e7af90490c1e415a7afc6130c2243e2720ce41037a06e47294e419c8206fc7af4ebd9d7a386a727ce4f1c1d3b3e968801f01093b1e76281bb1dad3af676c81bb1d8d393e75e81bb1d9d38f672781b91c793d6e0de8f5aaac309b45964a81958e09b4540555f80964cb2174c2e901c555761538e78aa9300f4aa4555b856601f2aacc03d00ed555e01c80a2aaab04640aa55538232064aaa8c3a703d1553ea1582cea93b1384a4e4f019e1211a4780554d89c2514aaa5c1f313590d1e91d8346a3a70c5c8e94f1783ea3c5aaa4c2ad00e9551e15586130e4555161908840aa8711e422a547787fe132c2255475807201daa25c2152649506626b9408a7bb163ca25538180364e021c0c35d07014ea6046808b1c714e060188430a6fb00cc018937ca37f023418982db237d4dc6189834ca58340bc1b5909ea4fb012c13e8277247b19cc300521d84be0cbc8f0520389be102422e51ef821a120404251e9a6c2112c8d6c00d002647028cecd530b0a16043029141880652f20f2c67103c944662c485a70b0143a619b829ca0bb03c4a3b80788b7716642dd5059866e509280dc87b131d3eb633f86309e67163c27d8da89aa71af42c08585082252f26a5c39f07320fbc102952c979b0e9491e49d980b23f8a276c86502621f7c27649bb8aca3dba4d3c6170c2242d24d0c3151aa526561028093021647a24bbc20503591d4602f875092d3098c14d48cb812a024418288ca927300ec08a81b901de24ce0c9950d00ed24a60838067042e49f248cc095065e038a489c4cb07fe1122486c47925ad241e08a81f1032523c60918eda91bf0f6c38748ab84024b0244fc48b020e221e2e3943e9073162c4ec47e78b1a4b123e4c67122b1186e078807881b303bc440803b1a95017602e80d91072251a06dc6bb0d72068c9cb83a326e1036602e80d90dc2265206cc6e100ba036c37289bb0d720de44b483030b3226842cb80d901ae01b403580690f923cd4817836b0c360f249cb897722823eb23e4c06b00d215044788f288c3f431485886132069017606d891300ba165c18186b9120e446443e8885110e1dec3e48815107e1f9c49185991252187c1d683af121a4e5c455821f0b7e1aa40c6936d134e162c48e86ab896e45ba354c6bb0d72160438683968c3f187c9cb858d121a16041ae901a8c3f4674455461b80da01a47998541213d1436089850d0a9118560d183a3072d179e269824f23dd11162c9938086e3063c90e436f951e07aa1b6c59302864ea20a7c6690d4d036e49180db20b2165c36986ed110621ec42a87c306de46b448386e512721b4c1b8836d0d520eb438f8675029e186a1b7c6d30dca24e448385970a8243a4376887b0f86220c42a8445075a0efc486835d06dd111638f86750c3e053e32288cc81b7416402ec9230da601b403591ad00ba4134834898f0aaa21ec48e881d0a0e151a02ed059235a241c372893912461b1c369806b00ce1bb443d87c3103a036c2a4805d179a367c38887151b46364c30a83670e55036e355853f06e1017636990590606248c3728939120e237c48c86ed10f62074222889f00ba15240a780db123a179c37c894081b741643728939235a036c06b806b0aaa41742d993bf082a109c49945e78d8e21f443d8885102a20fc8b785bb007e03bc03b87370e420d7c2f3872aa35b241c372893921d30a1c46650598dc2251a4d6c0ef0446480c03b49a988ca43a24d3d4190afd26962aa90349337164c8bd497b884e5202499d1ad12652586036806b12bf40bc47fc541206d23969ee80788607239418189ad017e25ec8d083030dc226b245fc54110e921761ae83af06dd0c0ea3689a70daa258482c946d134e032400b802510ba257c45f867106a60e94aa0867513521794332865b0cb20ae424f83070616266c9a283030b1a02a245fc95f108e51b44b089a701b603240358027002e23fc6b289a50d9e19bc8fd94751cf2028445f83a70e1e16344cd84ad20aa127c4d4495fa8da1b9c035837912bd550633883530d293b062138ec0aa7f18b4a1942f180820bc279bc3191e6d448e33191229d2f198c74b4f758cc63dd2777c0e91ddd4c8e2c69322aa0f19cca8353bf8b164efa055c7bf01550a36031828c8b3b01842ce48e3811e238a396c0610e59529e03094a6a3df185c8f78288a10f07cca714f4588de00fc03b48759e8a11a48a988750022000c843553d80961f72785c6c91e1554ee3658524aa33)) (q (ReplayFast.packedGroup 6 0x11e430041d98d8e44ba0ebc65503ae515c4968093012e006401481490b1a161435e809103d20ea4aa895490042034c06391ff0a4a076433f8ef48a4b006401481490122024c2c681e9074625bc09784150d8e149449041d98c0226ba0ebc65504361d3c11d81d90472050c0eb88f7276e26cc8ff8afe91ef19c45f18f9b28611d3ea2c86558caa24b4010821b20e6242c4cf874f12620344063824b23fe1b1c04b80931242251449386f90a0e30e47618597083e161c49b86b913191d3e485899f23fe086c01088f7074625bc47d84eb0e9d30e636381308e9f1b1c3a7893091f7242c47b870b11f6267c069918d0d35267e06880c71aa2092c1d488f6931b086c673898d0e3a165c4b78130931b1b3c048809507c20054339951122b123de048809327c922f635e86b91f5922be3328eb68cab22bc4cf80210122024c0f188bd1872393432a86f90d4e2632457c0910126078c01086c7115e25147268c390caa1be48398921121624c4493850711ee245c7b084af1d8523de6a888f7057e2444673c3bf120126e60108ce7126d240604b809501260e641ce870d0d821612461c0910126078c46189b91da22402673c64b11a130e604b80910126395c61c8f63037e39125b3c54d16cd30e604b80910126395c7644be3812202549764aff92de00843638917126e492431e83ad11aa24f24d7cc390041262e13b94b280432f8c6a789af01aa034404b802120e6268c37d89bf0cca127c4cc85b30b32444c6739126804300844c580d5005a3f1c22e498b80420354016898b08b926d624f866515fe159a4c5c021131619fc486c9870cde2434349498b9a9e26fc37c898b136a198ca6c89989a9f008406a802d1a9e11726d5c02d22ad366615582b31dc1353e06a802d0042455c37191a097c7008406a802d1296455c719845c92db0354016867f0d2613ec8ab4953a3c218ca46ec6bb0d7e18c204fc46b1e85008604f80211295127624e8eba915339247aa81bd1d990ba6141869a804304cc010895305d222a404880930dc23f848d0817d11ba11ac6bd42e985d2254e0bb8fe085d3024404981e302fa3f82010c1331b560aac7f0895301a603441e4802101aa031c1748091012605dc0be81e3115e390c728944106fa24424a9cfe10dc20aac099802101a2035406380d305d236ac0488095012646840bb817d03c6254c8ae8d4f1bca36624a9c0d3018e0064015835904ee392a45ac95312da2f8c45a4e4b85560acc1588fc89aaf024400c809500560c146ab827c9c87024404a80931ed639a40dd81bd1f3205bc76f4def896240ca6f2d4411c9e06e447ec1bd1c95027e04f88fd1bca252c37080910126462c37a91a102ee05f40f18d1b1b3137960638019010a4dac4a54dabab6e36026bdce431d79355e04880950ce6355a474c8e91af6340c16d8d089af70b7416f8d7a9b4719bc34a4d999152230c32388b491fb031c01080d101aa034c17485e90dca18da04fc8fd013d36363388d5787420c2a4d8c0d301a2355a47ec9b1136a571c47e4d57802a0f2247ec8fd1379353e35d8d569363031c00c936b0109260670685f71c3123b606980c7272920c67f0817f026503ae8c38d76813f23f404f80d300560a6404b809501d620c46cc8dab1b46183c4dc40eb81d620c630989b1137a3f84309855f1302193447640eb80520344069802b053203ac0ad8d3681d7034c0158299012e366426580911a0a024c6a780951b1a019406a80d1010e04640fc88311b3e1c5c6c9831d06fa36746f285b30ac6065c3b380c501d603b46c7868f1b3537962e385c91b36357c07681bb1e9920c60498d4f03f2025c6cc83ff099600b400c85410aca168c41891f50892117c23184311b2936ae6c686571b4536960dd82249b0325346bcc095012635561cf83989a0f223c9388f0c91fb19fc069802b21e123a66838d7905c6369204fc8e9013e19fc04a8dab012e37946f78657137d027e37186f50dc6182c06980950056024c8f086370d7e355447e809e9aab034c01591e11b2e00646c080951b560a946aa91f10f29355604a8dab04a6024c6aa80911a1e034c06882df291e0b041bd94b691d35714ae488e90c8218fc9b588dc91d3034c00c802b2b8623a2ae4c9b52b8f190447955c591da034c00c802b2b870a646cb82a51b0309f46c055c1806600c41b255bf8ce24b12adec3a7276d423e339842b211d56ee18680ff015156d65ed95b519e556e62348c64ab6f0efc4a655b588d2337aad9c2572a7d56c62be9142ab5f48ec1a655ad86f232f2ad5ca33164209b454655a98d9e012c13e825904f21c1c381889d253a0c2aad3d28704f956969bc81eaa4e749cc48955a3a4e601ea3e9c7050d661f4c9e892030b09568623c8cd49eb317847ac559f81e63d12acec6cd15f537e63318df8ab371b6411f55998a025642926c6cf0da24932acbc7050e064e72acace890d254e7627d92a7273a2d9aac9c4ff0d35564612285dcab1f1c1435980d52b1b53142d94ddd8dba3772ac5c66f24ae55e434a5589a1d2358c34a5587a0723ce41b590a0aa43082c10292e29b5f0efc6d78fb723260e7ca90541b87263a7ca0d5521aa42513aac2c0a5061d560e37e912eab031b441d4840c881f103c2bc84ac8c7755fc31d52c7803a4b1aabfc3350e95547e33986029d1313a4a8f4dc18422) (q (ReplayFast.packedGroup 6 0x35725bec7370e821fac408889b18da31ac6dd8cf118ca496c637860b0c260a6462c4a7794b60d3c1a9803f14ee2df417d8c6908de01dc3a08ec91dbf12bc6334ec985f631a40918811113631b427091fd0ac615f47648c3a9da3184c62c4ec983e21b4403b89390e6e302c3b6804f029206dc0c98c6b0232057c6114b7d86a60d3c52d8a77007e2df45fc8be708de0bb46cc80770e82204444d8bff190352f42578bf696fb048c16c8b7d08de119466c929517d312cc6714b7d96fa12dc6344b7d8da222240db81bf1a6612dc60c4a779892314c90a84b717c9296e75e89530d1e1ac43578a5b0c6618c453b847f236e31aa53bc4d90d9e455c8a68033003e09f46318c6714ee0bbc2598be694ef31c436786d118b64a5463386571716107c5be4a5b92a61a3c02f86cf0d9a0d3c52d806b285a0a6414f8c6f18e200cc1268c5b14ee4c7c632860f17d129de3478c71063e023416c84f725b230f463381ef0cae133c9034a5b9d7a254c347834f06a6296c90a82ed1b32320453b8025002e4d12640d31f1bca31ce36786cd19022fa65c78a530c962e2253bc68f12a63af452d82ed06a60d3c90a8d9909ee129c61e81ef14ee335460084b319d529de53b8cd7180a12cc6764a7794ee28dc1558c7f17d212cc6414a7780be18445f48c73190651d418f949894b71b3c3688c6f18e231646318611055629dc20f8a5a9d7b254c34786cf0d621abc368834f085a11e43188cf10532430c6aecc6f18e2319462c832305563802678c6cf0da200749434c8d86460aac3a64c3d8d9e1c1c1aa867124d249ac048943a82471b341a983790246323400d8355187a03bc0738c4d25562fba61ec123023632343678d6118be30f4011802924d23af4260806f0062006c36686d103123b2465b8cf1086632ac768846f1ab93af60b88cb8987b037c091811b023a30fc3678d6118be323401787050d660d3c0ac82171976160461e8cab1d7a093c14b8c78987b1b3c3688c3c9d7b32340118029069e00bc091811b0d9e358462f811d187e056477e8c4d01de30ac045803d00be044476887370ec21c8423b83f9195e458c6594c3183f2454c3b3878902aa4c540c94159985632a48f08c790546093c78f4123991a01bc35a86cd0d660d4c0918159025a081492c41239d7a32343678d61005e0d3c618816502d6048c8f08c4d2ada30fc62f8c0f18f206e415189c2986304443678d61191a3af4011802924d23b24766803100361b443388c3118d2302c611803b1dbe117c770807718ca1cdc3b0847718da138421a8c67095e318a76fc4c10d9e1b34368843318c611bc6ae8f449863323475e8023005249a47648ecd09821b34368803d186233c44a980771abb1d0440892430ac133c6646806f0062006c36786d10ce23b8421a8490986332340888ebd004600a49348ec91d9a0d543388c311dbe1cdc3b08ee119b211dc6ae8cf09dc3139c3494edf991a3b464a995589d9b03cc0778c5302fa32da764c6cd0da213dc27c85609d7b0d4c735c6cd1ef132361aa801b1cd602141a986b10d5e1b346468ce10c6e120c7bc4ce1805e0a5a646c3531bca33841a7802f05320d4c1aa8e6b191a19c475e86cd06f232bc3098c789d7b1a4c0188eba99c30d3c338835306aa39ac64686930062338475dc4e708b9338673586cf1ac23aec670817f18bd3aee1a7835306aa39ac646867119c2006c04286cf091205fc0b481751aba32ac65d8c2b195e17dc2a08baa99c30d3c1a98355003639ac64680850d9e1b4461e848c94cb2eb43258a64991b006c04286cf005e1ac435786d10d1e1204946848b0c620a6466886cf1ac231ac35886af0c6237942fb8ebb19033204308861319c13206646860f19013aee3678a77054a321a735c3531ca1395e23f8bd69ca31b341bc8bd09c9b05dc5e84d5d804600a435a86b322920854108812c99df092c2ad959692a70d4c6ae8cef12a61b341bc8de5195e32ac65b846b22662f424a9ccef08be1ac435786cd069e0d4c726868f06f232ac9269135003a254a726ccef1aba117c36786d1085a333a725c68f0d5e1c6a724c42d19a933be1a98cef08e23792721c471197938ce26a91cc99df0d4c6f286cd06a6118c1bc8caf19de2f426f2c6cd2b593666019801f1e9133be22f8d5d06aa3b3c677817f196d35766ae846d08de362667b8bdb02fe32f26afc0532499357622f86cf0da210b466a847317a633440bf8caa9a9f1b3c368842c9a3f2fcc665929509623332684c31f27d10046008844899cf30e47fc90390546373a61ccc3905560a946be4c399f960ac46c84affa2ba083c1ca4ab78466176a4dcc5d123e526ce11985d6935f26bc4d98d09055234124d9c2ab056639aa4d7ce8b2aba345a4cfd2e527d5263679f8fcf1ae9262e9c9827892ff05fc075496f820250fa4b6c937127b3e3c1558d5c926f0ac41528d5e924325fc4908d31054e3ba2493c129035924866cc82a91a3d03ae6c489211c9603aa490cd89055e0ac41528d8e921b11a42308de291f7041447bc04d010923be23690fa911b15c4aa6474f803200ac4c5402193721494010893c83af199455b40218042191447781d7093e19942f2802b01a6182c14c86fb0d8e035404b802d111a216c32c867508ba3d7a32ac66f0bd219fc372896d0c6114962f4867f1f8e1b94486863083d3) (ReplayFast.packedGroup 6 0x5fc10d8705010a43ac24184890d26317c0c88cbd03aa32dc2db8cba83ab1b3c6158caf195632ec2a08ba88323451c10b958e82b3139ca9f862d00661172091c4b71955027646686d10246027413781d505de064435a834f06a60b646488251181e05640db81cb0456457461f8115079232a4160877325dd056613781590a87059465c41598da2048c04e826f03aa0bbc6488091032201bc1aa834f06a6061c2a185d304963e941048c3f02b200740544543981e30ac037818704a2023402f82d9196e3b342a1824b1f4a07bc1058209187e32ec65484c7063a1e9c160454380be172465d84c70b361cdc2a1459b99760804089808d0ec22104a718477063a0c6c18f8961195e32a465f84e71df907560ea8ec884df064413782b11979150e36786d12ab23d1422f842d195509be62680ef032202741778c9104a200f416c80750e721e3c137409d86a602742a18bee813b166c4a9812305b2222425b84b1013a23361a98542813b06dc38286d10d6632ac65984030139166e4a986710e0e0644135830d012a048c35786d106aa0d4c16c859b119a24cc0a48017003e015c52d8889136e50345f292eb26552f9662981bb188926de38286d10d66392c04e89b694b71b3c5f98c01056217dc51a4933836e22245f7817717f523360b8816f02ba24cc46681b711122fea466c6d10292005c02b88cc926748746158bef195231e4073836b26252336382820927ce092c27c8bf90baa13844db459b92a619c4383819104d60c3402f81230d5e0d4c16c859b18322f7c34780e7111251d460f81b70e6e23346048eb10e3123360db80890376301ca068c1103ea0c94420935d09aa305c76d8c1a8b37254c3388707032209ac18680950d9a0d541a982d906f22fbc65e8889056206dc0df81bd119a2df46268c3f040a33ba2a1c6cd06f10fe68ee8737247d06460c883f909d6150c2378d1e8a870fe40c8893305da36642a186cf0da23b84079805f17e612bc7a28bf70e6e1d0440887770fd62fac0468c0519024a54264831f17fe2fd4279884107ee166c224477789c6129a2a1c3f9032224cc1768d9902461c1436886b305b23bd425884b714b633321fcc19112660bb46cc86cf0da23b843678933286206443bb834f12a60fe45f28bf90d1e301426a84d317fe150c9a54be592a60fe41a981230eee24cc0c882ed1b320b6444481b717ca26dc3478eb117d233b426a8ce897d3133c2598cd6936f2fa466743f9832224cc1768d990eee0fe45fc89b725b22fda4dbc68f180a0bb43588c0117d61b3ca1886af069e195c61d887917ea18c4307942d136e31cc27b8c3c98771abc104871a87f3039c0c8893305da3664367943100be0d3c61d8bf917d62fcc347808d007e300460292d9063e2fdc1fc80770e6e1fac42093d303de21e45fa4c3b832224cc1768d990eee048c1aa835305b22f9461d84b3199e324c3478cd7007201dc39b87fd1a1130ee01c808900be338c64a868f19d633b418f807711121cdc0db884103de092c27d8b7c97cb1c1436886b314b702740db8888813b129ca5e84ab01be02740d68580926706443bb805f0e0e0d541a783530ce20b641868be7012a0224073803912a601dc4448737036e24cc634868f1d7a3ac46388c6318da12cc26a8c6709ae4a24611820110820c941918c6118b2082403593e6926706445f3803912a6039c1a980770e82204416c8889036e1ddc36786d106aa12c425b8c6718c6100c499843518ca015c2628c0b09e606f42da8fa5187524ce6a7847b18d5064617d8be51266064422f846f1abe318a0c8c93317ca296c17d82ef18b602343bb8355069e19c462481b70396075461d8c0b0076045403684eb0122017c34984e71d1201dc9ad92891dfa31b439b81ef1846318426387610eda21040c883b502a531264998be505f631240298c63252a3b7a624c355015124ce5f284eb14b60bec3bb806f06aa31942348c4918de24cc2488b7c9d93013c0a44b7d8d9e56748c88af4926711a417d80910d9e1b440298b7d18ce10d49aa8027036e072c0ea8e891876302c6368115007615940fe893298932f94275935e96fb014c36786d116f92f9652d82fb05de316c3bb834f18d21a3c75e895318e20c7c6248c6509a62f92624c2fb05de316c04887050d6a1c1c3598c4894b70bec1778c5b01221ddc38286b50e0e1acc1aa834f016a02dc0798c690d1e254c6388a5b17ca312603684d910f24a549a58efd040a2bfc633857f18da31849228c3a97cb318c3478c7118de31941fb93d30c1e29de93087f294b7024436786d100a602a4216843509ee009c11b4777869e0d4c3bb80ef01ce312490a8be48eef296c53b877708be347c17d8c6318d2357cadc4d1f88be353c66784691a3d1dde53b8a5b0d9e1b441a783530eee31a4667921505da01646cc84348eef29dc09186d105b21ddc7648f3f189e2fcc44481b7037e34cc6094f3f85da366477ac6cf0da23b8602c84349d931b446248c6317ce22240db81bf1816357602b81488eef29dc36786d105f6318c029877716fb100c21a477794ee0bec631805305de316c0468c4900be048c36786d1069e319c2618b7d00ee000c01d8c0b029207340db8c3b1e9a33c421a81f118c210046ae87770eae064c18f856518e21c5c6364d5d98ca1fd4408925b1136182c63682990e2e)))) (q (q (ReplayFast.packedGroup 6 0x3aea71ec31f1c4e0c4c70981271c7931c6638860b21d13c96109815a98e302d47928e13236e31c47064f2586263be690e8e109deb054c71081f302fa382a22bc45f08e2115c2008e189ddb008430986111c364a947134ee18c160cbc70883291c260cdc713806106224984a134edf879a08a2766c32f1c2202341948e13066e389c030831101f213243aa4e4b8fb619f214ac1ff00c20dac00487ef24021e640078294801300240059472991b0cd45fc8e0e92c30a548e7943c8587133c1614127811a18b470d80651c4a039406780cb019a031c0938cfb020e040c6748e1f1c16384c262831305b60abc64691bc824f18b470d8e2501ca00f423582b100f21cdc39f81270f82384c1b9c31305b60d22093c10d1c3e049c26284c91c3618b471341278212382c0868e1f01ca032c01e860b011a2f7c7258e1b06e6258418e831f1c2e389c312862b024e381c75ec5411cd71c5c7114e518b6a08a2093c15b024a049a4b0c05f239a21044b08e069c97043470f80cf007a38942398c3d0c1609ac39f88591c4a0ac4239865113024d5c7104e3d821a387c72580e5020a33ec0868e1f0212382c71e8e0f019a39ac70d8e51053139ae0848e0b020a33ec0f9808d00be043470f80e508d221d42a095591c461cdc39d8841197e0c7c7178e169ca300cc067845c9c97130c2628e1d2406386a71ec08d03e60c6c15191cd1dca131c2648e171c4638be38b8e269c570c4c16d834724ba486a1a5c54118d9058610081f71c0e382c0b0834b19f53796263924a9b33117c0728e1f020e33ec6a7d55b1c49347e1c88fcc99df4c0c70a4ceda3723832675c7f10fe6454c8e18155001e0a42674c067020a038a671c1f5062e210265fc08d063a1fba65bc0b70182131426184c70992386c70e8e231c4e025c9018e890d06384a659c3150636384c9378e10992b0aac7124c93a39201f2648c40727ad32360f989339266381a639c6131c490d2e60f80651c2603e4156803d00f21cdc1a58e0f062a2fbc71384e909c6388c70e941712a708040fe89531c0d0d2e60f8e1301f20ab401e80790e7e1f0439b87eb0696182c6398e2709d2138c7118e1d122615047038c8182ca3882639ce13055a03e418c829f06920b6c708434ba4b63874271834b1c4d31c6158803d26a531b60ad8e0698a7097c12b83051c2a05e462983dd1799314e12f8257060a00748f781050652231c0ac9329061931267088e0d1c260c1416d82af143931162418c3fa2ae033c0424805a28e2012494c4d11252388a61ec0f300f130ee07c84f2983f11a460ccba919f515de19984e3094e47f4019857705ae2a3c1684c1785b648ca608d33b0109303e8a68e1a9813477c70448a5871a229468e4c07811a41ea602ce1117ff4f3c7044013820e004c22f9282975305e470a40138646134c30b8bfb00262ea25fdc2a91c492fe65f78bf797ea33ea144c17f1c41004e30b84d323ea1e64225801305112fd67108bf382fe38525f7c0f906460a9c2348e0097d3506470c4be58afa47f25e3d14716fb008471249298996131470e8e1f012e24a25b1d4351c392bfe30882a914ee0234045800b1c22382477c8391066251ea53bc31500c6470413891bd049a094c70682d91c2222949e69179071a402242bc611057a32323cec20303f6388c2be8e08857b000400582bc8d07182c10584e500da18b47078e25062a0aa401086832696038c70f810319f611cc3a6879d1c391d3604784c30e991e76712810319f618b470782a90c16082c5ef87171c2e1e74703885706d63864ab491c9268526de03e8cfa90af1004a5e479d82b64c9409286228eb71e7470343f5936e38521a5ce25001b1314032846716c6215c79b82b305520abc67d8e151c1e38340bc91b91c16385c0fa834b27a60fd400683ff0eb638742db8afe86972d8c42b8f37055e38341598cfb1c2a05e470582a91c1e46e470b81f501f20c641a582d9098a01948fa87ef011a2df242bc85705660aa41578cfb1c2a383c70681792372382c1e68e1690af183c2338319098a215c53b844a90af0c6430784c510ae2ea6433867c90af0fdc70c8013000e0c6407c8b6306920b6430784670e761e6442b80790522194467d8e0f0bea01349428e0d05b62df64708e1096c7183c18c84c50f761ff433e4affa97a388a52dce1502d638824dbc1631c1625860f88953a7a23822499c1671c29240e30b83f709a6113a3a9c0e324261d4c98c48cd919a377c23490e6919b11842328df6813b1be404e47a786ba3bb23c7ce3d12051dce6348c63096e2f9a2cdc0ef044509be1d08afe845708ac16f82db1c5d08ae71582dd1e4907562c694ac8247142c4da409d8df61bf45b14043813a010c0918bc703aa05f45eb41d5813a2f44091c043024605e40bf8c548247010c626817b1971010e04e83531ca2010c0ba8e6a80870d4c04e8e510d9a0de416c8c0f00862fbc777874723ea048c347913312a6379465f8cab16fa1204657819187ee4f4a091c3530d9a0de460782d900862fbc04e8e51196e048c61581691cd5048e0df80410d9a0de436881f31ea616d473585610912048a021c3530d9a0de4607809d1ca2019c1aa867105de0bec44e80471922317c0468251008639ac0b4848b090612246158191196e32bc655806103e6044c65480f7098a0fdc18e91d68323) (q (ReplayFast.packedGroup 6 0x132470f84c100623894898915719f6117caad4775898200c40118029024e038c22e862d1c4e13246cc915685831dd43ec87ad0ee21e64129836b05820a3c1a192a297f300c422e427185663892009c2610c2e09c47068bf90026387a42bc8571c4931b603e845f22ad2fce0938bf31c49314e70e860b2405311660f8e0119f52f765ee8e249833065c2b184ac98130aac03e4bf7832e132c2b18be1895a38725eec12705520aac7098ce919f5290e0118029024e03940e380e309ba387a50cc6111c4918be8b18e1c8c4f189c31786c28e4f00c479b40bb81760c44312c02f23c10e162348bf6817b1894a8440bb8622008c014802f024e383c18a831b1c26384405d926905a102ee707831b1c220c4401782d70646389c2718e1d09ce386c1ff84e91c46008c18d8e11062a384c1908e17017a02ec0888031003600a41bd945507220e147048f0d0ee23474706824f0e4e00f45fb49818646389c09384dd196520160fb8de48eab184419182ab05221e7c3ed880487f3195c7084025805e049c63684c9038e182c0198061004a0fe4707825f1c22023418f920d106a19e432b928b1c390fe601281c7049a00ac09383230eaa02340478e111c3a0c9c12c84df1c1a33a467d82a307f20a423aac32300c213240e38754804b00ac012820103e607fc7118e0b1c2e139477e49618646150430b89609267132426984cf1c3e386c70e809710f1225603b84731c490c9626483250fdd186e153861a8e030cb490440078f3e47743fa87370896001c03d414d811a0b6c8de414ba38634fa093cbf7024e052c70f814d1c36037c2378a431c41103e241914c824f052c70f8127029a386c2618980824f3884093872e840b120c7104127840a382c0a58e1f038e049c7078e250556103c711807d07ab1d04408889a840b052c70f81c7024e383c0f78207040a08241ea8e06838f03cc07b81c68c574d3c70e414d8296387c0938e0f00c607bc0a68e070426083410a82071c2e38247118e0b0642022c07b862b19f611a46f2462b829a24ca0aac46125cd05360a58e1f098a049c70781ef029a382c07b81550a82388c10b821107ab385c70493e306420dac31541558296387c0a68e0b098a03dc43a8bf6829b052c70f84c5024e383c5d482050416082467d8e091c46385c07985411129052e5fb8e25024e383c155815501de382c10382050412381c7048e1706d6052c78f876922a600148e1873d029a182cab441558e02049c70782ab03de0f5470d861308d647a41908e1702aa472c03e43d587aa387404781271c1e0aac2078e230e0207bc06f8c451c4e388450c923514874d5c70c4a19824e383c03181ef0e6e2864a0b43d5824e383c155870103de453422f84791c3200fc42b8e2707aa286618a872887ab049c707806303de46ec0458e09041a083c1ea485785560c8c42b4965a8560b5a380c1271c1e0aac06f80b7081e388c26884cd1c36387420484a6882f1cdc03e440f824e383c0f78215042e381c7728e1687ab1d6c70b42e18e121a6a130c0f501e2071e60c8e0a82ab07bc109820f042e381c9f184171c45053603a807b01e611c42358e1f1c3244d470d414b840e08146048e06824f2fdc0a58127040e382c077805f042a388c1098e1712ca07bc06e80750e7e1cec3e091e1243a095c7088e0d1a8632fc70984d5098e389c3478e1e8297037401e840e824f2fd4703812701ba478470582091c2e0814704896501be037406b80d117ba2f84130825704be3834708839d06fa08dc11889c71486071c3c0877f0e021f941708a1907aa0c12093ccfb12ca03bc0a68e2718a6095c706803d00ea1cdc3b0814b03de083c09393e302a905360a6896597ea38947198cfa8c0b134c26484cf1c36387c70e828988fe45320a6c675019603748f0921d053a095c7088e0d011a0c7c1448605029a33ea144ce150512052a315c08b0e59052e7128cfb01ba052c158840f9ada38320a5c9650296389c67d80ef1c2e07bc06f80dd00be2f7c8db8e0d007a43a48f0921d00ea182c315862d1c221cec1318e1b197e4d4c2688e1d081e388a4b2c0dd1c260d1e67d8e17079a0c5c0778d6d1c1a0d1c16c82db272238420a5ccfb01de052c704821112c93bb68e68c49a43a023470847298d1e384a0a5cc4903de33ec045814b1c36183c269846b0e5238ce62982b104ae38320a5c21b0296063410c808b1892037c67d8bdf18a600cc12b8e0d08ba0ac431791cd04c6133c2078e1c98a703748f04c4981ba0c7c708825f23c1311602f83230c221e2e8e08841000a1e2a5f9c06d0042038c9f38311066a0cac7088e0f1c26094c77682910f3e1f6c96f865713034a5470e48058646130433e47ed81e61d42302c209042e382c7198e22829b097c12b83350be200cc015801d175202140a68e1b188a114423e8e25261a18144c0818518a64c2c624414d803a021422f825f1c22389c18f808d04ae0cd4017802b0c16134c0a6844d0fda3c9470347ed8fe2454c5d48e0b03e6529c0aa80f501ee4f8c7098e1f041e13dc933414d805e3c94703814d0a82085c711414d9c1a381c71085411c460934015802501c6136c2708e1f1c3a0534397cbf319f505361ff8065007a496c39787ed029a1c92093c25f1c22095c706802b004a3cfc3168127100a386a79fc0331d763af470d4f378c5a) (ReplayFast.packedGroup 6 0x4c70480831c36296c703811106f60e4470b836b11561eac9a342c184c2296c70382010106386c2a080131c1202ec018802f054e04ac30b8e27032e02340478e111c3a0ccc102c4e305ae06ac256419794b6381c05d82010106386c2a0811123cd04ae9b091ad089d004e0cb80131c4e04ac7078a5b1c0e07e404580831c3602ec08880230052049c1968a43040a038c0868e1f098a353439687271c4508160098e2714b6381c0fc808b0106386c03080bb0982138c27484dd0eae38747118e1f0fea0b020cbc0131c4e296c70381f90116020c70d80610176384c13082050eae1fd40cb84e309d2137470e8e231c3e0b061ff8541070a11220cbc0831c36296c70380131c4e384c0cb812b1c1e0dac70b87171c46150413081f90176022c03082050eae20dc01885a30ac615945f0420594b6381c0958e0f032e0dac70b80131c4e020c70d84d11cd5065e70981970256383c0418e1b14b6381c0118029024e081470b82c10982131449480e30d4233ec4378e0a8583384c1028e1704c2004c7138a5b1c0e07e404580831c3602ec0888ebd240108160cb82610256383c10280831c36296c70380230052049c26084c501c6387c08386a119f63464705419784c2004c713812b1c1e296c70381f90106386c05d81110062038419c83331c2e38441b5837d05822fdc10240138256383c52d8e0703f2022c0418e1b0176185c26987d5032e384c1308013058633ec1b587751c2d065e3ea80e10106386c0958e0f14b6381c0fc8111024e0c9c1958e111c2e094c1be836b12c222441618e231c421e5c0e3876f1c3e1d7c0cb47d58106386c0958e0f0c2e296c7038111004600a409387d501ca071c13087ad01c6387c709836b09b6135c70b8e151c4638741ee92b91a0d1f5652d8e070256383c0418e1b09a607e405d808b00c2483441a86170cf90b0e04182c31c351eb60418e1b14b6381c08880230052049c07281c701c6387c26d84d71c463c8470e412b825600bc14d459d89b6171c2d942c389a6081652d8e07011607e408880bb0e5904ae52d8083031a04ac19b86248257544c46e86310d7a04b2041c08319f60814305812b14b6381c05d8031004600a41618e0f06d6385c70a859d016608040f981f91c46382c70484e507be4f3c77e8e111c26094c153829123ba1cdc636459d8586383c0418cfb192a00a452d8e0702560dac70b80bb040a182c2ce808319f61dd40938e150f5a384c1ee83c910f2387c0e38c071c224f3c704808b2382093c4528e0c8f5b02ec130859d040a182c0418cfb054e301c7088a5b1c0e04ac1b58e1714ee1eb404583cb17fd1eb61308a77069a002ca5c87be8eeb0cac1988e131c2209841538c068587020c67d859d0256296c7038061005e0a5c90e91e11c4a384c708833504c20acc70b81ff0586509c1d787c126e1020e102860b0256296c703802f1752382c0f980831c2e0dac707877523c212047668e1e81071dd452d8e071752382c0f9859d040a008c014812708a212040418e1f1c4a038c0e3833906560cd47138e1315fe383a3bac031003630fa311c0cf22ad16760958a5b1c0e188c70f84c9098e389c711859d1c1e1c9e1b5862f8e2e385a311c0310982455c23f8e208777296c70380230052049c1dd42058062081422e43bba5d6043470b926706d6383a149c4af16c5081626c8e1f038e296c70380610982139471182010176137c70e808f10821cdc01884591c4211ec2418e191e8a33ea095c12b09ca388c52d8e070982080426c8e1f038e044405d84df1c3a023c396412b8062455c22f812b22a61cf41028cfb0526383c1dd8e1304c2353a30dc4791c4a48d470c459d89921c9c71343bb805e049c31783290b390a4e1028cfb0256454c39e87692386117c05d83bb0526384c05b862e8527117c05d8c95052601e21ddc2a70c360a4e002828e8257296c70387751c2e1eb406081f303f218bc7058e091c262ea4094812b19f60eec70782a7017600c45ef845d0c16188c1498e271c961e7a1ddc33507751eb652d8e070222054a3baca5b1c0e04440ff81528ecf18b434c462f94b6381c088862f065a0ca419583271c4e383c70b8e111c4a184469f91c30ed24cd2341d1cf1a7d18be52d8e07017604440118029024e038c43c8ce901ca042470f8cfb1c1607cc0a9872d22a6000439e8894877700a4011812701c6296c703802f17be08040f981f91c46382c704934d0252189c14c42c38586384c1dd8ce11c1d16764998e270c5a0a621ddca5b1c0e07fc046806101760dac2ce84c109ca139c0628e231c4e1f5ca2342c394b6381c0ff8061017600c41618e0f06d60eec26084e509ce509c71186831c4d0b0e1618e09025604a40178bdf0c4e18bc07082988d071f64a23462f97be0b0c70481290256189c5fc459d94b6381c0ff80bb00620dac1ddc59d0faa0eea2cec799256e34fa161ca5b1c0e07fc0888767032e158c317811114b6381c0ff8767032e02ec04685630f5a1dd4707836b0b3a388c030803108ba182c1618d3f1c4e1e6c34187d7268e382a3d6c4e509be388c2b28e1c8eeb02ec52d8e0703fe01843ba9427106a00c43d68e2717f2182c8b18e1d0cae19e23bac03109821dd43d6c62d08b91dd671384cf0c5d1d9e52d8e0703fe023403080bb0ee21d9c39d80c50582383c3ba83371c4e))) (q (ReplayFast.packedGroup 6 0x2dc67d42958042049c19680e3024e00840418e1f17ea33ec2718e1d09ce386c92d87f50e8211cc0e382951c1e01dc5fa8cfb007a0b068db8e0c852b2fd46048cfa84bf0c643f74161898a1184956414d867a389c2748e2300ca071c260825704be3834708831302c20532102ce1304c2139c26f8e271c3a0a6412b825f1c1a384415793f68343139422e8401081218aa0cbc2a704c21cec03e41579c0e07fc3ad4151a81a382205bc0ef1c16001e710817d1c29000e67d82611c2602dc1968329064e389c7078e110c220aac3ca80031c3611ac003400399f603bc7058c811c0e098470983291c1e0cac70b836b05560cb47138611064e38443ca91dd0e6e1e6c8a981c71c3e02cc0a9800300f6117c23884551c31052e23593d28257049c03589191c221cdc3fe802101c60cdc71384cf1a1102ee0fb94168107043438040139c1633ec00980830e51004e5be812700260cb493f408380d6020c70740139c1633ec70980831c1e1c5c67d8013068d020e68c862e80270cdc19c8e0f1a32385a004c0310106386c0098e090012130426884cb0582388a004c0131c12296c70380bb0222008c01481270012388c0a8814b0256389c10284e901c6055c70f86a1251e382c45b8e1282af065c0ab8e0a832f06840a580091c46065c0418e1b1752307c67d82950fea1d0403e42958106386c60f812b1c4e0024711815109d2004c704803112260b020d0c12b1c4e189470780091c46008c01481571c162ea47448cfb054e384a0abc14b0256389c10280091c46065c0a88a5b1c0e02ec08881f323cd04ae0048e230296065c0a880131c12020c70d8a5b1c0e02ec08880230052049c0ab8e13251e387c0958e0b03e621d467d8ce909c2387404791e6825704ac0a580091c46008c0098e0902ae384c9478e1f02a2296c70386251c1e065c05d80831c36185c14a8e1700522ea4a0283e1183e33ec27094eb1dfe0a8c70e87f31c1a20d417683f90cf104ae0a580091c46008c0098e0902ae384c9478e1f0106386c3128e0f0c2e065c0a88a5b1c0e02ec09581f31c162ea462241578106386c3128e0f0c2e0024711814b032e054452d8e070176008c0148bfb025607cc7058ba9269633ec5f78e1e829705443128e0f0106386c52d8e07017606840a5844f1c4e185c14a8e1706560cc47098e1117f632343ca8e1f0f3e1fd4a0e89031c3a129470c414b81c205443128e0f0012388c0418e1b14b6381c08880b3038e098470f8e1307760cb419381571c4e38443b486170295113e0a886251c1e296c70380bb02220ce41998e171c2207fc1b59276834305443128e0f0012388c0098e0914b6381c05d81110afa387404781a1089e389c19c8e1703fe498a227c1a1002638240048e230afa38742b181510c4a383c0418e1b14b6381c05d8617052a49b470b8657066238420d0c0e102a200247118a5b1c0e044405981c704c2387c70983bb065a0c9c0ab8e271c221d8c3ff872682a3189470780091c46020c70d81271c4205440e38261032e387c70980e10b8e0eec19683270b66389c70886171a7e3bcc39341518106386c52d8e071c42189470780091c46004c7048111004600a422781f303fe05447058e171752172438b8cfb0b46389c70e861707fe06849a58e1f10da1fc48a98ef51c2906862e480cd01c2450c1e081a11f49113e2278a5b1c0e189470786830e5a385c0418e1b1c420024711806101761fbc3ab873b0fb61cbc38b867d1c4d1cbe143844300fa1cba396ca5b1c0e1894707836b0d07296c70380bb0222113c39642c185823872312c0091c4618941978e11066e389c04680bb0652384c1308a5b1c0e018419a8e1703fe1d5c400872710821e0c07081270d06382c1e681ff1ca216ca393c0131c12020c70d85630afa225c70e46838c4a0cbc708808d01760ca4709826114b6381c03083351c2e07fc3ab8801066e389c07080091c46004c70480831c3638842e485a3228638742b188968b471384ad8444f8012388c0098e090062023c70e82c389c20b062be84ac832f008c014812701ca071c07184db1c3d00260048e0f19c2384c1308a5b1c0e0804017829b1dc24782004ca5b1c0e00241b581971c2d00261608e130106386c1618e270c2e168c52d8e070402150405d81110f5a00249004197832e382c1608e130106386c1618e270c2e168c0098e0914b6381c05d81110036008c01481271c2a0f749e78e11011a113c07281c701de038c70f8cfb09ee0212227c2010a82479a0cbc2c11c26020c70d82c31c4e185c2d18a5b1c0e15040098e090176049c0cb808d0162384414a8e171c2a0f741c883c8832f0b0470980831c360b0c71386170b46296c7038127089e065c3d6836b19de385a2d1c0831c36296c7038111064e0cac7088e1706d61a0c455444f8586389c1608e130106386c52d8e0702220dec227832b1c2e0daca2387ab1155113e5d48cfb0106386c1618e270c2e296c70382010a82004c70480bb0046065c0e38e1f132a387464a8ceb111d0b0e1608e1314b6381c10080831c36150405d8111065a290c8f3820580263824018802f011a023c70882051c390b0652d8e070402020c70d85410176044413082c119f62ea4705844f1c4e479c017808d1c220b0cab2444f84c2296c70382010106386c2a080bb070b185c5fd812a8587) (q (ReplayFast.packedGroup 6 0xa9c130814d1c3200fc2378751057a023c629414d832e384404a80b7004e386c0368003001a383c18a8bf519f60a9c130805f024e10040a687ef011e387426f80e30666389c0b1860b057a071e22f914c82c700347078a19127505360138e1b029a455c0a680271c36137c70e808f08b2182c0b1419780d6387c05b80271c36000c0068e0f062a2fd467d82a704c2017c0468c07284e1fbc30588350e7602fc70c8401029a4ef4a2d8e1d27d2389a0a6cbf519f6000c0068e0f08be065a05fc03f08de30f2035c0b7004e386c0368003001a383c18a8bf519f60a9c130805f024e136405f8e250042038c1998e11011a01ac3f78c070e76182c9a191351c3101ae05f80271c3601b426c81271c4a0084071833900d6385a05fc14d004e386c0e380be82af07cc70540bf817e387471380271c361364093806d029a08140ab93e71c22195c0068e0f016e000c18a8bf519f60a9c1a28794840b02fc70e808f02c6009c70d814d038f182c88a4163816e000c0068e0f062a2fd467d82a704c2017c3c541579c2e080c71188d525b9053671380b700060034707831517ea33ec22f81971c4a219c308867c817f00340138e1b0006389c05f8e17016e383c5fa8cfb04c2053422f88570f3a458a0a6c027181d02fe0138e1b09b202dc5fa8cfb0006003470782a717e502de0138e1b00da000c0068e0f062a2fd467d82a704c2049c2608a5b02ae385c9f38e11016e387c05f814d1c4e44d470c803f00ea1cdc71291dd0c221e5205bc0b71c46000c0068e0f062a09845fa8cfb054e296c0ab8e17004e386c03684c90986389c70e8097228d053609380271c3601b405f8e27099e38742608003001a383c18a826117ea33ec1538a5b02ae385c9f38e110c161e548a691dd0e6e186a05fc0b71c46000c0068e0f062a09845fa8cfb054e296c0ab8e17004e386c0368bc6816f000c0068e0f062a09845fa8cfb054e296c0ab8e17004e386c0368127098e13542668e1f1c4e387419c91ea804f02dc0608a5b004d02de0068e0f18e62fd467d8003054e0c5413083bb1c49009e05b8e1f00060034707831517ea33ec15382611c0e3854013860b017e389c71283bb09a2388c009817d1c4102fe013860b17ea33ec001800d1c1e381c05b8e1f062a0a9c13081271c02134c1c280bf180e15047088e2309b64f9c46a402780060034707831517ea33ec153826100be009c713861709a624ec3c540279c0e02dc70f8003001a383c18a8bf519f60a9c13081271c4a184c235893b23da478c70e8e230026009c7088c930f29009eab78027297902de001800d1c1e0c545fa8cfb054e098423484c518e61c8a035c1ff016d0036006833700064aec006800317ea33ec035827106220cdc713832f1c220cd470b814d08be09845fa8cfb02c6105c3fe867a82c70c4419b8e27065e384419a8e17029a2fd467d826109a6133c26a8e1b1c3a388c23c8e251c324d0c39b873f0f8222641a68e0b0796172c75881b7058a168c704414d97ea33ec130845f011a017c32b8e1d2832386401f80790e6e1cfc3e088991c2a382c0b18e0703fe2104269812ba52a386a035c00d065e384419b8e27000609845fa8cfb1c4a0acc0358e0d0f7a0dcc32b87bf1c3a1ceca0c93431c3101ae001800d1c4a2fd467d82b30622038403582610012095c09589d91c324d0c39f87c106920b648d984a68257095c0018bf519f60acc006832f1c220cdc71380e101a601ac0048e1d0cae04ac9a18e1900b200d42008e1b08d62952006c06b024e003470f91eb1c3a071c0a68e1a838f003470f806b024e13640e3414d801a387c0358127029a388c26d81c796fa038a0a6c00d1c3e01ac712800317ea33ec093802101c61374713860f0632254c8f6400d80d6000c19e8bf519f6049c71280210566038c0e382051c3600340a68298838f389400184eb067a071c3b38e1a838f182c5fa8cfb08e6000c130800d1c4e138c70e925b0fea1d04aad40039c26000c71240b787ea381a012c4691879000e001860b089a000c01081270c22184c7138e1b065a0c22001cbf519f6000c0358e0f055623ac001802500da01ac31a87171f8d00965fa8cfb00d6383c1558069016e385c190815680072fd467d800305560ac41608e0e80070a54713802117ea33ec0938347004a383c31a825324d6038c7088003065602343ca8e170f32477439b807d17ea33ec2388e191c4236ec3028f311c4500961a382951c4e00845fa8cfb024e499c0128e1b08d6071c70f84d71c3a0ffc0a587f50e8246dc706803d00f5071e0e3834b05810096260832900420024093887909ca137c22984511c3e388c70e8325006e00948a84325811e2fd467d83290042049c43c8e1f08e6071c02f8bdf187a12bc39f87410e76386442c88110ca2226c2fa8e0b085a3884293862702ca381c1008751064a0c7c70b8e1107c20e341e44347868e11366b18e0e87f3098c14c434b97ea33ec235803d09820024093935300f2387439b84e10fd6388c1a5844c868f0a54713802117ea33ec093832304a649ac0718e1100061e548ee8737068e386c26983ba868f2fd467d845717ea26da129c32300422fd467d812701c213041a383bb1c3621e427284df1c3e388c70e84730e9a1d540fe820304a6382470b8e1107224ff41278e0c877711ac391434797ea) (ReplayFast.packedGroup 6 0x2c742848b130cfe2cbc966860510fa2054413916f278e48847e085688c5f25144a0861b095a1772315d49b1d6d156630d8941128a54cc5898fe10a9e2c1c283855915f2165c59791a32a62207a313c647050e4142312c0a10385186e30d85a71626520c3378b2b0e12198457e8b330dae43ac57c86490dd5186e12385c90436169ca41861b075a2ba43378b2b0d9254aa30dc66f1656198446a8fe1165e48ac59946059ace2c4a0d0c1a121f508161d282048bf7536c14f839485d7028489082ea8be30e8c3f345a38d921b2c5bd459b8be20b5a287c12506c913f6187830507425592256d5950d350e162e991f284570e141158e2c895742546994457ab82102a22ac29d066a0e521bed01506fa40aa229c49f0a1e1962227c26328650fd61df83f52825113637e835d10e5105e8c0806a8823131443a440d83e608921fac3ed07d63a2438d43bb835a06cc108857e870b02641158f2305c63cb21bfc09905ba22ea1b9c40b22ad0d265278349083229421a5c2e305ba3f721a4c41f149d0d1e957871c868b135c256432f80be1eba194c0c701a2092a192c65b0f9a0dfa095c3a502550c8e08e81ae86370a1c734430988161162162c4e328a50b062d481d4857b1ee42fd4295842e2352149c41109550a461488293127a0a542db8962852b3f4c1558d86852724dc15882a51b3e16dc6cd429185223e5c80885b720190a46148829305463e8c2db9062852735d42db8e028523239c82d428f91aa3f1ca9982170e1216cc29b845111790a3633883530d3509c620f863884c30ea40f3425f93220e52129c6710d35094604b84e12805004e0098e8b1cce0b6c741424f84222e0a102c35307d50686466846f1bd1065ea91959901c5058e21385390d7a52020abd05f06d63d420a8c26b1d7104ae338957a814f0404053412787461b4420640c1898e080c42040bf8672501a05bc0f504bd01ae1d383ee8027004c83682df1fd9004e17182dd1fc900361079504801703dc987400980a63f8a003c0ef117d00162358efa8007002c7078a5b1c0e00140018007236e383471e8ef8800f002c7078bf519f6001c00280c300060394709810f06320c4c0048e271c22386c712829f18e2182c70e933f17d1002e5fa8cfb000e382c00180e50016383491f8741102200141908e170646389c06489811c3e3894239889b1cd5002e00283151c260c6c7088003019a0bb49ba4009800a0c4c70883191c4e0c5427e8e0e800b000c0648005001232dc3504009800a2fd40068003021e002470e800b0255002652d8e0717ea133c2668008801b00140608a5b1c0e000c07280cf019a031c5fa8cfb024e04344998e1f1c4e131c0068e231c1e1c5c70b8bdd1dc900360058e1b098e13247118e270c5a0682005ca5b1c0e000c5fa84c509a6134470f86a10013389c0098e22800b002c0028e0f00122fd467d91b9016d002652d8e0700d6055c001806b040a1cdc3d28a5b1c0e07e4704800b000a383c05f800d1c2603940668bf519f6002409381631c2205446764163a81a08f49e7415184a238aa035c00b000a383c05f800301ca2fd467d805f00d646ea05fc08d0116384468f8e08800b002c52d8e07000603940668bf519f6002409380bf04a6383412780050e6e1cf43d287891c2a065c7098e2b1c22058c1e583df1c1607cc2cd91cd036e022c0a8416397ea33ec09382531c1a093c00180e5019a002c05f80050e6e477414787a5032e384c7158e110522296c7038163279e0a340fc8e0884a702fc00180e5032e384c12983cb2b5e001605f800301ca2fd467d8075040a00040024253832e384c05f800b14b6381c0018bf519f6058c002820103e6388c70586a1040a1cdc8ee82531c362fbc71742538006296c70381f31c161a841008e2303f2382405f80cf0192031c004825305263862129c059080200d412682910c164af2102c00314b6381c0f98e0b0d42080471180e517ea33ec7a2807d1c32307c70d8dbb1c4100160cb8e13017e296c703800301ca033c5fa8cfb00be21043f791bb1e7a1cdc3cc800500fa0a4422f84430c16116c70d4197817e002c70a83dd001a058e046808b1809003652d8e070006042470581f3021a387c07280cf17ea33ec02f884123761cdc01f807d001a386205fc003019e03340638bdc801b11a471093571c35002e52d8e07000603945fa8cfb1c2e07fc005800d1c1d002e52d8e0717ea33ec001800b1c26042470591b71c1a3bb45fa8cfb236e02de70682b11c49002e5fa8cfb04e2000c0728bf519f6296c7038e1703fe002c7728e0e80172fd467d800b00d700f47068257000603348f0400b94b6381c70b81ff17ea33ec02f800301ca46ec70b8a5b1c0e000c066808d0002002c708806b1c1a096405f80b70e6e47740a68d6d1c1d05361b5828e817f000c0668bf519f60a9c8f08e0e816f000c0728bf500ea33ea035ca5b1c0e385c5fa8cfb055a3124707836b11a5009e2e485a2801b32547724003804e386c05b800309ca254c7114003804e386c5fa8cfb0006003470782a7016e296c70381ff1c2e049c03693e71c220c54130806b0e6e1cfc8ee87c10f2a0d2460b860b05b238348d9845c80d701ac70f80271c362fd467d8003001a383c1538261017e01f470c845f259502de0358e1f016e009c70d8003001a383c18a8bf519f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7204dc5b91666026c0a7866f2541053e04d85b9166625044a295332691026e2dc8b3302c2053c574809b15b24a440a78ae9075e2b2a04dc09b164a053c57485b91666058458986d722e2165c3748885107e16fc2dd8b1d10fa20543bd81c1159637f4acd89e9075a1c7435c86a90afe06342c5936d0d562c1a0b0c161165616e4599929706da0a3c5838161165616e4599841f0c390db60b0866916550a3e0b08b2b0b722ccc58986d7051e2be432486e910fa211c3638f690cd21a8c432428f829e2ba404d8b25043e27a42dc8b3316261b5c0a18161165625044a2855506da0a3ca418b2f0cd243520b0c09b164a053c5748161160e087c4f48593028618bc57c8b130cde16e45998941128a54d45978625110621ec3fc881d0c8619ecab88415222119ee04d8b250a0a14448d18599163918be2aa939e82c32c4c317866f029e2ba404d8b25043e27a42dc8b330d8e14740b085970b322c742c68a07276e3e1c1d4949b10c918be4a0894510fa1894a9a8b2e8c4b16e459986d50dd9187686786ee8c0b1fec88845b981362c942dc84f126d62be22dccfe127aa2c1c2dc89e90c0a405a2dcd3d5160e026c59286cd0b72187458e855f0c4a2be22dcc5b9202d0dbe2c6836e8c4b51aca6345b9a7aa2c1c2dc84190c5e3b0a30ec58d0cc244b4a4d460581362c940a78ae9043e16fc41d88150c0916e620c809b164a053c57486ff0d4a520c7c394ab0a3e125c40a883b232a16fc2cb821f1bfa27a22acc5572315154e33895808a93193436f84430bc20a1c30e44bf8d2a1a4c8db844daa8618d20a7c9451282053c5959535165e1134ac58b331472191456582870cde15244f495410d2656245498d45014239e2226c14f1656113428684bf291a2cca286c35706e112fe58989451282053c5959535165e1b6c2a48a390c8a1ba443e86c713d212fc1a98a93015a028460194e4897f1a144a289412a3a2c4c0a78b2b2a6a2cbc36d809b164a28e432286e9110a20fc337869b09d645d42dc85bf163a165c10d91070ad22f3435c870d29e215fa226c9451282053c5959535165e2c4c57c9401088625144a0814f165654d4597866f147256243138aca86e319bcac9414f86e22ccc04d8b250a9227a40a78fc715962cbc2f0863d1ef621f4441888510aa20fc22685bf09d612fc54993790cea377451c44bf8ef63c2c7c392e3031a1892226c3711666053c7e38b2f1ef621f442385e115962c4c36b86c9043611342ac8a92889b14345e6844d077e2b620a7cb1306e22ccc04d8b25128225140a7859729063e1c2d885af073e0efc8c083ef0436151a1b8c371128225141bb8dae86e346a459783710db62c4a1b8cacb16262b641ae8b2f0bc23e1c364854913d2026c5928553074a56fc286872b10d2204c4148371163a162c25f450d8a0e14322a9cad906ba2cbc2f08f870d9a1b242fa8a930dc228e413c828704da19046b2884510a21cac282850712d22c1c7e885530c3a110c57c454981362c941d385490b2e2c4c2cc8b1d1f8e16345978acb276e1b74595867b0ce22a4c0f58f870d062ccc5438a3921d209e492f467b8bc21b2436e858d0fce55ec5038b33160e3e1c56c850706ba34bc7bd4549962606dc1e5809b164a15248d58b33077e3e1c35386612936560433d8b068d0718f433586ea8a930e9c11c83ed06ee026c11c8bcd03d63e1c59986d70c55151e907898e8a1b2c1c285812b16390a2e1bb947c844316bc98c421d8dc643d4a3494a1066e35b20b0cb071626141c36b809b164a24fc4a18ae90dda48c443e887b110a087c110821d102a1f0c40e883f278e45bc2a485470a1a16e402283f7026a13143ac87eb0ec21c84420816111020a2c1af89788cf7141c36b86ed246221f443d8885102a207441f93c722de152428685b9008a07cc09a80f70eba4a62321c941128a190ca998b2e8cf3125495e84928cb3178487c436d8a220db232bc551088919469df9419271918e636794788bf3137405f45698e3e1a3c1f7409b8c72026c7f08b32813718e404d8fc7165e15a457c85f90c8617545899115299d18e604d8fc7165e15a457c855d0aa22ccc5898b0716de52ba317c5071625186e364863f0bc219a48a790f88c0b52bc58945f98ad22be404d858f0b122c1c58e8419050a206c44291a51f8e2cba2b4c09b264e2ccc7e38569165e19843378ddb16562c1c589863d0bc2107c95491550bf115a62ad84fb013625044a285db254e1a4c0848233242515666b28a38897f4aa458344bb8da24f1204dc5ad0c0a251427c8941013649a4280861b0ca1026e4a2860512824d9c188862f160e13ec57c84190b8e140427585591666165c49f8a932936169c9098b1d1626142c14286d71032204c8c48807231e207422184bf097615a42a48b2f013607e4a9a88e3085a43ba317c6050b8e13e42e184fb0a021564599861b0c5e27a42d686390cae2a4c6a280a117fa1b1ca5f4657928225149348651a4261a5231cc9e916261b4457c8941128a526c3348a8f16562b6431c8b1d0362063ca9a8b2f222a3e2a31cd3bf2af64e9c288941924161612317c6d10c3653e47c3855916661b1cac0949b297d181630d86930c7218bc2ac8b330b2e169c33f8b1d16262cbc28592cd0c0a21ec40e91a30ab62be231cc5591666165c2c785910b1217042e28b0713d2) (ReplayFast.packedGroup 6 0x4d2a57ac017228d2ba600b92ea95b3005c93f4acb802e4602558c0172291038e00b80e289eb005c27a4035802e00d2553c017222d2a4e00b911a951319c43754a55a9261c6a2d1caf50b461ccc3348a5494ef16642a34a5b8b4e44648ec858294ab21c440b92a915dd294e6a293b30159035e36b80d6949f1ccc75b4a39802e0e9c2c685a71216361451c870f0d22140427c951d1ecd290e9c586f69473005c48585a70d661abc1608ab0936f2e2c33289b6864b0afc1924a19a666160a503cec30d3e3ada4dbc733136d27a62ae916a93cb0b5cab283310e3526de3538b809343192c31e8a529153127c4544991893e107c28482851032204c430918f224653342b3498fa73215fa4c0c3a31311251e5bf841f17191cce37c809a8def169c38c427184e245549544577a8261abc35c83bf0e3e0e7c6d692e30b1215dc2bf45bf8b4e175a033c7330b7d017637d9128802f005c4a38377128e019c02e86f70abe41a24a9c4af096e3aaa4a3c94723ca254c376896d90fa49ec04d4923873e419a150c2a11795019e2ae806680d323048fd4067802e01a40338247031124762b98dac915f162c9d0488592da3e5c6ba82a31f451ea64c681bf135d112626284488a4319ccac04303899626820f3c1e71d66078a0e5c3a9060d035e37c88ae81931be48974017802e41a2036c0b300ed005e00b806d00ce0de42af91a1092613ec02e4017802e072c48e906901ae032403480670aaa1ea40c481430495072e834855b1301005e099894703960c0c28e90690ab6005a0e5c92300d2019c4c7850710fa2054290812f290a141c4c7887d102a14848b78045025e221441f85b501ae03240348067136e16fc4c8959f0e7247140c0824b036e12dc09a8113022a38c40e58f14936f254c91849a983ee08924c8c06d00d2019c69e85411b8d005e0348067002e06224c0d06900da019c88f40178476005a4bcc4fb0d2d25be2c78da892d3163c2ea49638b1e2d9a4b0c26b2451256636183932a9d0fd61cf83bf28be0fd24a9c6d70db225624a2c94512a62ef43268b8e92a7191c3208b8c928b295c53c863f14f91e5e3cb8dfb135243f246ec6bf0d761b0431b93ed11b91ea603387a88f570cc43d547979a461e5c6f6494386ba2b1229ec5930a79058e2aa816292831b448b0852b0c3924fe2f682570c05001e86490b509a2001a454cf752776448a003d0b51f62430479c80071b9d18b6898862c893b22a424e493d927a06f40dd8edc927b000c0dc8e588c5b18b43b4869892731c0c3494937812641da454c8a9037e06e471a474983761d22499c1e303d646ba494c47d2369246616d8e5e8c47100423e862291df118c477490da1da44042309108920f02240478e4492073ebc74981bb1f0122fe7d58e8b03763dfa33ec4c9063219f2055c4c901551e4e12b88bf2866012c13e879304ee19cc34a48eb91d63d042668f4691d713442658f4a91cf051429c48e38d86234e28c8517006922fe45f8257009609f42f4927c919b132427948bfa266095c8db91e1066e1a62090c1211a6522de295914491571c742eb85f90ba922966998d5d0c0d225e028827c912b110c6bd48378eaa543441b4891912207c40fc8f1891235244788488f911e07e40f981ff1eb9223e44781f103f63c6a447cf171e1d097e12f839c910702546de4881811648da43dc20f071e249a43ac3bf10e70e7c1ca486f83821d42436c13b03c5219e86589a72071215e739902505ba4062423c71b1d121c7241dc1e303da16349ac4837807603bc03a483589a2206e232881a904f023418987ee90374b9c01f95a2900303bc0738e548fab19cc3ea95071a710af6335834304da0af23ffc6bb0d7e18ca3fdcaa71566199c5df47f98b4e3f1a3f9c70d0e16156c9ce46598c7e19623f3c381287221723eec6c91bf11f6e2cb95168fb3040c94147d78fae2bdc3278a368faf19149c144fd8e5e13f23eac7d70c01008e018801f0291005e00b802300ce1f523ebd38f04ea18223eac149030d1f368b68d5c8f7f039c96a4381875e0e023ded04910761b2c20c84f12a7616fc0df8e288f73249c8c181ac8263087c09847af8d9628b23d6cb2113ca087c572431d86420c7480a47ab8d761ad436089648f4b0494792479f877616123cec5990a1642647ad44598aaa455c2728fc708b1051609e814500691e6ea2f91848b7307c42dc46518b1619422fcc10b0bf11e660f88938829b0c840a6479788ce24323cac3a727c11e2e046957c8ef703c4aad4701805e1c02375c6eb11a91aae06e86aa8e9307ec3a44775854e505233dc47f0cf50586358816082ab13140aa4769820a30423b3c5c312dd1d7e073947483cb0d4c0f2475b81a2563a3abc0392acd1d560dc89068d5319c435447518b164e323a6c089275106d610681b48e5f04049aa40ab81ea02aa396c3c515111ca6033953c86c30964a81426986c209a2356c6cb0d591c9e2c893868e4719c4a7e47218cd25342380c01b172d1bfe2c894fa8dd751b47ca46ab8782532a354c3a529c11a8e1cf8e628c4316c431046a18b1a281a341c649247119ee26c83848c8703f49aa462f88f24b3a312c0fd1b89093e2be824e8c3b01543ee45b981d236921b6c1f92aa90c2616e9556851f014c20184308323118c0c841a1919a068487041618d6e1afc184414f866a)) (q (ReplayFast.packedGroup 6 0x16f628f867100421bac31e41a5874200c400d85bd16ce0b240d280e294c707042c14a4f80421f549db8031094e34e42ca464b8ce200845838b8b0d2918f632586450c7a28d2325cb290c9628da510d4f70b651b662d887508a3f192428f86d9149d1fce5328a628db319bc473451f8c92147c527866f0db252ec27d8ac70fe6156c33c46d98c921b6428fcac7149e147c55a86cf0cde53745a147d786c60f1c0d2839c8a3f19245278b550fae0dc407f851e8faf2d54056851f958e2ad4376887d0c92293c33794bb0dce53c41bc8a210c8a1f5c75b851f196a12cc5f84a218c561be45f889d50142288269cc5190b62069c2c34bf59af6184c47ece4f1c6e23f47ab4b55949e1b3c3378b5529ba56f42c6809d158e2ad43154b5580421924527866f297614345cb86cf16aa1a8c7eb8595035215cc5c5871e96ab2b1c55a8b43968619143158a478dfa1be45234b43956a2d2c3eb8eb68f8f1bf437c87c716951fce010869b2152474467446d989f600845ce87f3048e1c2499c87910e2e2fd234fceb70d3e1b6436a8b4324ea2d5255ac6d5156916a611a85a888a311442d94ac780422f74527c9df149e28943258ac69743522c5c64b4b8dfa1be45b54ab58dae1b645a547d78cda199455a451f902a1b1c432851f0df22e82324c6490fad1e561a987948d4b34e418346498d4a19226f3c0fd061537766ee94288c9319242d14de59a3a4e9a550c66d0cca2a826eec1010615027e04f8ead1bb211b46f34dc9a8ce372423590ae9bb742c42358dca9b8f127c15f80a11cfd19260108bdd0c91301e49f82768c9f42540d746498c92193c51a4a07980e06742d383468a3f147c50346a580422f7228fc6a50a3d1136226869284df0e84338826f060e0c2c35a88c1256937160108a889b7b042c49b4daf845a2f326d4c3eb07da08c45654da581ba507a69fc6cf0bfe34fa54fc6fd0df22a7a6cfcebb25c21c626cdc0ff25e13666028805503d9361e34286929b0b16448bd4d6787ae1c3a6a7c3e70bb116a62d485d89a9b353428f44fdaa0e13f43044b6385a20c9c825469d853250cc34e47298e522d8c24848e7884e15544734d4d8a12141c5854d4b8cca026a6a1cebb0d2534fe29386c29a7b52f40e04d39a56a0c2a473d50f0042180435e85ed11cd34be35f93930c0534b6aa0828d0bf2081232bc5ed028914f62c786d1028608ec2a886570a7a17741d18a8f282207b22d2c555274e16949df4a7b8c7a192c5328a7b14d6178c0914d238b121c3a528ca51293e34b2528d49f14a109ee019801f04f52eae00d91fa94b3191452c4b9d848e43aa538cbab278e2e72528ca5114e1298e531864517552ee63438cec971320e42708d1c94cb1b9c31e8a6494a319145dc49a180660b3a341c68313421a0c5c48a50809306140c4804922cd347e76a95509a3b14442c58d198f3e04742c24d098da214443614d07803e129a67dc021160e094a677c8c7156133b627b84ff01c533ae338869499c31c2c34a4cb78e061a6a659cae90d25325638485c30d25324e071956b2709324631a863309ca54e244bc307112e0c2a646c04323a10b86692850105c2415a340c68108a218d2640c21701c530fe12280be85d719b417544f58ab626dc27a8c3e8b4b10840a244a38b4a15fc6c284a325b131ce2a8858f0bad31c638486948d4f0efca098a55228608445e686a28b471a9c9ea85a2864b0ebc1924c6d8b623edc107883898a716cc1a34af995f212b2527c6d9149d266e368899a8d4f1a9c57d4c498aa607aa4dbc5ad13651a9e4db86690e661a9c5774b898c8a2e22412c8250ad9311615f8e9690b7211442d8e96987f564407148ab91561c6261ed5650615307e74a90c1096e42b260bc1bd1111179e1ff85e697ff15ec5ff4c1187c2211a607cc0f182212c42578e8c9823429425b8e8e981f3a4485c84b3214d2ffe5ff871c981326c45cb4c07a6b246bc2d6871c980b1c74a2e871a97ff1d449ac4bfda35e55425fdc347001a1c7237fd5c106e5195e2c986ff0cae050c2a8823b0a7a17742eb80530af6079a5fac5ad17ea546c5c54bf78b5e1c7a5fac35717e92c5e1ab8351046a2e2c58b80e28f2b0efc6bc806b0f2a2fdc11680db17f32e2c38d4bf7877e35e40358795045a2e2c4ad871f09b656925facacb17162c5a52ac3bf14aa504a5f9c71b0d7621d22bbc5a70aed168e2d18aec932303fc05649419322026a43bc665093e179443b4017802e2502441c017110524de00b893691c7005c47148d3802e234a1fac01707e922ae00b88aa91cf005c473461d802e1872423c017108d051600b81448fab005c3ea47f3802e1fca2fcc0170bf112b600b84ac84a3005c1284417802e105a0cbc017032d2fbe00b91ea8013005c0044be9802e32424ecc01713b1020e00b8082817f005c05f4753802e1d4a5f0c017271d2f7e00b910697bb005ca9a4bc7802e55e25dec0172b152ea600b956e8b7b005c2de4b97802e54725c7c0172a512e3600b952c932b005c4ca4b8b802e484a5c0c0171d112df600b8d4a846f005c11b4413802e104a5bdc01722c92dbe00b945496cf005ca32497d802e25f25b1c0171a712cce00b8eea965f005c9354b2b802e5012592c01727cd2c7600b93f89627005c77e4b07802e49a257fc01726b508be00b822e8e4f005c3934af9802e) (q (ReplayFast.packedGroup 6 0x37949d393bf08061bb231ecbab0c7909061208591074e347a739d161114937e6a4a8df897fb1adc832463d8482164431e8bfc96871ae45a14e6b8b622e2a734c3a50c71398ea5490e49cb31c341874e558422038a728c18b030e081c0ad4e4f91ee040c0c24e4b8556409a722c0a522bd390604f84910b45232e04a88ca91c72f8447148cb8042024400980eb119538f633f87909c6b4994a884a6589ba136c38f4a0593ae02845114865a2d2281242dc85b294518c63388a6488a31b947c8871b0c62085c22847c590ca1f1442e4e33928e42b25d6d42b13c91a261e0868896af19c4066834f06621a9236ec6dd169e1b6c5ab46dd8dba1b7c5d64e3182b616c42c34aa981422aa2717c10d0a0538b675884ac9c57110c3134e2982fa05fc3d44e27878606b20c7c287031e3dc2712d19b0cf1388e68c84a7297a037c9e18580928f2e7c4a34bc18d924a4a5b4cb69177d000e7208ec7000517f62fe8eb90bc22f0243fc29929b621fa2f3c5e712ed1d4638887509c431bf437c8b6c85034494140871a9c3f06c41078e1d84221c7245cc5af0afd07562d881d4804b00f40124407880e22e2698cf011a61386e3648f588647402470c83229c2b0e6c70a83229c3303741688e149c2f0b040714e15872a083c1cd4dd1a802445434947238e4638546e8846b2199385623884631ba52da65b482bf1565384e205915129a52e26469858096bb2e8c5c48b5c921b007c019809711c647f2477c90d11de439c23390e09baf375c86c846921ad3846add8306973f106c20c8b9e92e3241415f89709c1f16042c3870925fd383636492529c174ac46884b9988322e626efcddf1a35382615390889c0f3f0c2348fbe9c073444964846c8f531ea44904df79af6346c2328e41000637dc0dd8ec49bef3b5c2328ed89b9700c4219446d9b9637dc236846f1bfd37de6fb847122110fce63883f30bf20faa700d1fd29924c626feca230c9a2aca6fcc66f0bda181a0abd0db02ae3f122b4cb970ad1377e24e82a311f934b6696947c9b9f373c6c846119bbe184430990b69bbf40bc307903a9b9f40bc23490329b9743b487384731bbd37261a883dd05a221ca6d7c42d034101d618a80749a5b35446964d4b88ca4142671c3c10ea501d607882a7069a48ec03a4cb5a04611948124c31817a4312604c2ed27fd300e01d803900051e5e0778228813f027c3cb4bff9b92373c860846921692fc696e9401150d2f8e24f8a6e94b7162452d4b89857e2a925bed0b72076184c8654b558b1a18e25a1c51517fd2ca601881ac963b144452c84030b092b1e15688e6953f12bc25b8ea890e321c404d487f866e1c6a438c6f90cca1b1c438887f017a1bba2dfc5890b7d2a4e44e830e95070254048830c94f722746c84a718ce239f2532cbe3160e56140714a05a6ee1c7a501c6bb2aca1eac38d49fd9406281422189fc94b314449b4883894a3358c8748696828f051c09f8be0949f164c9db49f9850e2b9a11bc2a7046d27a6514826d150525162219078897f13ec25f41a5805206922d4c5890b5123361df8c088d071a0c4a240f981f22332184c0e70611089e07b8226882303bc20845a5a0e6169245bc59113d1101620288b68cab19545ee470180621c02483c08b120d1eae1c687aa92ff0e44a0d496f8df24dfa473c05f2375239602f88e491bb35e45be432f81e20cba43ec11918611cb606e872c84d300ac13447ff88d6551a229c66508a50dfe19e837e8fe703d4671400b83ee002a3e3c97f2ac5089e0fb82268e9742b485a8461218112ee33884ba8e47435c6eb846521a11bb668e84a701be4f0c5c446e78d86101c295952e8d3f0f1c1e28b1c8c931bf437c8a9f180602844fc463d848216449a0811d2aa1179e01884a68a3f062428f8f248b7b136c26e87188a3f062c08d8188817b02f428f86710c92239c2de44bf8b5a25ba1dcc42729490c0e1e683b8846f0c5482e42138d821aec3a587fe83332dbc6e040bd8a3e19c432494bb0c7a192428f8021046e1f5405e828d0ce212fc67d869b21520c0c0cc83a9276e541c832872303c2084a25fc3631ae633ea11bc51f0ce21924a5d8a4f0d3e02f452784bf0042147c583834f008618f41d4867129f2066c6b983c70d260dbc55a87f30d760e6433a86ed046e1c74177887d03c6165c40a812f14f629c49e38a58897f094c28f40bd8c7a147c32484ff09ee1f1c31e8a51017a192437383790a3e0ea49db868f2a0e00843ea84f709fe19c4325819914ca559418581e1042652048998485292d084e35e86bf0d6e04b40f4c21504261c7205ec51f14a2541c324863d00421f5401884f7094e1b9c1bc80bd05362b1c1a78b0703d20c0e90a93a483d3117ca529133226a121467390b12176431c81a85e71fed02f6a8386cf0ce2117c30585e9130e52cc0f49133090a237454984bf0d1e02f44cf90b12176372c83e8303206912fe33884be94a3192427d8a4f09ee13fc275863d0a3e192c34f8d73078e1aec55a871d0b2e2942563cceb0a3d293e6e2851e8f8f00843258b971b5d1a7e3e3809b0cca1a7a31ec51f0c9218f406580cf09fe33ea31ec63d0a3e19c4a5d86488c7b147c324864b0b7a18f45274a65878e0692527c6490a3e00843ea8031094e34e4527851f0ce200843758ab5074202746a58eb68c7b13ec2d682332671) (ReplayFast.packedGroup 6 0x394086901f020239b40838d9105e23b8c473847f0e7a1e2439b805f019602ec18b83132056405425a8223036e06ec7b7811d281512d6086901f062e3b8c0838d91020239b463b8c7b06820cfc46c84b3096a425c816953b0a0214c45bc42f18e721d140df82f11dde0c247e582d926ee405267dc1f703ea40dc60fc7172055239e817873d0f12133c81d81071b22017c0858f9d020239b4086901f01ca239c26589712062171c38b824f20563dbc1e6931091cf1cdc04487f320561c5c81b84d58022057c79444cf820e36440808e6d007203944738c1f12ce01dc60f902f09a6135481b810d203e0c640838d9100be0404736808902163e740728737099e21040f88f6e983f40d4473902d020239b423f8c1e89ab042c7ce81f7020239b40838d9109aa043480f88e7205a017c79d873b268640e260fd14d183b12cc81848f18ebe3642267c7390e8a1cdc473902d021a407c18c81071b22017c0808e6d0112042c7ce80e5099e1fcc420902b03e63ca425990310afa23c40da81b706120e4480a44cf89a6133c81794352061239eaa1902f09a6043480f8319020e36440808e6d007202240728c1d0eea239a60ec10b1f3a07c40f98f6f27a23ca260bc93f29692dde3708a8725e61c6a5b6cc1d0e1d2d66a3188d2956f14142c28aa292d321c45bb8b59075e2db2454c58f2ae92016676828c8fb30c4c402477d81de4752291cdaf0b4505e64388fe102f1075e705846c82f305e4454826b0baa16244b48b1f1612075c2848523013505e645481790baa16242c889690bb6086c59689eb163e2c2457d85090832075c3be87d91529075e4b48b0902f22bec20c85d50b122c7c28486fb0b2227ac840809b0cca127c0eb8893037a202425e47d984ea1f6470148a9956e3f8459689690baa05e455b8fe115f6251c2c4867514762c7c32688a901352ade2ea8709275a05e42ea870929661a6ca5288fb25620b166888afa82f317542ed8245048e1c2416285db0baa091455b81790e1a1c245418b8a858b4c0495341798baa162460f82c5156e176c1238c1f1e1a34942ea859112d247dc196918d182e124c0bc937b00422e2a60bc2d908be139c23e893701c633ec0148d331d6a3c3c7848f8d182e37ea787c4b12209307e78685d50b2247dc19685db091a12542738179048e2adc8c68cfb183d3c362ea8709254d381e26d8c80825b1af435f812c839719c40e54b038d922c0a4dac50b136935be04692fc88cf381c786846b08ce35ba786cfbb08e635aa20bc70d07b6176211ec417047a038a785c27918de3c0651d956115293bfe1ae8a249dfb46cc77dc5e90dc64f046b680e1066e455c87a4dbd873e0efc34d869507de1a8c53286871b790c9633383249a7b4e6c69e4ef98886365a139c27504e600d2703ce071ae93bd65b7839c8a1f19bc287869320de138ca0494809bdb0eac4c5839c8a1f19bc776425b84b6143a6dcc98d0f5224844d7804125b63bba6cbcdb91dea37b41548d969deb0acc15390509b73424c6dc82ab20491ffe26887fe93b31b0c12e812913b13bb696c941925f136d6077807c94fb420c53e82b30556408253ecdb50552364a44aceed14fa295c4eb889514d13bb66ef89ea9be319bc89b84a7297a37c26ccc0f709e52b96032808f09961fba4f4c9e915c9350e02c805329f92ed60f582d296a32ed45a8828714dd33f66a1849087473bb42c894e707464edc67e823b1b313bcea2d931f0d253bb60f594e69ad335a423184711ad526260d189890d6a457237fc6ff22ad3bae0288eb324ca3c1c4c44ee5819a032c1e447ff81e20c543ff438f871e4f7a450c08d114100463b087eb0a82134400884769dc300fc03b959f01de3e8276ed43704b93b66104820b1f6d102e2058d9e9ad33ed42358d68948b0ebc5224dd388e6119c6e94ed78d1e2f1a76ad10b25b13b364e88ecb8c7e274a763d15b287d36fe1548dbe9b97006c6e54ec5819a032c1e48e769d7b38640d790089afb033497d49cd829e43a48c949c79a3624f42348d7a938327544e389cd13823cbc4e249bda5ba500438c49839afa3fc24b8d02f09a240da4a2c0d5005a11740108095137a26644c1894512e226fa731d11508b650047f54e47a086180249ec93d1eca24f47238eca8c0f19cc2f682730c0d2a9e35e908f154d379e6f386a4936b16644da466d8cda52bc20c8e628caf17944da41638cde25ec0b1950f0cad3ade2f2896e9d5b402438685849d571b2c5764ea982c246d43004b038d962c0a749c947085a400a419ca3104da2a2a291c8330a45231631f88c48c0b106c30286589d2310b404f48c58a0e2312053c051014d393e28386db0d59061e72781869d1f0de4728419f833e0e6a746c8cd0e353a2e27284e70e3d385e30e863d806642aa120c2410c7a46ba291c41f0a453836050849f1d55324e37e8e0c940709945014b1d8b162c7252cc58b14b126de0498c9292ff1bec98d4197936e065a1c5c38b12fd09be065826e89fb19cc27e480581ee2012594cb2925b1229e45387189b4f179409144a39b4e16442518e1696f70e345bd4d7d9afa11947f94e89820e50a23c6c78d11352e6620d8b989d075704885474b813e05fc3a54e7d8126025c2c14b55874e26224c9c3a916a91b5e36b86d5132537962c581ab1639051e35e81472ae1347e21580349757)))) (q (q (ReplayFast.packedGroup 6 0x3e481b820305e240cc072833d032a36440818f9d0b6e047476f419585e240cc07c9037098e009435f86bb0d82133c63c806f00721fb4258883d206212dc4ec902c8183030473681899bde1d5a08ec0f9206e0bc481984cf0f190306178903301f240dc2638025099e039407d80ff01fa364480f8f9d00be16dc08e87a520560fc41e68317044e1e0c47880c1267225d208ec2f1206603e481b80fd1f3a16dc07d80e51e5210343c3873b12e503e601284cf05e240cc07287751f3a380c0c4902d10163644770803f0e6e1cf43b6878913f63dbc07c84b7135a089473685b501fe456c80f8563079a064c8158119032903e60c4902d099e0bc43ba880b1b223b843a088110e7a1e240128f9d1c0640cc072811d1cda03fc80f845922b616d407c822920760f3460f4459823a39b43ba8f9d13f63dbc0dc8ee3004a047c0c4902d11b60bc44869033095e40c42048ec908b24efa4fdc189205a0bc44868025206604a476d88d8823b062481682f10eea3e7481980cb023a2362486c189205a0bc48198d25121a3dbc0db8189205a00943ba8f9d1c06133c178903301ca3644770803f096e1cdc39e89ad1cda1db43c480ff044a407c2da83cd22b640ac2b187a503260464794490d831240b401287751f3a380c35f86bb0d82133c178903301ca033463c880b1b22017c77084b70e7639b407f88db014a407c4ac9435202a40c4261882690170624405902c831300943ba8f9d1c06133c178903301ca06246c8810501f6013480f8e6d011240d46dd8489205e01942628f0d13f605d477181e3008230ec051874311e221048158319121927ee3ba8f9d0312364402680fb1cda40d478684891b76041401286bf0d76133c4fd90390c6e27fc38b861093f7407c7ce902b07e227ea786c1b7037606fc7b78ee30a623eca784c4b1080640c2701c1f503e640ac0cac7a51e5106263ba806f1c0606540c4411d837e0472705c7991edd06563ba8f9d1c063ca40f9806f00be0094178903301ca36ec81784c5032a03fc80f8f090e76209c80a82651c16023c04590311ede04a40044e0b804a01bc3ba8f9d1b7640bc0ca80ff203e017c7018f2903e60bc481984c501ca3c2439d8827202a382c3d5902a9e1301bc4b94e0b80de1dd47ce8dbb205e065407f901f05e240cc262805f0fe61cdc4b94e03804a032c092815a9bf7057c81a47758eea40b406780cd01962bfc73682f1206612c48a090308eeb033c06680cb15fe1dd261dc0250d7e1aec36080cd18f20b6416e8959202925ce6c884cf0ebe36d473680ff133d00960129034921b1c5c81d411d823a3b8a405c0fb0eeb1dd4736467d896e40b2012c0250cfa39b41789033096240c425b9141205906567368d9105e240cc267821b0c46043c3b88787067a1d7c39b84b7205a06543fec5b909623dbca4e9030832b02241789033098a01940728c770b6a456c2b184b1097240c42be8f6f037607c4111819510820ec4ac1467d899e03ec07f8d91203e37ec1789033004a202c07d80fd1f3a03fc80f87370e7e1ff43e09039133e226481587172076184433e48f1875a0f343f983f112e5236e07d8d91205e105407e8f9d01fe407c1789033098a019426790390922267c9a188db0e6e1a643f98c1e9017009426782f1206636ec8169039101639b407d80ff1b22267c80f93430e7e12bc42c90312406194e30580bd0ca5202e0128dbb205a1dd617884b72065009601280cb019a033c1789033206e16dc7ce8aff1cda1dd43abc75720611dd617890330b6e3e7406580cd019e2bfc2588e6c804b0bc481980251cda36bc3abc2f12066033c25b9409205905760ae8f288c47133c39d875e804b188c81790370eae40dc818808f01fa3e7407f901f00ca0bc481984cf004a1f6480a402581fe03ec1789033019a1dd401282f326e900966c8883d004a3f2a3bac74110221dd23abc2f12066131c26780e50eae13ca3bac4cf05e240cc26380e509e51d5e07e8f9d01f636441789033099e039400080ff203e033c63c8317063240ac81d84a720de1c4c4864623a06e202c311903108121d5c73680ff0ee91d5e81b880b0c4640c420487571b2204143bad01f06321ddc81d475785e240cc26384cf01ca4c1c267875e8c470bc481984c7099e30ec406873b0c46407c07f810511e239b2311c4cf05e240cc7018e6d095e40b43ab86231b211d5e3ba87569c07133c07d8d911bf71dec81c4c3b899e0bc481984b11cda03fc61d901e90170bc48199037098e37ec73680fb01fe03f480f8e031b223e741789033099e0394000c05f101a202c39d800b000201da701c4cf05e230ec8194dfb85e240cc06784b7205a4d5c81a4def85e237ba6d7c4b12061133e81a84cf019e36bc9ab902c9b5f0bc4819846f1b22349607d88e7896e39b246cc4af2061133e17890331b9e40bc230902d01f6133c73647bf82d23ca2267c2f12066033c258940920610bc60868101020e407c7368d9105e21dd43df42f1820e364417888d92a86133a46ccd91205e13be2359038899f40b425ac471207104760db81bb1ede047427742f1a06a133c81d81071b22042c7ce81011cda043480f8cfb05e23b8c47388d9206212d481b8dbb16f312cc81648d9821a407c0808e6d02163e740838d91099e40ec67d82f11dc60a2447344b582163e74267903b19f6) (q (ReplayFast.packedGroup 6 0x1a646c903280bb12bc819404f841e40aa005d035001601a402792412059013e0278e6d183a002c034914c809f009402792f0801701a4005903300ba40b4298805d205a013c01293552a5e3c24736400b80d2013c005902d0a621f32005c00b0ba63e742e3903702ea3644077902f08ca00fc03b84d50e6d01a62ad800a80bb0e8c027cc79001601747368025009e01a202ec00b036e16d40a0902d031236440ae8f9d023240cc0e480e70ebe017439e90370f1226a208cc1191ede073c0a0902d0016164481a8531090a05b20e6d0150612407a08cc15d1f3a06246c88141205a002c2da85b90f0e1cec3b2875f08be072481a800b0a62171ca97903702be1004794902f023211da0e4c5910bba3dcc6dd8dce82bb06240a0902d036e002c0e48f6f02ba0734113c5d3206907366c885b52066073481c41df83f21d843b6884123be4fcc18883b506f60f2481541cd83f2039c239875f09621cdc3a090310eda2044aa9856328a61304279418982ea40d20b6d3b7085905060a080e701d205b46c84141801640d46fd8f2902ea06dc2da8d91096e40cc2e98f9d081a1e1c08dc73b018748d481c400ba072002c08d8e6d018606dc0a0902d07aa117c0b8902f07ee40d40ba8d910ebe222439b82d90fd64f4c81d868f0312407a0b8c47f2069046e06181cd0015030e00582f10186008c96c40c382e239b417880c30236002c0b88e6d039b013c7838e9918f2077a08dc11b1d9105c60a08c1d2059030e7949031206a0504816800b07aa117c0ba847f1b2240bc26581710452244c40d8e6d0fe2267c6739153018647da0b8c00b07aa11fc81784cb02ea364481c8061011e0504816845f0a8240dc0b881b707e206ee26d803f205e0084030802501de07ccaa59235267e1cdc308876d10821c5c188902b01c60ec410893f31edd05c600583d508fe40bc2658141205a05d46c8803f2072023c22f81bb0e6e1faca3b86110e2e40ac0b88f9d0fe6089a0ddcd9100f61d7c4cf8ce723ee39b20a0c00b07aa121481a40c3839a0992005c00b206902ae27480e280bb1d7c39e87890ff9015e6c88001913607dc07b880d101e000439d87890ebe01f4aac87971cda0d047e591f7203d002e81983d508be00940b8817502be3e746c88f2900be015c817847b205a40e4acf80210e7e1cec3e080c3206e01747b7808b0016407c4cf84b7113239b4815804f01562bd481d40c3ab3e1cf43c480f70b6e10340db83a280bb093c46c400bab3e1ce439b8761004200fc81781f300be03dc0128c7918ee31ec045811906da477c36f805d0016210481b84c9098640ec8188af50c521024815836701861c94126803502820e8a061c3fb07fa208a02ed59f0e6e1d848ef8741102200fc0128311018601748158d990b6e40dc2728c8080bb00941d9831d2a9606dc0dd8e6d05de197a02bc1711f3a057c79481f302ea364402f903301ee0f5422f8c77098a10442a0853f206e14ac02b90390042188c7b7808b099e1dc43f78545203e116473681bb0972554c258805c8a8b009405b831720762bd4815445982ea36440b88f9d02be3ca40f9903301ee0f542088541206e14ac02b86231ede022c22f81192072105429f85450872157c1788c7718f611646da87370fd61d848ef92e91f9600f4306903108062234aa68579233a4eba306c3ff28ee2394306835f0d5a1cac80d8a5c899f364439d84ce8c4740e46c8805f07aa117c12782112062188c39d875f00fa39b44cf8ce7039a47da311c021098a0094572831101c613a481d8d6f063212c480a901f281e39b2295c175087212441ea43a3804a0e8a267c75f00fa39b44cf8459a5d2339a1f8c1711f390f5681a82f102661582178d0350a6240b41789033004a050c1d1d2f111cd0bc6178902d074640c4012814325e212cc73643a3804a135c4d2850285e35064012862f0746121c29885330a56015c81c80bd206231e489f82f10d1e1a2c4cf870f14fe3acc5f1813d028639b43cf938914090e8e012862f0a62140c26e82f1a07244fc31a8611059f02f4598426586da3dba114d2730ebd089e347901e832b550c817418985ba0b8c80a83a31f9505b60b68f9c823b0f2c6c880f3011631e408e88df07ce40ac80f8317133e1fb208ec053004a48947e5933127960bdc80f883d237e405207ecb130d3103eea188e1681f3059479440c18992131c81d8b81206d00960c48e6d01f6364407f901f01f240dc0608f9d05e240cc26780fd202a0094179883d07aa36d207ec05f011a1f62012c1891cda03ec6c8805f01fe407c07c903701823e740fb82f1206616dc26380250d7e1aec36080e5019a31e413282cf12b20e347b7902b01160f348e940c1819603340678aff1cda03041789033096e12c48169453206103061789033018204747b780fd1cda06f4771819500ae19f20cac025018204747b780fd1cda06f4771811f01f220e495f40fd81f2009408e88391ede03040db80fd1f3a06e4771811f1d91047606081b705e240cc07c9037098e0094065812910f606b481583930406405408e8e6d01f603fc07e8d91203e3e743c585b7079a1e243cb411d804a03040db887b205604a406581ad0726405407c903704060bc481984c701ca047480f81051b22017c3118cbe823b009406081b70252032c0d68393202a023443d902b063a) (ReplayFast.packedGroup 6 0x21040598211042e3dbc81583b523f103e681b804701da39b40298027205e002c77180691b2200ec07780770e6e1cec10a80b303e24f447b740b38122000481884cb00ca023c012884106221514071901f09d240ec6b7940f202901a60238057004a23da023c025008e136c02b8503205a000481885c700b9015e02b845f000240c4013902f07fe132c032808f00163b8c0128485091240cc6c8903901ee00ec03b8021099e1cdc3b887eb0ec2112c3088af5205607d43f98cbf202a220c10882151ede3ca408a81b923f2552c39a815280af117c0009031004e40bc2658065011e002c7718025205a011c26d848b1b2240e4077933f246a0084308873719f6210418880e3042208547b78f29037206ea023d02d000201a2013c001206200946dd902d00ba13942e39250800340d40008e6d01da0a240008e6d004e3e740768047206900260b48d908003009c7ce8009205a02cc81980f70002137c270902f206e03f423081f70b6e08940db8cff00ad000600080b32066009c7ce903500163b8c07c8141205e458c8a694350ac6120c7b787991b2105060008027206a002c0a08d9119fe51240a585c103fa09820a5c1411b22512467f8001004e002c12782610b1a47f20a0c0b3206603e400080271f3a002c77181410b6a093c4458f6e828302cc8198009205a567c39e8789098a019400080271f3a03dc04b800b1dc600940a080e30622052c5f28f6e8297022c0f881b90ef900060138f9d016640cc07b8009205a40dc0fb85b701fa08940db8cff1b2211bc00040fd801240b481a87870e76567c6c880fd081e40ba07ec009205a1e1c39d959f1b2247d481b81c902a903e6004902d08be11848a6902e818333fc46094488167009c7ce90350512011a013c00b1dc600248168045206a009463c80271cda030426b867b070a40bc22f848b00ca364481c80f90622052c81d8fbd0c220644269893b267e02cc07e414b89ae1a2c92382ba81fb36448fa87f50fde1d04078807b203e4ba461c40f9a06a030426b838508be19ec8178009205a025c0058ee3004a09444ca9289206e25c47b78f290a8204540e68476818300248169035012e009481981191b22017c079959f0e6e1db40a580f9205e137c204903902ca3ca406080e304a224dc0f78209206e3dbca17902b098e22041da8c188183025c81a9033023203e481784df240605947948009205a3644acf873b01ba40cc6c880f300be009407e902b03fe54540608b2f197e405207ec33901f903e681a80f9098a40d40a58009205a04646c8959f0e6e1d8439d80f300be009423b90370b92093c1288f6f0622022c0fc87ee8297002c771811301f104660bd9034804f40d4004802702f6025c0a54027811240d40058ee302ca3ca40898027206e080407689950622081c81789710a82479c0738118840f0a2481a41fb88ee15040e6c76b0fea4b9a004c0091cda03b481a81fb09ae12140e64009880640d402982070012155421a4009804a4cc4a8380092812014c01280a909c24c8c97b420780a600940549331080610bc290828e83fb15f4a6441c780163b8c103820d1c163e720dec059092610ba076d035206619f40768025091223da076d03301da002c7718d91096e40b40e3875f0e6e1d04258876d102240c404b81fb205e131427985b503fa40dc127954d1ede158c3aa81bd1f3907f644d801101f23e720fdc47b2299071e8198dcf038e36ba0e6c047070a3e720dec00b1dc606f408a87370e721db43a281cd0325052e0058ee31ede06f46c88115205a12dc8199035051240bc4b383f70ebe40e439b87390fd61db43a2814b039a40ec0c9868b0d1e158c6a341cd80163b8c0de802503fa07ec81b902b09c22ccc58981cc83cf3ca4027821b16f20616794800b2a860614817889f11fd02de01292cf287e257a027c00b1dc6044c0df8041210e34543b14047a05e135c0128c79016e013c6c8848b113e140c81b82271cda011c8fd88c119fd013e05b902f09ae002c771802501de079c39b873d0fd61e2402781b7037e39b415dcd070151013e01282bb205a40e40c8903b0d1e33ec18e901f17de03d402742bb89ae009420184850586140c81b85b51351079e077800b1dc600ec81784ef00ed02de817821b00163b8c7b78115037207c40f38d91007603bc05b87870f0a1cec3b7807703260c244b340b7843640bc0f38d9101de002c771803b1ede07c40dc84d709d6125c01282250b6a140c22f848500ee1e6481687370e7645dc3f58761016e0db49738f29042a25c20f3cf6f09ae002c012848b113e140c81b85cd057639b402381e7015102de0128bef09ae002c771877123f202dc80f8b2f06560df205bc00b1dc604540f887710326158c0128bef063a40ec05b9163205d02de0f8808b00ca134c05b431d865a0ce480f80f520550c262b184a481eb03d493c42f182261682113c5b505e2089c7ce42f181121344032800b1dc600940fb80e9037e475411283110f0e2fbc3b2820d1e521504a7142bb80163b8c020808909a201942da811503fa06f481a85d31f3a03a42dc8f5323aa1e1416c83110ede064c8fc856306f60aec1a289a120290996794811308ed07262a081898f7e40d20b6d3b9253a41920aec4b1085e014c736414180163b8c10a820b04223ca47ce8f6f0372103208cc17b1b21))) (q (ReplayFast.packedGroup 6 0x8ec337870d0baa13ec0f8806d03fe1a5460482f90c9e37b20ffc1fb0e1a175427d823303fe0b84036868f10e219bc9418c17133e23cc5c541ff8e3a05bc11983e500da1c342ea84fb0a1e0b8433786b90d6e15fc693860103fe016434a842f005a2e2a0fdc1fb0ba63f820ffc6bb18120be48e89317212a08ec12f83aa83f73f8433785cf0b921a6c084925700da1b3c9ed8d4f05f24c02036c66f00da15749d641f987564eda036c06d0466091433781f90b2e169c34994b30cea2e2c4388b31137e268c6d3899883f321c45fe871d0e324c644a58c3e80db08cc122823b0cde174c2e585d1275621c427c871d0e3222ac592868f09fa0244010806c83e31944776898e83cf377c0e38d7a83bf0ef469041dba12a41920e6d0a11f063ec4838907f0e923a520e4c61110cd071e5988a690886295a059c0b3149906ee12c884a83472a045124195a9620e720c9cf0118bd0646ad5821f13d106267808ff8830b48145c3417b90e20de4780883d1306295a0b8c6710346163454780db0d6a010c11086a10c2a1a7c38b8e450d2d05763658abe82ab28f43238b3c82a71c6412086b90945052e06f80cf01c2035467741419bae374c869846b1ba904761438000823744cc0b641199416110c5004115a9d6474459740fd8d7a17fc29d40f7ab123f52079c49f21ed03be1a983a50c722f341218231171631c2061c6e32966030c77e40ed99da2c1c9dc40c3a31619bca5989870bd210a423d8c070c6d02de2d386f706721c7205acebb2b82534a059ca7f0df229d40f5909713ad025e075844f012e02cc70282ad202502ce15982af1b15025e84e8dc305623fba036c013120901a6010809706f221c485e89a3093e26fa032c873077a06ba02ec9a716f9013e84f90a0808f097430140259b3a36fc6ff400981a208440968034800340d40058009000240c423f847b12ad002e02790330012011c8ab801f001640b40009031004a31e425980b31cd9013e0009031001623e2023c00b205a0024000903109b20172005c0090802455c8da800909ca3f1a004c0091f3a002c0b29034804f0e44a6f400b80163b8c7948113000240c481784cb00123e7463c80272066011c81684b31cda013c4b381fb206e136c2e5914302663bac7e594a52072339c2fb80bd14f1015e02292e70fe21fd48a9874100da538a027c00902323e72023cf29004e40cc817804f1cda00247ce8047206a000481880091f3a12142e980b709de08a2027cf29004e40cc0048f9d0e5e50440ee81db206a12141c284dd276a18d481c93b70d05009e000903100123e7401284b1095e39b481680530c864cc431281b703ba3dbc01380f3008f04646c8402783f2002c7718113205e00247ce80012062009c3b187650ede2b940c983110aca40dc1058aff09d240ec18c831f203e0bbc80a402783f213ac0058ee302260004818902f099601940048f9d011e11dc81b9035041605ec6c88dcf007601dc08e81df0e6d00260058ee3004a009c0fb8009206603b407b85b71cda013c8169355036e08943c38765008e40bc02b8264808f002481980ed1cda013c816802526aa014c8fd83a9008e0004818840102ba10c42c9863880af0024817805700d2373a02bc00120620ffc39d91f5001240cc07b800b1dc6112405a8f4f1b21011e027902d008e40d2027c0012062002402e404788be00240768e6d004e40cc2db80f703ee009424484cf0f0e011c1124009804e07dc000903100163b8c004902d008a013c81a805708be122c23f8d91205e03bc03b80bb8e762b92059cf07259e02a4759928080af013c004902d000240c401384cd03ee023c0598e6d0176015c6c8805f02361fba05dc0ef14f502ce004902d0002307202bd035000240c444e8e6d02d2079a027c025009e015c6c880b3016a3b3c81740b58392009a02bc0b500163b8c004902d008a00048188027099a02ec22f80770e6e05c402b902e8177002481684b5001201bc188800b205a009c10d8025018640bc26c92d1005a038c05d81808187002c7718045016a01dc39b80012062133421c8057a67e00447948057203e1a3c308903881770004818820d1376071a027c0b5001240b40278d91017612d457740bb80163b8c004902d008a00048188027099a117c03b87370fd64b9c0b8902e8167122c81a404f809e0622034c1692069015e012831706260c6481590152076025494d404f801240b40058ee3004e421c02b8d91009e39b444e800b1dc6044c0009031099a117c24081fb205d015e8a9873d016a0024061902c801300248998d91207211ac0ca400980ae40d40348f6f012602cc1068009000240c401384cd03ee002c771802500be00ec07780770e6e1cf43f587e901761e24188822501c6137426c903b205e0ffc48994770b3219dc25040b3804e002c7718f290166364401d80ef00ee1cdc0088194816740d4242821b030a2bba034d035004e0004818800b1dc604542b287990eaa36443b8876502d23ca423b819480af002c77181b7037e1cbc7364047836e4d52013d035206e009c02b8047016603b40348dce81f322643f987ba816740dc02b8025110d01a644e8e6c808f40dc02b8025110e002c771903700d2364401d80ef00ee1cdc3b687610e76011c0009031004e40bc2658065011e03b4736805301f23ca408981f302a6) (q (ReplayFast.packedGroup 6 0xea44388b312832125c27592d9128e09ec036817b04560904079806101d20d2c0a9908484833e9c1a58e5282f739ec55940c18b4e1c7c37b86b92232083c2df855b0b1215fc3578a8703a24ec48518245018205ea018c22f0b4e1c7c37b86b92232083c12081ad006209162c485a70d7215fca8c80db094d09062d38a87004608bc38f80cf0dee1ae488c820f27a216242bf9519078a2fbc0839258839f2aa450540db8b4e162426b84dd1485008e06d85890b4e55cc117951900461bdc26e80b714b5008ea8c85bf0b4e162435c857f00464b6205bc22f0b4e1c7405b82448047154401140db845e16fca8c81750b4e162412086b90dc2036c2bf91190582480c26b81cf21465064253855b04a2002c0bd42518b4e1ae4160890b0e4d05ee06785a70e3e0f2419583350ce209ec0bd424999be119466a4241845e546437b84dd016e169c38e85892ae60904122c20f136d090611795190dee137452d404580820114686423b9d22168a117c22f047608bc4858685187d08ee10480cf0b4e162437b86b90afe44640e083c901c2070411d85e6845f242c2d385890e3a1c7c35c86850d0e15fc88c822f0382179a0a9c20109a215044cb859e819f242c2d380cf02a608d45c782492a4a038a0a9d5190a0216fc2a8890b019e169c5ef85890d5e28e4a8c857702c1033e12085a70aee162407080cf01be091ca8c84d709ba054c50c42418b4e15dc2c483a50c72090451c82450afe094406f84d709c606b4a8c871f005e006c31283e129be358418242519472242c128425d9f7e3ee42328d7484a316242d38577048209142bf83a5094e00c40d68977019615a42d442458d721464713871c8483169c2c491190b06229c28b8776846733b434c418b963e062c58a42298cca1ef20ecc685171616c45ef418b9eb6026a0b0c5a709f2296c0c589b30b4e3f1c27d855d02c1062e594933282c3002c34181610f9209e44388f011d250586216887106f238ca079ce9d1d42185c738406da08a43cc30b90e2801701b4005858921d603cc00585890cde04642d3857e81e719bc89b80f2823314449cc40f38016162403694bd25b2176206bcf051e0611cc6944053942a127c506400b8452035c00585510cde1adc3009495047e058402940658d6e5302029c00b0dca035c2a882290cde002c35b86030c0245b411f842f10e21004a4a8e3b0aba08cc03686cf166209dc4608d3301e6060487f878f24ca2ffc57d400b845219bc06b855100a6180411f949500ca035c08c800b0e3a19bc029860101ae1544114823f085e180c9cc822922da08cc03686cf031634cc0c087a50d85062e33786cf29f24df20b0c11900cb154433794230d9e09dc90b83a505d1014e06b86cf0d7e15441148053264217a40b0829310e2035c2ae8b3104522bec06b85510aba026c58f8b09162a127c20c844321b9014e03280530cde182402a801900a2002c38e8233001601b4337818b07ae105c1ec81810a024a6c34a418b8cde035c14986cf05d20a0c1ee8c0e80cb01b411980d70aba1afc2f6801b00a619bc304827500aa17a402880650316212c114816100161b3c120809d07560ba4141833d013e2a8456e871d075a076457d4241846601b41ce81e79e4a49620c5d0ff0366060475e839f06f10196036866f0d9e062a029c01b0bd6035c2a8822900da19bc367952f00a601940c5d4f91b0a281c0f1406581ae15742f4805910e2014c2f582290aa254bc00d81610bda1afc119806d0cde062c354884b048201940d9418b81ae15742f4805910e22cc402985eb04521544a978161052617b4119806d0cde062c0c090ff0d3a079c079418b81ae04662ae837881e7275c50a8a0d1402046432380f281af19bc06b823f0d6e462c33780d7047e002c114801f0bd23bcc03685d7003a163c2c885db0466062c43894a50e5e54bc0c190ff04831a7444a418b81ae002c03685d70e1a00642ed84f905c208cc02a818b0ad20de211fd4ed0c05035e114866f001601b42eb858f0b22176c17082332846035c3008fe1292a09dc3e68183031608fc1bc40d780da08a4119800b0bae163c33794230d6e17ac2f6918b0bd23bcc2ff8d7115de176c776869d01ae2cc452b8b851722127c7af868f1be508fe6a8954125362f3206bc0d7013508ce114800b00da19bc36782330c06529435f86b7009a31cc9904233845219bc94e804b0d3614040424229801601b49134227854a3412106ce671cf20a8c68b42078a022e2a005cafd10e2002c2cb8b1f0caa2cc458a850b0cae026a0fdc6a31299002e33a800b24ae171c7f0405d802a53d2005c00b009321c44a5400b841a19d40fd887100922ef427c85010b5a499c103865516624b741bc805d001501260fd86cf0cde19d41a8820700da083456c85c70b8608549848048841b19d492b42078cde1e420ffd0070d2507ee33a8da283e34e6c8a5406d80da19bc36781f10ba6173c34d90a903f6463417c870e83f719bc0f885d30d36173c2e486cf1a9d07c6036866f0d9e07c42e585c5095a1a6c34983e7265e0be4a7a41f18cde07fc2e8820703e208342fc86cf0cde237c1d681fb0436195448b894b00421b5c11f42258042241446489bf1c1a268a106c66f03fe1744367820703e2237c03682e10d2a0be49f742078cde1b3c89c41ff82f21a4a0f8c2470466) (ReplayFast.packedGroup 6 0x4d8c0e280b1123d04be05288ac810f25249ea8087048a0294145808b011e02244958915115a02dc48f8509043e2092043c9490dc20914043808b011e04bc2c7854f1156165c0e9882f0ad624aa0e9c92f025e2524366858f27120914052828b01161e043e8891503a60e0448441d38116022445981c3038a086c058412f8116023c0978779231e074c122892a825f0914097892a83a74d8c2b6850b130904be48f89491282074a058c12f016109164a480a50516008c4568915016e4dbc10f87810efe210c3f283d1075a1f6c7db41d3814a0a2c48a83b1126a02e600580b68163163c9ee85511152549c39784a50bae3a7c48340a592920af405281eb0d9a1b8405894871d06129a058c0a50dc2022c047808d01620a047bb40b1814a02c436681d103a624bc38740b18dc2023c044808d050239fa052c08f0112023405283b3017202c41228e7f120e3edca9b9359005e0b5a122d48701620ecc05286cd051e1d343708fb7048a2c3a147c0b101720ecc8818a86816302e41d980a50116022404680b10422085c4838e392206464a058c3b3017202945c186e10d9a241c8d793df0af600bc36185b30112023c0468e7f01c213a4272859b016224ea05cc0a50112023c147808d1cfe0b2c483802703360ecc73b40b19d460a6473a40a587660bfc045808f011a0294058958105ee52247bb40b1923e24ac045808f26c9029649a80a505fe541c370808b011e0234a4489e51eed029617f837b0dc202941d482d90d9a02c405c80870116023c04681710ce20abca4492471eee3d8c1778f7d0ea60f1c1818f8485ff074c9da42bd8b224ed414588b709f6157448a891b11ea02240058935253e24ec2f0863f057a233a145c28b1292157417f428b851602dc4a4892b05fe155c2af8377070620a441089251236247c2cc947f093624ea1c1c08b011e4d8c88989848517252436686e1125e2d5445683bd11ea242414583b5121d0a2e0458089011a0d741c187cf0efe070c10d828a877b1b344978b55115a0bfc370808f234e157c492891f0cda246a1dac37707e90ece2c693b4847b01ac11e43b1a6de22b21d1c78f00a6280450884f121710e3e916830e870b441475a84b122110df6479811d12d50db61bc8c0e86d329344eb821f14e907e62ca81f886cf4814593422d8cfe08ca035c22d00d502ae10580aa844f440482682ab1bd1083610682271a060aac72d42278562089a1a5d21d1ac60c1a1a2c6cd0dc2102a031c0632a890d0655c8ad6863f0a7c773814f10e50c7668891b508d90c4e02c92d28613006c00f84a70f3d0ba60a78d6307d50b86589884685871b2451a413f805e04fc08f832285070a0c52042c18c7e287a15dccb51b1d0abe33882a5869e1a1c34a429388362f02147d3b503821634a644067a90e129a032c701075501862ab866f00c201942af8a2b00ce180414786bd0bbe28b420c8a25146e28b436f84431c9e462477f85970b32289c9cb8a30851f1bec37c8a470be229b2033c061145a1054515850722de20644098855103a28944688a3701361b7c5de84430df2179433a854b06d21ab2032c55f00ca19bc7548a2b2b1204cc0be817f02d605dc03389c3043e28a2141ca3d043e2712033c25d08ce1cbc0338443146d019e2758fbf1f3e35ac78e80211806200476b84751f52019c03a425d9ad20972032c55f0cde0ddc2ab86f51a5a019207ac1f501e909de03188a084cb18fc302426189c20702022c03b0089094655a86dc848b083c1c7424182ee38a2117c03d158d08763a588ee840f1b3c47141a58e1a0fca0cec3a90c6105ee3328bb082c335840d7415397762d4a07bc01b09ba0d4c1d28bcd034a3abc61e40f38a5a10b206dd5891b41033e69d8d49055e0aa469a8d6d1a6d02de498806d016e2a2459140b7816e036c0678b2681b702dc3708a332342191c57940cf8c8a28ca05bc0cf016e4dac57940b7958a026c2f280db164243e44228851016e28ca06dc60b019e1b84036950710fe117c5628a33050e2c345f88954819f2c9c36386d512da1ba2061c6652899030632080f680db21c459380c1164601b436480c3164101b60608b2310e22c9c94f806d0aae2c02036c0cf15aa250c562809b01822c8c5468871164e1b8c37c8b0d0a0e1b7c0618b210bc621a43e5885f00d9033e0608b23019e2c844c3841510e22c9c33785e9047e24c4a59929f0dc62a3404d86670df21b3484a898b236625f469f85051d862c02067c1eb01822c8c54689e3014217d44388b270dc628cc9b98279019e106c3268e67133a400a060ca330136030459095ab0c82495206bc70d27150306519866f10e22c9c37080c103d6035c579864715e62a344f180a10c162c3475484431d4e1cc40568101133a027a06bc87123422c9a060c871164e24c45de86750dc228cc04d85e5151a199c56a82bf0cb6217c4298b0d0182033e8d08af281831b6c3238618816f1524586406d988a3afca7740618cde261c10e847b08023beca504031874a0d4c6ee828c800b34c406b84b1000a34aa011c7f90b1200c43108023135608bca8c80db14b606740d380b70d5e0582018c031045e546448582068063002c2d3871f019e1bdc35c9119041e008c117803128e20f2419a831127e24c8c2df855b13564f3c9e885890afe480c54395190b6a158c2d180c11076))))) (q (q (q (ReplayFast.packedGroup 6 0x14341ae8b93029e2534a7483c31336261c0838acb20b2351436780b50e2e0272134c00b06ba0054342866f1726053c4a680fd07862b2c9dc40fd83e2002c38e866f002a266c1c0868f1d8e09a4304860101fa17b44354381801619bc1ae8b93002a1a140a7894d02c6002c1ae89870cde07c438e915b002a1a145c9814f129a1b3ca008381294a42548d98601013e1af430e85390aae2bec128828e870319bc941860883e319bc35b8600829f21d435d86a6802b19bc005835d172600541df8bf2813b094404e83cb0c562cc457d814f08860e0c0f883811bb23bdc687438188860e0401c803f1d390e06221838100ea215c55741f1a10a3a1c259908a802b520435b871903e21c6c1e1801500160d74337899b22b61d4c70383dd14a6303a1c1cb65176e2d4455682bf2031053e5059053029d0e0622185991bd6424403a904e86ff29bc53f8a69038e1e7453a435d81ba03841e0868712b50d463678e728697271c6ef8a2a867f45b4a4a8364810f35749084063810e018a07cc08701f108be043822e865f021c1974325810e479a18fc0870e49031604380c48637021c42043038e16180ca5985ed0d3906e60dc887c85ff0474598418f9ab20d2a0a7c1b7174e182c53483c3077e053c5a781b1031e2d8217bcb0515ae2a4436587a685e33c940c042e78c0e537a16acd1d115d0ade15e845f05aa0b9c1778833056d0bbe37086cd11aa0cac171957f27aa50dc8f042b785ce0cf416a82bd16362a2c31f866b2792213c3d18a31056e2b0a173d1ab05aa0af42fa82e70c7e2b8c545827910660bbc51842e785ce2c6a177c3431fd90b9e370918b05ce3f1c33f859d0d310b9e14a82e685d30d7419242e7857a0b9c16a883323560bbc1e382e9108a1f0c5618b1b15c628c442e8ad285df0af417382d5106617d413c8ed92356117c5f88f971fda402c7fe83cd16ea110c5b842e9a9462ecc5558d6514d90b9e326863f14d50b9610782111f6d0b5657e82d485c71b847e3867f19210b5615e82d5052a2c2c05b826516350b56496867105aa361c33882d5160e1a6a16ac2bd0bea4f5416a42d792ca50dc16b42d588be0b5457e948a85ab117c21686710d9a2bf46be82d3018e0434085810702021bac88a8e771ae204cc0bb837707922a3c2ca9511279e078a169c503287e344a041c083178d0a5614a8fc6857b21c415e42cbaa423bc2133d5070cde099cab2834f0d290af657882bd23422c7a15ec6e1163d0ad633794bb00161b3c7eb81eb0b2a1a9c35b897a855f146c3678edd0e510a3e04e862a84d319bca5d850d01ee2334386859507de25ec35b8c0481ef19bca5d850d1cd23544aa0828d2a0e2e5c07b87d483ab075416f82e3191d075662d82dd18b9070645d837f05be3f9a09cc139054e0acc82f41399c96426a08bc1bf0e861d64abb8135022e530c09c40a3810e07cc089908723ce1d8c3b287450f0e028c19f82228183418c82a84cd20c63cac7d190511dd2416c10085b705e102b6795816b20bd01b603686e51b021abc0ea8bcd07de358c1ab835104da1c7c9978b8b0b1a02b4060816b043206a416986e10dca1b4c0de80bd0c9218aa0decb3114762b34050946f063503060ea8bcd0d5e0fbc1ab86e51b0209b438f932f0b1a02b43478b8b0d1a0d440368d63067a1b8435b86bb10e22cc413493f5018221941358279236621cc3008ebb037a01bc0e087a11476091415a41c18f662a54a3782e681831adc301871f0d0a1b8437286b91e02070406082190b0e059c9019409092a148a060c6e11e021b9459893d103520b4c5668fdb050e03045b4426d8b5e16c456542698d5e0d5c37286b91ac61adc35d858b277e11149db932f163a09e438f8bab042216bc1348dc8840b1ae49e88e3083ab01b46c083e9048608c45c5871f0b5e038c1028c710d760e5c38f85af0dca1abc35c87c90b0a129c01981d4840b1b84036824304621b946c08b8b0e3e16bc071817d04720fa401186af0d72093c2b993b70f9209e4056887116623c04102831f03822b341438fd0840b0eec01781d585360b5419d406d9b021ae41f683eb021201b40ea83511be20a2c38f85870d0a24da0eac06d0dca0ba400083ed07d60424370826d03aa0814056827910e22cc47808287140a397a145c5af165507560848d810d7207545c58bf7159509b637081d390e22b32036c3eb07da360458b806d0b2e1c7c6c086851b5107165988b5102a6166408e406d8dc2074c51d86e50dc20ba400081d307da086c10286d3038a01b4122c2871599074e36986e50dc20fb410d8205038a151c05b406d8dc21b94598806d14ee2c6a0e2c2e9038a2c4437d8001023a1b1c0e984991435074e1439231169104765a7811d14d107165d28b47023a297a0e1d0c90c2642ca0e0ca051cc9035e337850d0a1e0704a5d8b8b03b236a42d880d683831c7c2d785b11b522b2c670412fa82629541cf8dc08163136c72a40a193d6028454a40a5813627ac58f8adb1b8e2a52047cb85172226d45c3408d8882111c577408b8ae20702044c00b0b29021e438808705162452043c08711ea233c097808b011202340e1877f0fca4862046c12f043e02dc046826d001624d2046c34301120234172808f0f6a1f8c90c408f825e0d0c044808d05ca1edc3bf936f0f62463c052808b011e086c05b80231256) (ReplayFast.packedGroup 6 0x29434987110d0a23346c08ce9046223eca2494f108be19d420a801510620474043800b057a04bc0b38219031a04ec5988aa3016e05145d794d5174505162f28452827702f41c2412f8cde34bc89990a9277204141ac80a50d6e180c0dd8875002a076c3498685119a36046748231289220c408e88a3114a06cc3c78c3113d5029689993b90cde42a43498685020a0d644668d8119d223eca2494f108fa108c02688311a5e005400586cf0e3a076410a812f05ae051483288712a0200245f0813b0149051684a82ae824f1b3c30486010d7a557a08ec66f00161584244808129ae182207ec17f231503360ff8694812f19bc49f869d010f1d3c5ee404fa6d60de443880150cde56245988087009e1ae435d86b7290208fc30181db257a06ec10281c90e22161c9a8857f1f661c34821839512ed013e9b588710cde56241bc8b3106fa047404393f5002a420438d871d0cea1a1c2d88ced277205b4674836d082a108c21492bd009e025c71089691d6e46645ae40978e3a19bc38d86870b6233b42568015001607ac5b7809703020d447d98d5a812f4f440ad9325005e3ab2043c3ad0cde5624438800b002a42041bc93f516620df404380cd01960dc4772918d19d207ac0598ce7212a12ac178408786f2005433793ef0d2a1a6c38b8b8b017e4a6c69c820f0b06161c2c686bd114a391a032c871001619bc02380150ac24e645ee89bd21021b3c9fa80650e361c743438b8b0b2e021c9dc816d19d21ccc6888b7f15de2e1c2839205153e3b0a043c71d0b2e4fd484084eb23e6041c04387330309021e38e859727ea15848408d71010e2604710836680cb011c2b08065019a025c34a869b0e2e47cc083935115f635c4043d16d02b6021a04bd00719d20b12032d3ef2851011e06591d12851005600a83b9288a058c00ac12701fa0054337800b0d9e543ca1480c7012e1444abd8017115e10ac0328be1008e00d204bc1270cde1a6c0059429020e1a5433f8675030e03f4367814520ca21c435e8b31012e0dfc36d8a68828b19bc093869b001650a408380fd030e00543679095131605142ff8d3f0dce3a3a0a2c66f024e262c84a801501fa002c34d8ec72852032c06386010d7a17b40a38be1274606bc3869009068d049e07e866f0016543c0fd81271d82109c6cf81430aaa12320a1c68f021a1c6c38c82170656381c83985b2824f049c0a7866f01fa0054a7a8017aa1e05142f68016824f050c0934017a0ca005c3004127844a19bc0b6812703c505b697480ff26621822093c00b01fa061c33781fb2a1e129c71790a9044a071c0f8814f149e05b409381b51686060447d8db082db164c28885850db20744674950a829f00540c3866f2a1e03f40fd84a7044a07c40a7858b0a2255ec2c288af00ca0eac1c4842b27f6081a0a7c66f001603f40fd8e2f0d2619fc0c3950f094e455c11281c7132209dc59881f10cea053c337950f01fa07ec253800b1c5e264413b869321520e8c5ff8e1f253a05b467486090bda45f43eb8d1e84ef02f49bd41f1812241cc43881f0844b19bc00580fd03f638bc349867f030e00541708329024e21c44a24223a53a23ec30441fb8d0a0e0a0f8c09303c608920e3c01506f2061e07e855882df0de4598811d0002054c0b781c708860a1c5a0416f996232b479a92c1129e2d0207ec6e5002a21c435b897b001619bca8786031de603f409e414f95de2e442f2808e827b1b943708b3106f235640e480010e2204de0e281c281fb1adc4bd86e50cde543c7798603047e1804370801510e22cc4839957b00ca00d412b83790fc21d440e440659bca019200ac66f13360054213842501fa1ae435d86b70c0606ec43a813d026e162cabd8a59029e42541dd413d8cde180c005929d1d1205b209bc66f01fa1adc30186e500160d74a12899b002a1aec0dd8875084e46d437086d30d7210ac05786cf212a06cc147813d0d261c4457d831d17fe14c40b58136827b266c1478b3103660d740fd91b52916056c09e85330a6205bc0e48b8d173505be598899b02de359c9848187135e365c57d8443039d061e0ab80bd06fd04f6763813d026e14dc0c189b907be299209bc99b236a4bdc1e5851d0a5a05f46b393092852039409b8241051e0dfa09bc88f138224844d7898d0082088c3c387830eba04dc76981131e263c444758276827b061c0c0852d23e6237c53240fd802a07c4337899b084a1b3c0fd8bdd027a162cabd8a5904423f5c0a783bb034e2b2c07e8bab005e1a542ff868710e20a643e391a7147504f609e83bf0d9e19bc00a842b03e2002c213838103f62f741ae813d07860ec41d983570d36041c4cd8e1f236a02bc99683f910e2469c44a43b386ae1a6c08385330a62359c28f43b181c62e2c1c1c5bd0d2504f600a800b03f607c4212842b0d9e1c6c38e86850b66085499690650bda2f8409e800883f7024c0fd438184d2031c06a9073119a3012134cc110d2a1a6c3438ba083e3109c337800b0d9e1af408c85150a52101429393b7023607c41ed8c0483e339440c18d6728961c720a7c66f25ea0f646f840fd884a29642c58d09044204a4a0483ba802b19bc4cd86cf002a162c28888af1fae34649cd86ec816b0154996409da08e352c6d040158cde182430086bd0bda21ac29c855701fa19bc00a82690c12002c0f88685119a)) (q (ReplayFast.packedGroup 6 0x30405286cf019e0332073c87127ea05ba067d16d292a1f344ce84150dc22fa4442820d01d6020c00289e70db6110c715918913dd00160df8004819b00940288d3d009e19bc00a93991a5e000ca4a884b072a1c342bf85970016001c0f58aa10239013e00380870cde52ec02740c1801601440f58015000e21c43d78a3b1fc23edc2cb80f514c2299c50d8a4b13c21be4333813080a300540438097000e21c40128003082a02943378d2f00a228ec7f080bb945e02d600580f480cb002c51f80611481014602881331fc20d149b58fb702ee165c2d8817d0176030403280b5158101968c98675019a2bdc56b83af00c9033604d85e5019a191c715903f075e2b42066cacf05d22a12060c0c115ba2b847158ae681832cdc0aa8b3d12aa2cea05dc0bb13f22aea05dcfb70b2e026c1a0812f016a0a1c1d782f6816b2af45648951157d01de5ad8b3516be38ac5b54065918629f4041814080a321c41bc8b31048a0002012c025000e21c4001866f1a5e021c00a800b0d9e42548d985ff080e04f4745845c804b001c43880a5012e002c33790650d6e07ec38d871d0d0e456c1ac869b01d628ec9b58502800f46ac0128003082a025c04380150cde002c36780512976143421488cd23f63604032848521524ee4071807729e6001c05e8b09016a06340de80b716aa0af486f83750b32414a05ac66f0006014403284850d260054a5d850d119a360485480e3000e02f45848231085247eca788025082a030415e82851026463c05a80bb043102d60b5815f11461e3c4f5400780a219bca5d850d119a36040018065090a42a40718075002a002c1188693277253c404392bd004a1054052809710e22c2400380b5018334e40ec85b1040a086205ac00b0cde021c04b80a500061054012805129764af428688cd29e2019400a84852772360485480e300ea21c4584800704620af41428813231e02d405dc597031502d610c816b000207148644007966208c40c693d104221c74003817707c603040368153050e0af4a6a8b4e80ef0ad40d486a280cb0144286866f2976000c21491fb29e2021c95e8025014a025c33c806500eb21c451d4065919a019405e8b31044e183c30990611b3a1a3c09c40659b02089c6ff905f21b6441475a8139064200e40738acb00ee07bc05d4051802a0094005856100a202f457d4051804a28ac00180a5012e00540324025a356021c337845f1d52000c0528097002a002c22f85611a225044012868f00a2033c880905f221a185c51b405188be0144032d1b1201d014605e8647166100962b086951b7a44940288139004901462b08a1723623a02006c1fb01c62e2c34a832b0e35000e043866f0c1246cc30086b71b3e511484a8be100a21b3c35e80b503f6029404b801500160194001845f1ae2027c2b0948b1c5e47cc099837704ba24cc08b813b028a365c22189fd1636283ca108a12800701943378609288a180484a8be100a21b3c35e86b7016a07ec0dd8d2f002a002c03a800d03f2000c38e825f04220e72001c66f0c021adc00a8065001601d40fd86cf0c121af405a9445212a2f84028800d03f22e540528097078e000c67680d6800719bc304944500ea180435b801500ca002c0fd86cf0d7a02d484a8be100a200340fc8b95019a021c69785ed1d7a0e1ca7891b31b3e029404b849113ba2bdc49e800317ea254a066c0cd231a17e434d400d83d603140068c52818b1c746028a2080eb01943378609288a180484a8be100a21b3c35e86b7016a06ec697800b10ea01d413480c5074e24cc0f1883b1c39031603a866f0c12002ca2286010d6e09a4032909517c2014436786bd016a07ec0528097002a165406b93b727720f641f18db30e3901d6005806506ba19bc6978609037621d41e586010d6e07eca789445212a2f8402880370d9e1af405a91b3014a025c0438cfd09fe33b45ef88cd016207bc10582150e36078c34780c50f52346c47e8075234222fc067c0bd147503164e08921135e263407489ad019e044c8e34065810e19bc30491b30c021adc6cf9445212a2f8402886cf0d7a02d40fd81bb014a34bc04b80150016049c032887516aa0c2406280d709fe076474640d79c5e47cc51587a913b9031622f8d711c5e15841bb81a480cb049c33786010d6e07eca7880870c1246cc6cf9445212a2f8402886cf0d7a02d405280970016013c02380650a0638bc8f9815b0266462c6a080d704ba031408b813b028a365c22189e6828b002c03089ce8277002c12080f4822f27841208a4b043e2982062c25d0cde180435b918b01ca1b3c0db89811dca1c8c08b8a2f1b2e04ec1e680c508822dca09dc2bb025f2b041438b10822f002c3378609288a180484a8be100a200dc03180f580c202da031c1f51b2e24844d78443087e2d2c06282bb00c6045a062c1f5062e03d43c480c481af28ac3d480d713b9049e33786010d6e07eca7880870c1246cc6cf9445212a2f8402886cf0d7a02d413580a5002a002c9dc8491013e0cf4755812726a21ccc54282eb13b9049e5158aa103f60b842cb826d023a035e4c081e3031a035a08eceab15ba1ccc05b813113b9035e56e8af7159e1f9c55e40a58cde029430086b7024d0296337913321524ee4349810511f61a141ac88cd1b02029408e80d707c601b208ec66f226642a49dc810506b2) (q (ReplayFast.packedGroup 6 0x1a6c3b38e9926d61f541bc812d1c8d009610a80cb2a0e19cca8f860929fa17ac6a1935503c20022002c069001619cc38683a904ce0114a8f86090d7a1adc002872f060a0d54347806101a20222002c673008a547c35b800b008e1c34a5986bd0bd64b8418183a90b2e4ca496186750e2e0d5417e806103de16c41058211000a20c40394005808e21c4a8f85df2966002c00293d507720de40128bff011d001633986092a3e177ca598069008e0b640398fe126d6508c3e680bb006e0d2c442820d000a10ec03183af13b5018e03b89f5024627da030c1fb2b1a0032022c50f0ce60be434d84db010e17a404195070d3a1b3c00386b729a6011c2ff85eb0d7a002c34a871707523ac4180870d00d20b64a1f8ec71c4603940838585267a350400b80d71fc202dc391804500c201945228070808b09740fa89210f5226bc022843d00c627d41d789f0810f19cc17c8695000e1b3c91e80870e221b0a043c67305f21a6c8999543082a028c02383a91d6213ac34a830104ea001c2cb950700161b3c16c86b9154e234c0908be91b4a044433f8299010621c40438fe1016e025c05d40a3801619cc17c86950e2e011c1d4869b1d62136c180806904ce1c34a8382d9012600a406880d3004216cc33f9073298a0a640e68d330d7a48f4899944306f2223c0ab80bb131a24843d489af14fa2444020843d075e22c2003c0070ce61afc30182f925861c3491e94190d2a1c5c46a80690106541c360800b06ca04a42c28ec6812f36e48cf8d4c8107011c9b5801790e2020a003c673054a028c57c801700d2001c33986bf04b6180a00bc6bf247a011c418811b06f2025a003c6bf247a028c33986bb054a2be403480a5000e005c19f40078d7e48f49db81830a5a0cfa002c007028238fc4f68af7050e0012052c673054a1aec0fd804726d61f540768379023e082c0c040a380d2541c0148364812f1afc33987d5023e0494723408786f2158430f8b3080e3018452540698742541c023800b0ce61b3c1528a8f10e2021c03486bf0d6e17ac2f4906b0bf607ec04480710e3a0f1c34f80ed160e4ee45d08101061e0c2c13993cf012e154c9ea89eb06f2240c0e28000812f002c436859480e30e84005807080d3021c438800b0ce6025c1e380690e2a07ec2d94069808e21c40438097078e19cc11f923d0c061b3c15283a12a0e002c7e380a303f61c64034868f1aae1d4c076810106161eac3618aa7264101a67e3923d0ce6002c0238871010e180c04b80a303f60f1c11f869b160e0294016806927aa10ba052d1a100d1028e09e8713226a1a4a04bd23d0ce6180c15280470016235404b871f0e3a1a1495e813c812f0e84a2f8673047e48f4301800b22b602345b3839908460bb4a14408d816208445584087810e1b3c54786bf0d6e0234a3085730e39023633986b707421afc8358089044217ac35e8993078e1c5c5838e0f277206ac13984fc81131a5438d8cb30e31021e33982a52a0e478491e80870cfe1132043d23d082a19cc301823f054a541c3678a8f132647841d0957b01160dec02382d900e63f849b586e1026620c40b581190f9a10bc11086c302fa00b41ad8bbd0176021c0448587112216c438b8b070732263453e892105e638dc4d78eef008210ec3a183cd0eda3db49f98f26811321ec1c9891c810f4dac00580b7013604bc37c8087050e17947278abe810f1be458289e704522bda039c87106f201cc5984083966235641bc807380022b341438a3a80e337042d9405186d22cc40a98287167e087c4f9404f8d4a559400e80a9071d011e1d28d51001619cc023804f179a01b407b8268809f011c1df8050808f354407783bf051a3544023800b0d9e1f24339899b01de0d7402791db0d521cbc173404780e20a34005835d06a635440238a650479011e6a8800b06ba0f0c4028795008e002c339803080e31b3c04487c880a335441e083c3100a1b3c3e4812b13260a34023804f86a638d40f24047a9be476c6fc40079d3639bc1558d0a800b364c81f94ff2079000e0288047000a0eb40038003082a19bc6978097010e00540388073102a45bc041815d16722a640278b4481070a1c0008379068a4dac7158aec80e701c40238051000a0eb4003887100061054052866f1a5e025c04380150fbe1fdc40f80b900e60a1c0008379068a4dac7158a8528a22b72039c07302663f841a2936b02fa020c59b8b3902aa110ca3f910f0b6e3efa041c3cf28a20cf477c8a9680e72a74a288b3e80e3011c4388a3b016a3f82028c047000a0eb400388710016000c20a8087002a2cc47f080510fbe01c40308a7280e32b9ca288a9080a320548b78b04808f021c5888007010e025c438802526d63f843378d2f068a04cc00283ad0006029400a8a2f008e057459d8a9b169a013e1a186670191011e577864702fa05dc143862701b602b47748fa3011a01c42348073022607cc192905b062250448038e790482028c814402586f20bfa002c007000602943378d2f012e021c00a800b0d9e009402881eb1a7a24044ce80c1009e3aa43e69399292a45b4023884b02b60e54386857f0b2e38b407386e117d2221410680eb01060334577800513c103360058087012e001c01280511a7a013c3378ea9000600548b6804702b64e64697949510960e54386857f0b2e039c48081eb1c5a) (ReplayFast.packedGroup 6 0x309461081f7104e0a7c61340578e0a1c1c3818cdf19aa30dc02b8b6c81b7010c64d8c9d1852303402bc4d10a82015a05fc0bf01b6117c062805f008633d46518cc519b603c418b820309a20c6c39b877b19ed039602187030d2902fe67b80db017213dc27f845f018a010c38180210d2a4a6c05f8c3319ea328c62a8cdb056636d4008873681b7031405c847901b6334467b80430e061a5419c802119da07bc1078ca30e0a1acc2c09163007e010c381869519ea3394266832f02b2321a06dc6af0e39033ea21929a819b031405c80cd1976036c62680cf197213fc0218c9700be1c0c23f8695197a32bc01082b309a24a6c07c8ca8819f031436786d1019d036e2a180cd819a32ea06bc42d19a5033661580c50172035c2a08cb9195e11fcaa180cc81af02e406280d700861b343688cb9192e158423f8485197a32bc65582b31069035e36786d109f6033e21680cd80e6390c65540c597ae2f640628bc5040202e4064845f08fe12145ea8bd30a82134497387f122a6538c7268bc281931b4436686cf085a020c5e940c597a205ac5eb40c19996333c2348bd2817712bc64f40b9808632da05ac0b501722f241538c5881730ab415040b580862f3c62e82a318e902a602181d517da2f9c16d8bea814b042c59940778c262cc202ec63d22ad016602c86cf0da2569a021c0770152017403986cf0d9a010c05e8dfc80ef017405280770ed22f6a052c07700ba1ac435780a527822f6c00f913c814b02d402e940119be1a3c05240b580ee017436786cd016a1a0c6c440b580ee017436786b10d5e1b343198575016a2f6c05e804304f23c045e440b5820a021400f862c80ef02d402e86b10d5e01dc968911500661a3c14b863280ef010c368805d0d9a1b3c216827900ee026404b8772816b017403986cf0da210b4037c06f01560922054c6cf05b209e405440ad99a211c467b40ab81560edc5ea40ab88c611ac5e9407780ba01cc0558cf318022274ada8bdb1abe01da055c05d00e61b3c36680bd1e022f9c634889d203902a616c805d0d9a1b44367842d10e23c044a38c62814b01cc36786d119e6118472440878d9e1b34368808390e2251a02ec0830e0e1ad48358091003202540158f4900b9020e438808710e2020c36786cd0e06010c13c8f0118ca1bac36687031662562476840878086021a041c8710e0a1b3c35786cd0e06020c0218357173a09e478081fb119a0224375871d0fa631840ac8c2318b20dac56640838106043407f92950d9e1b3402182791e0231a463384b117cd020e0418c8d0d5e038c195832d0e35020e64680e10105028e36786cd04f2064a04bc8711e01023e084824a810f1b3c3668f0a810721e4273893880ef11bc66a407380e600142d1407390e22bea038c671075248bc3a9406d90e22c22004c8710011019600b944e80c717842f28bbe80131b84584806500c6002459640638dc228ec3728b3100c62c52032c6e1162a28ec3728b3100062cb4031c5e10c8209c2022c0090005010636089272b824da200bc3bf2a4235e41218bf9077e005c1cf806c802f0efc6bc82430472091ca9080410d7621d475286ab035e038c0178a65002e0b42020c3bf1af20e7ca09871b0e5a02aa01bc8bb03822464742403584f20622012d1730ddd005e5c59378800f0efc46e8ef105962ea2002c0030016011c01a86b7231601a400380050abe522c1a34005806a1adc37a8017000e19cc9dc8223000a541c2f4869d231602e40be82910175005e01a86b72341001600293b905f600d400386b70dea462c023817717f5001601a86b7000a4ee417c93b72316002c2ab8594800b00d435b86730d7a264c002806904ce42fc1aa8007004a024c00b81a70019001601a86b70d7e1af4367870d000a39f42c0857f1daa495c9dc84e305ca2c1a01ad5070ce6180c91e823f00d200d438683a905f21a6c01b80410126011446994190afd011617281b0808300dc3398603006a0be491e869b22660c043868069047e541c16c804500ca3f8434a8c170d9e02ec4cf8241135e1bc40be81770d862634490836500823bbc088806280cb1a6c89986950d9e1ae436093d9080a462c37a8407017605f40888c17048226344d789211dde0104031c7470eba04d2022ce7d171100de0028035806a01a4339923d26d608fc367842f0dc24df201ac673006a428c2ac4035a47a14b47f040178bd6541c3398273006a350c3044009808e001c7e380170011009670791370b0d0026023806906f221c40039507001652cca8f8b3105361af435b85eb00021c741a38d9f041e383c09b40078a4a01a413380050ce60024003951f15060c1c35b81fb160d001e0048005276e19cc152800701220bec34d8ced0ecd001e004806904ce0014023800b0ce60c2c01280070b66136c0a54007800a4edc00380470d9e15bc36186e1002d0096339806904ce001418583550012541c34e82a5000e011c00586b70bfe07ec00685b30c9641cc4c994430016092c0148d33004a1a3c1e4871a804b1b3c20588ed0e2e005c9b5821d1169002603495070ce6099c00293b7000e011c06880df0b62082c1088215042e44ec438802504ea00dc18580450d6e17ac2ff808900121a3c1b68fe102ee04ca022d507008e002c367923d257a04f45f486c322c22a9c0628594806f4edc023867305f6)))) (q (q (ReplayFast.packedGroup 6 0x90c1a986712851001eaa0867106a61a6c1d28d5106a619c427b84ff172e2f3401f8de7009e0b24003403f874a00fc03581dd17525442097c151061d04b64388b2c81af21c406b406390e2018a028c87100a100d64388034814321c4050412b90e20712093c87106f90496438818a824321c40e740b390e202ca029c87100a5047e4388b30823b21c4502411b90e22a8a08cc8710bf9045e4388be2822721c43fd411190e22662086c871169d04264388b1481ff21c457540fb90e22b6a07cc871154903de438890481eb21c45a940f190e22922077c871144503b64388a0881d321c40238f8881cf21c47c440e580e6516c34788ee81b7118c2358d95055236da04ec09d00e6027c6f185c7287e040400289af01d618f496c84b31be902766cb807301d611ac23280050626382404e40ab8dc20b8c46a8fc70cfe0cd402e80ab117a139403d40278616009c0f140d9877e355206bc8d50e3a1c6c59885970cea195a067c00504f103360d0848f00e503260718b251bc1007e00f83650a3600f2062c7091cb101de28985ef00ed003e00784568183003c76e40bf801e102a05ec00f0dfd02ee00780fa8173003c5d640b5801e384a056c00f1a4502ae00782128153003c1b740a3801e248a043c00f118101f600787b880f7003c1b94079801e2fa203bc00f0c7501be007937c80c3003c1c5405d801e55fa02cc00f29f1015e00782628087003c8ac403f801e1c3a01ec00f0d85007e00e801f0be500ee00793a3256500e66ed90c4804b003c5474011802221c458f4011800a0adc58c400f801e004401d802502fe1e4c43880b9090200e201dc025001e010c381803b09161a6a01dc87100861b3c38386cd0e0600ec63580391e024874183403b804a003c24080b88073321c67b86b10d5e1b3466d863700ed009600780430e0e1c0c01c8a93004900e6ad4800e804b003c008817f007e31aa008c00f0086004465c848b196d004600886cd0da2158465c40118d9e1b3436880b909f601cc65e842d195602f45cf400f8072009400786b10d5e015c31b845f0022165c02187050d6a1c1c36686d10e061acc05c84fb0eb600ec1cb88710e3600f45988ab70cea1a1c2c28af9057a0fbc02c865712d1016601d86af0d9a003c35880570c6e21c45988cc318fa184c664403d8076004401280b909f61d6c27f86af0e3639aca64403b8022009405c84fb0eb613fc26d803900861c1436786af0e0e1b3438186b3042e338c59285b310e2161496c803306f2225c0514039802207f401c8093004a004402187030d361a5427f8333016100e600786b10d5e015c31b86cd00722f545e5805f17b500e638386b50022039438b839500ba02e40498011004a13fc058831119e21214108805708be010c36787070e06016444b80b500725044054905d194500e601d8039007a2f9c9828c0a80bb015c030806f00f2017463f40798d9a0a9c03a406f8086328405d8c9a80c30044108802501ca024c5dc405f8c260b3a02bc025017213ec00880430d5e1c1c366870310e21d6c375887f053e007412b8307249e02a454a403f8d9e1b3404b400f8086003c01287031cae1a6a007c011004a117c021870300ae02e423c86950e2e003c6608c9b185a5684078806f004211d403e8c7f0e7e0cdc3e08af91132313a007c0430e061a5402f8ca7001e0ac41558c5d2b6631d2007c057004a010c02f8c2900221c0c34a8717193200fc22f807b0e6e1d848ee806118ea4cd4007814c80bf00fc008802500861c0c34a871708be03c4037805f00f101be159806e80bf1cfc02b80b900be0186021870302b21a5202fc7c100861c0c34a802509fe004402f8c8b18fa008444c80611895017e01f802508be010c367823705b2017c015801904fe232a02fc7c101e20c541a683cb00861c0c34a802509fe004402f889908ea3084030c20b1715017e36683791951017664184af1909015e0218cb70022085401287050d5e1c0c35984ff09f60182012c0c900220094043805725ae334202bc0110086200c2e38cb6804b01cc00885970d9e1b34368842d0156373402b846f08ca2e7c66c85c7004a2e6202bc0730d9e1b442168dcd00221b3406085c70ac1004636786d1018a0044039805700ba10b46e6405d80ae004403980c5015a550c05c405780221b3c368842d017203340088057018a017436886cf00e611c423280430e06017c34a8cdf069201be15382ad191656cc637405f8086329a02ec6cd0da21584037805d099a4a54666405d82fa313c03784f90a02010c64d805f00ba335c66a8021056603e4660833901c6083c6208289199a159441b8177182501760fb8043193603c43678319045e0174631406f80de01ca02bc011018a33e403986cf0da211c406b4011819a031402f80b900861b14381845f09fe02fc23f84850d2a00446528cd319ba33e4078803f07ee4d0c01082b30e6e1ce439f873b0ec21f0442c865300ae30d40bb817d1836315c08980d903e62264843831f198e1b7c29f824d06be0ce414c8ced1912083c18a8255188e2b944bf879880af010c65280cf198e22640b28c568023010c3818695090a11fc22f816b02ee05f406d80f100ae1dec01082b30e7a1cfc3e088590ca600446178c1518a22264661833919da083c0dc8c4280231dec39d873701e2017c26887ff0022) (q (ReplayFast.packedGroup 6 0x516a025c671000e4de434b834f16ed011e0038005085a001c370800523161bd4022c17f1c8100c600386e104420014010809501723f341408a0313ca146428b85110ce20d1400e8259058e00c48c98fb70b6215bc2bd8b07033a4b140a482f5086a4b0c0ce8095160e032416c86e1000a00845d4810719da462c3e38073069237dc7668d008073272c4e489d513a223144e94031800e1b8405c828113ca0b1c04a825900622ddc38b93cf1dca00740108a03068a19c42888517000a019c21a85830e1a1634027868f2342021472040318dc208845cb86a902020a32011c0f504ca0432003c0450042047c096921f0cd2008c04b800700ea074c07d80ff0dfa1f12011c12d0cd2008408f85e100ea03ec3208c92804319fc01188d5004256dc14a8689045a0efc3728fc70d32136c64880bd117a0172010c67f0046368c67580230cfe1a64018802b003209fc01080d5018e024404a80230dca002c2818013234203da01bcfdf1cc20b747f4403180461b9446a82950cfe09e4018849b012e00dc1198b95066a0cc4ab18fd9013603bc15f80f0806f00c4039849b012e04b413c80231f8e19fc0058699287e35f40808e5f1ff21934077811d176a00da018c03101560de2018d36b06f1008e37280232342012401188d51f8e19fc0058a8900620d5c13688cd08a24cdc340403191aa3f1c375832b001600c48ad88c68063008c544800b0dd61c245ee81130cfe23547e38ae926520cac1d686e5052a0a2c2d78ce904f2025c91180390502026c096803101361be490f812d082a107c2488495252a011c7fd817703d9011e16a80588073002c054802d86f2028472f4023852a3f1c039802317ba00b42d78b070156044c09680970136106c018c5e300d500b60118bdd00e6004437d802d0cc219c4055809b012e04b42f18292805b23547e3802315d22572011c02305de0122011c0d50016031c281802d0cfe455c34988bd0e12531200dc0090e39002e018800915fa002c09686690046004404d85e3093e046c00d87190b2e159c414882b1092205c4038861018600e403980830cb243e425e8eb9023e0b7c6e2828501f100e6011801115fa026c018811b0012006c38c859701ae548c005812d00721074036403989f6008464a8699065613d200dcafd0046004404d80310012127c08d80d7001604b433a867f0e2e448c08f885f1092196403984fb0ab6006a018c02300222bf4005812d0b1e00c433a86870cfe047c04d85e1093e448c42f88490cb201cc799854d0b2e1c440918111032d00c657e800b025a19a401180110df6487c0188f330b2e224c416812480632bf4005812d00e6106c01886710046004404d849f0cd21bec90f853d00721c642cb8893225620242858121097900e60398afd0046004437d800b025a1b9430d811e8063026c57e8031000e00e2018c0230022127c57e800b025a011c372811f0f2200c2023c02300222bf438d804b008e258c98b8978808f047c24f804680971c6c0118e012a46004457e800b1c7a04b4039841b093e09e404b90011d724b2c4268077200a2024218817b009a11a46c140398046004457e809b093e002c096807b0e3600e44b180730096106c6e287dc80f72bf4372811f009613ec79984bf12f216ac5288379024e2c1a025c11f008f002c096803180e6465c73d401b82f21c62006c039000e19c41d08047001a026c03483c70aa600c4183830d1c2233fc6cd801b03cd00c61d086712af6154c096826b00621b0435d8363010e105420d80730aaa02ec29c4031874201ea006c3a10ce2011c018830706aa2a0c0064031808e00c401c83ad000e09ac1e38009013601a407386f901320e840038671014a26240ad80c104fa0de402a804b030102961b1819e813304b4840872100b101ee0b0839a80b30164580400d878e00240064047808e0d541c683a10ce201ec03994bb0d3d01ee04d8069025a106c3ee845f1b8a1a0a02ccadf212e03b2023c04700e601a4096841b00b2026c1c68331012a00c41d086710132029467f83c72af610b4004875304421584080807b019902961d08170813319c4187826b010f178c331806b8df22f0202cc09b008e01a409685e300e60ae41d086710022030c20d805910be0264424812e80b3178c331849f0186106c21b4047813601a409685e30cc6487c1c88331012a0ae404d896f20ea19d434c8c7109fe381c531803f893e0042013c2f304fa01540134031807e00c4338805907422d5c85f8b7b0d3500c601f8671074202b4008800b025a12ec012826f0572026c34d84eb09f6020c63886751d2e00c4431403f80160e841e3804714e22c1a01cc3ad041200e401f83a1069e0d5419e821b000e012407f80e307a61f94084883f008e023c05b81710b760042023d5230976002201fc0390412001c9f84039800e0de4338869b0412001c01c810b04960ea472e85f919d500e61298039020613ec27c80a525060c140e58cfe807319c412984fb09f2174c34a80730bf236ac01c40078ce20e9400380871aa20d4c1469541217e13e4280833301c608d40ef804e806320240bd400786a619c434d803f008e001c041812d06a619c404d80e90bc6550401894290cea0ae4080865b12c21aa201fc3a509760d4c338869b007e001c1a98671077e00c4a14836102021aa201fcbcd000e) (ReplayFast.packedGroup 6 0xec04b83791fe63fe402f800080774f549b5842c8027000c002800f16c621d4010887f172a002c0f5870b20d6402470c839500260eb411080e3007604140228379017e4f549b5823a80771c2c8358b95001e001470c8021001607ac0019009002608840718b63072a0eb4330887510fe1a6401e80bf00fe07ac01d899d1c8100ae00e8dc11715007638c871d078e2e2a007c033005600745ca80050042002c14e8003001e1c64a0993190e3a0eb41e38b8b007a1a6c674804506f2462c2ab91a108660102022c2790dea339c90f8113016500f6002800b000609e40108b95053a07ac330868d015e00ec02186f52ac600f2021c0fd06f100ee13c810f01d60b0c059918b02fa1bd2007c003172a00ac005800503d600ec1e383bf0e2e1a6404794eb19d2003a01ed21f016500ee00581eb0e3600f4385803a807b00cc00e839500c22d9a01dc0050d36000c5ca839f06b24744082802b095a003e019802f004202fc0ad8e41275e4b1c9b59258801b19e40eb8072800b0014010800d172a0a72006c00500420a7c35d800d0e161152006c00500425622002c021001600341e38005074201a40078d73015231240cd948b06b61aec58183990e360ae433a936b0073026c01bc0110df6047c096806304a2046c8468e96801f00141d0800d078e037c005800f291600dc34781430e3e1aec6e04037874219c41e380690196008434a86a50cea0ae401c8fb7006d00e633a80210e221bcc01bc11f0136487c03180e712dd003e005800d078e001401280090e3a16c42ca4005806e4f5401b86e10dea462c0bb800d078e00dc7db85b100720b94370802101be462c98e81e91db20b2c00581eb001e001458180110df61b848c584eb0016157c01d89e92b56235c4ef8f60807709e40758073007609743918043050635dc1b58d34807709e4075872f093a270a01bc0030042003401c803d078e003c01b870d001607ac31080450e22094406580d101ba02c410585970022047c04d85e5025a487c04b803f26ea029c13d839d1b3e3bd4360835b00aa00ec08d925512fe2fd402940458e3a002400a8279007d00de06e803726ea00fe0758074807b0f1c06580dd01a21c7c67080b10f3500e600683c70d1e1c7c34880d101121aec06580dd0071003e00683c701960374068800f0d221a3c044871f0d7600e6058839d1d4a0452007c00d078e003c370918b113e3eda01bc3c701ba1e6c1088dac801f000c006800b078e037401b870d001e1e6c0d48211003236b201bd48b0902122c24383c701960374068862109520064018871d01620e74040841280631ae429a80088033026c16580dd26ea025c1bc9563022e3fd2006c00b001a034c0708687172a0f1435b80090e3e16cc04d858b1afa00dc012897b0032009e34383c50e3e464c0058327032a09e404b8379049e3fea00ccb9500121a1c1e2833b059a1692006c021001600646768073006e00c43388069004a00f4a1486950216040408386751b1a031415c826b001a009c08f809b025a18fc42d402784d601cc010800b0dc2462c37a8fb725ba009c0798039007e15cc0094027801602a473b400d804a19c40059429020203141358d8d05720e841c786950cea041c085806900e60084389800d279e0e348c586f517e200fc0228027007300e404d4045a70201e201cc25d0f5a00e442d403f80e600fc21681771bed00fe297852d1bed00f656c868f1dae003438f4037877e005c7788a65159500c6018801919da00dc76b809b001607ac01086f9007a279c002800b03d601cc06780eb13a2235c31f9254807b00144ef800b00422fc413c80eb058600f49ea8073069210b40218d7e802706bc88e8129002500f60c889e909da56aa01bc01919da01cc010811f0136000c096863f012e4952018c00b003233b4010810717162fbca1f92cf05a61c6408f809b00123d7c437803e8033007c00c88310091007e03483a114e1006604a809301b2401c00c802b119609fc0028048801f022c2544007800e1b848c586f502fe001c3708021000a003c018800b006e3b149b5807317e2007c01e4043808611ac232900280873ffc238900a803f01bc6e58433292a007a01ec2d3013d00c600386e10062462a01bd1ab000d004e8bf803c801f001c37091a1000e1b848c580070dc2003c110800b008a004c8c989b1006e1bd434c82d306ee3b9201bcacb27e100c62ab80068027001c2ab80128053015c43f40138d0e011401080070dc22fc4039800f00620884002800b085a00a407189cd04f21bd4021817702fe0ddc0be816b1c5e040402d80eb1dca2d641a48723008e01f40db804f11d2004c025846b034600da027cd0105822872025c8e90456004c235836b2081011e0f18df713850116003800b18da522c021c0070dc21bd48c58005085a0084020cbf1008900a60038005085a1b84010800b0056006401480c706ca02d41698073010a027a01cc04b1d95003e00386e10042011c0208039001e4c7a020d36b000d00e6023800b008219c401880070dc20884002802100e60b4ca45842d1c5e35f48f980c7020e04040389511060a010ca1283471ae21bd40bb8d61035a37dc01c8073013a012e06d8d96808f010400386e10042012c9b5804f008d010600386e1000a00842a985110b1631b403e8d530b020104684404f801e))) (q (ReplayFast.packedGroup 4 0x44a7586a310ea06bc0178b628023098445c400f800a00840078011063a01ca008c0030d72002c0048005001e003434987090a6e1b840f593290136005490f8021023e1aec712886f002221dc70a400d80421a14006400f80061b84024800f000a000c04d8009002a1ae438480310a6e004c34c810502e60194013835880271c2c00580030012005437086bb03d61a1438887130d1a50244378395072e04fc4708019035d003e00290a90d261a6c3428ce9001e0e7c8e8400f80061c4c33a800f000a002400a86e1022604b404d86bb004238641ca803305723a5c42f88490026105404b811880271234072400f8016000c00486bb0d7200140f58021125200c49df85390e121c34191869300663aea001c021001e1b04014800b000a07ac0018279005a005c01a803b0026264401f403ba3161bd49b5803b0081005e3848017014500d6398827900861bd401a811f025a025c320811d1cbd00b65ca800503f61a6c01e94f523a233a4005800503d62e54010800f0d8200a434d803d005a488c0018e410076004a01ec0050d362e541df86a328260d5c6bc808c805b000c13c802100164634016809706f23e4c0288000805b00849b58e62802709e404b802c801f008405f8b95000a003c5b1887500261a6c1ac8105000609e4010887f1c82) (q (ReplayFast.packedGroup 3 0xc00f80050ce21a4c342869b160e0f1c1aa8675215201a41d0828d004200040048b0300560074021835b011a1bd41cc809b057200da000c003000a19c434d83a10042002c00f86930d0a2c1c0c78355051a31249ea811f01360de432e8cff00020db4095804d125223dc21081990385000e00280210016000c35c80090dc2005408f812d001e00442aa801300e618fc0bf816902ea14ec38480230d261a6c38987692b0d00460078003001215540018009002a0014010801108b63904009c0030dc21054010811f0012005409680730c7e026c37c81131c350046002800300161aec35c81eb01be1a1434c86930e12) (ReplayFast.packedGroup 2 0xe00140018671004a007c349869b0d0a2c1c1e380010b1616c400d400180060014338869300d200940108001001a00242968e410aaa3742004c0050006007c33886930d0a1a6c58383c706aa19d48548069074200840048b03005600741ad808d07320ae401d80388003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37702 : (runProg 6 (evenMask 217) (s37702,get4 s37702 0) p37702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h46 h64 h76 h84 h90 h91 h102 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7540,(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z6094 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),(R Z6880 u44 44),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u76 Z182 76),Z3861,Z7698,(R u76 Z182 76)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5193 u26 26) u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1851,Z6422,Z1851,Z1851⟩,⟨(R u120 Z2857 120),(R Z6978 u44 44),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4236,(R (R Z7828 u44 44) u116 116),(R u71 Z364 71)⟩,⟨Z1119,(R (R Z5375 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u120 Z2076 120),Z6716,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7156 u116 116),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4496,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1470 u30 30),(R Z5674 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2344 u125 125),Z6799,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,(R Z7359 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,Z7579,(R u65 Z24 65)⟩,⟨Z778,(R (R Z5069 u84 84) u117 117),Z778,Z778⟩,⟨Z1740,Z6174,Z1740,Z1740⟩,⟨Z2639,(R Z6897 u44 44),Z2639,Z2639⟩⟩,⟨⟨(R u38 Z267 38),(R Z3914 u91 91),(R (R Z7739 u28 28) u116 116),(R u38 Z267 38)⟩,⟨Z971,(R Z5254 u117 117),Z971,Z971⟩,⟨Z1897,Z6514,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z7015,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4276 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R (R Z5397 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6737,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3317,Z7202,Z3317,Z3317⟩⟩,⟨⟨Z632,Z4642,Z632,Z632⟩,⟨(R u126 Z1535 126),(R Z5779 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u63 63),(R Z6816 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3509,Z7418,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7605,(R u1 Z40 1)⟩,⟨Z800,(R (R Z5095 u84 84) u91 91),Z800,Z800⟩,⟨Z1771,Z6262,Z1771,Z1771⟩,⟨Z2670,Z6924,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),Z4102,(R (R Z7761 u28 28) u116 116),(R u7 Z315 7)⟩,⟨Z1044,(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),Z1044,Z1044⟩,⟨Z1977,Z6570,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7058 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1187,(R Z5452 u91 91),Z1187,Z1187⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4904 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),(R Z5864 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2481,(R Z6837 u116 116),Z2481,Z2481⟩,⟨Z3550,(R Z7479 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R Z7629 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5158 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z6366,Z1819,Z1819⟩,⟨Z2772,Z6952,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4154 u84 84) u107 107),(R Z7799 u44 44),(R u71 Z332 71)⟩,⟨Z1083,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1083,Z1083⟩,⟨(R u71 Z2018 71),Z6650,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7096,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4344 u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),(R Z5557 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u107 107),Z6781,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3422,Z7300,Z3422,Z3422⟩⟩,⟨⟨Z696,(R (R (R Z4943 u26 26) u90 90) u107 107),Z696,Z696⟩,⟨Z1640,Z6031,Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7506,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7548 u44 44),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z5019,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6110,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z6885,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z7710 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R (R (R Z5199 u26 26) u90 90) u107 107),Z928,Z928⟩,⟨Z1859,Z6438,Z1859,Z1859⟩,⟨(R u127 Z2869 127),(R Z6988 u44 44),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4255 u26 26) u90 90) u91 91),(R (R Z7844 u44 44) u116 116),(R u71 Z368 71)⟩,⟨Z1125,(R (R Z5380 u26 26) u90 90),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z6720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),(R Z7165 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4570,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1479,Z5693,Z1479,Z1479⟩,⟨(R u126 Z2377 126),(R Z6804 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z7378,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7586 u116 116),(R u65 Z28 65)⟩,⟨(R Z783 u12 12),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1754,Z6190,Z1754,Z1754⟩,⟨Z2656,Z6901,Z2656,Z2656⟩⟩,⟨⟨(R Z295 u102 102),(R Z4052 u84 84),(R (R Z7744 u28 28) u44 44),(R Z295 u102 102)⟩,⟨Z977,(R Z5283 u107 107),Z977,Z977⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6534 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2946 57),(R Z7023 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4282 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,Z6742,Z2167,Z2167⟩,⟨Z3322,(R Z7217 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z641,(R Z4658 u117 117),Z641,Z641⟩,⟨(R u126 Z1546 126),(R Z5796 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2431,Z6821,Z2431,Z2431⟩,⟨Z3521,Z7437,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,Z7612,(R u65 Z63 65)⟩,⟨Z804,(R Z5113 u84 84),Z804,Z804⟩,⟨Z1787,Z6294,Z1787,Z1787⟩,⟨Z2680,Z6932,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R (R Z7766 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1051,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z6594 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7062,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4307 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1205 u56 56),(R (R Z5474 u91 91) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2212 u44 44),(R Z6762 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3376,(R Z7276 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z679,(R Z4911 u84 84),Z679,Z679⟩,⟨(R Z1600 u91 91),Z5974,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2487,(R Z6843 u28 28),Z2487,Z2487⟩,⟨Z3591,Z7490,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z7636,(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R (R Z5163 u84 84) u107 107),Z859,Z859⟩,⟨Z1825,Z6382,Z1825,Z1825⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6959,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4168 u84 84),(R Z7810 u116 116),(R u7 Z336 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),Z6662,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7105 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4362 u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1355,Z5575,Z1355,Z1355⟩,⟨(R Z2318 u46 46),Z6785,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z7309,Z3428,Z3428⟩⟩,⟨⟨Z702,(R (R (R Z4948 u26 26) u90 90) u117 117),Z702,Z702⟩,⟨Z1649,Z6050,Z1649,Z1649⟩,⟨(R u121 Z2535 121),(R Z6865 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7515,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R Z7564 u116 116),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6134,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6889,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,Z7715,(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,(R (R Z5203 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1867 u116 116),(R Z6454 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2920 120),(R Z6996 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z387,(R (R Z4260 u26 26) u90 90),Z387,Z387⟩,⟨Z1129,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3254 127),Z7175,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z620,(R Z4602 u107 107),Z620,Z620⟩,⟨Z1487,(R Z5703 u117 117),Z1487,Z1487⟩,⟨(R u126 Z2390 126),(R Z6808 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,Z7399,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R Z7591 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z790 76),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1761 u102 102),Z6214,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2660 u116 116),(R Z6907 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4064 u91 91),(R (R Z7750 u28 28) u44 44),(R u7 Z302 7)⟩,⟨Z986,(R Z5299 u117 117),Z986,Z986⟩,⟨(R u38 Z1928 38),(R Z6543 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2951 121),(R Z7029 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z447,(R (R Z4288 u26 26) u90 90),Z447,Z447⟩,⟨(R u71 Z1169 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z6746 u116 116),Z2177,Z2177⟩,⟨Z3328,Z7240,Z3328,Z3328⟩⟩,⟨⟨Z649,Z4676,Z649,Z649⟩,⟨Z1555,(R Z5824 u117 117),Z1555,Z1555⟩,⟨(R u127 Z2443 127),(R Z6825 u44 44),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3527,(R (R Z7451 u28 28) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R Z7616 u116 116),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),(R Z5132 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z6322,Z1797,Z1797⟩,⟨(R Z2689 u56 56),Z6937,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7774 u116 116),(R u71 Z324 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z6614 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7070,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z512,(R Z4322 u91 91),Z512,Z512⟩,⟨(R u120 Z1217 120),(R Z5486 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2281 76),Z6767,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3385,(R (R Z7288 u44 44) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z686,(R Z4915 u84 84),Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5990 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6848,Z2495,Z2495⟩,⟨Z3596,(R Z7497 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z157,Z3833,(R (R Z7650 u28 28) u116 116),Z157⟩,⟨Z887,(R Z5172 u84 84),Z887,Z887⟩,⟨Z1834,Z6398,Z1834,Z1834⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6963,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),(R Z7815 u116 116),(R u7 Z340 7)⟩,⟨Z1107,(R (R Z5355 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u38 Z2041 38),Z6678,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3107,(R Z7126 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z585 76),Z4416,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1365 u28 28),(R Z5617 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z6789 u44 44),Z2323,Z2323⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4957 u91 91) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),(R Z6063 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2548 121),Z6869,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7523 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7571,(R u65 Z20 65)⟩,⟨Z754,(R Z5059 u84 84),Z754,Z754⟩,⟨(R u38 Z1723 38),Z6150,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2634,Z6893,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3879,(R Z7725 u116 116),Z247⟩,⟨(R Z966 u84 84),(R Z5212 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1874 38),Z6498,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7004,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4266 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7189,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z626,(R Z4616 u107 107),Z626,Z626⟩,⟨(R Z1497 u125 125),Z5768,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z6812,Z2402,Z2402⟩,⟨Z3501,Z7411,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7595 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u76 Z796 76),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,Z6234,Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z6920,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4086 u107 107),(R Z7754 u28 28),(R u7 Z308 7)⟩,⟨Z1023,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1023,Z1023⟩,⟨(R u38 Z1940 38),(R (R Z6554 u28 28) u44 44),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2956 121),(R Z7049 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4294 u26 26) u90 90),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u71 Z1175 71),(R Z5433 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6752,Z2186,Z2186⟩,⟨Z3352,(R (R Z7255 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4696 u117 117),Z653,Z653⟩,⟨(R Z1577 u63 63),Z5838,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6832,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3534,(R Z7466 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7623 u44 44),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R Z5151 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),Z6350,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2740,Z6941,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z328 71),(R Z4142 u84 84),(R Z7789 u116 116),(R u71 Z328 71)⟩,⟨Z1076,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7075,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4334 u91 91) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1229 u84 84),(R (R Z5504 u91 91) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,Z6774,Z2285,Z2285⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩,⟨⟨Z691,(R (R Z4921 u26 26) u90 90),Z691,Z691⟩,⟨Z1634,Z6018,Z1634,Z1634⟩,⟨(R Z2504 u128 128),Z6856,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3611,(R Z7502 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z164,Z3854,(R Z7671 u116 116),Z164⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5181 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,(R Z6410 u28 28),Z1845,Z1845⟩,⟨(R Z2848 u56 56),(R Z6969 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4196 u91 91),Z7822,(R u7 Z344 7)⟩,⟨Z1113,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1113,Z1113⟩,⟨(R u120 Z2064 120),(R Z6702 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7150 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4474,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5665,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2332,Z6794,Z2332,Z2332⟩,⟨Z3451,Z7338,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R Z4975 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6082,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6875,Z2581,Z2581⟩,⟨Z3656,(R (R Z7529 u28 28) u116 116),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R Z7544 u116 116),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z5012 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z6095 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),(R Z6881 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u76 Z185 76),Z3862,(R Z7703 u116 116),(R u76 Z185 76)⟩,⟨Z919,(R (R Z5195 u26 26) u90 90),Z919,Z919⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨(R u120 Z2858 120),(R Z6980 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4240 u117 117),(R Z7829 u44 44),(R u71 Z365 71)⟩,⟨Z1121,(R (R Z5376 u26 26) u90 90),Z1121,Z1121⟩,⟨(R Z2078 u102 102),Z6717,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3204 126),Z7158,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4508,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1472 u30 30),(R Z5683 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2345 u125 125),Z6800,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R (R Z7360 u28 28) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,Z7580,(R u65 Z25 65)⟩,⟨(R Z779 u12 12),(R Z5071 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1741,Z6178,Z1741,Z1741⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨Z268,Z3923,(R Z7741 u28 28),Z268⟩,⟨Z973,(R Z5273 u117 117),Z973,Z973⟩,⟨Z1908,(R Z6518 u44 44),Z1908,Z1908⟩,⟨(R u57 Z2942 57),Z7016,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z6738 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨Z635,Z4644,Z635,Z635⟩,⟨(R u126 Z1536 126),(R Z5784 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2427 u63 63),Z6817,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3515,(R Z7421 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7608 u44 44),(R u1 Z43 1)⟩,⟨(R u76 Z801 76),(R Z5102 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,Z6266,Z1773,Z1773⟩,⟨Z2674,Z6925,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z4104,(R (R Z7763 u28 28) u44 44),(R u7 Z316 7)⟩,⟨Z1046,(R (R (R Z5319 u26 26) u90 90) u91 91),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7059,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1193,(R Z5468 u91 91),Z1193,Z1193⟩,⟨Z2208,Z6759,Z2208,Z2208⟩,⟨Z3372,Z7273,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),Z5958,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2482,Z6838,Z2482,Z2482⟩,⟨Z3572,(R Z7481 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3808,(R Z7630 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5159 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z6370,Z1821,Z1821⟩,⟨(R u62 Z2777 62),Z6954,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4160 u84 84),Z7800,(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5344 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6654,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4350 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),(R Z5562 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨Z3424,Z7301,Z3424,Z3424⟩⟩,⟨⟨Z699,(R (R Z4945 u26 26) u90 90),Z699,Z699⟩,⟨Z1643,Z6038,Z1643,Z1643⟩,⟨(R u57 Z2512 57),(R Z6861 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z7508 u44 44),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R Z7550 u116 116),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z5027 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6886,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7712,(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,(R (R Z5200 u26 26) u90 90),Z932,Z932⟩,⟨Z1862,(R Z6442 u116 116),Z1862,Z1862⟩,⟨(R u120 Z2907 120),(R Z6990 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4256 u26 26) u90 90) u91 91),(R (R Z7849 u44 44) u116 116),(R u71 Z369 71)⟩,⟨Z1126,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z6722,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R (R Z7168 u44 44) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4584,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1481,(R Z5694 u117 117),Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z6805,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3473,(R Z7379 u44 44),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R Z7588 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,(R Z6194 u28 28),Z1758,Z1758⟩,⟨Z2657,Z6903,Z2657,Z2657⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4058 u26 26) u90 90),(R Z7745 u28 28),(R Z296 u102 102)⟩,⟨Z980,(R Z5288 u117 117),Z980,Z980⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6538 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),(R Z7025 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4283 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6743,Z2171,Z2171⟩,⟨Z3323,(R Z7225 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z644,(R Z4660 u117 117),Z644,Z644⟩,⟨(R Z1547 u90 90),(R Z5802 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2435 127),Z6822,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3522,(R Z7442 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,Z7613,(R u65 Z64 65)⟩,⟨Z808,(R (R Z5118 u84 84) u107 107),Z808,Z808⟩,⟨Z1788,Z6298,Z1788,Z1788⟩,⟨Z2681,Z6933,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R (R Z7768 u28 28) u116 116),(R u71 Z320 71)⟩,⟨Z1054,(R (R (R (R Z5323 u26 26) u90 90) u91 91) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z6602,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7063,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4308 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1206 u56 56),(R (R Z5476 u91 91) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2213 u44 44),Z6763,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3378,Z7280,Z3378,Z3378⟩⟩,⟨⟨Z680,(R (R Z4912 u84 84) u107 107),Z680,Z680⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨Z2489,(R (R Z6844 u28 28) u44 44),Z2489,Z2489⟩,⟨Z3593,(R Z7491 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R Z7639 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z5167 u84 84),Z864,Z864⟩,⟨Z1828,(R Z6386 u44 44),Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z6960,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4170 u84 84),(R Z7812 u44 44),(R u7 Z337 7)⟩,⟨(R Z1102 u30 30),(R (R Z5350 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R Z6666 u116 116),Z2030,Z2030⟩,⟨(R (R Z3093 u28 28) u64 64),Z7109,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4364 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1358,(R Z5577 u117 117),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z6786,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z7320,Z3430,Z3430⟩⟩,⟨⟨Z703,(R (R Z4950 u26 26) u90 90),Z703,Z703⟩,⟨(R Z1654 u128 128),Z6054,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7518 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R Z7566 u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R Z5047 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6138,Z1706,Z1706⟩,⟨Z2623,Z6890,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R Z7716 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z942,(R (R (R Z5204 u26 26) u90 90) u117 117),Z942,Z942⟩,⟨(R Z1869 u116 116),Z6462,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6998 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4262 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6726,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3255 127),Z7176,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z621,(R Z4604 u107 107),Z621,Z621⟩,⟨Z1490,(R (R Z5757 u107 107) u117 117),Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z6809,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,(R Z7401 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R Z7592 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z791 76),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1762,(R Z6218 u44 44),Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6909,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4067,(R Z7751 u28 28),(R u7 Z304 7)⟩,⟨Z989,Z5301,Z989,Z989⟩,⟨(R u38 Z1931 38),(R Z6546 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2952 121),Z7030,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z458,(R (R Z4290 u26 26) u90 90),Z458,Z458⟩,⟨(R u71 Z1171 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6749,Z2180,Z2180⟩,⟨Z3337,(R Z7248 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z650,(R Z4680 u117 117),Z650,Z650⟩,⟨Z1558,(R Z5828 u117 117),Z1558,Z1558⟩,⟨(R Z2449 u107 107),(R Z6829 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3528,Z7454,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R Z7619 u44 44),(R u65 Z68 65)⟩,⟨(R u1 Z823 1),(R Z5133 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,Z6330,Z1803,Z1803⟩,⟨(R Z2691 u56 56),Z6938,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4131 u84 84) u91 91),Z7777,(R u71 Z325 71)⟩,⟨(R Z1073 u117 117),(R (R Z5332 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),Z6618,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z7072 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z514 u12 12),(R Z4324 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u120 Z1223 120),(R Z5492 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2282,Z6771,Z2282,Z2282⟩,⟨Z3386,(R Z7290 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z687,(R Z4916 u84 84),Z687,Z687⟩,⟨(R (R Z1631 u28 28) u64 64),Z5998,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2498,Z6849,Z2498,Z2498⟩,⟨Z3606,Z7498,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,Z3835,Z7654,Z160⟩,⟨Z897,(R Z5173 u84 84),Z897,Z897⟩,⟨Z1837,Z6402,Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6964,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4184 u84 84),Z7816,(R u7 Z341 7)⟩,⟨Z1108,(R (R Z5356 u26 26) u90 90),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R Z6682 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7132 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4423,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1366 u28 28),(R Z5620 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2325,Z6790,Z2325,Z2325⟩,⟨Z3446,Z7332,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z4964 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),Z6070,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2556 u117 117),(R Z6870 u44 44),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,(R Z7524 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7572,(R u65 Z21 65)⟩,⟨Z758,(R (R Z5064 u84 84) u107 107),Z758,Z758⟩,⟨(R u38 Z1724 38),Z6158,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2635,Z6894,Z2635,Z2635⟩⟩,⟨⟨(R u38 Z263 38),Z3881,(R (R Z7728 u44 44) u116 116),(R u38 Z263 38)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5213 u91 91) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u38 Z1876 38),Z6502,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7007 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4267 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R (R Z5392 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),Z6732,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7193,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,Z4622,Z628,Z628⟩,⟨(R Z1498 u125 125),(R Z5770 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2408,Z6813,Z2408,Z2408⟩,⟨Z3503,Z7412,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1767,Z6238,Z1767,Z1767⟩,⟨Z2665,Z6921,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),(R Z4088 u107 107),(R (R Z7755 u28 28) u44 44),(R u7 Z309 7)⟩,⟨Z1025,(R (R (R Z5314 u26 26) u90 90) u91 91),Z1025,Z1025⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6558 u28 28),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u121 Z2957 121),Z7054,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4295 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1177,(R (R Z5434 u91 91) u107 107),Z1177,Z1177⟩,⟨Z2187,Z6753,Z2187,Z2187⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩,⟨⟨Z654,Z4702,Z654,Z654⟩,⟨(R Z1579 u63 63),Z5845,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6833,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3545,Z7469,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3801,(R Z7625 u116 116),Z87⟩,⟨(R u65 Z845 65),(R Z5152 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z6354,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2741,Z6946,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z329 71),(R Z4143 u84 84),(R (R Z7792 u44 44) u116 116),(R u71 Z329 71)⟩,⟨Z1077,(R (R Z5338 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z6638 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7076,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4336 u91 91) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1235,(R Z5528 u117 117),Z1235,Z1235⟩,⟨(R u76 Z2286 76),(R Z6775 u44 44),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3413,(R Z7297 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z692,(R (R (R Z4937 u26 26) u90 90) u91 91),Z692,Z692⟩,⟨Z1635,(R Z6022 u116 116),Z1635,Z1635⟩,⟨(R Z2505 u128 128),Z6857,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3613,Z7503,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3858,(R (R Z7683 u44 44) u116 116),(R Z165 u12 12)⟩,⟨(R Z913 u84 84),(R (R Z5183 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R Z6411 u28 28),Z1846,Z1846⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6972 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4200,(R Z7823 u44 44),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5361 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u120 Z2073 120),Z6713,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7153,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z590 76),Z4486,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z5666,Z1447,Z1447⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3452,(R Z7341 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z6086 u44 44),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,(R Z6876 u116 116),Z2582,Z2582⟩,⟨Z3658,(R Z7530 u28 28),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,Z7546,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z5016,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6098,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R Z6883 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3863,Z7705,(R Z190 u84 84)⟩,⟨Z922,(R (R Z5196 u26 26) u90 90),Z922,Z922⟩,⟨Z1855,Z6430,Z1855,Z1855⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6982 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4248,(R (R Z7838 u44 44) u116 116),(R u71 Z366 71)⟩,⟨Z1123,(R (R Z5377 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z7161 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4555 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1475,Z5685,Z1475,Z1475⟩,⟨(R Z2346 u125 125),Z6801,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,Z7364,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7581,(R u65 Z26 65)⟩,⟨(R Z780 u12 12),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,Z6182,Z1746,Z1746⟩,⟨Z2652,(R Z6899 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z287,Z3935,(R Z7742 u28 28),Z287⟩,⟨Z974,Z5275,Z974,Z974⟩,⟨(R Z1919 u102 102),Z6522,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2943 57),Z7017,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6740,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩,⟨⟨Z637,Z4650,Z637,Z637⟩,⟨(R u126 Z1541 126),(R Z5791 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z6818,Z2429,Z2429⟩,⟨Z3517,Z7427,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,Z7609,(R u1 Z44 1)⟩,⟨(R u76 Z802 76),(R (R Z5106 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1779,Z6274,Z1779,Z1779⟩,⟨Z2675,Z6926,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),(R Z4108 u117 117),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u7 Z317 7)⟩,⟨Z1049,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z6586 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2965,Z7060,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1194,(R (R Z5469 u91 91) u117 117),Z1194,Z1194⟩,⟨Z2209,(R Z6760 u44 44),Z2209,Z2209⟩,⟨Z3373,(R Z7274 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4906 u84 84) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),Z5962,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2484,(R Z6840 u28 28),Z2484,Z2484⟩,⟨Z3574,(R (R Z7484 u44 44) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R Z7633 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5160 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6374,Z1822,Z1822⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6955 u44 44),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z334,(R Z4162 u84 84),(R Z7801 u116 116),Z334⟩,⟨(R Z1097 u30 30),(R (R Z5346 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R Z6658 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7100,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4352 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5564,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2310,(R Z6783 u28 28),Z2310,Z2310⟩,⟨Z3425,Z7302,Z3425,Z3425⟩⟩,⟨⟨Z700,(R (R Z4946 u26 26) u90 90),Z700,Z700⟩,⟨Z1644,Z6042,Z1644,Z1644⟩,⟨(R u57 Z2518 57),Z6863,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z7510 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7559 u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z5034,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6126,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2616,Z6887,Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,Z7713,(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z5201 u26 26) u90 90),Z935,Z935⟩,⟨(R Z1865 u116 116),Z6446,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2908 120),(R Z6993 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4258 u26 26) u90 90),(R (R Z7851 u44 44) u116 116),(R u71 Z370 71)⟩,⟨Z1127,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1127,Z1127⟩,⟨(R u57 Z2099 57),Z6723,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),(R Z7170 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R Z4592 u107 107),Z599,Z599⟩,⟨Z1484,Z5696,Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z6806,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3475,(R Z7390 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7589 u28 28),(R u65 Z30 65)⟩,⟨Z787,(R (R (R Z5078 u26 26) u84 84) u90 90),Z787,Z787⟩,⟨(R Z1759 u102 102),Z6202,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2658,Z6905,Z2658,Z2658⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4059 u26 26) u90 90),(R (R Z7746 u28 28) u116 116),(R Z297 u102 102)⟩,⟨Z982,Z5290,Z982,Z982⟩,⟨(R Z1923 u117 117),(R Z6541 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2948 57),Z7026,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,(R (R Z4284 u26 26) u90 90),Z436,Z436⟩,⟨(R u71 Z1165 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R Z6744 u44 44),Z2173,Z2173⟩,⟨Z3324,Z7227,Z3324,Z3324⟩⟩,⟨⟨Z646,Z4666,Z646,Z646⟩,⟨Z1553,(R Z5809 u107 107),Z1553,Z1553⟩,⟨(R u127 Z2437 127),Z6823,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3524,(R Z7446 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R Z7614 u44 44),(R u65 Z65 65)⟩,⟨Z811,(R Z5125 u84 84),Z811,Z811⟩,⟨Z1790,(R Z6310 u28 28),Z1790,Z1790⟩,⟨Z2682,Z6934,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4126 u26 26) u84 84) u90 90),Z7769,(R u71 Z321 71)⟩,⟨Z1060,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1060,Z1060⟩,⟨(R u7 Z1992 7),Z6606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7068,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z506,(R Z4316 u91 91),Z506,Z506⟩,⟨(R Z1207 u56 56),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2279,Z6764,Z2279,Z2279⟩,⟨Z3382,(R Z7283 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z4913 u84 84),Z683,Z683⟩,⟨Z1614,Z5979,Z1614,Z1614⟩,⟨Z2491,(R Z6845 u28 28),Z2491,Z2491⟩,⟨Z3594,Z7494,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R Z7641 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,(R (R Z5168 u84 84) u117 117),Z877,Z877⟩,⟨Z1830,Z6390,Z1830,Z1830⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6961 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4172 u84 84),(R (R Z7813 u44 44) u116 116),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5353 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u38 Z2032 38),Z6670,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7114 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4376,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1362 u28 28),(R Z5582 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2320 u46 46),Z6787,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,Z7321,Z3441,Z3441⟩⟩,⟨⟨Z704,(R Z4954 u91 91),Z704,Z704⟩,⟨(R Z1655 u128 128),Z6058,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2542 121),(R Z6867 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7520 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R Z7568 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R Z5052 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨Z2625,(R Z6891 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R Z7719 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R (R Z5206 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1870 u116 116),Z6470,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4263 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6727 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3256 127),(R Z7178 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z623,(R Z4614 u107 107),Z623,Z623⟩,⟨(R Z1495 u125 125),(R Z5759 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2396 u102 102),Z6810,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3498,Z7404,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z7593 u28 28) u44 44),(R u65 Z34 65)⟩,⟨Z794,(R (R (R Z5082 u26 26) u84 84) u90 90),Z794,Z794⟩,⟨(R Z1763 u102 102),Z6222,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2662 u116 116),Z6918,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4076,(R (R Z7752 u28 28) u116 116),(R u7 Z305 7)⟩,⟨(R Z991 u28 28),(R Z5303 u117 117),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u38 Z1934 38),(R Z6547 u28 28),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2953 121),(R (R Z7032 u44 44) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4291 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u71 Z1172 71),(R (R Z5427 u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z6750,Z2183,Z2183⟩,⟨Z3341,(R Z7250 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4688,Z651,Z651⟩,⟨Z1564,Z5830,Z1564,Z1564⟩,⟨Z2454,Z6830,Z2454,Z2454⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R Z7621 u116 116),(R u65 Z69 65)⟩,⟨(R u1 Z827 1),(R (R Z5134 u84 84) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u107 107),(R Z6334 u44 44),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2729,Z6939,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4132 u84 84) u91 91),(R Z7778 u44 44),(R u71 Z326 71)⟩,⟨(R Z1074 u117 117),(R (R Z5333 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6622 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7073,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4330 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u120 Z1224 120),(R Z5494 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2283 76),Z6772,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3388,Z7293,Z3388,Z3388⟩⟩,⟨⟨Z689,(R (R Z4917 u84 84) u117 117),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6002,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),Z6851,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3609,(R Z7499 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,(R Z7663 u44 44),(R Z162 u12 12)⟩,⟨Z909,(R Z5176 u84 84),Z909,Z909⟩,⟨(R Z1839 u44 44),Z6406,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4191 u26 26) u90 90),(R Z7819 u44 44),(R u7 Z342 7)⟩,⟨Z1110,(R (R Z5357 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2061,(R Z6690 u44 44),Z2061,Z2061⟩,⟨(R (R Z3119 u116 116) u128 128),Z7145,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4443,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1367,Z5627,Z1367,Z1367⟩,⟨Z2326,(R Z6791 u116 116),Z2326,Z2326⟩,⟨Z3447,Z7334,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R Z4970 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨Z2560,(R Z6872 u116 116),Z2560,Z2560⟩,⟨Z3651,(R Z7525 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7576 u116 116),(R u65 Z22 65)⟩,⟨Z768,(R Z5067 u84 84),Z768,Z768⟩,⟨Z1726,(R Z6162 u116 116),Z1726,Z1726⟩,⟨Z2637,Z6895,Z2637,Z2637⟩⟩,⟨⟨(R u38 Z265 38),Z3898,(R Z7732 u116 116),(R u38 Z265 38)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5220 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u38 Z1877 38),Z6506,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z2939 57),Z7009,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4274 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7195,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,Z4624,Z629,Z629⟩,⟨(R Z1499 u125 125),Z5774,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,(R Z6814 u44 44),Z2412,Z2412⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7598,(R u1 Z38 1)⟩,⟨Z798,(R (R Z5089 u84 84) u91 91),Z798,Z798⟩,⟨Z1768,Z6246,Z1768,Z1768⟩,⟨Z2668,(R Z6922 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z312 7),Z4092,(R (R Z7757 u28 28) u116 116),(R u7 Z312 7)⟩,⟨Z1028,(R (R (R Z5315 u26 26) u90 90) u91 91),Z1028,Z1028⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z6562 u28 28) u116 116),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z2961 121),Z7055,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4296 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1182,(R Z5438 u91 91),Z1182,Z1182⟩,⟨Z2188,(R Z6754 u28 28),Z2188,Z2188⟩,⟨Z3355,(R Z7268 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨Z1582,Z5855,Z1582,Z1582⟩,⟨(R (R Z2478 u46 46) u64 64),Z6834,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3546,(R Z7470 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3803,(R Z7627 u44 44),Z88⟩,⟨(R u65 Z847 65),(R Z5155 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),Z6358,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2743,Z6947,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z330 71),(R Z4144 u84 84),Z7797,(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5340 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6642,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7077,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4340 u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),Z5549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),Z6779,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩,⟨⟨Z693,(R (R Z4940 u26 26) u90 90),Z693,Z693⟩,⟨Z1637,Z6029,Z1637,Z1637⟩,⟨(R Z2506 u128 128),Z6858,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3614,Z7504,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3859,(R (R Z7693 u28 28) u44 44),(R Z166 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5185 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,Z6414,Z1848,Z1848⟩,⟨(R (R Z2850 u56 56) u63 63),Z6973,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4218 u107 107),(R Z7825 u116 116),(R u71 Z362 71)⟩,⟨Z1116,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1116,Z1116⟩,⟨Z2074,Z6714,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7154 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4490,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1461,(R Z5668 u117 117),Z1461,Z1461⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3454,Z7347,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4992,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z6087 u44 44),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2585,(R Z6878 u44 44),Z2585,Z2585⟩,⟨Z3661,(R Z7537 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z7547,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z5017 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6106,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6884,Z2611,Z2611⟩⟩,⟨⟨Z194,Z3864,(R Z7708 u44 44),Z194⟩,⟨Z926,(R (R Z5198 u26 26) u90 90),Z926,Z926⟩,⟨Z1857,(R Z6434 u44 44),Z1857,Z1857⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6985,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4254 u26 26) u90 90) u91 91),(R Z7842 u116 116),(R u71 Z367 71)⟩,⟨Z1124,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z7163 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4566,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1476,Z5691,Z1476,Z1476⟩,⟨(R Z2347 u125 125),Z6803,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,(R Z7373 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7584 u44 44),(R u65 Z27 65)⟩,⟨Z782,(R (R (R Z5074 u26 26) u84 84) u90 90),Z782,Z782⟩,⟨Z1752,Z6186,Z1752,Z1752⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨Z294,(R Z4050 u84 84),(R Z7743 u28 28),Z294⟩,⟨Z976,(R Z5279 u107 107),Z976,Z976⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6526 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),(R Z7020 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨Z3321,Z7216,Z3321,Z3321⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨(R u126 Z1542 126),(R Z5794 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2430 127),Z6820,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3519,Z7436,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R Z7610 u116 116),(R u65 Z62 65)⟩,⟨(R u76 Z803 76),(R (R Z5111 u84 84) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1782,Z6282,Z1782,Z1782⟩,⟨Z2676,Z6927,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R (R Z7765 u28 28) u44 44),(R u71 Z318 71)⟩,⟨Z1050,(R (R (R Z5321 u26 26) u90 90) u91 91),Z1050,Z1050⟩,⟨(R u7 Z1986 7),Z6590,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7061,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4306 u26 26) u90 90),Z484,Z484⟩,⟨Z1203,(R (R Z5473 u91 91) u107 107),Z1203,Z1203⟩,⟨(R Z2210 u44 44),Z6761,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4907 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),Z5970,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2485,(R Z6841 u28 28),Z2485,Z2485⟩,⟨Z3589,Z7489,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,Z7634,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z6378,Z1824,Z1824⟩,⟨(R u62 Z2781 62),(R Z6957 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u84 84),(R Z7808 u44 44),(R u7 Z335 7)⟩,⟨(R Z1098 u30 30),(R (R Z5347 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z6661,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z7103 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4356 u91 91) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1353,(R Z5573 u117 117),Z1353,Z1353⟩,⟨(R Z2316 u46 46),Z6784,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,Z7308,Z3427,Z3427⟩⟩,⟨⟨Z701,(R (R Z4947 u26 26) u90 90),Z701,Z701⟩,⟨Z1646,Z6046,Z1646,Z1646⟩,⟨(R u57 Z2522 57),Z6864,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3619,(R Z7512 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R (R Z7562 u44 44) u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z5037,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z6130 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6888,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R Z7714 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R (R Z5202 u26 26) u90 90),Z938,Z938⟩,⟨Z1866,Z6450,Z1866,Z1866⟩,⟨(R u120 Z2914 120),(R Z6995 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z386,(R (R Z4259 u26 26) u90 90),Z386,Z386⟩,⟨Z1128,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1128,Z1128⟩,⟨(R u57 Z2102 57),Z6724,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7173,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z609,(R Z4594 u107 107),Z609,Z609⟩,⟨Z1485,Z5700,Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z6807,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7398,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨Z788,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z788,Z788⟩,⟨(R Z1760 u102 102),Z6206,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2659,Z6906,Z2659,Z2659⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4060 u26 26) u90 90),(R Z7749 u28 28),(R Z298 u102 102)⟩,⟨Z983,Z5296,Z983,Z983⟩,⟨(R u38 Z1925 38),(R Z6542 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2949 121),Z7028,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R (R Z4287 u26 26) u90 90),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6745,Z2175,Z2175⟩,⟨Z3326,Z7232,Z3326,Z3326⟩⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨Z1554,(R (R Z5812 u107 107) u117 117),Z1554,Z1554⟩,⟨(R u127 Z2441 127),Z6824,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3525,(R Z7450 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,Z7615,(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R Z5128 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6318,Z1791,Z1791⟩,⟨Z2686,(R Z6936 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7772 u44 44),(R u71 Z322 71)⟩,⟨Z1070,(R (R Z5328 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6610,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7069,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z509,(R Z4321 u91 91),Z509,Z509⟩,⟨(R u120 Z1212 120),(R (R Z5479 u91 91) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2280,Z6766,Z2280,Z2280⟩,⟨Z3384,(R Z7285 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z684,(R Z4914 u84 84),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5986,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2493,(R (R Z6846 u28 28) u116 116),Z2493,Z2493⟩,⟨Z3595,Z7496,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7646 u28 28),Z141⟩,⟨(R Z885 u26 26),(R Z5170 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1831,(R Z6394 u116 116),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6962,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4176 u84 84) u117 117),(R Z7814 u44 44),(R u7 Z339 7)⟩,⟨Z1105,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1105,Z1105⟩,⟨Z2035,(R Z6674 u44 44),Z2035,Z2035⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7124 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4408 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1363 u28 28),(R Z5613 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2322,Z6788,Z2322,Z2322⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z705,(R Z4956 u91 91),Z705,Z705⟩,⟨(R Z1656 u128 128),(R Z6062 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7521,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7569,(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1713 38),Z6146,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R Z7723 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5210 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1871,(R Z6494 u28 28),Z1871,Z1871⟩,⟨(R (R u120 Z2928 120) u128 128),Z7002,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4264 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1137 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z6729 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3257 127),Z7179,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z625,(R Z4615 u107 107),Z625,Z625⟩,⟨(R Z1496 u125 125),Z5766,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨Z3500,(R Z7409 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R Z7594 u28 28),Z35⟩,⟨(R u76 Z795 76),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1764 u102 102),(R Z6226 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2663 u116 116),Z6919,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4082,(R Z7753 u28 28),(R u7 Z306 7)⟩,⟨(R Z992 u28 28),(R Z5308 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u38 Z1937 38),(R Z6550 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2955 121),Z7037,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4292 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5431 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6751,Z2185,Z2185⟩,⟨Z3351,(R (R Z7253 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4694 u117 117),Z652,Z652⟩,⟨Z1574,(R Z5833 u117 117),Z1574,Z1574⟩,⟨Z2463,Z6831,Z2463,Z2463⟩,⟨Z3533,(R Z7464 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,Z7622,(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z5136 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6338,Z1814,Z1814⟩,⟨Z2735,Z6940,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R Z4138 u84 84),(R Z7780 u116 116),(R u71 Z327 71)⟩,⟨(R Z1075 u117 117),(R (R Z5335 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),Z6626,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7074,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4332 u91 91),Z519,Z519⟩,⟨(R u120 Z1228 120),(R Z5501 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2284 76),Z6773,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3390,Z7294,Z3390,Z3390⟩⟩,⟨⟨Z690,(R Z4919 u84 84),Z690,Z690⟩,⟨Z1633,(R Z6014 u44 44),Z1633,Z1633⟩,⟨(R Z2503 u128 128),(R Z6854 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3610,Z7501,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3840,Z7668,(R Z163 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1842 u44 44),(R Z6409 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2838,Z6966,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4192 u26 26) u90 90),(R Z7821 u116 116),(R u7 Z343 7)⟩,⟨Z1112,(R (R Z5358 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u120 Z2062 120),(R (R Z6694 u44 44) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3120 u128 128),(R Z7148 u44 44),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4462,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R Z5648 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,Z6793,Z2330,Z2330⟩,⟨Z3449,Z7337,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z714 7),Z4971,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6874 u44 44),Z2576,Z2576⟩,⟨Z3653,(R (R Z7527 u28 28) u44 44),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨Z774,(R Z5068 u84 84),Z774,Z774⟩,⟨(R u38 Z1729 38),Z6166,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2638,Z6896,Z2638,Z2638⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z3911 u26 26) u90 90),(R Z7734 u28 28),(R u38 Z266 38)⟩,⟨(R Z969 u91 91),(R Z5231 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u38 Z1879 38),Z6510,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2940 57),(R Z7014 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4275 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R (R Z5395 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6735,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7200 u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,(R Z4636 u117 117),Z631,Z631⟩,⟨(R u126 Z1530 126),Z5777,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2423,Z6815,Z2423,Z2423⟩,⟨Z3506,Z7416,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z7603 u116 116),(R u1 Z39 1)⟩,⟨Z799,(R (R (R Z5093 u84 84) u91 91) u107 107),Z799,Z799⟩,⟨Z1770,(R Z6254 u28 28),Z1770,Z1770⟩,⟨Z2669,Z6923,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z314 7),Z4094,(R (R Z7759 u28 28) u44 44),(R u7 Z314 7)⟩,⟨Z1032,(R (R (R Z5317 u26 26) u90 90) u91 91),Z1032,Z1032⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6566 u28 28),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u121 Z2962 121),Z7056,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R (R (R Z4297 u26 26) u90 90) u117 117),Z473,Z473⟩,⟨Z1184,(R Z5441 u91 91),Z1184,Z1184⟩,⟨Z2204,Z6756,Z2204,Z2204⟩,⟨Z3357,(R Z7270 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z4716 u117 117),Z663,Z663⟩,⟨(R u127 Z1583 127),(R Z5858 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6835 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3547,(R Z7472 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R (R Z7628 u44 44) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z5157 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z6362 u28 28),Z1818,Z1818⟩,⟨Z2744,(R Z6949 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z331 71),(R Z4150 u84 84),Z7798,(R u71 Z331 71)⟩,⟨Z1082,(R (R Z5342 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6646 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7095,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4342 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1250 57),(R (R Z5555 u107 107) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2288 76),Z6780,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3418,Z7299,Z3418,Z3418⟩⟩,⟨⟨Z695,(R (R Z4942 u26 26) u90 90),Z695,Z695⟩,⟨Z1638,Z6030,Z1638,Z1638⟩,⟨Z2507,(R Z6859 u44 44),Z2507,Z2507⟩,⟨Z3615,Z7505,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,(R (R Z7695 u28 28) u116 116),(R u76 Z178 76)⟩,⟨(R Z915 u90 90),(R (R Z5188 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1849,Z6418,Z1849,Z1849⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6976,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4226,(R Z7827 u44 44),(R u71 Z363 71)⟩,⟨Z1118,(R (R Z5374 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u120 Z2075 120),Z6715,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3181 62),Z7155,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4494,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1469 u30 30),Z5670,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2342 u125 125),Z6798,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,(R Z7351 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4997,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6090,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R (R Z6879 u44 44) u116 116),Z2596,Z2596⟩,⟨Z3663,Z7539,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37702 ok37702)
