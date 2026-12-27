import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618299446) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 900814488306401324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131956429390024) (lf 1103469879971020826) (lf 131956429390024) (lf 131956429390024)) (node (lf 136905708437720) (lf 101165405093914) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1138699) (lf 963886877550231636) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1035951066443415604) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 1103500669115629636) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326247) (lf 999917870841004102) (lf 3326247) (lf 3326247))) (node (node (lf 10182836931262867980292) (lf 85765799706652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 96111964126363120197550110) (lf 9150485886046581620800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 7453223270889304653832) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457387)) (node (node (lf 990879889489035404) (lf 131948912001064) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821732469624815622) (lf 9150666049822886068324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7583899689) (lf 6125012663782550487052) (lf 7583899689) (lf 7583899689)) (lf 116557292929064))) (node (node (node (lf 1138823) (lf 116557561364538) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 9150566939844758159404) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 1103489671583268896) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139))) (node (node (lf 112710479093893) (lf 1026938371845161046) (lf 112710479093893) (lf 112710479093893)) (node (lf 131953275011216) (lf 8486457137089800208438) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272265) (lf 6272523563778688778248) (lf 15101272265) (lf 15101272265)) (lf 3309887)) (node (node (lf 12416360585) (lf 8412616103305648078876) (lf 12416360585) (lf 12416360585)) (node (lf 106115624272048) (lf 8412679177889687191624) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 7453250292487068925960) (lf 15369789635) (lf 15369789635)) (lf 3424633)) (node (node (lf 14966579355) (lf 1008916274136809512) (lf 14966579355) (lf 14966579355)) (node (lf 119310502109321) (lf 1103500665089097736) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929895) (lf 7453250294686092181516) (lf 62129856929895) (lf 62129856929895)) (lf 94561490010123))) (node (node (node (lf 1409392645) (lf 136348502523962) (lf 1409392645) (lf 1409392645)) (node (lf 11544125578) (lf 900825483422728244) (lf 11544125578) (lf 11544125578)) (node (lf 9003002017000365523092) (lf 134702523793446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7969786164642314584102) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 1035953267949748324) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 954873077803057210) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 7453151213295266594824) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 1026915279751708712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181763) (lf 9150539935839179931724) (lf 42336097181763) (lf 42336097181763)) (node (lf 7986864231) (lf 882780298453483528) (lf 7986864231) (lf 7986864231)) (lf 85765396856843)) (node (node (lf 106113677893777) (lf 1026938369496236072) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495237412451287052) (lf 1103500665357533196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 6494001592850987663380) (lf 2007251) (lf 2007251)) (lf 3892740107))) (node (node (node (lf 1105927) (lf 954873081494143048) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1117002666804314164) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254427492562) (lf 1103489672657010736) (lf 135254427492562) (lf 135254427492562)) (node (lf 3326231) (lf 882802288686039088) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 85765396955164) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 1117012562409111610) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 7453178234893030866952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 18143888187405) (lf 136347495333928) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 9150566962934502342742) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040457) (lf 6124985642184786214924) (lf 6913040457) (lf 6913040457)) (lf 1035913685531148316)) (node (node (lf 15235080355) (lf 136347495776296) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 1103503964429336596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 91264163037206) (lf 7986798679) (lf 7986798679)) (lf 119856096297012)))) (node (node (node (node (lf 155659) (lf 981884783385329718) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1116987273641410604) (lf 56628540153895) (lf 56628540153895)) (node (lf 131956429357200) (lf 1103478676064174106) (lf 131956429357200) (lf 131956429357200)) (node (lf 2007261) (lf 6272640670563140157472) (lf 2007261) (lf 2007261))) (node (node (lf 614411) (lf 1008922873824018516) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 1080989262411497524) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 134705073340486) (lf 123709622509769) (lf 123709622509769)) (lf 3260715)) (node (node (lf 10537312389) (lf 1026906483658752028) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372703) (lf 8855473088855513284672) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321433) (lf 6494001586253917896712) (lf 15101321433) (lf 15101321433)) (lf 3285391)) (node (node (lf 4228128799) (lf 954868679756480552) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 134699301388296) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605524254760) (lf 693631313126834188) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 119856096297000))) (node (node (node (lf 1204363) (lf 119855827861562) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 9150666019036560490540) (lf 3288670247) (lf 3288670247)) (node (lf 48933972254741) (lf 1103473179177041956) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 6494019616045590200356) (lf 3285391) (lf 3285391))) (node (node (lf 7527046280383705464964) (lf 1035947770123173978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8486511180285328752694) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 630578719320277000) (lf 1794139) (lf 1794139)) (lf 3195205)) (node (node (lf 14563942537) (lf 7896161312436369653788) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 8486484168583169130568) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 792708305905909768) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075)) (node (node (lf 53330676293649) (lf 1080973869248479272) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979623499) (lf 134699569823756) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194343) (lf 693635708220522516) (lf 16175194343) (lf 16175194343)) (lf 900814492802809900))) (node (node (node (lf 4630683653) (lf 900825487919087680) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 105560230330420) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1103492970520854566) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 909828290939273254) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 1117018060974129252) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1026930672914726970) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 738665108095549448) (lf 14832853149) (lf 14832853149)) (lf 3473749)) (node (node (lf 120407060603027) (lf 3892740136) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 8412679184486756958292) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 8781532959386884407304) (lf 61029808365639) (lf 61029808365639)) (lf 85765799510027)) (node (node (lf 8265006124671624773776) (lf 1035947767908483112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906480331) (lf 1103466581033435156) (lf 15906480331) (lf 15906480331)) (node (lf 2023603) (lf 101165002440724) (lf 2023603) (lf 2023603)) (lf 105562444922932))) (node (node (node (lf 581639) (lf 1026930675263766600) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 1035944469373550644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 134702926594110) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 972885284000301124) (lf 3277083) (lf 3277083))) (node (node (lf 1543675923) (lf 1008892084880736284) (lf 1543675923) (lf 1543675923)) (node (lf 483373) (lf 1117018059967332410) (lf 483373) (lf 483373)) (node (lf 123710025195679) (lf 6493974564656153624584) (lf 123710025195679) (lf 123710025195679)) (lf 3318163)) (node (node (lf 88521223397525) (lf 1026920777309929512) (lf 88521223397525) (lf 88521223397525)) (node (lf 7822338331541218279556) (lf 9150593984532266614870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584145449) (lf 7010429357724455305228) (lf 7584145449) (lf 7584145449)) (lf 94560953106443)) (node (node (lf 1351717) (lf 864785690750517292) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 134701180551190) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 12348604438) (lf 16712130791) (lf 16712130791)) (lf 125353386082356)))) (node (node (node (node (lf 548883) (lf 105557411708939) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 8043681230626878980140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 134700509741082) (lf 6107619411) (lf 6107619411)) (node (lf 16577716415) (lf 7969741125347505913888) (lf 16577716415) (lf 16577716415))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 1117019159478976564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384969) (lf 1103512764146368586) (lf 14564384969) (lf 14564384969)) (lf 3309873)) (node (node (lf 47832447049751) (lf 864776894657544220) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565935550622) (lf 7896161336625625464904) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304993) (lf 747672309632122888) (lf 15101304993) (lf 15101304993)) (lf 3359091)) (node (node (lf 6375596059) (lf 1035933474257109032) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1103473177297993736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 720652910891106316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452897726504))) (node (node (node (lf 1597587) (lf 125351036928011) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 109955995090996) (lf 2751766537) (lf 2751766537)) (node (lf 119311307530437) (lf 1103486373316771876) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 7969786163542802956324) (lf 3178761) (lf 3178761))) (node (node (lf 253963) (lf 1026943869403299936) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 9150620988537844842550) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 666607513118081032) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260743)) (node (node (lf 118757994430600) (lf 8486511165991677591580) (lf 118757994430600) (lf 118757994430600)) (node (lf 6644359235) (lf 8486529204579442917448) (lf 6644359235) (lf 6644359235)) (node (lf 1099008066820260036) (lf 101164197134344) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 112159246352395)) (node (node (lf 10805829789) (lf 1035940071326973992) (lf 10805829789) (lf 10805829789)) (node (lf 981896882577490058) (lf 1103473177566429196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194349) (lf 7231817312605183361044) (lf 16175194349) (lf 16175194349)) (lf 1026915279751708683))) (node (node (node (lf 11074084997) (lf 963875882702389312) (lf 11074084997) (lf 11074084997)) (node (lf 3288702989) (lf 954873077803057204) (lf 3288702989) (lf 3288702989)) (node (lf 52232641372183) (lf 1103478677137915946) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 882796791127900198) (lf 3178773) (lf 3178773))) (node (node (lf 3288473609) (lf 1080990363735162982) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287311026) (lf 1117002666804314170) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14832804045) (lf 74771488489480) (lf 14832804045) (lf 14832804045)) (lf 3490135)) (node (node (lf 981871590655615114) (lf 116553870114856) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 97926681115941660810297348) (lf 8412724220483030745172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 1071931485487415304) (lf 131407143526567) (lf 131407143526567)) (lf 918820094950866972)) (node (node (lf 2886000675) (lf 123152416636968) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 1103475377126588436) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 972858889278636052) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 116557292929076))) (node (node (node (lf 9740061023700435124228) (lf 1117002667811340360) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 1008923970718318644) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 134704671424600) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 130854232637510) (lf 3277089) (lf 3277089))) (node (node (lf 12013707411) (lf 1116978477548240924) (lf 12013707411) (lf 12013707411)) (node (lf 532509) (lf 1117024657037197370) (lf 532509) (lf 532509)) (node (lf 14967070935) (lf 7453205256490795139080) (lf 14967070935) (lf 14967070935)) (lf 3440993)) (node (node (lf 88521223348365) (lf 112155286781992) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167501956) (lf 9150621006130030886998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121098341) (lf 7969660049559096819724) (lf 8121098341) (lf 8121098341)) (lf 9328558120)) (node (node (lf 55528894308389) (lf 1035922479140732972) (lf 55528894308389) (lf 55528894308389)) (node (lf 16174915785) (lf 16443179030) (lf 16174915785) (lf 16174915785)) (node (lf 2023639) (lf 122052099489814) (lf 2023639) (lf 2023639)) (lf 9060565044)))) (node (node (node (node (lf 1138821) (lf 109960491499578) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 9150503889449974857772) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295916691) (lf 1103473178908606496) (lf 14295916691) (lf 14295916691)) (node (lf 16510599358) (lf 101165807747104) (lf 16510599358) (lf 16510599358))) (node (node (lf 81000833945388945089052676) (lf 1117009265149542484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 7822320307239519846454) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026697) (lf 5682227753418909384712) (lf 136903762026697) (lf 136903762026697)) (lf 3522871)) (node (node (lf 84023517546408279781031942) (lf 1116978477548388380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 954873079279550536) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 8781397851398063046664) (lf 7181475939) (lf 7181475939)) (lf 3506547)) (node (node (lf 10805829787) (lf 918844280247222312) (lf 10805829787) (lf 10805829787)) (node (lf 4899512329) (lf 1103486371437723656) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 6494001588452941152268) (lf 15906676941) (lf 15906676941)) (lf 131950724382760))) (node (node (node (lf 872488965) (lf 126453166161978) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 126450682773556) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 1103500666968145956) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 1080987065200279648) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1008911876090232890) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 6493920521460625080328) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195211)) (node (node (lf 972878685320413320) (lf 9150620974244193681436) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161633475) (lf 8855473093253559795784) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 1071957875511640072) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 85770966990876)) (node (node (lf 15100813471) (lf 1026937269984591912) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 1103486371706159116) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 7010483405318030360596) (lf 132507124990128) (lf 132507124990128)) (lf 1116987274916986924))) (node (node (node (lf 13221601413) (lf 1080969473014235200) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 1026930672914726964) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804653084887) (lf 1103492970789290026) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211543) (lf 1071957877793341482) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 136348502524010) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 1080980466318344250) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 6272586614173472079880) (lf 1826911) (lf 1826911)) (lf 3342681)) (node (node (lf 18143888236565) (lf 125351036878888) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 9150611997831264501844) (lf 117111747322053) (lf 117111747322053)) (node (lf 135255434215590) (lf 666609712141336588) (lf 135255434215590) (lf 135255434215590)) (lf 981870490002604060)) (node (node (lf 12013838499) (lf 1117018059967332392) (lf 12013838499) (lf 12013838499)) (node (lf 14832738445) (lf 1103489670777962516) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 747687700647411734) (lf 2023543) (lf 2023543)) (lf 117653515960331))) (node (node (node (lf 9740205152083120300038) (lf 1080976068271767563) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 1035947767908483124) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 134702925660222) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 972881979022819390) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 7379472334386467536924) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8412616123096857378880) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 6272631650169745866760) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309929)) (node (node (lf 720662262378037388) (lf 123151745237032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 9150612004428334268512) (lf 56630687899719) (lf 56630687899719)) (node (lf 8120999977) (lf 738667307118805004) (lf 8120999977) (lf 8120999977)) (lf 105562444922920)) (node (node (lf 125905692565667) (lf 7379517379178834346028) (lf 125905692565667) (lf 125905692565667)) (node (lf 16175079625) (lf 134703730999318) (lf 16175079625) (lf 16175079625)) (node (lf 16577650871) (lf 7231844337501482516506) (lf 16577650871) (lf 16577650871)) (lf 131950724382772))))) (node (node (node (node (node (lf 155653) (lf 100064886734902) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 1008900880973905964) (lf 125355399856260) (lf 125355399856260)) (node (lf 123158994157712) (lf 1103472078994309146) (lf 123158994157712) (lf 123158994157712)) (node (lf 136905708437688) (lf 882790194058133530) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 106507) (lf 963886874261880843) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 123152416636980) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441764553) (lf 1103503967650562116) (lf 119311441764553) (lf 119311441764553)) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 864776894657495068) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732417495893935505438) (lf 9150503900445091135552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 193520556769312) (lf 7969732104954111623176) (lf 193520556769312) (lf 193520556769312)) (lf 3506539)) (node (node (lf 1302559) (lf 136347495383080) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 9150666050922397696102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8120770601) (lf 6272586616372495335436) (lf 8120770601) (lf 8120770601)) (lf 117656804573224))) (node (node (node (lf 1204359) (lf 117656804573242) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 134700912394272) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 747687702794911780) (lf 3227907) (lf 3227907))) (node (node (lf 112711552966797) (lf 1026938372113596502) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564863632) (lf 8855401025763917086774) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950553) (lf 6493884492663606050824) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 14563844233) (lf 8486403079600620503068) (lf 14563844233) (lf 14563844233)) (node (lf 106115624272032) (lf 8486466154184659615816) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789603) (lf 8191120055436793167880) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 14966841503) (lf 1026930672914726952) (lf 14966841503) (lf 14966841503)) (node (lf 14564270217) (lf 1103503963624030216) (lf 14564270217) (lf 14564270217)) (node (lf 110620845065368920025317422) (lf 101164465569804) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567328546860))) (node (node (node (lf 2483134469) (lf 136347495383051) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 981890277923356724) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834291348) (lf 1103486373450989606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 855785095410728998) (lf 3260685) (lf 3260685))) (node (node (lf 1302663) (lf 125353654567012) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 963880277192015930) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 7969660047360073564168) (lf 15101305051) (lf 15101305051)) (lf 3375445)) (node (node (lf 85232590957989897410068490) (lf 1035922479140667432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 8486466156383682871372) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449927751) (lf 7453367386077380771848) (lf 7449927751) (lf 7449927751)) (lf 85771235524636)) (node (node (lf 123705863938193) (lf 1035945568885194792) (lf 123705863938193) (lf 123705863938193)) (node (lf 182524098150412) (lf 1103503963892465676) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219)) (lf 9328607284))) (node (node (node (lf 73735) (lf 963880280480464968) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 1117004865827602484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135254830153943) (lf 134701986136112) (lf 135254830153943) (lf 135254830153943)) (node (lf 3162395) (lf 7969876242132420296752) (lf 3162395) (lf 3162395))) (node (node (lf 1319057) (lf 85765799608348) (lf 1319057) (lf 1319057)) (node (lf 34638576050203) (lf 1117015860944044090) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 7969687068957837836296) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490139)) (node (node (lf 2214830101) (lf 864791188308672552) (lf 2214830101) (lf 2214830101)) (node (lf 125907840311429) (lf 8412724221582542372950) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040425) (lf 6272559594774731063308) (lf 6913040425) (lf 6913040425)) (lf 1080949681804935196)) (node (node (lf 12013887651) (lf 1117024657037197352) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1103512760522489876) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 972868784883023894) (lf 7986798647) (lf 7986798647)) (lf 123154362794036)))) (node (node (node (node (lf 286731) (lf 1035927978913873974) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 7379562415175108132908) (lf 30239724199971) (lf 30239724199971)) (node (lf 1728595) (lf 134702523695130) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 6494001599448057430048) (lf 1941725) (lf 1941725))) (node (node (lf 1155211) (lf 1008922874092453972) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 1117018059967332404) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 134706147213382) (lf 136904298930391) (lf 136904298930391)) (lf 3178801)) (node (node (lf 14295474325) (lf 85769020932124) (lf 14295474325) (lf 14295474325)) (node (lf 12953575607) (lf 1116998268758081600) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179297) (lf 828753600028393480) (lf 123710025179297) (lf 123710025179297)) (lf 3309935)) (node (node (lf 6375612447) (lf 963875879145439272) (lf 6375612447) (lf 6375612447)) (node (lf 4899528773) (lf 1103466580228128776) (lf 4899528773) (lf 4899528773)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459)) (lf 123154362794024))) (node (node (node (lf 1335435) (lf 119852807700491) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 1026920777309929524) (lf 2751782921) (lf 2751782921)) (node (lf 1531272257522516036) (lf 1103475378200330276) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 765702101304426532) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 1080983766665396314) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 14564139169) (lf 8486457122796149047324) (lf 14564139169) (lf 14564139169)) (node (lf 4765294659) (lf 9150566955237920948296) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7453277314084833198088) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 10625612834976808796176) (lf 1117002666804314152) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979639883) (lf 1103466580496564236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085478) (lf 6125012668180596998164) (lf 16108085478) (lf 16108085478)) (lf 918828887084204043))) (node (node (node (lf 4630814725) (lf 918839886428602432) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1080969471201902644) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1103500667102363686) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 972878685722574886) (lf 3260687) (lf 3260687))) (node (node (lf 2214731789) (lf 1117018061242564708) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 1035937872303685690) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 747672307484508168) (lf 15101305045) (lf 15101305045)) (lf 3490133)) (node (node (lf 120407194820755) (lf 105557411659816) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042086981) (lf 8855401042256591503444) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 909801896486158344) (lf 56631493189671) (lf 56631493189671)) (lf 85771235573788)) (node (node (lf 1335331) (lf 1117012562409111592) (lf 1335331) (lf 1335331)) (node (lf 13758980237) (lf 1103469879568367636) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795)) (lf 109960223064116))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 1122439) (lf 1122439)) (node (lf 1062946280693858444) (lf 116555346772020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106603593) (lf 134703329247300) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 999906881764573252) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 1026906483658653724) (lf 1812111379) (lf 1812111379)) (node (lf 483357) (lf 1080990361923141690) (lf 483357) (lf 483357)) (node (lf 15101321431) (lf 7010483398720960593928) (lf 15101321431) (lf 15101321431)) (lf 3342687)) (node (node (lf 88521223397517) (lf 1116992771199516712) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 8486529212276024311894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016393) (lf 7231790286609372577804) (lf 8121016393) (lf 8121016393)) (lf 94567328481320)) (node (node (lf 29139809902627) (lf 900814488306352172) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 134701314785302) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 118759604551702) (lf 16712130775) (lf 16712130775)) (lf 125351036878859)))) (node (node (node (node (lf 548899) (lf 105562444922938) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 8265042159511796252716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430150867) (lf 1103500666297057306) (lf 14430150867) (lf 14430150867)) (node (lf 16040845503) (lf 8191102054232423186464) (lf 16040845503) (lf 16040845503))) (node (node (lf 1155085) (lf 1035944471856726100) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 131948912394292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885015) (lf 1103503968992739416) (lf 16711885015) (lf 16711885015)) (lf 3522869)) (node (node (lf 10256632915856606773254) (lf 900805692213379100) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 8265096218100487585864) (lf 1581121) (lf 1581121)) (node (lf 15101272225) (lf 7453232278088559411208) (lf 15101272225) (lf 15101272225)) (lf 3391859)) (node (node (lf 4228112407) (lf 105560230330408) (lf 4228112407) (lf 4228112407)) (node (lf 4899528713) (lf 1103475376321282056) (lf 4899528713) (lf 4899528713)) (node (lf 16175177957) (lf 7453205258689818394636) (lf 16175177957) (lf 16175177957)) (lf 126453166161960))) (node (node (node (lf 1597603) (lf 125353654517818) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 119852807700532) (lf 3288670217) (lf 3288670217)) (node (lf 117112149942421) (lf 1103489671851704356) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 972878685588357156) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 1026943869671735392) (lf 385055) (lf 385055)) (node (lf 100067571941522) (lf 1116992771199942710) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610379350227) (lf 5682263782215928414216) (lf 122610379350227) (lf 122610379350227)) (lf 3293511)) (node (node (lf 118759605141652) (lf 8486529180390187106332) (lf 118759605141652) (lf 118759605141652)) (node (lf 13624713411) (lf 1026930673317609544) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 909828288926007304) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 116557292929035)) (node (node (lf 106113677910173) (lf 1117004865827602472) (lf 106113677910173) (lf 106113677910173)) (node (lf 112163810721930) (lf 1103475376589717516) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192107185) (lf 693635711173345300) (lf 132507192107185) (lf 132507192107185)) (lf 1026915282369413164))) (node (node (node (lf 13221568645) (lf 981890281211904064) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 963880277192015924) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 134702523826218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 972868784883286054) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685277862) (lf 1117004865827602490) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832803997) (lf 972852292208476168) (lf 14832803997) (lf 14832803997)) (lf 3178841)) (node (node (lf 981870491076804746) (lf 117653515960360) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907571876035) (lf 8855446078252865290324) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 7969903241739952013320) (lf 135805726941351) (lf 135805726941351)) (lf 954848891969896476)) (node (node (lf 6644097059) (lf 1117015860944044072) (lf 6644097059) (lf 6644097059)) (node (lf 14832738501) (lf 1103478675661520916) (lf 14832738501) (lf 14832738501)) (node (lf 2040053) (lf 999880487445512212) (lf 2040053) (lf 2040053)) (lf 116553870114827))) (node (node (node (lf 9740205138888510980100) (lf 954875280248963148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1035945568885194804) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 134705074077790) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195173) (lf 972888582535184458) (lf 3195173) (lf 3195173))) (node (node (lf 14161191059) (lf 774704901304713244) (lf 14161191059) (lf 14161191059)) (node (lf 434221) (lf 7527172407557188288576) (lf 434221) (lf 434221)) (node (lf 122610245099679) (lf 8191075019440519381000) (lf 122610245099679) (lf 122610245099679)) (lf 3490145)) (node (node (lf 121506840682645) (lf 116553870164008) (lf 121506840682645) (lf 121506840682645)) (node (lf 47833655337027) (lf 9150666042126304673878) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584129097) (lf 8191020978444014092300) (lf 7584129097) (lf 7584129097)) (lf 100059182333963)) (node (node (lf 55528894341157) (lf 94565113954348) (lf 55528894341157) (lf 55528894341157)) (node (lf 16175079629) (lf 134702925594646) (lf 16175079629) (lf 16175079629)) (node (lf 2023607) (lf 6125039693076896153626) (lf 2023607) (lf 2023607)) (lf 7113965579)))) (node (node (node (node (lf 1204357) (lf 112159246352442) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 8265096202707324796972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 1103475377931894816) (lf 14698602707) (lf 14698602707)) (node (lf 15973728446) (lf 882793492593016864) (lf 15973728446) (lf 15973728446))) (node (node (lf 81000834017446539126980612) (lf 981902375571374166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 8412616117599299239990) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368585) (lf 5903588682303826657288) (lf 14564368585) (lf 14564368585)) (lf 3162431)) (node (node (lf 10805747849) (lf 7379562406379015110684) (lf 10805747849) (lf 10805747849)) (node (lf 106115691389089) (lf 9150539933640156676168) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 6494019600652427411464) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 12819112095) (lf 954873077803057192) (lf 12819112095) (lf 12819112095)) (node (lf 5973286921) (lf 1103489669972656136) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909)) (lf 136348502523944))) (node (node (node (lf 1409359877) (lf 7114014731) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 7114014772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406084) (lf 1103503965503078436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 765703200816054310) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 1117015861950873696) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 1080969471201902650) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867162) (lf 828743704423596040) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293515)) (node (node (lf 1269787) (lf 94561490010152) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 9150620998433449492552) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 7231979435594699227144) (lf 1892455) (lf 1892455)) (lf 85771235426332)) (node (node (lf 10805813393) (lf 1035944469373550632) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 1103489670241091596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 7231844334202947633172) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064618266676))) (node (node (node (lf 11074183301) (lf 1116998270033264704) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1035937872303685684) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568621101266) (lf 1103500667370799146) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227927) (lf 7453367404769078444074) (lf 3227927) (lf 3227927))) (node (node (lf 1187981) (lf 136348770959466) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 1117009263874179130) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 828747002958528520) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 18143888236557) (lf 126450682724392) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 9150621005030519259220) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255904018598) (lf 5682263784414951669772) (lf 135255904018598) (lf 135255904018598)) (lf 1026906486007955484)) (node (node (lf 15235063971) (lf 126450951569448) (lf 15235063971) (lf 15235063971)) (node (lf 15906480269) (lf 134700107087892) (lf 15906480269) (lf 15906480269)) (node (lf 8121147495) (lf 765702099425329174) (lf 8121147495) (lf 8121147495)) (lf 117657073008692))) (node (node (node (lf 13490004101) (lf 1080976070084001868) (lf 13490004101) (lf 13490004101)) (node (lf 4228243495) (lf 119853881704500) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1103500668712976446) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 909834881834991684) (lf 3227943) (lf 3227943))) (node (node (lf 46732801122323) (lf 7895981168451274506268) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244535) (lf 8486403099391829803072) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (lf 3342697)) (node (node (lf 990879889489084564) (lf 125351036928040) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883331) (lf 9150621011627589025888) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778593321) (lf 765688905285681164) (lf 6778593321) (lf 6778593321)) (lf 109960223064104)) (node (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101141137) (lf 134704670638102) (lf 15101141137) (lf 15101141137)) (node (lf 2039929) (lf 720660607472500762) (lf 2039929) (lf 2039929)) (lf 136348502523956))))) (node (node (node (node (node (lf 286725) (lf 954863185621057590) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 1035922479140782124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131955087179920) (lf 1103473178505953306) (lf 131955087179920) (lf 131955087179920)) (node (lf 1121531563521802424) (lf 6125057710773940551712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 221195) (lf 963886877818667092) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 1080987063388209204) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762043093) (lf 1103512763743715396) (lf 136903762043093) (lf 136903762043093)) (lf 3195179)) (node (node (lf 10537312403) (lf 900805692213329948) (lf 10537312403) (lf 10537312403)) (node (lf 11732417495893667069982) (lf 8486529200181396406336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321437) (lf 8781388844198808289288) (lf 15101321437) (lf 15101321437)) (lf 3162479)) (node (node (lf 2214846491) (lf 900825483422728232) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 1103458883646619656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160192310947151912) (lf 7010456379322219577356) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 117657073008680))) (node (node (node (lf 1335431) (lf 117653516009483) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 9150611975841031946284) (lf 2751782949) (lf 2751782949)) (node (lf 8043744303020015894674) (lf 1103500666699710496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))) (node (node (lf 6346382602072256233604) (lf 1035945571099918422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131954281685136) (lf 9150548930943806783542) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711885001) (lf 828739306377019400) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 14564139157) (lf 9150485866255372320796) (lf 14564139157) (lf 14564139157)) (node (lf 106115624206496) (lf 9150548940839411433544) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 1318945) (lf 1035937872303685672) (lf 1318945) (lf 1318945)) (node (lf 118760746287240) (lf 1103512759717183496) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503521126143666798638) (lf 882782497476739084) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 94561892663307))) (node (node (node (lf 4630618117) (lf 136348770959418) (lf 4630618117) (lf 4630618117)) (node (lf 11476942986) (lf 1008911876090232884) (lf 11476942986) (lf 11476942986)) (node (lf 1761367) (lf 1103489671985922086) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 882806693175001126) (lf 3162383) (lf 3162383))) (node (node (lf 86871083401350) (lf 1080989263955099748) (lf 86871083401350) (lf 86871083401350)) (node (lf 105015777091763) (lf 981894675969933370) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 8191020976244990836744) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 87421711769747) (lf 1116987273641295912) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 7969876220142187741192) (lf 7449927719) (lf 7449927719)) (lf 819740903148535836)) (node (node (lf 123708011454621) (lf 1080981565829988392) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758980293) (lf 1103512759985618956) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 747678906701889556) (lf 2023651) (lf 2023651)) (lf 105562176487476))) (node (node (node (lf 188423) (lf 1008916276754251848) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 963886874261880884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135254830145746) (lf 1103500667773452336) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195163) (lf 972874282441424944) (lf 3195163) (lf 3195163))) (node (node (lf 1450129) (lf 864776894657396764) (lf 1450129) (lf 1450129)) (node (lf 532539) (lf 1035953265466703930) (lf 532539) (lf 532539)) (node (lf 123710025195735) (lf 6051252706886319079432) (lf 123710025195735) (lf 123710025195735)) (lf 3211615)) (node (node (lf 2214830093) (lf 900819985864507432) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182341) (lf 8486511197877514797142) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121098343) (lf 6493920523659648335884) (lf 8121098343) (lf 8121098343)) (lf 1116978478555529244)) (node (node (lf 15235113123) (lf 819749693805723692) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 134700509380630) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 999890383049900054) (lf 7986667575) (lf 7986667575)) (lf 123151745187851)))) (node (node (node (node (lf 548875) (lf 1116992772206690358) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 9150449846254446313516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 1103486372645683226) (lf 5839167571) (lf 5839167571)) (node (lf 16376496348) (lf 828753601639006240) (lf 16376496348) (lf 16376496348))) (node (node (lf 1269899) (lf 1026937272333533268) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 126450951569460) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272279) (lf 1103500669518282826) (lf 15101272279) (lf 15101272279)) (lf 3211569)) (node (node (lf 14295408773) (lf 1080949679992504348) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 9150666030031676768320) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 7010510420318724866056) (lf 15101321377) (lf 15101321377)) (lf 3342703)) (node (node (lf 2080595991) (lf 981890277923356712) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1103469878763061256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 7010483400919983849484) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 125353386082344))) (node (node (node (lf 1597579) (lf 123154362794042) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 100062672109620) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 1103478676735262756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 385041) (lf 1117012563415990362) (lf 385041) (lf 385041)) (node (lf 3691405347) (lf 8486529194683838267446) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275530) (lf 7969624018563054534664) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211591)) (node (node (lf 14564139145) (lf 9150539909450900865052) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 8486511190180933402696) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 7969786148149640167432) (lf 6778560549) (lf 6778560549)) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 954875276826345512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 1103469879031496716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 6272586620770541846548) (lf 1974385) (lf 1974385)) (lf 981879286095626284))) (node (node (node (lf 9463472261) (lf 954868683447631936) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 1103503965637296166) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 999900283486847014) (lf 3293455) (lf 3293455))) (node (node (lf 3288473613) (lf 126452897759334) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 109958276907066) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 765686706262425608) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 711654513434574986) (lf 109955995041832) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 9150548947436481200212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 972852292208869384) (lf 61029808136231) (lf 61029808136231)) (lf 864776899690758172)) (node (node (lf 2617548835) (lf 1026943867054456872) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 1103472078591655956) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 882786895523250196) (lf 1859763) (lf 1859763)) (lf 109955995041803))) (node (node (node (lf 1368199) (lf 1035937874786959432) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1080980466318344244) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 16443179078) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 118759604551750) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 1035913683047612444) (lf 1812127763) (lf 1812127763)) (node (lf 532533) (lf 1117019159478976570) (lf 532533) (lf 532533)) (node (lf 123710025162911) (lf 7231844327605877866504) (lf 123710025162911) (lf 123710025162911)) (lf 3375457)) (node (node (lf 86322065875085) (lf 105557411708968) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 8855464093750886432854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 666609715362562060) (lf 8121016361) (lf 8121016361)) (lf 9060122664)) (node (node (lf 29140078370853) (lf 1008900880973856812) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 134701583253526) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 107756837699606) (lf 16712130743) (lf 16712130743)) (lf 126452897726516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223064122) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8412616112101741101100) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698586323) (lf 1103503964831989786) (lf 14698586323) (lf 14698586323)) (node (lf 16510730462) (lf 765699902281170976) (lf 16510730462) (lf 16510730462))) (node (node (lf 42334217805837) (lf 1080980468130512980) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 136347495776308) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622493385) (lf 1103512765085892696) (lf 123709622493385) (lf 123709622493385)) (lf 3359031)) (node (node (lf 10256777031044682629126) (lf 85769020981276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 8412670170690432434248) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 7969741112153366380552) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424627)) (node (node (lf 6375596055) (lf 1080969471201902632) (lf 6375596055) (lf 6375596055)) (node (lf 5973286981) (lf 1103478674856214536) (lf 5973286981) (lf 5973286981)) (node (lf 16175177933) (lf 738667309400621068) (lf 16175177933) (lf 16175177933)) (lf 9329000488))) (node (node (node (lf 7158066364012550996100) (lf 126452897726522) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 123151745237044) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 134701180829732) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 7969849213937586257956) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 3557072917) (lf 900825483422728250) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066955) (lf 5903624711100845686792) (lf 122610245066955) (lf 122610245066955)) (lf 3342663)) (node (node (lf 118759605043336) (lf 9150611967044938924060) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161584323) (lf 8855464086054305038408) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 972878683709308936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 123154362793995)) (node (node (lf 123705863954589) (lf 963886874261880872) (lf 123705863954589) (lf 123705863954589)) (node (lf 119860459298954) (lf 1103478675124649996) (lf 119860459298954) (lf 119860459298954)) (node (lf 16175194289) (lf 6125039689778361270292) (lf 16175194289) (lf 16175194289)) (lf 1080958476085461003))) (node (node (node (lf 10000375941) (lf 1026926277485690944) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 981894675969933364) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 1103489672254357546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 999890383050162214) (lf 3227925) (lf 3227925))) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287311014) (lf 963886874261880890) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832738461) (lf 5903651732698609958920) (lf 14832738461) (lf 14832738461)) (lf 3227993)) (node (node (lf 981871590588432522) (lf 119852807651368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 9150593983432754987092) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255904018658) (lf 8191264170624869285896) (lf 135255904018658) (lf 135255904018658)) (lf 963856091224653852)) (node (node (lf 11208532131) (lf 1035953265466703912) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 134702523645972) (lf 15906480325) (lf 15906480325)) (node (lf 2007269) (lf 720660604922314774) (lf 2007269) (lf 2007269)) (lf 116557561364532))) (node (node (node (lf 79791760605864921497911300) (lf 1026932874287022156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 117654858416180) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 134706147819630) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 1071975470918910040) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 774704901707366428) (lf 14161240211) (lf 14161240211)) (node (lf 434205) (lf 7822320312737077985344) (lf 434205) (lf 434205)) (node (lf 14967070879) (lf 8781370829800298774536) (lf 14967070879) (lf 14967070879)) (lf 3514795)) (node (node (lf 121506840682637) (lf 117653516009512) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 9150621008329054142554) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584129065) (lf 8781316788803793485836) (lf 7584129065) (lf 7584129065)) (lf 9060171816)) (node (node (lf 88253503491431971867082756) (lf 1080958476085526572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15101173905) (lf 134703328296982) (lf 15101173905) (lf 15101173905)) (node (lf 16577781975) (lf 6272613645666841002010) (lf 16577781975) (lf 16577781975)) (lf 9329000500)))) (node (node (node (node (lf 1335429) (lf 116557292929082) (lf 1335429) (lf 1335429)) (node (lf 126456052375686) (lf 9150539918246993887276) (lf 126456052375686) (lf 126456052375686)) (node (lf 14430134467) (lf 134702523744288) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 909815090625691680) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 1008923973335646294) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 8486403093894271664182) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885013) (lf 6051162634893771505672) (lf 16711885013) (lf 16711885013)) (lf 3211583)) (node (node (lf 12416458901) (lf 9150449837458353291292) (lf 12416458901) (lf 12416458901)) (node (lf 106115691323553) (lf 8043744296414825070664) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 828755799051681800) (lf 6913024035) (lf 6913024035)) (lf 3375481)) (node (node (lf 14966595743) (lf 963880277192015912) (lf 14966595743) (lf 14966595743)) (node (lf 14564270277) (lf 134699301781512) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 747674508655378444) (lf 15906480301) (lf 15906480301)) (lf 136348770959400))) (node (node (node (lf 2483101701) (lf 9329000506) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 131948912001076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 1103512761596231716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 1117015860944044043) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1116998268757737530) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 7231790284410349322248) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375437)) (node (node (lf 50031738724379) (lf 819749693805658152) (lf 50031738724379) (lf 50031738724379)) (node (lf 1017928978064244931) (lf 1117002666804592712) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6913024071) (lf 855758700689211400) (lf 6913024071) (lf 6913024071)) (lf 774704907143184412)) (node (node (lf 12953329821) (lf 1117009263874179112) (lf 12953329821) (lf 12953329821)) (node (lf 182524098199620) (lf 134699570216972) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023669) (lf 720657308937617428) (lf 2023669) (lf 2023669)) (lf 100064886702132))) (node (node (node (lf 13221666949) (lf 918844284206678088) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 109958276907060) (lf 130304007577765) (lf 130304007577765)) (node (lf 122060287959250) (lf 1103512761998884906) (lf 122060287959250) (lf 122060287959250)) (node (lf 3277079) (lf 101166881488944) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 1117024658043895920) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 1035945568885194810) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001999) (lf 7231817306008113594376) (lf 53332690001999) (lf 53332690001999)) (lf 3391835)) (node (node (lf 2214830107) (lf 7113965608) (lf 2214830107) (lf 2214830107)) (node (lf 125908377215173) (lf 8265123247394833252438) (lf 125908377215173) (lf 125908377215173)) (node (lf 7584145509) (lf 5903624713299868942348) (lf 7584145509) (lf 7584145509)) (lf 1026906486276390940)) (node (node (lf 11476983971) (lf 1080990361923141672) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 1103492969312894996) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 792723697592205334) (lf 8121147479) (lf 8121147479)) (lf 119855827861556))) (node (node (node (lf 13490069641) (lf 1117004866834595916) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 1117012562409111604) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210438565960) (lf 1103503967247908926) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260711) (lf 972885277557702724) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244527) (lf 900825485704495168) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018337) (lf 828752500516749320) (lf 53332690018337) (lf 53332690018337)) (lf 3359083)) (node (node (lf 990879889489084556) (lf 126450682773544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 8855473108646722584676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098313) (lf 792710503452557324) (lf 8121098313) (lf 8121098313)) (lf 109960491499560)) (node (node (lf 94569074278532) (lf 9150404810258172526636) (lf 94569074278532) (lf 94569074278532)) (node (lf 16174882961) (lf 134705073340438) (lf 16174882961) (lf 16174882961)) (node (lf 206716307161176) (lf 6272640667264605274138) (lf 206716307161176) (lf 206716307161176)) (lf 136347495333899))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 1080958476085575724) (lf 125355869642884) (lf 125355869642884)) (node (lf 131956429389968) (lf 1103475377529241626) (lf 131956429389968) (lf 131956429389968)) (node (lf 2007277) (lf 738678304516898848) (lf 2007277) (lf 2007277))) (node (node (lf 352267) (lf 981901276059746388) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 1117015860944044084) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 134704670638150) (lf 14564384981) (lf 14564384981)) (lf 3244331)) (node (node (lf 14295408787) (lf 963856087936040988) (lf 14295408787) (lf 14295408787)) (node (lf 11732412989545260630046) (lf 9150611986836148224064) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025212065) (lf 6272640657369000624136) (lf 123710025212065) (lf 123710025212065)) (lf 3211631)) (node (node (lf 2214846487) (lf 918839882200645672) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 1103463281693196296) (lf 1646665) (lf 1646665)) (node (lf 13282196226605658472488) (lf 7231817308207136849932) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 119855827861544))) (node (node (node (lf 1597575) (lf 117657073008698) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1116987273641803820) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 1103503965234642976) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 8781397866791225835556) (lf 3260675) (lf 3260675))) (node (node (lf 7526974222789667537028) (lf 1117010364392734806) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843240136) (lf 7231754255613330292744) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3178821)) (node (node (lf 12416458889) (lf 8486421093999130017820) (lf 12416458889) (lf 12416458889)) (node (lf 106115221553312) (lf 8412697192288196706376) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007331) (lf 7231916385199915925512) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 53330676293661) (lf 109958276907048) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 972854491232124940) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94567328596012))) (node (node (node (lf 2483200005) (lf 900825487650652224) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1026926274868150324) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 134701315047462) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 101166210400294) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 1080989264223535204) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1008916274136809530) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 8781316786604770230280) (lf 14832853197) (lf 14832853197)) (lf 3424597)) (node (node (lf 120407194837147) (lf 100059182432296) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 8265105231896812109908) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 8191237149027105013768) (lf 6912794663) (lf 6912794663)) (lf 85770967138332)) (node (node (lf 15101075617) (lf 1117010363385823272) (lf 15101075617) (lf 15101075617)) (node (lf 14832738507) (lf 134700106694676) (lf 14832738507) (lf 14832738507)) (node (lf 2023635) (lf 8781397857995132813332) (lf 2023635) (lf 2023635)) (lf 105557411659787))) (node (node (node (lf 319495) (lf 1008916277022687304) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 1008922871206674484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 1103503966308384816) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 107764488126532) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 900805692213231644) (lf 1204243) (lf 1204243)) (node (lf 483381) (lf 1080989262411497530) (lf 483381) (lf 483381)) (node (lf 15101321435) (lf 6125039683181291503624) (lf 15101321435) (lf 15101321435)) (lf 3244383)) (node (node (lf 1946329101) (lf 963870381587218472) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172896167502018) (lf 8855446079352376918102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584145481) (lf 828743704692031500) (lf 7584145481) (lf 7584145481)) (lf 94567060045864)) (node (node (lf 8338730055520019054755) (lf 94561892728876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 134700912082966) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 792726996127137814) (lf 2040055) (lf 2040055)) (lf 123154631229492)))) (node (node (node (node (lf 286739) (lf 105562176487482) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7822320301741961707564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1103489671180615706) (lf 6107603027) (lf 6107603027)) (node (lf 16577847519) (lf 747685503771656224) (lf 16577847519) (lf 16577847519))) (node (node (lf 1400971) (lf 1026937272601968724) (lf 1400971) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 1080990361923141684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043081) (lf 1103503968053215306) (lf 136903762043081) (lf 136903762043081)) (lf 3244337)) (node (node (lf 954848892909928580) (lf 1116978477548339228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292319) (lf 9150503904843137646664) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 7231871349203642138632) (lf 15101305049) (lf 15101305049)) (lf 3482023)) (node (node (lf 4228112411) (lf 1026926274868150312) (lf 4228112411) (lf 4228112411)) (node (lf 5973286983) (lf 1103472077786349576) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545429098538) (lf 7231844329804901122060) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125353654517800))) (node (node (node (lf 1335443) (lf 123154631229498) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 105557411708980) (lf 3288670245) (lf 3288670245)) (node (lf 1531272257522401300) (lf 134702523777060) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 792723699068698660) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 1117012563684425818) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 8855473083357955145782) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 8190984947447971807240) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227975)) (node (node (lf 101165808386184) (lf 8486484144393913319452) (lf 101165808386184) (lf 101165808386184)) (node (lf 5033746499) (lf 9150593976835685220424) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 882806691161735176) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 10625756967207516225552) (lf 1026932871938015272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291179273090748661770) (lf 1103472078054785036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210993) (lf 7010456383720266088468) (lf 7584210993) (lf 7584210993)) (lf 1026915282100977708))) (node (node (node (lf 10000343173) (lf 963875882433953856) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 918844280247222324) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 1103512761730449446) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223))) (node (node (lf 2214731785) (lf 126453166194790) (lf 2214731785) (lf 2214731785)) (node (lf 855785096552530086) (lf 1080973869248479290) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101304989) (lf 882780298318888968) (lf 15101304989) (lf 15101304989)) (lf 3424599)) (node (node (lf 8043492070650799079562) (lf 112155286732840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 9150566961834990714964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 999873890375745544) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 900805696709787676)) (node (node (lf 2885984291) (lf 1035951066443415592) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 1103473178103300116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 7969876226739257507860) (lf 1728691) (lf 1728691)) (lf 112155286732811))) (node (node (node (lf 1122313) (lf 1080973871060746312) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1117009263874179124) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 134703731900490) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 122058139484230) (lf 3244321) (lf 3244321))) (node (node (lf 10403094675) (lf 85769020833820) (lf 10403094675) (lf 10403094675)) (node (lf 532525) (lf 136347495776314) (lf 532525) (lf 532525)) (node (lf 15101321375) (lf 720650711867850760) (lf 15101321375) (lf 15101321375)) (lf 3408225)) (node (node (lf 121506572230805) (lf 109955995090984) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 9150611998930776129622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912811049) (lf 7453151215494289850380) (lf 6912811049) (lf 6912811049)) (lf 3489988619)) (node (node (lf 55528357437477) (lf 1026915279751774252) (lf 55528357437477) (lf 55528357437477)) (node (lf 15101173961) (lf 134701985955862) (lf 15101173961) (lf 15101173961)) (node (lf 2023655) (lf 118753161953302) (lf 2023655) (lf 2023655)) (lf 126450682724363)))) (node (node (node (node (lf 1106053) (lf 109955995090955) (lf 1106053) (lf 1106053)) (node (lf 100066766635142) (lf 9150485875051465343020) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295916739) (lf 1103472079396962336) (lf 14295916739) (lf 14295916739)) (node (lf 16510730430) (lf 792721500045443104) (lf 16510730430) (lf 16510730430))) (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 1117024657037197364) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (lf 3408183)) (node (node (lf 10256777044239291965446) (lf 1080949679992553500) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362477601) (lf 8486457146985404858440) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 8191102041038283653128) (lf 1859683) (lf 1859683)) (lf 3473779)) (node (node (lf 6375858207) (lf 1116998268757737512) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 134702523547656) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 6272640659568023879692) (lf 16175177901) (lf 16175177901)) (lf 131950455947304))) (node (node (node (lf 1089541) (lf 126450682773515) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 125351036928052) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307415701) (lf 1103492970386636836) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 882795691616272420) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 1035951068926492768) (lf 647215) (lf 647215)) (node (lf 1387137825643986964) (lf 981890277923356730) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371)) (lf 3162443)) (node (node (lf 118759605141640) (lf 1035913683316555804) (lf 118759605141640) (lf 118759605141640)) (node (lf 15235326147) (lf 9150611991234194735176) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 999900281473581064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136348502523915)) (node (node (lf 12953329823) (lf 1008922871206674472) (lf 12953329823) (lf 12953329823)) (node (lf 119860392116362) (lf 134702523580428) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175177905) (lf 6272613642368306118676) (lf 16175177905) (lf 16175177905)) (lf 1080958477897957420))) (node (node (node (lf 11074117765) (lf 1035933476740448320) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1008916274136809524) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110882003) (lf 134701583482922) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162391) (lf 8781623047872106397734) (lf 3162391) (lf 3162391))) (node (node (lf 10805715085) (lf 131950724382826) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 1008922871206674490) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8265136760400524181660) (lf 6125012661583527231496) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277145)) (node (node (lf 1286173) (lf 123151745187880) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857387704486) (lf 8191327221019652587528) (lf 130857387704486) (lf 130857387704486)) (lf 981870489734168604)) (node (node (lf 11476967587) (lf 1080989262411497512) (lf 11476967587) (lf 11476967587)) (node (lf 13758931085) (lf 1103486372243030036) (lf 13758931085) (lf 13758931085)) (node (lf 2007253) (lf 87965628104726) (lf 2007253) (lf 2007253)) (lf 117656804573236))) (node (node (node (lf 9740205152082650513412) (lf 1026932871938015243) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 1117010363385823284) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1103489673596534846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 882809985267433534) (lf 3162407) (lf 3162407))) (node (node (lf 945853788618653843) (lf 7084324429206577840156) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 368669) (lf 8043681241621995257920) (lf 368669) (lf 368669)) (node (lf 14967038111) (lf 6125057697579801018376) (lf 14967038111) (lf 14967038111)) (lf 3457383)) (node (node (lf 121506572181645) (lf 119852807700520) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 8486529217773582450784) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121000009) (lf 693631310174011404) (lf 8121000009) (lf 8121000009)) (lf 9328607272)) (node (node (lf 88255274378863047984037892) (lf 1116987273641361452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16174915729) (lf 16442245142) (lf 16174915729) (lf 16174915729)) (node (lf 16577781943) (lf 7010483408616565243930) (lf 16577781943) (lf 16577781943)) (lf 131948911951883)))) (node (node (node (node (lf 1597573) (lf 116553870163979) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 9150548925446248644652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 1103486373048336416) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 1008923973604081750) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685164) (lf 9150485880549023481910) (lf 131954281685164) (lf 131954281685164)) (node (lf 136904298930377) (lf 6124949611188743929864) (lf 136904298930377) (lf 136904298930377)) (lf 3277119)) (node (node (lf 14563942549) (lf 7822320292945868685340) (lf 14563942549) (lf 14563942549)) (node (lf 106115288670369) (lf 8265105225299742343240) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 765686708141637640) (lf 15504023779) (lf 15504023779)) (lf 3408249)) (node (node (lf 12819095707) (lf 981894675969933352) (lf 12819095707) (lf 12819095707)) (node (lf 13490495625) (lf 1103492968507588616) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999)) (lf 94567060111404))) (node (node (node (lf 4630585349) (lf 131950724382778) (lf 4630585349) (lf 4630585349)) (node (lf 94569476931722) (lf 136347495383092) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 1103475378334548006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 792724798580326438) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 1035953267681312868) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 918844280247222330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 666607516339306504) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 94561892663336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 6913024039) (lf 7969849198544423469064) (lf 6913024039) (lf 6913024039)) (lf 85770967089180)) (node (node (lf 15100813469) (lf 1008923970718318632) (lf 15100813469) (lf 15100813469)) (node (lf 182524098199564) (lf 1103492968776024076) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 6272640663966070390804) (lf 2007267) (lf 2007267)) (lf 9060171828))) (node (node (node (lf 13221798021) (lf 954873081225707592) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1080973869248479284) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568621101266) (lf 134702523875376) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293463) (lf 972878686393663536) (lf 3293463) (lf 3293463))) (node (node (lf 1187977) (lf 1117024658312331376) (lf 1187977) (lf 1187977)) (node (lf 16711688377) (lf 1117010363385823290) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 693629114103578632) (lf 53332690001951) (lf 53332690001951)) (lf 3440987)) (node (node (lf 15944730714125) (lf 131948911951912) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 8855419057754612645974) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016421) (lf 6051198665889813790732) (lf 8121016421) (lf 8121016421)) (lf 1035913685262712860)) (node (node (lf 12013854883) (lf 1117019159478976552) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 1103500665894404116) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 101166210138134) (lf 8121147447) (lf 8121147447)) (lf 119852807651339))) (node (node (node (lf 900799099506311300) (lf 1117004867103031372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1026943867054456884) (lf 7449600047) (lf 7449600047)) (node (lf 12691900403601495457864) (lf 134703328313412) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309863) (lf 972888576092618822) (lf 3309863) (lf 3309863))) (node (node (lf 46732801122309) (lf 9150359765465805717532) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356211759) (lf 8855337980866691924032) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818520) (lf 738665110377365512) (lf 193520556818520) (lf 193520556818520)) (lf 3441003)) (node (node (lf 990878240020267148) (lf 7114014760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098281) (lf 76970511745036) (lf 8121098281) (lf 8121098281)) (lf 112155286634507)) (node (node (lf 125355869642914) (lf 864785690750566444) (lf 125355869642914) (lf 125355869642914)) (node (lf 16175079569) (lf 134706147213334) (lf 16175079569) (lf 16175079569)) (node (lf 136905775325369) (lf 828753601236353050) (lf 136905775325369) (lf 136905775325369)) (lf 136348770959412))))))
set_option maxRecDepth 524288 in
private def p25000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2e37a86ca8d831bd436047018e1e1c0237bc70f0ded1afe38786be8c4f1cbc31346fd8e5e1bf2351c6a30e191bee35186fa8dd71a8c37546d98d461b62374c6e90e151be637486f88daf1c2436b46718e1219c2310c72b0c411aa639586a88ce71cac33945bb8e3216ea388c7170b75189e38885ba802b189c00a46238c460052310c6210029187630e80149e53033c0318f2886030b8c0c7827706013b3e0338ece9dcb03b40328ee49eeb06147ba4e9381c63a4a054c08b015114ce2ea8532842f01b410b43b381220eca10dc06d043508660368218843b01b410e423f811e08fa121c08f048510f62eb843c814f022c05340a581160292298c5d50a6114e62ea85388a6b175429a45378baa14da221c5d7088510fe2eb843e8877175c21d44418bae110203fc06b00fd180e2e986028c0b174c302414f811a053a0a6c08d0299054e0468152848b023c1224f778bd23aa2231c05108c5087e036821e9e533ca40384f75810a03ac0ac813e9e0f03447834f738b321832300c48f0bd6180278fc18f00ce0af478f46898a1a3a6a334c6890cd13be677c86a18dd21a82331c7290cc53dc607481129edf00c41b74f6d811a06847a84f6b8062006c1cf836c9ed3085c0158eee9ecf00cc1b74f6583aa080a79ec4610a86112c4e18b6b0af22dc2325c06b00a201fa05cc64b0171196e06e80c48c93018c05c80630c921c6c32d8f3d02253d8e18a81aa9ec3064c7a74f5f8d5618c2767c2751d9d3d760728f589eb71ab435cc72b0d713d6604780c4876b02441da4ef185320312357c0b91de20452322c0b90c8a1924394871b0c621abc039800706f93d5e0728eee9eab0fd40624f53838e0c927a8c0e501893d3e15e867e9e9b031c0624f4b804a03127a4c03901353cee06883e31e753d1e06883e90a8e3cea7a1cf4301713d16012802104893d0e324863500e9193e32780b89e83018c08a4f3f85f606aa79ec2b9042d3cee11983930c4b018c3124f378c8a02e2103c207041d1cb615e8f368e271cb438985ba9e73018c111803d00e13cde13d8f368d1f18d43474f37845619fa79ac0cf044e09bc33f4f3380c600fc1cc80729e630c541494ed7830602fc2d383050b5a0c4c152467f80c63be4374867f041a003c0028ed69df3018c31c865f1df11a7e384869e8ccf3bcc3334f2b83ae3caa797c1d704cd1ad635186b49e5b015c12b81d703f9191e32380b88cbb023c32e4f2b811e094c1214f299e1a06aa793c2c906493c960ea8ee895cf0b9c5734f0f80b63c3a791c0630192025c0398f218c6a190278fc0ed022508ee171823a9e3b104426d84ae9e37103c2154f19810e08ea78bc2e515f929265248a3a9e2b0ba451d4a4985ca2922344c7090d113c4e06c825b0539245617389149e0b022c06c825b1e091b7639686dc8e431c8c390464d8c9a02e2362c72d0d893c460e283249e1f07540fe48f585ce23d276fc3f308ca129a342c23d01723b7c34246838e521a0a33dc71b0cf53c3633786358e3618d2785c15903553c1e03382271e0d3c2603280b91de20462783c03b00e118fe395863e9e0b015c05246798cf23bf639586849ddb0714193467780ce3bf2315c0cd049e0a3a30fc6770cfe187c31586310d663bb2781c6490171189605c86450c92187c31286310d5e3bb677680749e031c6c3574eff8cfe1ba43594efd83a2083a77dc32f08a20e1277cc0710006044a148c29101713bde07180c48d1b18fc395868c9deb024406246298c5202e2779c71b0cb53bc632d871b0c9118a6314864a9ddf01b406242918c9a0a44348c62b0d213bb6003837e8caf1ca432b4eeb80ca00f40678ecb80e202e476586309dd301b416482169dcf1c24334465d83ba0912314c6290cba044a769ced30ced3b960c681129dc71ca433b46658e561992770c08f03ae0912355c7290d553b7e39586469dbb19ac0d64151811a054276dc0bf05393b6632e87090cf93b5e08980711dab195c769c7290c61194e39586528483023c1204ed18c5619fa103c67f017218ac32641ff83fe00741034ecf83a20832766c28d01721a2c765c7290c893b2603681d5042d3b1e00f803303f93a3e0298e8e82ab02340aa4ec58b52185a34cc5f905b20abc168462f8c5e1a620efc1df03c21742761c42d0c5b1b2c2fe862d0e493b0607c81309d7f17841bc84529d733ae42804ebd83b600d2363c501081a1bc4363842c8d2b1cbc34a4ebb89fe3ae6362872d0ddd3ade2eb8413090e134c085843c9d6b103c2164eb3898e1832758c5eb09263aa238ac7150b751b1e39186c69d5f179c30b4ead81c60c9a755c6c30db71cbc36d4ea98ba61802366c72f0d990a6e14d80c49d4f13fc39087230de13a962358ea3881a10aa750c01b00620da2575caeb0ada260234dc7290d353a7e3588e9d8e1219720edc1d903b617421dbc091076d3a6e0ce84f89d3302f406181c89d2f16743064e958ba6179c3024e938a1a1022231c06b01ba01fa1d8c0910761117623185c708b91446288860c9d2314143064e8d81220ccc7464e8f80d6037c1cf807e9d1b0f141d84e8b89aa183211fc1dd047d3a262e0859d1d0f13343064b67875212c21fdc3fb01892d4e2e585c7042e15625a5cb4b16a611b45b34b4b88e211dc5a54e858bbe17f220bc417083200d210fc1dd043d3a0e26d84110959) (q (ReplayFast.packedGroup 6 0xba43dc509f8a3208e41d48590a13b105425f509b8116023c046826304d20c7c305817c9bab00646d4c02b03f935de6c082bd1b5237540b08d769be715d43ce4d81811602346f98dab02c2360284cc08b0032023c015860d212f3fbc1344df58b2e099a6d6c08b011e02346c18df502c236b283ec26701760a927fec3e31ff937de1348db9803200ac1014d8d8af215c43cc4d85811602346c68d848583177c1604d8da0fa36e40af8d8c9b0b36146fb462f85ce1f9a160c2c10bfa18bc3935095881e10b436587251d09424e175909185ce1d0a847c091011a423620d84bea11700e40398f210e111ef617387bca11311dc17387d4a10f06f4191508585ce1ffa409c81305da1f0a841c5eb0c09420607e87c2a0ff17ac24986049b5f0bd43e14d859b5e05846c2507d82b2056c6b4507b83ba086283cc399046214b44d150779e6641d676a8112935b26e44d683471335078e0f181e50ba141ce0ea8218a0e30394203461d80ce073430e506f81c20c7c14e506d8a9a0e0a835c08907ca1bd2834c0cd01a6326a833c0d904aa02a2832c19f0299418e07090618336031282fc0e120bb067406248758aee15c459c48698aca15ac2af8b3490bb21a442e834910e921a61a5834510d13f9e7f3837ca0b73b9c3218098a0b30634076813e9f63032401c8fa90a1a100c0ab8fb09eff01247bf45a58b16169282bce8d1add4156264817ea0a703a40768d5aa0a30f6c0548597080d1abe03286ae8ccf063409f86670229413e02f8034a09b0fac2a1837ea097067c188442f89fe1bbc362838b085d412626a80a30301411e28a84a108094116822904712c215d454550478afe15c44ac5045952e257c2bc8a88a0873e74193504185be128c74a46c788d21b1a81fc1a50a0140f62068469085940ee265860ca073106c25d503781de053281ac5cb0a6140ce20a843aa0630b7c30243718d7a0f021b3c367003e0dc2817c0db015140b675485c50a6540ae2628415087940a62ea860ca04f105422050258bf2119219ac5cb0a6614c402f833506d1408e209843ca04317e41684ec388da3b0a37ec1c506451af637e86bca03f1bbc27f501d8a4600d280dc71f0bf93dce2ea8f72a033148c2908034a02f069428141c3882a12e20dac1c3036a031280ac10b087920de14b83248fdf1fbc1738836a0271afc370501183ae090a806c089010e4032807c3ff0189403628c8590a017103c258500980ce1acc7808ed11e06002c107500781120f9c37a5005803607f2801c4c7097d3e560d58f95012d400602c80a6860f0b8c1834fff80b6080a7d4c0e31f513ff619783931ff70dfc7af80749ff3067477b4ff780ca114438b8e9f02313fd6020806501963fc43878ff38cae18f27f8c161012d3fbe2ea82029fdb00fc0688233073201d27f5c4cf03013fa601f838d06fe3f9e7af80729cc7398c73283971cc1398e1c683911cc5364e7f38cf10192364a7f3c0cf019632aa7f2c04d014d3f8e2da85aa9fc3106c25c4fdf8be2185a7eec0971f2a06b27edc193057a044a7ecc0ef033205a40a640f5829a054407a84b89faf143c3064fd58a5217427e9c4d10bae18327e8c08b02fd3f3e1118ece9f9b134c3064fcb8be6185278fc2bd1e3e3b641064fc987b205d40534fc7857a03a47678ed902253f1679883689ef3097c7bc4fc38e0a1b7c2564fc1881e12b27dfc4db03593ef60e68f391da608327ddc5f109d618627dcc0731f6f3c8404c4fb586320a927d9c31906213ec61dc80989f5f16dc3064fad81c2100c20285b70a213eae28884029f5314340e44fa783460c427d2c5950c193e8e171818f027d3e861528f9f8b2e09a27cec1a31ea13e6e0d180c4802b19c400a4f9986560df201bc03700ed3e5e0d680991f2b18fc3364f938caa19027c8cf0d03593cee31a86551de63cec0394f8f807201c27c6c5ad0b113e2e01982029f13045474e80149f0f036c0bb83d9014d3e162e9860c9f07045432b86509dbb1bd476e4f818a5a07da7bfc42902053df601281fc9ef73b4c7674f7987b602a27b8c5f10c291b4636885ba9e930f643064f4781da061432086431de619c408981ab05720c4c1884f4181b60f5c0544f3b820611ac08a4f3782ea183279ac4cd03913cc619b83350ba10f7e02b826107be02a2791c0711dff3b547724efb8be213ac30a4eeb89a605f276bc0e308051a76173810085ab3bf434e42cf859e172416a472f9dfe0dfa324c06d0c911cae1f68ed6840f019c103472981123cea391c26f1e8d187e034861e8e37061c775423b810e08ea38cc2711e611c5e1f28efa8e2b020c791470f830e3dc2386c1871e811c2e0c38f348e13020c7a4407580c601d2038c06300e101de031807680e7018c039407980c601e209fc085027d0836033820c8137020c04d423d810e08f20a0c0850281050e0428142870301a41c0437f80d20dfa04bc083012d0ebe04483ae86fb01a41be438580d20e121c1c069070508460338210841f019c107421380ce084a08cc065023104560328114822f019408b411380ca044a1d6c0890759026604180988c03174c30047058e461c52367c7230d9d188e38d86228dab1c6c36a46758e3619d232ac71b0ca91bd63948f368c3b1ca430e46b78e521c12352c7290d6d1a4e35286928de71bd437946e38dea1b8a368c6f50da1) (ReplayFast.packedGroup 6 0x102420185ad0b520f141eb8cc71982325c13e80cb1b6d10be1c380c3017a01ac27d855b08a63e4c2178cc5198610242018459094e13e4268841508820d84887445980d6330c0368cb7198a32fc1c38027002e121c22c838b0a8e32f41b68ea5221944463588f011d3a3c0c0048114a21f01ac0368cb7197e382c45fc547117e234a217cf9309f6156c035842f1a6204946a64f9389f6114c2338f92a20308243cd442f88a644042174d4987163522217d10f0ab60e1c22980bd00da01ac0928d150812100c1c585471a8a382c469842f117e0d84448510f870e01ac2ad8d3500da342c2298027002e0e2c2a38d2f086e129c1b690fd221b10bc448510b8a3e14ca45fc56b0aee22fa884c023002e134426a810ea20f172c2e28460a20b401c318510384f63d3a880c47b08ea225c08590f38ff6368e17a8764997302f470584088ab7156c6d18387017a0e4c1cd8399024a321c73e840321aa32e22adc393070e02f45ed840321aa0e6465c8dcc8aaf156c2e28556a04713448114dc9804e005c2eb85d506da2f626d1cda3072637226d1cda3023e0e1c05e90f318e239b41c6840321aa32e473450f388a63e4e23d847508de225c87988a69c330e6c1c98e6c9b4701ac09b8da3070e114c25384371c030e641c98e669b470e1c1c98445017a37a470c8403019e3e4c70080ed0e1a3a7431b910100e200e401f8da307ae399a880c06d0456391a7c9d0d5017a100c636869d18da3aca6fdc1611f2536266c48dfb02be36426c4c16102b2362287fc657022543f62fa8ea4a1f7009c00b85950b260daa705c5ef1c1543e619783aca1ef15342d3469d8186008c745814e895f103c21586c30db612bc0ac869d1ee943d6087812ea1e717c486f50f1898a1832659cc99196a325c0ad8cb29933326464d815f19a932660b0815919313e4e04c8f9302053fee00980051ff543be3c5856f116943b62f38602a1d7164c29850e9869e439e35486329d7f103475f4815852e0c9a3e5c7cb05ce205286ed0dd0f0143962f682db0c05438e101859b0c1933261158cc89fd30cac7f4486583e233da431c86508d211d4431486590ca11ac44e50e188de11d43c1878121bf104c23050dd91220824402445388a6436e2f38ea8a1b3229440382090f053ace05e84031d66435605e84090b2a100a75dc017004a16642ce82049c1701b42d4855a99730f4c306485f99ce08a46744847845608cc70547e989f218623d7c2e710391e7e3f4879f03da07c43d7482d899218323f1c82d05ce1f8a407ccb9045637023bdc2e7101d1bbe75d842a88a7179c3018493093a12942f38467017a01b416f82dd0ef64354423886b116a2244452880b081a179427f86ef0de21b14367842b0716114a423c8470ade218a423c56f10ca217c27f840d0de21b3c75f884705da1f2a86bc59b0a7143562ad85a908113a9603690d28ef701b43c587830ef61e0420684ff0dde1bc436286cf1d4a3afc1a487910f1a434e28f8558a1a301ac69882271cb91b462f086d11d7d1bb62068ebf09fe1b3437650cf80da0c2c16750cd84de4022865c26f040d187e30f820ea1930cac1c4837ca18f0734862c27d041d430e19983b08d7717cc30b45a383be085a1d7c3af0b461ba435d50c18956050a19dc33b0ba104660c98118a17f035403f50bd82fa3fac0778154a1770cec1d950b98e021b8285bc06b038e04c23f4d0b70f1a07b43f450b783e607bc3b650b38b5242c62f78614a15f104c2fc85d0a13717cc1858618a127066c7ac50918a3e14c2844c5f908b542162ce80a304cd3dbe1a9835f006937d600d8f6e9b5f342c722838d1c8d209e3ae8693056e209c6d786031bea3b14841c8d50ad21e726fac79911a215b446f4daf904e1d7434982b71bea1e64468856d0ade237c6d7886e9beb209c6fa8ec58afe15943c94df5904e37d42f3879c9beb0adc2c0856911aa36bc43648278bde37d43ae8693104e37d4762857f05ce1dc2762c2b70c0642146fac75d0d2620fc15b87770b0215fc40c88451b5f129474a47a7811602340de81788ebb1d7485787a69b5b17bc7624d8b899205f2247c48f210535de048808d099212f2417c5e90c051d76174875c900716ec365842a8f7b164c306445f8922117a317c4c31b590ade16f90a321660adc317875d85ce1e8a317c7bd105e00ac317875d21363ffc85b475d85d615c43ae474b81160064047802b040609a2317c74b0056085c18f8319011602342ea859b0c1a18bc0bc8803212118be07c90930bbe42b485884c91aee42243174d778bfa1c7c36282e70faa3ad43f0482f8d26209e17387f89007362c6c282e31aed1d2e045808f04ce098c2cd8db88e4f125421d46938116023c14b8df4856f0b7c851880321661e9c15b8daf0e950ade856909b105e07a485b80f90f860a9c15b86930e4e209c3bb50b78116023c046817902fe0c7c85ac60b04cd42ce17490aea163022c04684d3021605fa856c08b011a42b2857c2f30f85209e742846708e211dc2b68827104220e420985f508c136de1f385a70dd219326bbc08b011a35dc6c24dad8122023427384bc9b17023c6d68d8b02b6057c6db4d8b9b5a022c0478d6302b2362a856c4cf038a05f2855c2e705e61e9a854c3a90959429e24285eb1d514276048808d098a4272852d0910e95428e8428844a143))) (q (ReplayFast.packedGroup 6 0x5c1ef842708ea10a423c8d4106d233046978735099a072416f88ba9a5f01ac2338ec099830e1c1ef8427004e005c03584291a820da426a87358e6a01ac5ce860c87bf01ac23380f90186008c6608d2f19520f7c66f814f02d604c21efc06b01f233046978ca9173a02f400b83df014e02942ce8f4887bf01ac66880e9031a045432c86531a5e32a423380f902ae040c02480471a8233fc09880bd07be01ac5ce8f369a5f01ac66880e91a5e337c0c68f830f2d34be061802302a93306233902b1102117426c84e508a632f6444847b112d1e5e020815f0205156e01380170996156a3c6c4cd1f4917fe0b08f968917122c27d806b19a22e7421780f9070e009c00b85ff19de061c3c6850f092e128c3cb83f306d233046a08ca90092058406581ad0cda0ecc31f8d4b11bb0eec04c479791ba160c2be879691bb23742c0879a9163032c6fd478d8bfe1e2e03581308bff01ac668850d0a26353c2248d4c89171e2c1c390d5017a1024201806b1a6233442458d4d088a17fc25388b10f3615dc2b5878d0f220d8484848b180d601b468885830ade08a44698d290b6a155a2ffc06b017a0e1c2048cd1091635340368d11173a114c2ff84d909b622c41148d290b6a1852458ceb30f0d1e2e217806b1a6203e465e88b10af61e2a65ec38721aa02f4201806b19a2122c6a68445197a129c2688361206a110265ec5ff1d4a43ba245c44908de11cc22988ba885f01ac217848b1a5e399c65e8125197d32f6035838b197939a62a3822904de034c8048385001a004c8654e679a5e122c0358e66997b049465e4e67891a34c2731cca91bd7183405e83db198210126e9c387017a10142c9885d870e21726e8c06b199f0e2c6674dcd857a1c2a6e5cf9100e134be1cc8d2e8137093c04d4dc98a264352697c393091610bc73381251b99330e1b48497080521ce1c38cc30a1e21ca661c387017a100c1e9887289170e1c24588739b6e1c5e446860c89170e1c2178027002e10d41e98368885f0e1c05e8027002e122c217871710e60f4c1b484cb080521ce03588731a620e5c733487387220e246974717885e122c1c3806b1b9634d47368873071a39a2217c48b070e009c0118017085e133426784cb06d21c5c0878cc2998b17742fe47178046005c087806b0e2e32fc1cb8dcc8e2f0e441c48cbc885f122c21784d908ba0e1c05e806b08060f4c26884d5198a330c38b813105be3a62661c06b198637441c68dce998b122c1c380bd2212100a38bc38710c63314440448b8e2e0e4c38b806d09160e6c729448b8e2e122c6a2c39b1bdd122e2458717070e35147318c631ba5351638b8227085e122c6e48deb09b211746a28e7d1ba13866068822704de1bd43578631000601c26f5c39307360e1c05e840300da01847328def1ca632d40688195044e09bc1e283d71cfe369c83580391bd318c40384dc98e2e122c21784d908ba01b46e48e6d1bd6392c72f8451044e1e0a6e4c42f09b2117403683911bd2391c8688d4588921e0a38bc06b0e2e34c41c78d348e2f3724245842f09b2117475d8717023a0e3c0358e188e2f0e1c05e840300da01ac0308d2d1a9a334c68a83e9032a0e2c2a382291a8a0f141eb8d53195a1c5c06690cc9f272e843064ebb885e3aec6e44f73871e0e546a04ebb89b239f608e85149b930e1c0358e7c89170e1c035848b1b9239f665f8b8719860e246e98cbc9b93122c1c38e7d071a0e446e48dd31b9d39f61cd8dd09c333344677844909fa2272245c387017a01ac2458e191a6234d45cb83891f5e34bc2048db70a2204da245c48b085d39ae17a8754996b0e641cd8e7c89170e1c245888d196a1d9e1c98c87072e31fa245c4d9070e183408e851521a910be2458393085d11660e88206885f10bc22c848b0ece0e1c2828e6b190e0e646e98e7c8cef09d433b4e6b8736122a6e9c60d1b6f02f41ea90fb0809331e1118fbc998b11cc23588968ecf0e6c740455b899a0da2245c42f08b2156c1c380bd00d61d9c202848b071e0e545ce8d4121f63a42245c0bd070e1014282806b174235341c3860d21f6122a660c017205e32c62cb860c8ecf10bc22c855b196232d43b34cbb862234f265ac06b17422e741c48b9a8ecf01ac3b388b5891635323b3ccb507e60e3c748806b19fe01b468880bd004a16741ed82a1048632a469488b504421d9a65cc221219532d600b80251d763fbc7484cb1885e11642ad838707aa223474848b58496093c67c488d804e005c2eb85d506d921ce013801707a610e41b4455b80d6353c1c78d5688b310bc22c806b0ab614240928d3690bb21744398347111917ae17388408ab710bc22c855b071a14242f5455b885e1164284855a8e6b009c00b836d0b320da22f5c1251cdd156e1c3850f092e156c0928e6a8ab7009c00b836d1ee60da2246c38b1a5d122e1c58d44885f10bc1c38453117632e42b588b488b310bc22c806b197e374c1c380bd073637442848453117610242b58e0b116911661c98459091a114c2f5848b1d51123622c806b00da32dc662842f091a22ec2a38577116a43f4458448d80d61434246813088b301ac6628cb1197610bc22c8cb50256330c225850d113911660358cc5034a04c4284806b198a10bc1c380c308a61cd444e84f9094e0de420a84c5116a11040358cb1030e01b465b80bd00c2) (q (ReplayFast.packedGroup 6 0x2172399c3e301d20e1c036806b0e6614246f58ba3171a2e445ca878b832a1144069826f0d5d1cce1c380bd080643541ec806b0f161832398c8a1011201ac39883d907960f6c5cf860c8e630e1c05e806b08061cc424b8deb0e660d145cd48a1810601ac1c58ca690cb1964432864690e70ae4825486586ea045234ec3df0ab612341a0869d085d20160658f948d3b04ac1c380bd00da01ac3c588050b6e16d42ab8d4910ca143c75984030d3a13541ec8c990a861d7a432c06b0f16218e7d78805870e02f420284090f02143c74b478b87162e6a3c0c0bd05411ce628790288e1b02f401380171985122e446848a895f34bc6fd83e3065e190431e86551de6198c352839b095e0eb2311c7810e7203f43b6455b86820e4c2ad461d80d6405c098455b885e156c1a0844b091a03e430e86230a1a42dc0df845d109e0bc43aa4623870e02f4036806b002e0094201862310c62274440847b09a210f445384430b8e0b747bb83610fae080c87090d910ca2282311c45d204613642298cbd08ea11e445d461d81f21e2a2adc42f01f201ac098806b174201b468a848d068210bc1c380bd0ab6100c86a861d063634fc30682bd05b206f426888050e8a03f43dd461d80d60d0405e842f0ab60e1c201861d21aa3e4a2adc0e9018602f40358023002e13ec286845d1aae06541f48451073619840df86eb0eaa1384254814f19c6057c2558cad1aa60f2c053448d868201ac2ad83df0919156e03583df00da342c5cb8341070e02f443983d30ab610247d78e0b1a4a151c11487908417010404180e9030e34bc06586410c7a3bcc31186f50416044a2adc70d085e03e4035855a90e710bc07c8387017a01ac201870d0ab7144c09a448b9b6e02f41eb84030ab618321efc39306810e6e0ca834388a204521a0c3df06823804439842f068201ac07c813486830d041ef83431b3a122c1cd8e64891736741c38d7f111a0d0421783df19820e1c05e848b1a623eaa660cd4501f20e1c6d38dd70736034406180bd00da01847298cc11cfe09bc783831b0c6218cc31f8fb11b4a3a026ebc027002e37261e28e8d20560da26d3c39b1b4d36960ca906a9b3b04ac1a0428f85de0a3a6bfc34107be04ac65a4cc181a201b46f78e531cf2089c1378f60868735fc1a18cc09aff0e1c6e48d31870e36dc65a4cc1870e3eb418f860d0c3b030c05e84d51e69122e1eb8cb486870e1c446875686830f7c217848b0686385c1a0861d04be330405e8017014e308c1c3860d099e100a660c61d04be308c7a4461d817a005c30e80a88683375c074806d1c1e00ec1c38061004e005c6c88083019234c46608641012e026412383b91cc6381c79c81cd0c66188432983410206386c213836899833644064806d1c1e00ec6604d318186008c0ab8d30998318d41158070868710bc24583df0186008c1a18157198234c60a68d88998310bc1ef848b0686055c0368e0f1e0e18e4348826f044e034405e8017014a091c178828c8c3b0e641eb8e1a8687375c074806d1c1e3c1c31886330ca618fc068803b070e018408184271982386c1a28343013239f46c88e151e5a381c30e80890e620f2c70e4cc1804e005c1b483b907ae02646c8470d885e03e4035812e8917122c0c3818b1be20f7c217806b01f21c3428481308e1b01b46f080cf00760e1c05e840307720e641158ded00e20f5c3198d7f0c7e34ba245c3df085e033c01d8387018602f4011848b080643541dc870d198234c430684d5098e0f4c0a78d890732030c6d28ded1c0634bc0748f470c8239dc7798fda9a6303e41c385d50c1222345fb8c7f177a060407481611bf60d243ad4cc1817a0e1c86a840307ae0f643068757873231fa386c0bd070e100c1ef842f00da1c346ce83d707323942386c06d1bc203a462380bd08060ee486a80cf007605846978dfb0c82190c2138ef31e7619c43868e53035a1114253845309b6183475984d50ead122e1ef842f1a6219bc660848b0c6a033c01d838700da3aec6f08c4701d23cec6f58e529d77033c03580f9070e3ce474c81311bd7143c6f54e99802e00947f78c3499830f7c21780cf007619bc31a807101f201ac7f58cc10262128c2c187649cc7005c7be4d3189f60f7c06781ad1983030c0ab8023085e0f7c2458d89029e130c0b08387198236dc1cc8da499832ef4306448b82b2055c1c380c3017a008c00b80a7099a0f5c245814f198231fc6f54cc1817a005c05383cb099a0e5c66085c1190e142425c4cc1817a005c05384cd070e37aa245c387182237aa1efc06b085e0e1c5ce8d3119a203a424583df1a9a33046778187022a3bcc3378e990a1e3aec0658e629d77143c27d806b19a2061c5ce81ad02c2398a74cc06b19a210bc698848b198233bc0c380e9022a197c3488659070e01ac67780bd080610242d68e991d7601040248ca907ae350275dc3b90c7e01ac66880e900da34440308d2f19520f5c6a083cb1d76352c68f832d1cf93aee05e8017014a091c036806b1a223aec12a8cff1a52088413780d3051d34be0b08d2e9d7702f400b825701493a661dc863f00d6334467780e900da344407c8061004a055c8248e6719520f5c1e58d411a9601241968e7d0486347a73ec08703a21882733c0411a5f032c04c4cc180d60f7c0958d4c8e6b17e416b43df80d60e1c06180bd004e) (ReplayFast.packedGroup 6 0xb9c55b4a3394660b945214da7837a0c926d2c13b02f9367620e80349aff06c406241e583ca075c2994d5786b6424248ec2f505da24726a9c90f05e229326a4c0e505493516238847b162134c620f85d09a5f017c1014d01894a3aa267ac01f040532b614a826a922b24546564cf38bba3b0a678c7050dfd33ae0cc80c4995733046554ce982660e840974ce385ce2b7a66aca3d05d62432669c5e70c31333e077810e964b11d423b84691649330e0cc81c88ea71d4c17a87d0922b0bd448a4cc185da0bd41738910995732e46554cbd88ee11a453b4cb985e20b944804cb585c231c2657c47508ee2982656ca3b05d6242a655c90305d628ba4ccca4105ca28c243cc0cf1b950ebe1f383ae90ef133c85e487581963f721c2c0cb070920ee30390969063033c0d64811832a3fda183c277060d1fde0c98fc68fe709ec78f479781c2266204dc0eb0f2d010e021809a8fd70e4c65a47e5832243023e7c5d7215d1ed606d90508f630fac83647ab8abe21d2333c0ed0ccd1e960208ff0847709dc11d471981a61c6238ac0390e291c9e26587268e63068439847a1808234ba3bfc19d1f511dbe06d8f788ed3035c7e4470f80ca1c3a384c0c90e111c0e02690be8dc70b7c83f46c180aa3e1a258c54d0c3d126617682e710210efe1e083bf05ce20ea24ac1c70a290efe17382f3077e166c3d243bf85ce12540448083010e12642c887030d820efa24cc5191061125624a859b0b3212c224ac49510ee167417987b0892b125424c86e30b2a0bcc3da46e3893212c617987aa8933165c2ce8878892b0bcc24a859d0aea1dfa24ac5750ed10f061e0876f0fed0f0630580850112020c2ca85930fe61f3c3f5900d0e061b0437183c1067e0d1c1a587cd0fa612543f284990fbe12c4741840b0fb2120c21d44998c161fcc2c987eb201a1c0c3608089010616543e783c1068e1f341a587d3067e1bfc39084150876119c24c84830ffa33143ec4495810a022419f834b0fa6125421d840b082a12c43ef476f8ede32ac3d0859b0aea1faa655c2e90f81329e18586ba9937124422e4c99805e006c10146458c8a00040068fe693330c7c0e4492183aa086a45fc5cd0ab122c6068861e913b173c16948899daa01ca440c32b0701187e7fd861e90d317c420d84f108b5219602d810e90c70bd417b89f68e2f132c21e45738ae61c5a2b3c5730ace15f45bf485d90ba15942bf89a490bb26ac2b48b3a8f17296458a80fd12411cce38b8b370afe268a38bc5810afa2762386c34b06922662383c55d0ae615c459d469d966e21a459845ff81aa3f922adc527006912be545848d85ce2ba2245cfcb0621114e14e8597054910be2678cb087bf0f7c444847111010f7e23b846d11390d062a690c484170d0410583df072601ac1c78cd287bf0d041c983df070e02f4201820b00d60f7c1a0838721aa10bc1e98cce885f01ac5c4860c87bf0d041c9806b04160d045c48fd7070e36dc6e843cf8b8216f423243cd8b3217547434385808217fa1b9c1cd1971082e2ad842f091a0d041ef869d06e60e1c0958385004e005c1b68497093a121c105845306d60ee407480c300d601842458cab193602241f1832f079a061c65180d304de228443284510d7232bc1e783ac88a701b4035848b193d082e00b8387004e0dac1dc836d084e03a4036806b0082082c4588ce6841701040498017070e009c1b583b9017a01ac030820b19e210241f185ad08a612bc67490690e6606540c6819319e63354675878b0c261c1c87b8cf4895f01b42da8557117d114e137827d19d216d467a43858e2e0e1c446833f02561c341dc83d306c2218c020846701d201b4035838519ce344c06584ae870b0104049838700d601841058ce919e241a413783e3065e1ccc0ca818d032633cc66a8ceb0a12114c25384450f161ab42a383848f17008c31f809902ae4192399c06104160104049808301d201ac011862910ca0af431f8ceb0132055c8328c988417010404180e9030e032c1058d2e8e2f04ac0748387018601b4035806109161c346558c9b193e0ee404483e3065e061c1e68ca301a609bc4508865088a114435c8caf075a14241e7c4a909f10f361c3870d07a622344314373804e0ecc34e83cd079e1c5a105c6410c7e3bcc4328115016e0dcc1054717870e1c5c34e4731896e053a34ec3df0ab61234095842f01d20d041c380bd00da01ac030869d0e621ccc65681870f16100c1dc83cb0716343c6938ca704de034c0b08e670c7e21923c5c12b0e6232b407484fb0a12125c65e832b00921e2c42e85d51ba63f5a3c5c18700d60ee41e5878b015e0fa42ff8cae8f1701b403580610f1634241058ca28f17061c074806d00d6034c2ff8c9f0f1632ba65ec18700da01ac6878d271a8e09bc069845107d21aba656c06b071633b2399c3410ab60f7c398869d091a04ac21780e900da01ac03080250e6633c46898d431a56061c195804901a609bc432863f0c4239f40e68d211a02090c12382571fe232aa450c18701a61aba399c341065e0f8c246855b07be1cc434e812b085e0e1c05e8733114232f420148a1825601ac2878509092e22840c3819519e52286450860d065e0f8c6568cbd87720e2c036806b00c2343c676820b194d32b6036806b1ba6343c6768d271a8e114473448a180d6181c2ea8b9b07c2)))) (q (q (ReplayFast.packedGroup 6 0x7c4711844b1c4937663cd82d9101a08242f788d29993126c036806b002e00941d2835d1192080c0f88cc91bb145de1ae90eaa2eb164c84b51738be2437e20d91728907120c86f517389e211928b8c06d1c8e45be2288e4ca2db17342e282d2a2d7165c14b85b8a2d3173416b48bb888a0f7c44b84691175078e0f18244860f063c1834fdb89a63f6a65cc2ed1971010e06680428f4b032c3d25039898640e28a1c59b228540ce26290328e5709fc395462980ca18a2888c06522211cbe2a6872f0681459e0c39126a2cb014475e4295852a03128b1cfe30c3545862c9915fa01a36b28aec05d06d11c5e24b8716a2b7456482fc6190646417c1905159861a031224ac4970929455e2488134995b02746565155811602441f05153811a024425f48b58fd622d2887ce19221d454606a80a8a29f14841ab8530a1fb43f429c514d8cca18ca8a5c5530ba145260e28feaa28f17dc2ac5145882a10640aa51438a4607e429941e583ca09128a0c19b02f129561738a54a27f09141334f978bf23e5a89ec24504d144ee2b68afaa2730b944f351378ada2c8a81cc4e5207144d603f8130a26706840bc4d318bea34c2889c0912225422605d829c965b42fc84449a1963e11dc23c8b2d0ada2682898c5930a653eb62e681d91f5944be0cf8154a25b02fc2015005805e4012895c05f0a61444e1998034958f444c563847915ad444e23b911294070bcc50151298b722b86072840294fb29f41738ae0a24f03a408a5125852e09aa891c0cf0355448619c83b0a23f015c817511d9a6a397c1138e4aa0470b5c1704b4f8baa20b20a4c4c9084605241d984be9207408c4818b4ea23741cc16b5119828e12ea09cc17702ea04e288bc5f71c32174288ac7250de6140a1d7c58b075d444e23d8ac0a21f17e4698510d942611dc5074e19855e38627a0c0591e8111d650b8a2308ea2872884c5f908c1280e1738a029c330ac401a406780ce386287ec3690a4214ca3e2c147036205ea3bdc7c505da1dea87dc145020a06c40bc50f78bf2107c15885d0a1df2b441738a60a1c315ac4a6417f830205fc0d88154a1b30bb44cb50c58bf20b4a85fd025094d2ade1598f308c8b01a43224a4d949a0bb41728a3e949b2adc5264d7f81e203cc2e84abb957615fc86241bb837635fa692d0bf1c7a08ac69250d582aa05e22f6c5ed1fb91dd61738774906b0b9c41a47c58f7e0b943e250d193a608245bd4877836a031404e8876a19b0b9c57850cb85ce260a862c2e712d943061768962a17f08a41198d0aa17b133c30650b9813a0a5413350af88420eca84bc017004e01ac1b783a4a0ff0f24306506d8a321632835c561170541a62bb85790ae226a25afc40f081a2d7a244c48907492c3e1a58b0ea0a313ac859449f8bd2127a587c349161d408e2078411169910f6269843c96cf42e45b3501d88e22d222adc29b064d14962fa85d10a4a156a80bc40d1c39288680b8a20a037103c70e501785e629f2806c5a921663e742dc4ffb8aea265a7fbc55f0af2273a70ec5df1c3916ee2f282a70b753fc614d8e879d0e03127f3c4f919a53f9615385e50e093f7616e86029fb7042c24e843c9fa315d44c24fcb86760eda7e4d0b90b193f1e01984249f7b29641768af89f630ea41de4fad8a62017c0fe4fab894a436a7d4c59f09b2380a7cbc41d0ba13e5632986ac9f270b7c8764f91894a3b02597cb2f00b205fa7c3cf6f0a613e0e0ea85589efb147c29a4f6185b240827a4c4d90c3138562c9910a9a8b164c29c4caf881e0ea423a834508560ef45b4c6bf0d912d5675385fc968f404c1de4b2f82f605fc06b80a8964b00740198368963f2c7c2b5856d1335242670a8908963f2c5c2c189ba814313542cc801f01420d8c79a42bf854e177c15f4a5794ae2984543847514dd295e52b8caf08f6294252bca5708f2299a589cb13164a35147a44b1396262c7c5974b13968e2d542398b12963f11b423c8b1e965f2cbc2358b689e932d342378b1a9e3b127486d46dd9e3a136c36e458f8a3616842c74f47833605ea52fca5f0afa15fc4a64a5f92be160c52f4a8f8afe15b45474f3b811a3f4279cc27b198d3cde1d48eba9e6b0edc1f04f1f8baa1ef2783c5990a613b0e19983b29d830b7c74a4ebb89b61b747414eb389a6042c24d84429d0f07041924e6582163992218c5c708623aa2740c2150ab1355e2cc8d569cff076c0fe4e7d8b323a2a052c055014924264848a4c9cf317dc29385d09cd307cc0f889449ccf15dc4c2486390c6243a700c2f51c0137b62c9909096c3126c21e4903881a2d8247bc8f71bda240a47bc2ed05ea23da47ec2f511f939960de81809c2b0bb470a4e6380be0db270ec2a70e26406a70ac2f31419242617789f68a9f0bdc48442bb8576153a703c5390a660d8c80e4e038bce185247bc2f311ed240e47982ef1205127e24f8ea89c030bcc47f433b86720cea6fdc46d08ee2d8a6f8c0e5053937b61788dec91fb0bcc47e4def8b8e12ea6f6c2f713d137ae02b80a69baf015c6eb4a4585e20bd45224dd781b6029a581c2ed1605374e5bc846916dd37462fa85548e930bd417387488e831d0417587c09aa7160c2b589d4956b0bac482491d923a354a4ccc99905da0b9c55a4abb85ce2aea6e5c1c510ed1b7636e901e9b6f28d41728a44956f0b9c55e4a4385da) (q (ReplayFast.packedGroup 6 0x3d147ac51538b3640a2790c26901b2029a384cf210e11408e303808f0116099c3ae4f3b8d261d7218fc6090f2e038479d85bd0b86174c831831f1dde408a108c1cd044608428a8cb5903e226f28a6c05f1f160db2890c0cf00e544562ea80510406075c0ff86070e06118c13351138d561b4a847c5d50bae2d444db81f114cd3a1e14a8e869ebf3d7c3084f35838a1452671c63f0f412db67af807687a30f441b74b6381b60f5c8004b4d8326449a558c609037213b428a49258ba6175c58d8a6101fa2492557c4670ba6175c062910f155b0f7c4534aa98c1217542eb8607003200b404580bb211e0db479a8402954317542e985d715422ac455684770ae22aa41fc8aae964317542e9911316922c844e389c108f211dc2b8899d137e0fe44e24b219642174c6718a769643175423c84770afe15e45b18b2107f22db25a4c5d30bae2d245a64aed929a03f44734a9195220b9c576511388ce443e2de85c108c12d262ea85d7169215e44da51018c1217048a984f8a1e3112c2248c88a1d3164c73585b89f9b03bc39844b58bae3f3219cc339096a0eda86ec2c90b4542062cd8ec6a07f166c135501f8b3614ca80ad10f006940262f884f70c313f9620d91209f73018c032806919a13de603180d104da02e27a4c1d51ffd2d865ab822d16c13d0e20991089e1b175c8784e6b9c063e747574e55809a4542716c4112151388e2cc85389c3b023c77b4df984f6084a258c3eb096136d601f832d077643a46d9c0c900e936ae6d5822f044a38f26d5ce2d045238826c7d1590c312eae6c78c0102c22eaa6c7c15f02b22eb26c3cd8702be05646c74d879b0e05846fc4b83970635b24fdc9fb1ac120868408820970736f40ad8db293f736ac0ad8db48abb27ec5c189d913c615744ef4a2b93b225840f9894483db07b40f78a8a93f7387471189d70aca27524f2c9e5145607b44fd49e583e207bc4f24e238abe15c44ee4e1d8ada15e42bf8b7c9c27014473f4b8397062e042b48b7e9707158c2ba8b829bcb15ec5c04b57807a2d5a6f0c23300f1376601e8072812f00e404b4dc785b20ada6e2c0ed0229368e1e28ec29a6f12ac69b4cc99a9e12ac6a54b69830e03ea5b0c68f05192d5e1168070956f08ac2a3861e91a70cbc1f1837e919300e403948b1817e1012452c01b114922a61738a06914b00c41b54897806600c455b489180a2080c0fe88898b3614c2438c1dd042d213e5bb8b5708ee2dfa41ac545218e1a0437d8584906340241bf800d0026081a414c59704c9203626184e70975202e2d48554840b017c10247ed89923e12270c4e102821994372441f883e11823cdc05f22250ef623483bd16d23a8a3c3c26f11611e0e0cc808d1ded1cde0cc814c8e5f018c7a14713811e022c131876a8d3f00ec0758159019e05048a680728d2f0fa4864462781be01ac7cd461187c60cbc1be45d9872e0eec7dc454b89fa062c41845498746037c28484028a7b036c1e580a7003e0ec228ec1a5063a3d2428044df81a201d226ec35d0b364242226c0cf0e1e00ec44443318bd61fea181c6b11d3a0452088c2ed05ea213c0de875481ff44546624015802a1dea030c3eb039a1cba00ac0ff00c217c400a87e308e2171c23383df1cd6134c80a40ff81fe1f8c088801485830b9c17a8746822317645aa40ff80c21f8c00a85f105820c0c2f788350bb217cc23885fd0e3e11440ca84d901fe0cc408887ae86630b9c198437b89a6042c5b040ff8d8a11c481e80ff05ce200207fc42704160c4c036837b0eea082407f8e5286f703e40359171025e08240de8622860717bc18143319046136c41442c1802a17c42f782c1060722942b68782858317cc2f784d900c21f8c00a85d908e2137c26d84dd06f6202c45482a7198a0b0438e869505860c0c206811111210c0e189827b0d9a082c22a862706620dfc358869f05ce0c0a1bdc7e3002a11c403085d906f617f438e86950d9a115422682a70586152c70e444d8bb211c42fe871d0d9a1154226853d0c4d11362f982a910010dee3f184db0be617bc26c806d081a11346f0837b022243721bdc06d1bc217cc40482090f0d04462de85c7004e131425c860d07920eca030c0150bde1fb42b6876c802b00542f387fa802b17c43f180c310e2179c45388bb0222005426c84f90c1e184403085ef11a617cc40682a7112e10342ec806d00d60dec28e8e570a923f9431386f10d8640f407c903f026114762ec85bd017a01b400b81250256147407e876509920c940c08f790c191476206851d20790dee44b840d00da008c00b837b210e40f4087851d8d86371c2a48626822317c443885e70be620342f788d3114e22ec44b831300da44047298de1094e04441c380ff1c8d0dee03580f901fa04bc0de876481ff01ac0368d11024a04ac6e28e0f01fa03fc07dc0cf03563c34039401590e2179c2f888a7002a17cc40685ef11a6225c2ec845100c214f4153840d0e261a5c16140618bde234c2f99101101900562f888710bce229c45d87e30be6203444b85d90bde234c80f82a7081a1cdc189806d00d60184362903d01fa03fc07d8765037a1e6c1048e551a2e3794709837b02221c4c06781ab0a3a0052438c5e71192082c438806b093604d40858da2919317c410588710f3633244538dd9093601b40358017004a0e941ae88c90406) (ReplayFast.packedGroup 6 0x1f543ed86c70fcd0c1e016830702e606f428590ab075a1f22285c5970ec240a46dc4307805a00a400c810f213a1d62016c589060e1dac016850b0f861d0c17a873c8e871e8c3a1450b818202ec34987c3039100b63b5879d0042024404681c7037e40e426184bd0a161ef401687b70e8500b600c909d005a0dbc176884d10aa2144425874d069611b407e8dce8f7b023404884bf0b821ef23c4c2ed10b206f43c4476b8ed61f0e045808d20a91ee63dc846d08ee227a3dcc88508e2222a3b5d0a505ea1daa3ced09d004202440469003098e102c20d84bd09b21e743dc87f922aa0fbc1ad87c310161ae445c85711165202e5a585711bf51fe62ce875c8f73023404884c71d2612f23cec08d0122131c25e84d92006106c205909d004217ec1f9859507e22c4c3d3879d0ad6218435c88668f4f172c2e3880a8f3b224c35c88b6860f1f843ca87e10f4e0c1a3acc75905ea1f822c4c08b011a05e42c4879d0e860bc43dc47b785e21f223cec7b705ea022c04681790f391ede045808d02f20bb417a874c885b1034236842c8b13022c04681790b121e243fc45898042022c04681790afe16223c7c35d1ef902563db883f012a21ea2ccc5990f1d1f0e01088950ae2223a3dcc7c90d261e8e17b87a2812b0244045808f011a02546d08d83075204f441e47b381160234775479d8d261cf6179873c8f2b0bd43ac472786ba40d439347938176101c3c7c4d106c245523c4c2f50ec51dde455857f0f111dae01087f90afe1dc23b0c08b011e3e7a39dc1fd1c291c4e389878f0afe231a389cd8d00411bbe2d586148dcf0ea47e484ac8dcb02ec20146b9a2aa0cfc3774679845608cc6e045898ee20bd439d43ad85ca1f0a1b5c7e1060f0bb442940b98b3a3a2a040c0390b1236cc37d863a8043020485185ed060e00843bc82ed0ee1008687683070456436c0608311004202ec7b4808b011a1274092812b02f202e465c874c8173022c04680b91b0a36044fd82e310410c1e872882683df08ac11982311c3d02e6045808f011a37f46cb815b02be382408e8dbe810302042f690a28103020405c80c1004202ec7b485ef21a502e6413808101720c1c1d685e70116023475486031a0204940958179196607ba183c3070b3602ec00c802b00fe0dac1d684a51a0240b42e284859d1e22421d6c7ff05da216a1b5c6931f22420c46f430781760a8479d829c860736245c142d590fe0b5464e824919450b56125824d19f502e605c808083df1cec3b0856f0e9d02e6045808f0eba166c1334081810207bc05c42b78b9222fa0f7c0bb00323eac03f40cd9abe14b46b540b991961e742ba88df11b61e74465808b011e211405c885b1b72033413187b9050a07bc11c8e28819b02ec045802b08a644f414e40b9908a1a4c850408181020adc33c80b90a86151c15c808b0032023c015808d0432080c67b8d0719ae327c68c81cf049a0334686830705aa08ea066c61319960dac68b40b991aa20e487280b881030adc040867881730b9442b40818056086c048808f010202e468987131a32150c4674081810202e62a388c111aa436c2a380b88103020446088d521b602e6252886d0af61e4a040c02b0436332c015821b0122344c1f1808b193e023466b808f1a0e01a4060808101da06341b58d170c26343413b82e3060611142258d150a1213e425481431dce02e40668fe31a110c0e0468cd7031a03b40488d13075a0e1c1818610875b023c683808d19ae3434171802d003220642b0838f0716232c4518d151a1e12141b6436b811a335c0c680911a260cbc1f1802d0032114425584e30dce1b9478086b906fa0eb41c3838b07720dac68747139a0e162c68c42db82b606b215bc2b71b5a0b6c86d8dad0bde02ec68084a308110b6e65088ca856f0adc87688db0122023c68e8d3305b6162c69c42db856e0244699808d19b643b430985a90ed634dc45742b78cf2226438982db056d1c4e0478ca90e26023466c8cc90a760ae41648557199a184c07688111a451c4e05d8019005632ec2ab85a9054a080c045808f04c620fc389857511861ecc11c88328e271e5438982390eed20fe3db88d7047220fa664c0c1062132ee0158ee89953436c0158ca91dd2023c0488d21011a338429d80bb0102344c2ab827503a2184c2d48d5503220fa410382291f6a34aa654c091011604ac6c94899919622642d48ca19be6237a3b5c091011a1dac25e489980563ba42ab487f994233e41278d1a8ed702ec26184c7080d19e6048808f011a352c68f8cdf22fe19e4465887f1952236c2c58d510c263324457909d098e1dac44c487f997621fc3098ca89977023466f8091230532a60468cdf011e347c69e82e3108921fe0478d1f0122352c6a8858b11b51dae43f91851a8119e62f48603011602ec00c808f005619e4872820319fe1dac7d082628ed7022c654808f1a3e0934844876b045e34a233cc53b056e00ac10b8d11003245f40478d1f044a32ec33c86769977023c68f81d1011a337c0458ca90182093411d8cbaa2ff46048c3917f0ac615847d5877ca2ff0064015917f0f1d461e46585630f394616016801910fe0dbc1d4909d115d35061a58d40a30712f466488aea3031e4c00c802b22ff0864688822522fb080c67f4e078b32381a8bdc03300620aca8bcc5971f0945c62698f1e9e8b))) (q (q (ReplayFast.packedGroup 6 0x41ec61e8033039630ac3428c350a8620f2342c5b5187a09e4043824707e20ecc3f38c370306162c1f38684875f1e543b185b50ff220fc1d78025002e3fba41fc5d50ba61edc41ecb3b134a15e459843af8b6a1d8c3ca87f904a60a5c78987590b5a0fc41d987e70306174c1d78c85189e2f14648822b1b6a0eec419855f13650ebe41e8833045631145d88c3f189209e419683bb075d20f60318545176230fc62488c904f24412419c95b05ce25f23fcc5d50bae30f46148c330a8a08ac4ea89a513760fc41a589b08f2b1d8c2da85d50b7e16f43ca85550ff208646978c3d186a30a413e822b09611fe62ea85d7003a3d9a3f3c5d50532165c7788f59011637da3cac7630b2e091c1dc83f107ae1e3c129908b175d1a6e2ea85d305320a5c00d80e719321e5434d80ef0fce0b8408e810505721fe45f48c03182e063477280cf1d3a18dc3b188c920ee2ebc61983d7014d1fe6018801b0baa175c4198795007a0a5c2e987e705c20ae434d8105023a03bc2ea8c9900360a643fc883f046220f23fcc0cf01922eb405383f10ff120fe2e987950baa175c41f884707f208c429689b913b211dc4e648478baa41e241fc2970ba61f9c17082b90d360494077879518261d8c5fd8eff1bb120f66078f2317e91fe62ea8c1720f230823f3c7f90d3603bc60585d5193230bc3ca802f1032068c3f38c7290730ae410b48339bea0fc41b647e78f2a008c014802f0d36175464c8c2f01de302c40c9063183a033c5f880e70fce18c432b839b18d920860c68e9d1dce19c408a8fbf028120665f885bd0b860b4463482171882088c0e687f28d371e5403785d51932039c2e185d30b820a5c3fc818301ee066409782e105721a6c5e68be9182e00ec0898813819e203e74e863710171d8c039469b805e1fe42e185c101ee067c2de82970ba61e540378199025e0b8416b82190a760ae40d080e7007a16d43b1869b0c621cae11880768d37060c34d86570d6e044c5ff8bf30e562ff23fcc02300523bc23f3c7631bb102ce15c80b30156064c6638c7b0592312a3f0c5d319691f6e3cc8b208fab2fa42258c348f33174c2eb87d50f3211a42388a6e8f331f542e98799211d1f562ea85d30faa423c2368b7903e2274a3eac5d50ba6175c234847122a11eb62de85c108c217546178c6b18ea31c45f88c6d18820cac225854d00c229cc0f88b6a8f2b0a643d687948f9326e44ec846d13811f0e225844717f91ef65fb8c8721e22c823dccb710af2270a3d6c01b00fe175464c802f0b7e16f42eb85c10b6a3dac1fc83f10746155410c84610f5a2fd463f8c33190231143db844b044a270a3d6c5bd0b8211842df85550baa32642e985d70f5a2fa461c8c350f6e112c4278b4906962d0a3d6c5bf0b7a155429687ad0f6f1edc2a2854719151ede6278543188d1eb62ea85d30bae2754427822518951e5614b82990baa3264073802f171e1e8c15c8b890b6a1d8c5d28795171a061c089865f1da21eb410c8b910a8a089486347ad8b7e16f42aa47958f46175464c8b8f003600c42eb879506da2e6c2968fbc8f2b008c01485bd0b86418c0dd82d1023a1e523d1c5d305c22e5a3cec125172d1e662368a868f2b170c2e08793033203da3c9c3f903911e162de85c305ad1dde576899a8ec70a5c3b18777070e16fc2de85c30b2e16d42aa878518fe0e3c1c98c81173604b4381878905a51e162df85bd0b6a155414b87630eee0e1c2ea85d70b2e22341b38e8f07ae0fcc3c4878f011e0e1c2de85c30ba6175c2e082d71f3a42fc3c2478f8baa175c13487591cc51e2683d907304d11e161c385bd0ba6175c2e084611626321c1c98ba08efb170c2e985d70b82129c85f8aa91f3a40823bbc5d305c231b463583931d1e2e5a3b1c3990ec51dae1f6871a8ec7174c14b838b0ec60b846364763872a0e2c1c385bf0b7a170c2cb8b9d190e16d409691150e061554169907b04d11d66019801f10751d3632e82688b4b09e42d2474b8d5e44443a1c01106f91cf639e822b044a33f239ece210462342a39dc1b90a291c9e3938ca30452327a393c22b04663662389c84710bd1b1e09681ee8cf3036c1ec84028b3308941158d048b131624702822b19c91626118822519cd142e4078679045232da0f7c58903de142c2c481ef19f516261178231044a3422285c22919ed141e17882e5122504fe07686410c7a190c77986630ce23b9479f813e875b014c03f420586da00cc1024019803200ac39d402180420c8e409802105ca0b9c3e440219e760082183c51f0b5202562f78554805b165c3a5402180421c4c3ae802d0b3602ec045808f054a099a016c3ad012a00b41838d570b36371c28f84a90a16426c18590990646421c28384d68a1700ac10b85ef0ab10c1e0108ec50f3215b446840958a160c1c04a80210afe006401581fd1d8a1e3c3be4095860e1664016886f06ba3acc04a87628a17166c1d687270f250eb6010830710de15fc3be43078042160c2be8798805b022c0148019011a00b418383ad021e362c3f0802105da0bcc42987ad0d261dda1d6d09d005a1f840858794860f00b4010802900320c1c1d6810f213a1dda1d6c307005a069407c8091011a06fc0b981bd02160dac6bb908d097e136420583ad00421ee40d287890afe1e142858cf31115142e28582ed1099142e75c842c875b) (ReplayFast.packedGroup 6 0x18c418f411d81660a5c2e981b105c20ae41d7803d023a04940e48c1f17962f9c0c980e902263a7431b87630e5507260e481b10ba60a5c0fa8bf304ee062406783af039e021c2e185bd05c20b5c036805d007a091c3b18dd9046218c4319872f0d0619cc11d81f70fce2f9429681a117ea2ff41e883e517f107d606783af0392073c0d8811d024a00f4123826917ae09dc3b18dd9046218c431986830ce63c6417381f484d3033c1d782970ba606c417082b9007a203c38741c9852e174c0d882e1023a049405982b900ba09541d7803d17da2f4460d88130e1d047605982970ba606c417082b900ba09541d7803d00de1a6c2eb81310f1605b408e823104d1047602e806f0ba60a5c0d880b3075e0b8409885d70d361e2c0b682b9048e073c0e480cf0239072660f8be70372300208ec05d00de174c14b81b101660ebc17081310bae1a6c3c5816d057200f408e8bf3181a08c4791411d875e073c02e806f0ba60a5c0d880b30262175c34d878b02da0b8415c8247023a2fec60981b983923b9208ec3af039e017403780b30262175c34d878b02da00f4123811d17ca08ec3438635101504760c4805d00de02cc09885d70d361e2c0ab83af007a04741188878823b06241d782970ba606c417082b9007a13ec3cc880f022d02ce14b85d303620b8402e825501160ebc34d85bd0b860a64123811d016606e40df82b507da3bbc16b43ed8bae08c43119062856b2f445e382b50e6e2f2215ac1cf05723b9432c865f1dfa3b4411d83ec816706c42e982970256047417082b900ba09541d78299048e02cc5ef8bd1178e1e640e782b502ae05ac5e48ee50cce197c1718ed107db2f5c1648fcf179d0ad63cb8cc30306066c5e4811717ae072632c8efd047502ce0d885d3052e04ac17082b900ba09541d7803d00c60a6412387db18b62fec04381cf01d202cc08986591dfa18840e487971986066c609823b18f5072619485d50bae027c051836f19020cac64341b18bae1a6c02e82b507da095404583af05320a5c1238c53039e2f540e4815702d606c460580eb0b4a31a411d86691f4516962de85c306223bbc16941c98bae1a6c02e82b507da2f541d7806f05320a5c09a85130ec6072466187770336302c1f88819003a029a1f6c1710f150ad61d78231183a033c1d7805d04aa314c0e7803d0532091c03886330ce607dc0fa85a507da055c15a816d181606141768f28856b0ad45ea45a58a5a0f5c63543eda00214b4635431f8ec601da134cc0717da306c0678f2280bb1d8c2cb83af03d209a434d85d705320a5c123831f0b4a1adc087801700ba1d640648715119218c41f690650f1e056c3c28c208f1f1e1460743ed8192018c2da83ed0f0b1754118852d0eff263c176895887db020c63b8c851842062413f815b0dea303c1f68f6d19051d662ea8bbb046214b44c7873185e223aa35bc03d0c12174c0ab817d0e2a2eb42da80cf00e608c431886370cae19c435b8bb9031206b45db84fb05c2049415c8bc117521e6408b46b7978a16fc2de819f091615545de8f6d0a861e422d2c08f023e04742d2819b0d6e055c0df871517821e6455746b78bae043c00b90928b4b16f42e182d110e22fc45db8c691882032415e8f38863f1d8c031869b0b7a0a5c123831f174e16d4064871511922f8c0ab86310b4a2f2c3bf86148b4b055c041815b179241945eb818904fe1bd480383ed17ba1cc45f0431f8ec6165c1d781e904d2174c14c8297048e1694170831f0c12060435b85b5075e16fc2de85970aaa1e243c2819f175608c43db88ec8d6f165c1d781e904d2175c14c8f590462188a18fc2970ba60b842da85bf0b7a165c09586b70aaa1e2418f883e8dd3112c590431f8baa175c1fc83f1212e0c7a35bc19b0cba1e122d2cbb70e2a055c0b0815f0eee307460581990f250ebe374879504a61d642ea85d70b2e0ebc3c7805f07e20dba1f3c0c921150ebe2ea87951b721ba41d787630b4a0f9c2da8bc507da0fac5e18e991ff10f9e3b185a5015e0a5c1d787950dd2094c3ac824721161c541dc8157076616d43bf83e719220fb464743e787ce0eec64245a58dd21e5412987590baa36e41d786090b820a642d285b50d6e2efc1d983b707e21fe40cc819d09751fe62df85bd1dde155441f46b78b6a2f1412985bf176616f42c586b7177a15542a188cd0fcd1ade2de819b0c2d169612380c921161ba43ca82530eb20ee42d28bbb0b6a00fc5e283b3177e0cb403986310d5641345de45a587721ba43ca82530eb20ebc34d8299052e091c2d683b30ff20eec62a85b5190a00e403986310d6e16923fcc0390106018c2eb8c590b6a324413c80730e2a18c40ab86f510ca060c5ee81c907f21dda3cac6e9075e018c14c82970b2e091c1348baf0106032401c876300e61c5431881570b6a1dfc61e8c3b07da2fa40ca86f504fe09f46188c29033601b47ac478b80aa043a3bbc5d50bae24943c585790eed0f4602c85d50bae0f42374c7f904b6095461585b50f2a1d8c61e8279186a0fac37447f984b60ebc14c80ad015e1d8c3fc86e9986616d461e85ad186a0cac82685430d661ba42d347f9811617542eb805907ae029c1b7802703750ebe14b83af019e032460b8f1317591a1602e810e87a30ccc1e843af8b6a16fc2de85550ec616d403185d50ba60ebc03690730432)) (q (ReplayFast.packedGroup 6 0x325c0678d690306030c0608ba70c4a35d419c82311abe359c0ea8ec920e60b2c16382b90a7615446b685d107261cbc6b981a11ab6414c77290770cc23a746b586b50c6e16940398423000e0dfc1f19056867318946ba8c97019e35a40c18063174e1d8c15c8ec91abe00f410e821710e201c429d85531ac618d40ef8d6d0b5e3ff41f48d6f067235ca3b1cc97019e060c3b18d5f007a3c8c0388d5b0c62068432b8d73022e11446b64763992e033c6b48d6d07261cbc03c8d730c6206843b0c65706791d3664b8d69062a09c40678ec91abe2d841238249047e358a312cc97019e18946ad81a10e991c6e38d875990e2021c6b1474d8b3e186a182c0cf062a08cc77c83048e5f033c0c180bf072611441f4864504fe09c413b8d751aca358c2da8253054118963978183192e02146b6854307d60e4c312874d046207546af474d81da02140c186488e5f325c056827904fe09cc6b18d691aca07740cf8d591ab63cac6af803d046220e4791472b840e1c3e37a80051bd11ba601080c48d6f066c0d18d5d0ed635ca1c1cd6d003a01fc1c38d75005614ec1f586b7070635643588e9d04fa35740c3811520a6067c77746b79ab21adc22881a31ae51ade0158f4a8d670c7c64b46a39ada1a6e22886878c2635ca341c26d0cd303946b2445384e23d5c6b241e990e2358a06ec21900da359c06e802105b20a94229915e80eb01d406f8c9680eb073c0f48d6d0a76031c01e8393046201d47fe86331ade03943398d65049207dc6d180cc8477034411d40139ace3c946af40118022004c08a8ed9041d003e35886b31d3a3b4408a800f041d196e035865a8c4f055c0a64623831209c437a45af810e09dc781427584de09d46b28f5d1ac5169e76980788b4b3cc4827426383ba075413180dd1f41162e6b18d5f1aca098c124822f128109a61f482691ae511668648e8f1ad50fb61d9803304890f467648d5e875f0b246b3433d9dca356a140c08708b1074606f81d1070e192a0e8c1d101a6357413ec1271acd074613e83eb0a9a08a406f806b050220c40c18f5903a10c7e0968d6683a335946b1827503a2153410786810d460fac2d785a6856b12dc1da426987c635bc0488626847b09146b1423b8c623782108cf4f1ab107d612d8f40839302740c041b980ba0ba41778a2e836306c412682491af906c66bc824b1bb906a6264911880bb0bb417982e713fd011e02e804703522e340d8812b17422e24590844b173906c602e8b970353011c2e9829703520b8460e81b102521f820d8c2970ba606a41708047183a2fc40358b21089231cc0ce87e6835301ac02385bd0b8606a4093812d184a2f9c0d88b2108920b5c61381a30fcd06a60358047183a16f42e182d103361f9a059cc3917d21ba461a404780ba0a5c02382b90f4602cc09187e10ba60b845f885d50b7e16f42e085b518ea31b42aa8f3c81670a5c02e804705721e8c2e982e1048e2f540598bb70f4a190478085b51d1e1d8c63a8c6b18da0476195904c81670a5c2e9804705720b8402e87a304b61c0c61783f90fb60e8c3f040478ec616d408e80b300da01742df85bd0b86170414c85970aaa41cc3c4907b04320874045801d0396011c1688f9d035211941fc807f174a2e245ce8ba30a8611445914047825a04945c48b9d1f722e3c5c98b87008e021c074870f0cb21884195832f17360f445cf41a980da0b243be83a3172d0476059806d034a1a6c2df85bd0b86175c14c8597023a06e42da8133009e01fc08781a907e21d842aa8789043208740b6803305a20ecc7ce8bf1181631d46368c6f18e603b42a188108373069409b411d8166069402e869b0baa174c14b82e1059204745c4813117323d245c781c90bae091c12a878b172605b40e781b9171507262cb874c823b02cc2df85bd0b2e04742da81c90aaa1e220e4c1211d1e2f645ef85d30baa16f42e0825b0e062f341fc87990a5a11845a48dfb16dd047609085d3052e02cc17082c9048e06c45fd811d18f60194074870f04aa096c381865918b630e477e8087039e09dc11e80470c420ca42da83f1076632542c58c8c836316fc2de8597164216d42aa90730f121c0c1fc87db0fa906a62ea8f64816701740598b910352312c5f58b210896311a0d4c12d188102ce12380b3035206c40e4812d17e23fd4091812d17a907260968bb6836306a40598297048e06c40e441e7830e112c08b41c98b7a170c3f0811d02420b4a0d8c763035216d42de806b0b861f9c06081b105ae189c3de87c3164106c62de85bf0ab220fc3db8aa0835302cc02e85bd0b860a5c12387a317122e745c282d3030e3fd45c381251742112c08b86610d6a16d43b187b1174904765e08bfb1fea2f7a059c5b50b7a16fc2ac87630b86096c12a81e700ba0a5c05987031d1e04741d187ac816702cc2de85bf0ab2174c2d68b8f17122e4c5d28b9d039a08940c3808707d6153441f88351322277c10383f903523fda08ec08b0d3618242df85c1053201ac026870302423a3c01a83f1067a1f9c05387c5076902ce13a827d18b9017605980cf03620a5c2e982e1023a0b2415c805d04aa0ebc34d87631bb218c432b8ee3039208441118ecf0a8e315a0e4c5d717d61c3c7728bcf180a05b43c540b383620a5c2e982e1023a0b2405982b900ba09541d7803d183630641118ecf1dc6) (ReplayFast.packedGroup 6 0x61c7fc8d5c840f0a746ac82791ac20c046b382b9059635a46b6844b1ae2019400980071e0618d4182820704ee089c129420784f2358403a8d5b1ab20194009802f0502081c6b181cd0486412c6af8f2b048e0c4c7668d64860b08241bc80790d650b2e6ac82791ac2004c07382bd05950c066ac801301ce0b2e314829d847a35cc03a8d5b0062022413fcd6f096e0eda13cc23d1ae6079c03a8d5b1ada356400980e7004600a401780071ff23574062818701be325c13c8445089635c428484f9096e35bc044864884f308f46b980751ab635b46ac801301ce1abc3228089071a35bc6b584b71d1909a6043865d1ac508f66ac81951ada114400980e703ce1abc0e8c02f010e08f203ac1d100e9094e0968c9683a3008c01480071ea101d66b2815d1ab20634009808500ca09e432786eb00ea358413482bd1ad207446ba86131ae635b46ac8451031a00c427184a90956094a13ccd5900ea358413482bd1ad207446ba8d6d07d21a1a134cd6500ea35846b68d59004600a400382791ad209fc13480c501c6325c3858d5c84ff359413c8d6902ba07446ba8d59031a02146b6801301ce1a6c784427980ea35846ac80230052001c06280df01c6325c6e68d5c83a3079c6b683eb00ea35846ac818d010a0194009864d1da209e46b2822903a20d043878c9684f3356403a8d6104f2359c15e8d6904fe001c7d9427984f235b213fcd6d07d635640c680850026039c15c81e70c5109f628484f880eb00bc03a83af042d09e61f58d59010a063407380130c5101d66b68d59004600a400381e7018a038c03a80e501be35743188d650cae3b9415c874c84ef3ecc6b24275800e03120e8c15d0a9a0dcc0e88d5e84e7038c6ae4253876e35ba112c007045208ac6b2865b192d079e0118029000e3d3203ac0e501be359464b83931bc1004e0f38023005200bc00380c5048a358c13b8d69043201d400942138aa2452a0f3c0231ac207860038274828735740c382b9017635940038d67059235a4229830481bb089c26f40cda2220df204ac06b000e037c3744007800e358405f8095192e09f46ae80cd044a359c6af812d0c9635c41098d591ada1ac474e8142819b025464b827d1aba03746b880cd0cc235646b68143800e35840f3814304a5037604a86b2819b025464b80071ac23a3c1318095192e07846b286b50426118c37d8d6b019a0e542c285ad01b9084e04a8c97000e35841c383a3073e35c46b68d6b0a8e09cc44041e1812a325c13e8d5d000e35840c1822904de034c0f0838707460e7c6b88d6d1ad6151c195883104261a0435a838104e7112c6ac42638a8e35b20f0c0071ac208a404a8c97017e3a3c3258d6b019a03746a289a3071635b206ec095192e02fc03f801f0036192c74780cd1ad6030c06084091162381c4d189d7072a15cc2518d70812b001c6b0822b03c2033c6ae8199033635646ad8d69057a02543f98e9d000a18dc06e41e183c2001c6b0822b030635b42a38393106209ec6b481431daa01e20f0c0071ac208ac05781e11ae60fa46b641e1800e35840c181a303c1084e05b80071ac2151c1f482131ae6068c6ac8253857a35a20f0cd69220635620aec0d301a2357413e8c968287060c0cf81a31ab2414c1a18d72822f03445ab40dd80ee0e4c6b6409583320cf46ac4007812a356408b8006812b0c7c06e4007812a001c6ae819b1ad206646ad8095018603040ee8d6305c606ec0db88e305e225b208bcc97012a033c08b8d75000e07546af803d00e218c432b83390306067c35190530229045e64b80cf012a060c2d78383022e0004001803d0c52357c13982791aca3cac6b14117812a0e0c0678183022e01c40049074822f018c04a8183019e0e0c7918ecb1ab609fc0cf8d6881bb09f40998d711ab2037415c8d5d1ada112c0f386590cbe198433286a10d6a045c6b983e908b1045e06e82c9057209f46ae80950342414c32e81a11ab635a46b182e306023e8c4ba81a709da25e206ec27d1aba02544388d6301ba068c0d08d691ab605e4171815d11c5037604a8871042e02fc00e8d6d1ab20874764807f1ace04b46b8844b04fa35746b98c9b09fa259c4df8383093e0fe46ba8e8f0286271c4e28f7d0ae2162a04acd59012a037408b4095842e045c0ea8d5f1ada02541178d671aca050e10b801d017e04b46b8844b043a154c03f838710e2358c04381d51abe072c29d80651d1e16d46b58d490656012c44083190d5a188482981a10c31025610b81e1012a087206ec143042a03746b2822f1abe0144101851f0909050e05f9073043208746af822f1ace359416c82630539045e64b8183174e045c11882331ae6357c6b38d651d920b2416382b9059635646b483391aba06648378d5b20a6094c7728d630cb20b8c33287e5028635bc2548fca800f35b40038624822f068c0ce8d5906723572003cd59000e11446b981a3033a357418f8338800f085c6ac82b9043214ec0c181170cc23a7435a8637063e325c1c98077000e0e02312c2191ada085c15c853b030635c41c78d590896045c3308e9d0d6a18dc1c08881000e35ac03b8e8f192d16be1f58d6c8707167c15c80bf042e21c410e81d51ac6357c04382790b5e1adc1c18c968b5f0ae410b81d51abe078410e859f1ace0ce40968d6d1ae2112c7478d6b1efa374429689c08673))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c54184db09fe121453a843b06821bc4390830b145a06f440a8e8508f9121624a848514b912563f887f507fa09ca242c4850b062572242c6e3152911f616f8a9488c717a48698ec92215116674b834088a711dc5aa443b86862a0c238846f152a3e4452e43eb95060e562348ea719890d0e4ae8395152a0fac546849f14ba0d0c2c08a9287d70d0c549856912b90f4682186fc875f133c79a439586860d6a1c1c2eb14750d6e549857f12b90d0e1a1835b15290d0e251834286b70d6c1fc8a5d216615ac546437f899612521b9c4970a290d6e27787f50fe2403a1a1cf77151a0fe452e856f12b90d0678a89f2840b017c102433d81ea12f219cc4f303510c7e268843a84d3144c76b41b184d206c46bd4305a00a2192108c21105a50c061d48b670b190b461738a0885970b3c34c8218853b3ac4170428187420d9a13fc2e7130109ee8668a9684f3061c0d642778b66183213ac5cd05620abc7b790ea84e7456480480c484a70d6c711423d847a094c4d74269812606c46ed824f1bcd098e0178033164a381c1b6425d94b2293c1a58a5084a726b411e8345134508f638689ac84630b6484340af88fa1b4c36a86ab0cde0df405a80af035908961f484fd088e0df4889847c841f17bc30c420d86221862103c2310a5a01dc873835081e703cc6ce41e98b2e3c320a7c0ef029d079e0778199029d035e06b81e180aa029a0e8c49108c1037606e8af68007000c2b381d10aee15ac5be41d18ace07445c041dd89d206a20e8c52b0ace41aa0e4c0450196056c82d8140832700bc00d820082bb406429a41438b3234641188e268233167413540dd85ca2b1205bc30b1f7502c6048905c812b068427c40758b8e173c1684067852e0c82009c3a9168e38b2007c579137d002e1748a34800f067c8a04005803e0eca001c69d0f561c1c59f4001800a0ae40018d610002003c34181e8800b000c6b08d59012a325c0028001001e031c009800700ea359413682711ac635a46b681dd0726378400487610c610026832824302aa13240e44003801e000405e81e0800300046b68d59001e02541f583e901c635d405b8d72800300240008d6100060ebc06e40038232000a002c0e3001d000e0008d6104d2356400780c7012a325c0318ecb000600f43148d5f05723b22000c00b0012356400780c7012a325c03a8d6500ce0c4c00086370c7202c433886911aba0a340c382f722450006005800f018e025464b80710232000400240b18636359a033c00b0012356400780b100ce001208cc00f1ab2019e0c38272800b01d46b2800b1ab2003c0638095192e018c37a8f031d96019c318867b000a01e410783791ad902c66ac800f018e025464b80850162356c439867e8017003c05d82248013356400780c7012a325c6b4819300121cb46b040099ab2025464b800f001635940708d5d00123b246af871b01bb025464b8ec90462357a005c009012a325c005822d044e050c6af81d51ac1002e00780c7012a325c6ac8d690326002c8818d608017002404a8c97001600f41e8400b9ab235a40c98095192e018c00780c71d9600246b48d59010e00040058d6301ba357c0eb8143023218c4771815d1d9235820aec2bd0419050e04a8c97044e085c6b04119801e031c04a8071192d03760048d591ad2025464b822d01ba358415e877281bb1d64004cd591ad2064c00780c7017a025464b8013057203746b08119010e02240048d631ade07740a18d6b0f36357c0728d6502263b545ab4143801e19a408c80091ab2064c15c8d5921fe025464b86311fd9046615c8d590326003c0638095192e018c37a8f030cd63bcc6ac8193001e025464b8013000e038c0728d5d1aca3b9418a8d5b0c4e448a06ecd591ad2064c00780c7012a1cb464b407581ca003e6b6800f016a01d2007c1431ac2151c04a8c97001e089c137815d03cd01d600781431ac209bc04a8c97044e05746ac8d67040e14ec0e88d750726079c1f48d73016e08f403a8227057a37e433e8ee31d3a18c408c800301b908f6225812b1ae10746103853b012a325c00781431ac209bc113815d000e12c41f5820b05020742103c00f028635841378095192e089c0ae8063040e35d42a683eb0fde1caa103cd59001e050c6b0826f012a325c113815d000e151c1c987ef0f0e1ca43918d6f1ae602dc1038d630b4e19da103ce1d0b56009c43580e787e20eca007c00f1ac900461e28404801f00840738263012a325c103806d1ac208ac3c88d67040e003c03685570c260c6485982a4801f025464b806d1ac208ac0078d6904f60042073c0e71ac108460ef8218840f008413a41e78726187a0e8cf591ac5050e01080071ddd039e0038f56802335640c98210801f35b40678d5d1ab2003c2258d710256359a007cd59004205746b280071ada0e4c05780ab015a3d440368d61044a151c008800f06fd02de6ae8c970286039c6b285b500ea35b41f18d6f015e02dc0368d61017a2e9c15e8cc71abe0a8412e860d1d220f1c20341438042001c7a8814281cf01b40738d608287357464b8d65000e03140738d610c26050c3a640e79b9a01d63098d68802700c46b680751ab6004c1f483e304fe35ca009c0751ab6356400980e7004600a4003823d1ae6079c0e880c501c63db46ae88a11ac9079e0f38d59047a35cc0118029040e) (q (ReplayFast.packedGroup 6 0x11dc742871f0e4a1b14379867701f2187424887d709b60e52012c06b0906126c06184390749008e2f5801301461824088877b05b2008c09e82e710360bd426a8746804700540138023004a136464d869d084a05f209ec77b0026044416c87e3027a202444385df08a504f63bd80a300260ee426b81bd02220b6400a86090fc6009c0118025027a109407d817d8566174428b82e7103a200480b8822827b01ac248813101f20b9c40e880108ee4252088c013002a0444241877b09221c8c0de86268223028c00983310ef6433c00a87e300da01ac38781110bfa1c94379817d093604f40d285011a4a136418e8618827b1dec867870f0bfa1c7c362806b027a04bc26480f9085a1d820bec77b00da01ac09b851d223904463f1806b08ce11c409b81110fad030e3bd80c300d604c4815831b0fd1028e05180130936175c05e806d00d60e941ac8407038e3ebc0f7413d80d6008c00b90f4821f1d5417a87d681f722ec55640a38146043c16040a38ef606f419880130186008c00b80a3092245cc88781550c1a1ed40be40a38026071c3ac83df027a04940c080fb0442028c036806b03dd08863bd8181038e004c00a80bd00da01ac00b80a904420c640f742218ef6071c05e8617064a0a8412982770f3e30c207dc77b0302071c00a8157070e0c4c05e806b05f2185c19280a305423c7c13b85890f3e06245e68b8f007603ea051c77b017a0a5c0518406827b1dec0ab8387017a1d8c110860d05f204f419282a10172101a0e3c017004a071c0fe42218ef60c4c0368221044638946f18e11007a2da2110c77b00d634fc6818319044234b2111c223044e38d418c8e308ec701b40358017004a3fbc5d08c4b044630e23acc06d00d61d640e3873c8ec31ebc3e8475980da01ac00b802503fa1cf2009c3f900250b06160873e838f005c0128fef21c5043e17582f50f7d004e3bd806d00d6005c01281c70942043c00983190eb21754748859b03fa07ba3acc0130ef6071c18c806d00d6005c012820303dd004e250810f0eb21e0400986170b7a17bc748859b0ab91d667a9877a80271284087860f00da16ac86984a1002615fc2bc88c486ff175c81d410f8ef60ebc1bf810e838f12840e3474d8946071e3bd806b038e04da3a5c4d70c191cce45d8ea2827b16548ba410f8ef6008c00b810f216d004e01383ef076621f446c85ef0ef601b403585570ab23a941d2859f0b96145c8839097067e229c2658013075e12e43b28841027a22b2216ceb508591c9e26290268b1301b403585888e271c4c0b087268e5f166c25a401389b2139c00988ac8e5b0f8c3c3422180da01ac11682211a29046605181188e5708ac72040ab815601ca394ced507d51c8e0358491026d1c860c581ac885b10b444d471b84161f2a2a7c8fd0a9e27ba387c5dd0bbe201a2bdc70f0e362dfc2bd8b3a8e3715bc2b18b368e1f26ac4ec856113bd1c362e685c90b9e168c2ac444389a6110a219c5d71afe10cc21d470b8a4607542994707861e402237ec04f00fd15ce0468cea819b03348348733166a160c4eb40cd819a2cfc6f289e2819b15cc3998575135500363a5800d01990a2e2fc8461220e173c3754285850a0a2c51446f1882e1102375cf9720291ba62bf88328dab441c44846d19d1e07543688218887f041c21f42e385c62af21a8c42900920d42369c423084200d2368c1d500a2080c28f8890854711b423b89be8513278c4a28289132d0386070831d05451ade28d85a10dcd1ace30c85670a291abe43286850a6d0f761ee90008d47015c10146a185d60b9c487469f89ce122c30d469d88ce11741ef469b88920faa34cc69911e2157c47646998ac615e449c447988f211dc509469785ea0bcc47a468d88961842343ce9f07d51a0e1f4867f871a19fa043c08704da3c0a33fcf99007e2db233ec0cf01923642322c5051eb61842180c59b0c8a450c7b7413d882204f4180467b8be6139c30c467988de104426d86d08c57010c346862a8cef11dc75a466983364022326c64d14b6160c4ad465f84321cd232dc9230ada239a327c2e1026519362b690e08c8b1914298464b8062007c0874627802e008c03586268c9319242bc858315f11926733898e8c8b40640fd85388c53450c7c346258c4a19ba313c10f0269189677983ea8c3f3a8434245b381923e3a2d7cae505ca2c122d3d0bb097116661ce91068b0b17242e185848b17335417382f5122d16162e781e2821b136c0094107820e043401a42db830a0b6a2b3c0e320c107462fa81d08aa7061434f4551810e3de22a6c0d11bc112162428dac8a0b0f8c87c44ff8a0a19e20dcc247037113ce06488c889d30a5c41444e38182440226fc0391b65121e2438f428963111c34b449f8b2e44920e1c4c50385035e0b880d683cf05a40f3449580d64592242ce0b201911f61578e7888b315dc6a94095896e025221dc05b1d790b6e06582da87d706346e240978496025a1c1c19f1eb104761c5811c86b7171c44e4341868229221a1c59709690d061ad8a950bce40c42528a5d06860d041c1838708010e0e1ad8a950ba60e0c48584d508b10d6e1ad834186820fac41b81bd12290fae48a83410b2e1fc43fa843b14f6132430685bd07d613646c78cad1dc242e21f5c3430682165c3f68a9503d229ac24283eb14e910ee2428a750876) (ReplayFast.packedGroup 6 0xc241e882d900420a6a2a7c15304630b641e8806704621c8c2a7429b85363ab4062472580420312391c5790e3f1c7c17382f3127d1c7e4a482e912751c6e18487108e1f0c3c38845918bae0be42c8415380420f440a9870f0e361c760d187108e3736b41e8471187fa0312351ccb90d451c3e85983d0801f003c38085790e0b40745a84701936a11c44db400f9bf611b423b800e8d4733044a58579148d192613286a304cd15de4ce846d1335054e32482e502a515c62e5855482a70bb40a9443b887611020a9ca310aee28da077c0ef02a50f461e885fb208a15e42b8827e8cef008464d84ed063101ae261806a8bd708548a343d187a22b9c54443d18afe17ec4bd82e72089082e18585ea838f0bc449940bd883a1492012d0ef004a02f42bc81c6804b00945644163838a42b41e883ae8223229433b40f989f20832061c0f902c6082c07c80c30686044237fc56d16611bce50b82f314c117ae2f982d90bd51bc62d586168dd7068c27c4061865e018236dc2e712dd1b4e3ae850289df13bc30c46c59d36186235dd12f20120552216c4ef085918762f3861c8d67083400386188d3b06d406280db1fd51a560cf8f46886710cc17a82f713d510ce48282f311f1004e00984328cef004c3784573802615ca145c013051518a6009915a8c4f004c369461d80261aca302c0130dd510fe009843e8877004c21d41078026041a180c013060117f600986288acf004c2b3438380260e0a1e8c01307a117ae009905e82bb004c0ae4275802609d2058c0130161098e009826281e7004c079452580261492139c01304e5178e0098ef48b4b004c2d245db802641822dbc0131d0d164600991168b13004c80c455b8026363a2a0c01322c114760098e6a8a33004c87445078026387214ac0130529140e00991588a03004c77b44c580261e0a0ddc0130375120e0098f5488a7004c70c442d802621da20bc0131fe110460098f6e87f7004c84943df8026418a1cac0131de106d600981b48663004c7fc431d80263e6a18dc0131f390a6e009829a818b004c062431980260fea01ac01300690be600984168587004c5a9425d8b2e121211cc4a321b505f6283891b05ea2902061c0c305850466273880d215e12f2061c20b0232030c264917901f205f417487a900260b7c0de9087061a156a0bec0c301f2082c08c84c922f205f208cc0f90222097410581190471097612e82c3822203e212ec0c322e603e40b180c30416266407c82c31626129c26483670b2e183464082e704b90b0e00984c90c5e0b0c30685b707fe456478842c3802618bc2e081dd201d08e60b180f88417082c7c980cc841703e41058fbd01f20b947e8420b85ca2bfa087c0130bde363a07cc2231592009456840c3827a030c08781190222030c08780f9023302e402381191dc24212087c10f027b058c09e41c785ce25320b1c2e905ce27aa09eca0105e628c2087c0cd0ba6030c05c810f02230b9c55a410f8ba602e407cc91305ea28c2061c0c31f2603e408740fb8026403a07cc13d01863ef407c816305f23c5a07ccac505f22b32061c0c3038e0d9c10580f901f60c642d483b5047245ac0884239802636b418690b309b216a465382391632218458d8a990752146415585df1f861044588827305360ba4507859701b6127c7708266847342cc26c85a9081e08e459e83a9095a1b848b58701058508e6207834b216613642d48ca70af245ac12089a7075214642568e5b0dbe08e44fc82ab0bbe1c1218cc0fb06322cac2af8b28863303ec18c8b1b0abe2c5a18cc40f057e2cf459d85190632167c2a08ca722d62a7c50b82ab19e2427a18cc51907521b9c83684d90dfe426c54f82ab0bc61c1215fc5790abe269207dcb27162a2ccc07d8b310b520afa07dc3a9081e2cdc28d85db0632167c6538a9b05561c443808591047203ea18cc3a90dce163426c86ff21361c141558a9a857f0ba407dd16b142903e610581630416071c07c80fb081e0afc85984d905ca2bf442483a9095a1b8424287010b2e427c50542c3a13e285a15fc2e51602157c57d40f981f2082a13bc0130be61aec7ce86148417071c5648ac1158a2b441a5840f159a0ea42af8acb0b5242cc10584d91e363aac25641c7818609dc52a80cd057e0b0c17c81c704ed0be61d4834b081e436c2338f1b0d921b0c38086db20da3ea425642c384ee0b061738340857f02f413bcac9159e15d44b742239f262662110c02f1f8d082e5608ac708da3bec56141c785ce29420bec2e905ca282a087c10f157d058e1728af6827b03ec560411185d22842087c2e515e503ee1728af481f30b9457c40c3957e0b9c52740bd85ce2962051c4ab163901b658d8b0f166d01ae00984e70c5e1aca013c4e70c2900962bc896e8047139c28a4015859221c2009c77b00260b7c009874d002a082c30284a50f95005e195834c8027004c3ba876c80271c6c00980a3004613148b980fb02221dec16c84c921e61c3c2fe871f0d8a043c263860b0fc6005c19f87330ea5005e387810f0bfa1c9437985030ea617f438f86c5081a40f421580490bfa1c7434a8017017a029c1c3877b062601b4035802505ea1d143a882a705e60d2c3ad90910ebe082415f82c303122da44028c9e804b058c39f4023802604443bd82d9002a028c3f1802500461fec3e887bb0fba))) (q (ReplayFast.packedGroup 6 0xd74239c4cf1e3e110221fc75b038610fc58f81c30882175478f80b9099215ac2c1854f13b626c465789c88883070c14d443f83860d7632683438386160c2b58750866b1df43bf42f98c9a0b2e17a865a858b02dc4b2856d153909fe24a840284ef1dec4fa82e91479070e0e18a5f04ee16dc1738ace84ef160c2be827e84bb225c1b4420b9d92155a0e1c3070bf603340a9c021090a181c05b85ef0b52155c3d385a282a3008412e410d836620da05bc2c502a602dc1ae849b087e166c010820b1d6623da05bc335058a054c2c9875500420b140a98593229e150405b85f30baa04348a181fb0686086417c810708a61cc42e8852f22d203dc393830f02a104360a980b70b263eb40108541021a0c2c02e864c821b17cc88d40b7858a02dc2f981530042110419f836506ba0d841ab859108a61c043268593226209dc27785cb0a4642ec10c857705ae184c0e1810d05950d8e2e584e70b4d08c611890d286ab1dac27542c58042082c162835506c60b944a4857f14790d8e4a5857f14950d561768aba85df01740dc82ef13d10cd652f802104160bb43c3857d0ec10b160a980210b4a0b1438785f3004209d42a0911a858b169419a805f02a6008405b85f30baa17ec1aa8fc506c6186418782c5018a0ffc06f8ed7094e04da1b1c0210c0a17cc19a81530baa169402f869906aa3f1459281fd0b260cfc1b1858500421c8c06243638042054c2a080b709ea04344cc43358b4a054c01085410be60cd4387873f21d509de01082770b710cd62d280210e360c3c06283ff0b4a00840a98541016e11cc34c864d06aa164c19a871b061e03140f285fb094e0d8c8028723872a125606d826686c700840a9854121d614842ea85f3092a0d8a38dc02102a6150438d90ea86c722d41654355816e00840a985410be61754391852f00be0d5422985d106c617cc30c8747084a00bc10c82d68e8f008427a85ae8e4700841b180210a821c8a34cc0210415169601081530a8217cc89885230432169438791688b4b00842d2860585e203ea2d2c153016e351489885210b2617ec25385a521fa45740298ed7026116960a991310042054c2a08523043217342f982d706c70c3c2d742cb85da1d1a05bc0b706c60b2c27542ef85de0b9449f857f140d13ae547877485970b2c01087070e210d8e1b182ca887723842bf890c85971d6416587010042054c2ea843b0a5e017c27587850c0913ae0a9852f0baa43dc2e782af0b4a409221dc7070b2614c42e585cd0a461a6481284eb08751d66165870102a6164c89885230b9a172c81284eb0ebe10ea32fc5cd0a46197a165c0b702a600842a08a5e816f02dc3ac82cb0ed70bb43b5857f0ada2c22165c30b059502de01087070e2202da3acc0b706c717cc0a985d50042147c2a08d570cee43dc869821508223df484887590c16166c1d9840701b6038c38b8f0f0f0202fc86a88f6816f121c1b187010e0e008406283ff06c61c0405b81530b2617ec3c18b25066a3a8459685a52262173421d45a58e0e17cc0a985d50042017c0fe85a522a60e542c284ff21691e0e1b187010ebf008423ec7070b5d02de0a983630e02164c2ea82e705da0bd423e80b7217a244223ec15306c61c042c9870721d61a6429185cd0b9617ec596843b84321cd4309912886c717cc0a985d50042147c87b8363082611f421d83570ebd10ee28f8f7d0a62420421d436386c615f42dbc57f0db50d8e3c1802102a6150417683630f0e0c2c84d900909e202dc3bd91530b6e135a3c3c7610b0626521b1c1530baa147c87b802106c60d5401a8785a2861d6a3c1c1530a3e14c42cd875a8f0313c47f04441804214d429c85cb0a42148c305810708811dfe4f882e914711df617982e714091dee17988a88eef254417389728eeb256c2b2895e8ee700cc3ac476b8ed626523b6c59b0bf90a8605f82a08ed715944c8476584fe257a3acc031003e3b1c2cd87588ec7039415047018e0217ec42e89a90ada2ce2380c5830afa15ac4ee45f7969615fc151c2a30e01164628f85f700423df41b283571d02164221dc5d5004214c4305843a8ec326142bf8afe8ebf147c1b285908e2f101c07190711e4e41c475684068aef041c38b4473963e11cc2bb846d226d11ce2c1856b08e6270a3adc71f0b0604f23acc0210822162429844ef85b213ba3aac35d093610fa3a9c75308ee11b45b2856d137d16662c985390b26166429947538e021d4c2b682e714d11d4e56a847115ad1d4617a88ec8e9b37ac1334747a27626123a2c5930baa1d2a39fc5cd223510fe8a780210a62172c291843e89df1734277410d8b0615ac2a789db1386272408689b08e6725f417588ec8dff173437f47318baa00842c485a521d51c8e2c98e230a621c6e2e685c5223513be2e284ee8dff3eb42994699804216ba033c8150042159c03344ef89de0b4a2d7c3f70189153e2c1856b139d13be385821885e317cc18784ee84631b441d241c785e2153c398856d038d054e11881530af315e43bf856d0b5d15e62af857910650bc62fd855f0af21a6417889908a9f2c142b6898e840300cc00f820086130c244e64459938215b45b5423187a2008422c871b04610b2e16c82ca88b3054c14d43398bf6157c3dc43098ada2dda15fc41b0671090e01982428537116415f84590dfe268a0a9c1530a9e) (q (ReplayFast.packedGroup 6 0x1aac22883e90e860e6a316c22103b50f1e1e3907e8337066c0ce8cd28c4f386c1c98cec8a3b16d428e433b86760eca143c287080511c600d84708c4702fc302c3111fcd17f672383e91c9917ee6748530801300240bc42118baa172c29085f908a6084229bc59b0a4607e429b42b18bf20ac22fac51b0dcd085610a862680eb157403a80cc81fb287407e88fe85630ac416945e188d617722efc6a1147e0bd448c42e985a227dc1748a3e85a30bcc16845dd881a17844014277961a0bb454b41d1950e32f4537407583a2326c03a861304ed176617884828b6f04ac0929048821f043c09c442d806633d21d7c1c5215a0ebc011842c8017280c00545a785620a222d2c08d01f5081e1cc8206839306140e44395872a0eca2d1cdef0c29138685684e08b2345ec19d43d1861232aa1b2c45321890d5e1b2835707a1162e2698e648b0b0c2c378400b801627b22bec57d0c2d160e27a80c48afb0ffc369414b8d2e052a2bcc7090b65115e0d080c4851317cc2bc4285850a0a220efc22103bd084e30b861908ae084a2bdc4c71f4915ae2d4856a8af30c3c16b45779bae42d2143c0bf09f10a161428b0d050a0a1a2b8c1db1fa915b65718adb08d22b7a2b5c5ef216237443758616850f0a1c506456593062bc42ba8ae88a4b287450f84691445142e6e98b5885470a8c4e989c708d226f21aec58906b911d6095812d08e911e6186814c82ff05fc23c8b2e80db0d1c03645019c061bac75744ef96e22d6c2348b7a89d7001c80441a989ea06a223cc05908f113860ee80c487933f5c28483c909711376235892c88f711ec69d83931ced11ee1cc838b1a7911e60bf80a9017e05521a4cf2104c90d1e1a38b59068a0d245a24347868e0d245a04477916a1fac7b944758e26142a181c30319660e346c3800108ea056c6d840bd9a6202f401a44759b760e346de447180620db2190c3270ace0c82236c5930a4614da09cc503027110ee21d85450a8e39c221dce470a86393a113c26f044d0a4e7108d9b049a38e2113c0d1044e0a4c3478070807300ec01c800085f3172c2e382f8885726cc1d489ca8233130c08c43d18b12114c3e743bd85e2130c273833d867a0ecc08c8395806205321aac08b20f9008e261802286871c0c13543398e06342a15fc5f1057d0c262cd8b4e85ef24a44958379123d05160a28a6508e2299a177c4d51e3d0bae17688e0858734c4292429b813a03120e1c0c9038509de2fa857084c70a6c2bd40978192025a0a9c02b02a505260188148840f00f41034009833e0022105c0ed104104fe0c7813e838701142ec41b9832213820dbc393156d054e00e8262821b034c31140ff8d8e36aa030c475221a11e423d8a1a801f003c03084eb05ce2bac2b286e880c3003c05b81c3041606e42a784dd021a00842cd851f0bfa054c0db85f71aae42441a98149067e09dc03080ff14da0b9c56c4277816e070c0dc810d0416153c010859b0a3e17f40a981b71aae42441a98149067e13742bf82770eed06de08281b684ef0b0c173897f12f225c44ba827712ed0b0e4a9834112ae253c4aa827787520ef2105c00f0e3e15fc13b410d8372003c105914306aa02dc086420b801e0bba07fc62d01fd071e2818fde8373003c1e841b78942133c0df83ef229204c48a98e5482a706dc007843b05d6054c2bf8948836f0bd417381530afe238a0a9c00f0b1501ae2f7806a82970bdc47982e91201051623b846d14e104e68b18324821b17542f7851f0aaa140486982c3042503fe5af842a80c317742ef8aa2801f003c1848597096a0c240e1802107fa03fc28180610e4903fe0e1800f0612165c3aa86a280c306dc41b400f8686003c18481c307fa03fc007814b00c2070c05b85fb05c20c2478f85b52286008418083fd0b2e1c940a2824504ce05dc07b90eb1d1e0e7409c40f78b96173407b40618612052c8a180b70386003c010830100620ecc1fc85fb05c2054c10d810d072a06e40308f1321f501861c38d451d1e0e7439e8e6d1ce639d472580611c6506e605b85fb004213bc3a94153a28617541fc8387016e14ec28f8ded1c2a3a3c1ce870d058617442fa81530b6a084c69282a31cda39cc69a8e5f0e5a392a0a9c0b70415052e0e183fd001e0c2407f81530af1043618485970b7103fe01087250a060432007c1c307fa070c392800f07f2070c0a58308801f15ac18481c3001e0c242cb8021090a071a007c5970042121419c850307f220dc00781b9034a03fa2b5c3090b2e070c010848507f209cc3928579029700841808f1f07e200c41d9814b09ad153e8a18217842e0b2a280c5c30e19116689984f886730ce422c44ef820a06ec248864e898343ac2e584648297108c27a814b098111ce80480c4857f0afc278820c888337ec382435d882243aa19ac40f21510c260a9871f0ada0cd20dccff70611068e0d1845c80bb01740dc913913d10d0e1f881c285f33e0c16142f785ee0bac4f342cb8bea434a162d12d0a01070e0e187010386193416281c30596134c27742cb8596070c32681c30e020b141a1917108810b160e1870106ba070c17c84730c9a0b1458f44ef9e3e0a6a162c1c308823c7c26484ef134215b40e182c5134e267c28d901a89df0b9c56542cb83860b2a1b1c4c306c510fe3a6826485f30d740e182f886bb070c38081c3087e) (ReplayFast.packedGroup 6 0x2d4724850d1c1a09e443a866d048e18fc6f880991c7a0ee412583ed1c7100366208077078e003200bc4f301923eda006c1ab1b36010c0128017001a38340b48173023e046c0ad84071d2a392c6208faf1bfe0e1c6858d2509e60a8c3188445012b195c0f3400d82b6101c0d58d9b0086055c2098e45004a0e1c723832b001a392c0918d0b09e61c5431882470d56413472785b504a238f2006c413004a01dc0ad840708ce0e9474a800d1fca17c4230404f89520ed2006c0171bbe061c723844b009e104c722832b00d206ac6cd80cb008a020c0218077012200941c38c410546041403a80e71f1203b46ff809502de003439840e7839607ac1ae82031c4101d60a281d0808701dc0ad804307960782021c4131c8a00941c38d9b0086342c0918e4b1c8e377c225811b1c1a01d4710852d01ce351474a800f02ca24d2073ce210a5a0cac6cd804502b6101c1dc834f0d4e1aac82683811c9e14ec2d540758086342c0ad8017004a391c0918e4b1bbe112c02780770122104c62080e7080e01d40d785f71d2a2dcc2ba856916de355c27741af9d2a0a8a03ac48f220e3c1c03a855d056e0be4161400d830e391c2258e4d0bfa193427e800d0cd60a0c0d740e7804a005c03b83f10c960eca021c0251b36104c722822501ce010c0128387082601dc00b815b05260fc421e8c9881cf0094018806f00ee1cf40738025070e005c0ad8293880e0ee41f38247060908960378017044a219439e422588263914012801710ca010e1c38d9b09e618cc31f815b1c4214b411283b907e20f9c0218247052638f41508f44844b101c00785ad010106ae02a87b50d821c9a03bcddf1c92104c7228025070e01dc72581ab00aa013c02d8d9b1a16388439e852d1b6901de2098e45004a0e1c0918d0b1c8e0f8c03b86870c2219fc6cd86b11a4a1cf474e82251e0901de0128e4707c6048c68580650112104c722838708a2393403b815706b20bf601f8e47004201940ad80cf030e2da47998fe90c6210ec33186f50c26390c06282fd034241646ff4077804a391c1f184131c8a048c685803f01120e1c03b86310d56234c29d843b0c26390c08f8e0d021a3f8c71e41ab9bbe06ac0e1c44b1c8d06ae6ef8e490826391401283870386391c30886ad0d6218fc74e83eb1bfe06ac0ab816902da38346cd8045019623720d5c025070e391c30886b11d3a0fac6ff84131c8a046c70681ab07720eec2ff8d9a835700941c386110d621b5c32284a9001e053c24081a10355070e6ef8e49082639140128387002e342c01f81c300ee18c432b83eb065901de685807709e6349439e8f051b35070e2098e45007e00941c381570386366c0b8816d1c1a37fc3949120882700941c3839d073e0e5e7258d0b1c8e377c2258da31c921a1c3088d9b0d622d8c74e822582da1a22012c02506b2056c01281231a16033c1128e45007e391c6d7832b00e618cc354828d88060ee41a7852b0185081e1e58d9a80c318d47994025844a391472582071a160e5c0308e950049018672580171d2a295c00b82251d2a081c7228e4b1a160e5c01f82ed05e60bd403087150b36366c29c825b1e5a38f471c80d104da01cc31c86911a4a0a32112c22507aa0f4c3934359823e38321a6cd0b07ae366c1e28e4907261a1a196cccf1bfd0c7e1d68136840f056c37e41e787d6377a00bc15b002e100c0f38e45040e39241968017084e056c1c3849b1c96042c0f08d9b008a0eec1a686a70d56391c3468dde840f005c1d9831f1c96048c685842703ce391400b815b1c8e0cac1038e2100b6101c21e8f8a863f005c0f3846720660ed20f3c01702b610dc21c84071882079c2d8860c844b056c20141e79d2a155c21d8115801e2a4200bce47002e392c21381e71c1a0d64722831f20660e241958413044a393427c8183034237fc6ef80ed0896045433086d9001e11fa1acc36106b2005c725838f01851a261f58dfe83cf005c0f383d51fa51a1e7af84f283cf392c722831f2066104c34481e71c9a37fc6ef84490d0e12c200bc3b9086e39140918d0b084e047c7068399019e00fc0398e470c661aa400b47319f5e38f2128c24b049e0942396c11b1c191c9e620860c8e4703b46ef415b81ca036c06f8e3d1b36342c0ad82330b650c5e68583931c8d094671090111c7106ae27e8e4c82b7038c7068713018e039471e80db1b3609446e186370ce202fc18b81ab02ae056c81b8dfe862f039471e80e3062e3832128c6330c7e09443d2471b8c9a377a389c1871bbd1c3e2f38e031f4e185a0a1c5ab02851c362358ebe8817102c25f89028e13175405c42fb801e2c2c55982fb15dd1c165818a62899b139c26685c10b7a12ec30c819f09051c0625b83b08de3190c17987a48dd70b2410f42ab8b123c1a07ec0fd13ed07b651586eb03da39a44fb42a985520aac4a346eb93b207b451246e99c02218a373c5d51cf917a628f85e90d8f3b242ac406785be019a351ca5305ce2b0a34cc2f101891a5e0fd81f900690bae17588e48887110c11982291a21110e694822b1c7d06de1f481b680f3033c03c443da1d614841d9441980d202241f18f0280b3017c02c913c82ff134c815843d088610640bf468f96ea2a9c10489ca8c4f189c1c5839919dd0f0e35e83c284c3447c1308e908cb702fc18841b781a209bc0db464d8cae)))) (q (q (ReplayFast.packedGroup 6 0x2240ad87130c8e377c07481130096022c062831d0342390c6ff82ff1e15012e0ad800d1b86391402480051c92391c19780170a12011431980731a16377c20184090b2a0ee46cd83e102c2015426a874f00810116354800d1b8601240ad828c802f0e741c380051c92391c1f18089001a370c0ad8e450746342c01080c5034237fc6ef815905f9001600b8e0d000a012c022404380ca377a00bc005002e366c1e58269070e391c0218e45001a370c0ad80b1098a39342fe8dff1bbe114407580770735005e0218005025236bc00680050086370c2628dff02be04a46858e450092024400b83b9009d02561cd845100ef198435a8f98808701dc002c0050086081a002c0051d8639140068dc3012a37fc07580431b36392c0ad80a702ae3dfc3288663076a12a40a0818d1bbd02560218d9b02b60f2c04a8157012d02560ad80431b360f2c04a8097800a029a04ac0431b36025472683cb1c9605ac70683b309fa00346e183290666391472384290712111c057409587960ad2041c0a31c95010e021800d0269010e00680c91c8e392c6ef83891c8e0cac0068dc3085203a422580432192220405a91270cb2198435486d906a2157c23f40438d5a194c0b38f7e808300346e1804102b6026409f804280ef0e741e2804504d23832027c00d1b8637fc0af8d0b01d636bc27986310c66198c31f8077009e050203bc00d1b86057c0ad818f1c860fec1ef809680ab00346e181610082377c0748187009a015432a810300ee0ee43d083850c7a11a435286dd0a0a391a03bcddf009a06946ef800d0266391c2a4916e80ab00346e181610196056c320866f0f4209e41dc83bb09f639141cf8402809b00346e180e902c201048b386591d3a194c378810080970ee41d383c5079603b47228d9b0c82190c7798671009a012c6ff404d801a370c23380eb05b6072475d81e6809700346e1804b034212dc13e844522ce377a025ce47001a370c726818b00950116723815b1882011402a8d0b0746152420284031c9a01dc6cd804d015210bc2ff4055808a391c0068dc300de033c04a86310c6e1aac338805502ae05846cd853d16c612dc6d7871b1c9901560ad80a51c8a03bc203811d1c9e16d43898e3d0bc6020c02a40ef89f614240d6818b1c9902960ad8333073a1c042018e4d09f61c8204ac0cf001a370c01d8e47072601ca022ce47034a00346e18dff01d605640c280451a1600ec06780950cde19b431a866500e605040528dae812b069472380451a16033c0068dc3007637fc0c2815908ce0e9c0ad81ad09f6100c1c380730aa618c475d8094808b37fc006815b074615242018e4d0a1e01146cd804d02f6029a064c0c91c8903b60068dc307720f2c073c7a11b3503261998053073e3722052c4a91d19028e0d2800d08ce04ca041c0d31ec501de27d815b00ee15cc7064077801a370c0c580cb02c206b43378ef30097377c2289126808b00346e1804101060fa403484fb01d606440af80451c96144c70680cb05b621d476e866d048e19940a08f75095208dc1d882431c7101160068dc301d60fa422381b909523a3472284b11f2a3dfa012c4511bbd00367238ddf00ee00340228e4b009639141c4844b004a0fbc3514025808a01dc0ad80250146366c052859d001a3104748845c814701dc0228e4b009639141c48025001a13ec1f78ddf08961a8c22e84e509da14340a78e0d014637fa03bcddf00ee39241f1815b004a07846cd804b1c8a0eec0228e4b0712112c7cc86450d6212a474e83eb01de37fa03bc15b004a07846cd80451c96003427d8ddf089601dc2fe850d1c1a028c7e68dfe8147189416d4077808a392c0258e450712003427d844b1f321ac436b800f090101560cf8e428097391c0228e4b1d1e342c1c880451d1e0e5a022c0451c8e003401281230a1239340258e45086e377c228834d0c3d012e00685131c1a142472681231a16033c723838d007e01cc38d8630808b1284006402580ee39140128d9b02e238340b68dff030a00340ab84fb0096342c06780450359012e0918e4b00ee39140128d9b02da37fc00684cf1882391c1c4804b07960fbc1ed8e491d22393425e845d088e028a025c0771c8a0cac0918e4b00d200946cd81711c1a05b46ff8185010a01540ab800d02b6310405480c90ede096c8338e911c4238e4726804b039e12c435687230c41032612384fb188238f406981ad0cde3c0433a84b11c9a09847488e2104b2012c71c8dab039e3e0203bc0251b3605c4706816d1bfe061402a8157001a01dc7478d0a80ef391c27d8c41019e06b433786710c6a01dc7108dd9022e0e4471e8e4b0ede3f5a03bcf4107ae31040fa825704c238f471c85fd0aa100960768dff01ce383403b8d0b004a391400684cf02b631040648e4b086e0e747eb83d506ce3c7c20240c9811a03240ab84fb02b6391c1c884f30c6618dc31f8671035a152c0c48e4d1c860e0c18d80979c72025c71e40ed81ce024c00684cf1b49039e0df800c80ef0094722815b02460e7c08d831e804b009406480cb0e5a342a012c00d004a392c6ef812302ae13ec68585131c1a09e4022c0610cdd00960128dde80870c74721402583860034233816302ae010c35880251c8d010e0ab800d09f63a7433883eb04f237fc0b48e0c804b0cac1c4804509f612c41be86111c9a) (q (ReplayFast.packedGroup 6 0x83c2f7804b101a009e0cf820c8047000c273820f00d617bc025862f09860bc434c848301b60d8c1de81250212008c25c83b3006609142ac83b300660b3402e883b0675008e10a835a802333741c58cde8007000c01884a30045000e01385ab0986000c1f98081028e01da001c62f01f600c426180230106012c27380110122171c2f98003097100462e2809080071284170812f01be411c0088f070005009e273861b0096009c2e3880d033e122a041c0310046130c04183f30122171c2de83c8812316ac0134083810600c404880930231024601184e70986171c25c80910765024e2738619004e067c2d285aa8123125c32540838106171c0ee80910b8e077431780fb0b550246025869e8107139c30c8083033e1694377408389ce1bbc040c3f3023101fe26184e70c5e128c30e40318062020433d4031810201fc31784e7098618642e385bd097220340da873700623e941d9407f80fe139c0408cd30ab90206317856680ff012c27384c300fe12f425c81990b8e083203fc07f004e171c40681bf0e6e00c41e683b280ff014c2d5404b8102012c0e2814a8097020427384c30096020c2d1861b061a1b4c1fa807e8107012c27384c3010602fc1fa833c8107020c04086d30649020e04085b50ec5012e27380831e221864072804a8107008c040862f061a1b4c34e80e501250206040862f0122020a040c0810c5e0ebc0a3869d052a024e0928eec8123130c2668e968107130c2738081010612e41d98031029a1cdc05f810e8107171c21184790c31020627384c3101a12f42108e89076501de273811900fe1cec27390b307f2128c03b407f872a03d203bc05304c501a61c983991cf5018615385e080a7014c2c9873880a701dc03483f9003e018428a84cb00a60fcc03f8d4522ba04c203fc07700d2018428a84cf03f6052a03dd12b0a6501de2c980770a620fcc03480610a2a132c1fc83ff099e187c89a407780c20fe402980690a2a133c26583f30b2643f41ff851f0a5e11dc0988865005204e40be405387f201a41f980610b26175403b85331a8a17342e280531f8a132c1b9407787f201441ff807e80e7003c48440698baa164c74840658b2616e2030c5930baa144202aca91138e0de44d5404f93ca251c49e81f312d10136007891c8097171c27040498412001201bc00f1499005e0248043002e0e1c15c82b1000a0084027877300c201340258d9f194a3b3c02a8ee3006a18c401b406180920ac402180210ee61a5c808404b8092005c16580b70c0200145488545057214ac1c3804b1a3a34e476786810df63e342d5404b8092001430082cb016e2a442a282b90a560e1c040804b0b5a16ac72c40558bf20764169404f8092010c01082b10bf2015c2c4876d1d8e114c169404d8092005c692804300420ac42fc916d05a60b3c3b68275055e07f4070805b025d012e7bd84de809300842ea80490a3e010c0ea8217002e43dc6ab84110eda12246f6871700b9012683980438b32003c30082e90c02094c0078021002e450c86b901f0b360cfc1af84110a2e147c54882190086024c0248265069203640a4804b0286167c0e382a4809727844f189b3085616841b8858c8093024c11a825503de27844f189b30786163a021c59b228644f200bc021002e094c00786010086012c1d081270242441c299901f0c163954024404b802e14d42489106809306043744043802e124402191070a65010e03d8491002e010c29a815d0b8a107a021c60100960b2c2cd807b00920d4c1b285f100fa18a4021404b802e01ec1cf85351efa148c108821a802f005c024c4911d1e441c8754017873e005a021c29f001e0b845488285000a151c72e4017802e0144368802b011e36a42cd83551122371c2e690c5104d005e03e801700a20aac33b8406807705e40a54025805200bc1454017873e124401786d4801b03040d080f70069001672380171c1a377c0128005089604a47254005804a377c0028e491c8e003430880171c1a04a41c78e4a801b00346e180e902b61ac474e839b07d62d347268dff1c86023418e40259bbe391c0028e49001a370c685803b00860c5c01286108087377c72384511c9a005c706819d02b61c92020c0491f32009635886b51d3a18ec0559126802f005c0c580051c9200346e1804f1c8a0124012808300820e1c1d18d0b1c8e033c039863508310106012804f1c8a0014724801707ca062c04480431b36012c0208d0b00c60184781404180860102025c0cf0671010e012804f1c8a0014724801707ca062c044800d1b86032c1dd8043009500960268e47004a005a026cddf009e39140068dc3002e459c02a8d0b009a366c381800d1b8603a40028e4907ca0e1c04a8e4680ab3a7431b80ad009e3ccc722404f834a0034747812e802f003400b81a50265012e6718646808b1c64086868a802f0114723801707163912020c7031b35005e72680170a12056c20184090b2a0ee402280051c92391c233800d1b860f4c1eb8d9b019605843d086410caa3bcc0258713070a377c02a9167089e010435c809a80970e4c68540459c9a005c0068dc302b601140258d0b0076033c03986330c7e142420183b907ae039a025c045002e056c1d64045802e011406580cf0672366a022c0051c92391c1f1832f002e391428480450cda19640068dc300d2) (ReplayFast.packedGroup 6 0x14e42988dd50b96171402d80070076012406283f721be1d2a024c0bf0cd209cc14e812e8077001c2c985391baa14c4802858900ae17542e585c500b6046427580c50072024c106833102f100e641681c121a9001e2c985391baa14c480285890b96001c1f883f70072031421981a9014100e600383f10236014c08b84770202129a003c0190b2614e429885c51baa40142c480570baa172c02d811b010a045c02980df000e0e1c23b84a7225a2b8476b90ed05be189c86a811d013200e4221837905ee01244988937195e249a003c5930a62171408b80df00a600ec08c85d50a72172c02d8dd5200a162402b8745023e001c07c411f8c321b1422c403b827a164c29c85310b8a3754802858900ae17542e5805b07fa1c442ad8457033a00ea06fc5930baa037a01cc0530b5a00e4474409980a616b404c80391489047608e80991316069c4df411d91f60bcc483411b8b263a3c29885c50baa14e429885cb1c25046608390e500b9041e00782e8810b164c3858219003300642a04013a29e041c2918531002614ca041c3930716351a002c5ef0bce2a442f985f105c2248421d80050c1e020c042405b80b639fa08bc593096a052a052c0a5212101167508b250565002e00580448227002c310410f80161bd2086c00b052104260058ecc820b056410541038a6e0912080cf9300b903ee0cf81a119a503ce2d4855681df068c80440dd83c6088412240c3870e030c11c912c818708e47588fe721da17b416f8310809329e417a892e8087003c02180c31f5629f2021c0ef01ba0dac02e8053008603cc10e8fab1522272c1708049154d03d62c981e481e7450c10c806a81df03bc0408f91144103be7c98b2a81db0ff41f880810da6135c19291770b8a1b12040c59307fa454c34991430a06020418040eb948628ca073c0e7049a093c62840e79856092c61640e584661caa071c5ad0a76003c2c340e185ce15b206fc82d029502262f382e881072a44347808309b62a9402489c6810b151c73740679162372a005c00f001612643e382e50f81002e005904101c1002e06f800b01c2019c3ef82e71055019e760849d094a0b7c371806705ce0222033c0670dbe1b3c3ec87cd010a1f4a044c0670dbe1b3c40f8825102e021626d870d105e1fba033c0850112402c7418882801722f4033800a81bf037c070c7fd05ce210a06fc5d301be0f04416874081bf0efc2e9882d0e9102f606c841681371b440024097898e3a5a032d0a700c901de797826a80cb3adc012c00f0bbd005e2f990df012e005c012806500ee039406d80bb017a038c383809a817b017c763900506ae0da205dd03f22a607e412290b4813744c419b84871d42457486a874480cb00942a08065043241cc236406581361cd42f980650c261302032c02500ee0394032409b8b9a43aa04bc47d004b009404b86930616164c6ea85330b9a3d8204bc6e71955009605d8403002f005c18580248087147c2b54017802e00961918096802f025c65380170b561a4c6ea8042802f17541658025002e0b1c04d40978be602f406f8d451efa161404b40df81be0c2c05e80e10a6e0172070c0e101be0c2c1878491018a01f409881bb1955038602d80f301c1037e06f851f0cbd037e06f805100b6039c16c915681cf07ec02e40df81be1074070c4912211037e2ea90f708a600d40ea8734817b180406f8036814b0d7c1a984530baa147c05280bc81bf0d7c1a984531ec20c2c04bc601006d00962fc85d5012e0b2c6ab8025014a005c20882c9017636b420340d983660c92065cf27064d03265ea860c816b394c1158d4c81630b9c56e40af863a0c92056c99311de069c4e840ab8ac2250a049c2bf0d7501de38380c4807317b43b2849d1f26164c23380770072129404980ab0a62172c28b80ad0ee2256c4a880af068a1bb44a784db0b5e06a44aa40ad8b2614c428b807708ce430405882ed015902c615385930a62145c2e582ed0ef226244c883450cf2261c4c681a90b5d02be4ad89510bc20aa44a440ad929626244b1840d015a3a8a055c33f00ee119c055894b131226444b18993081a3a8c28d80ad8d9616ea055c0ab05da2542055c33f0126103475186c90d861bdc36682ed128e1dc44ad83410bca14641bc851b0b3e115415d8802807312947c98093043a43b4095812d024a00e417581a705ea252a01cc6270eca2d8c01c83790e6500e67078cef1b22008401c867d0b66147431c8e170d22089c137828e804b006c01240a981e22192052c5270bd5028e0078a96813717bc1094099824a11d204bc2311ef9025616f84a302c5024e36d894c8123146c2ee4083a1a22aaa040c01b052e20dc3b4913e80ff0914013406785ce008a025c07f001736dc0258a8500ce002a025c04b1b6e439403fc00f150d012e4ab804b0afe2a1a025c00b009629fc2cd895708c615a454040778bd23852035c3010b4e1c42025c57512ad00ce07885cd0e120d843574023801e2b8c7c98022806313448a94027852e09fa011ca3505da2ae2001c00f000601fc025891c8007008c00185ef0c5e012c2738027006217641e586b28063000c01184e7041e18bc08c819f0d39009e00184e70c5e083c26184bd033e1a74011c0230986139c001820f0bde012c0188027097900c600180230bde00c42e085cf078e0cea018c00309ce))) (q (q (ReplayFast.packedGroup 6 0x181c0228265004202dc198845703da032c60b8c03185a30ac618831505c5016e00783468083005c02d85d50bae0104030805f229a00cc5ca822f171d01862ea85d707ae0d9a02fc5d70baa0d9c1dc8041229a2e140198b95005216b43038b8f04d618ac137826d172208fc5c940418082005c2ea85d706ce0182020c01700c20ee401985d50bae010463183d7177a017c2bc8247049e081461a405f8066318c116805f186901061c98016807f00a42ea85bd0ba6175c2e0806d007e005c020845b0ece0d9c1f98b130726321a020c03f0bae175402085c10b7a174c0148edf06cd010601f806d00c2005a01fc06f00da018c01485ad00660e1c03a839d0082319c6418c8901a200fc1958fed004208cc31886330c7218d432b86910df2038c5fe812502562f8461380e9089a061c38c916702260ae463e85e5089e072c156821b0e2231340cf826f03a6305420c8fc30aa501061ce83870b5a0494095804101a2153401082330c6e18e434886f901c601e45fb8bdb18461c6463c8711033e041460840798a9a18e434886350c6208cc068806307d206dc3268beb17ce062c38c808717e61bac5f64041806631846318bef17a60fa4228804080eb00a42e085bd08b601d41fc806d074a00cc2e985d700be0a8c02a8233185901d603a838700da018c0198c9318ca31ec64380d104e2065c1f4810f047501d601483fd070e01b401980210bb61c440cf807517f6324c6328c25190e08cc03d807880eb0e9401483f10c12170425d90c30baa175c6fa85bd08b60fe41c3806d0ba601d4098868502ae0b9c0428bfd17f22f9c5f28bf709fa12ac3e18b5c810b00cc878866718123054608854d00f71934318406f879e31cc5f8806f08a231b2037c06d0052174c2eb806f00f6119c5898137026a0e1c1f880d7176e13cc31886570d363f64605407b805201b403780330ba6175c6388c5f094e0e746368c6b04661a0a037c5d50bae0fe41f98367002e0e64635406d97462e240368ba108922c82036cba3171206541e7806d070e0e745ce8b9b08a20fa47cc86b11d3a449c3ce8b8680db175c01485d3094e0fcc2ea836700b22e6a022c0330baa181c0ea807a805301140198607005201b4014823f00de008402280330baa16f42e9800f0c32159c02e81ed0626140c6168b8f186a305c6158c3b018e036c13680630466062c1f48109010300cc0738bb5175e09245d9406f8baa16fc2de85d300de15542ae406f8052008402280330c0e184c198832500ba01b632e8264805316fc2de8559005101162ea85d30aba01b403780b705b2011203fc547152101ee32481fe80df16fc2de86c680bf017c01985d50bae181c0ff842d1fde0dbc1eb807680db17546dc8b970066317c119806d0ba6175482285d3001e4362036c033064101ae63583d7176d0186037805b80b61d5c5ce405b87160e4c5cd4059801e01b202bc4410a1501562ea85d30bae01d4151879903e211045b740478ab21572022c5d30baa411413b82ed1ff62c1a019c00f0ba600cc02382e88067174c2ea904505ce1592014c5d50ba6157200bc223001e43ba009c00f0bce005c01980a3011200a40098a8a8053179c01489608067179c2f78a91002e15a44b04017802e179c86585e70bde15a45484017802e179c13d4017802e179c00982d0802f005c2f3848c802f005c2f380298bde158c54840178bce432a006c1df0435001e2c883b6800b001c02985d50062005c00685c50172180c00282dd1a0244b41064017801a1c242cd807b111217542f680170bce3eac12e401788623f6a009c031006d00360188caa800b0c1c0028f1f001a022c38884fe801b166c07a826705321c94002d1430b36086407a8f1f0026030427a819d03420a24007800d002e099c2cd803100a600142da8054802f3c7c018859b09fe1b047d5830105c203dc2fd400d817e450c2cd901f0a7244f4290805907ba05dc0064013806600a42e6888900a6004c02b801700ca13dc2d780448067173474788888027173444480290b361724198853300a6015c02d8013015200cc184828680b717344448f1f00a604bc0988435094e0b741e9804480af450c2a08219006201ac7d583010e220b84078819d025d00a6018914300a600a406082b3002e0f4427c40558b72185c18d8614809310fc122801d014e01da018c69300a617540188097009220dc04082c48093015c018c6930b3600c4032827307fa0154177804921710156349803104e602fc03280530baa32c42d784d68063016c14b80530baa32c42cd84b501da00c402a806103f201fa030c49f16c6040a02dc05b00a6175465882970b36135c1e983d90a6e44fa02dc2970d2602f4349830d0e220bbc02480530b36009a02bc693061a1c442ea8cb103d20c2404b804900ab0a5c2bb84e8809309147708b2508d900ee0588a72807313dc2324019943e0244513400780ba3e4c01d8007073a00e400c811b010a014c08b871f001e2a4402480b50a86151c72b8d150b6a0392024c075001e038201dc03b001e1bca01dcf93003200e400380850232045c0298387094e2c4c19f803b001e271c02a8a9112d626f44b08e530a7e018201dc00f0ade2a4201cc0070b261bfc08b80530baa17c4798875d04e602fc1fe85af01b63a848ae90df00721d2a003c11b0232045c2c980530baa) (ReplayFast.packedGroup 6 0x5c0248403025a04942db86270016184c0088033019e013421684430055002e3138fb908f6002c02180d304e20c54086803b0886347c6688cbf0fee3442005c39308f6189c7dc8443015a0e640348e610756002a019c0190022033c026803308863264015c047009e00aa019c01b084a00d401f81cb01fe011c015c03d00e218cc33981f70ac21cca003c0090bce3aa4301812d0012179c3018ea90062001400a8027005a001c0068003008a188c7d580170256049401584030c0a03ec76d81ef00a20f6401940478726011a027c1cf039a38ea023c3991c6d010e693838b1a5100ae021847106da054c015400780aa08040c982b30a52001a016c0090c02124c0778017008a0014016805c807f10b464c8047007e0aca013c0090bce009c754404d87260042024c04306d901167c98008802b00242f38d010012179c00a8ea8804f1274004401580123c7402680310012179c02d801700920114002800306ce0054062821d03fe180c09682df15c2036c0f7865b047a11ec02c82d500a60e4c027802680b302ac4a0405385aa06c41c982bd1ca101460bc830311d61584476404d80b6000c896401580b60052024c05b00923eac00440498006165c022840315c21252022c0090bce01441208597008a334c2598f84808b016c00485e700a20904122808f03ae011438786132096196c2cb8421076612f426485b50091011604a8502807313c400c4009806e0024083403182a200e408340279c5636541258e2e802b1b94001c0150472000c03d802705e601f2013c2390012011402640038062004c11c8053000600641dc80630752009c04380730c2a136425686e10d7e0fe402c8fb080e708e40298073001d009e11c8053001e0fe401340318472014c007803100e716a408a856100ed00c611c837f0b2e01cc1bf85970afa014c018807787f2005a018c2390bde04542b0800e804f005c8288561022900262cb8009003e0a5c1f983ff0091002604982970062165c0128021037a369c013840301b632b403b8c991ffe002204ac0db093d024e1f88693052e165c1fe8503106e012401480d902ea141c85a400f801e12ba048c00f04f5023600785648113003c2b64087801e240a042c00f0d41020e00787fe8103003c56f407f801e29da03ec00f143101ee0078a6280f3003c5374075801e2b4a037c00f15e101b6007884480d7003c4c14067801e258202fc05f0765018e00782c115dd018620a8018808312e400c403b86ea0ddc01d40398bce20bc0798dad0f4e0102016c49310d200b42d780c2805f0d1400b401f805e007c04a8045019900be00f80310e120c24033809d0809007e25083ae803b00bc0884011803a007c2558010803f020c6a7401d9a860e2c6a5401b803a006c00f802b80560acc003c425007100060008006801b0004006405f8002164202dc0010af5015e00080dc80ab000431640518002078a023c0010ae10116000842e8087000444b40418002437201fc00103b500e600085d0806700047d2402b803a007c294402980021832010c001017100660758f93001e29f200ac78d0003006401080150baa00042e085bd0052117c093812d0c121454368800f0b7e174c2eb8559007e2a4402b8563054500a600c80210c0e00542ea81ff00a23fbc090803300ee03546dc81270da200042de85c3063a0b5c014401580420064096800f0042006401985d50ba6181c01c8c65187200fc11781ed04ca21c400a812705b200ac4cb4039807200040078019073e2c84059804118fe112c5fa40418baa174c2eb84290a5a2d6201fcc4b0b7e16f42e98c870ab201fa01cc00f0042006401985d50ba604845e68bd3045e27642968e8f17b1000600c80330c0e00e41a180008073445400c400180321c0c00c8021024204b401c8017001e18242e985d7030200fc0008041182e2ebc61c816109ba2c82020c00f0baa174c0f6400180662f345e9824f000100fe00b85bd0ba6175c2e08a1d01fa2f7c2358461143d00e60108127003100ae0198c7b18ca0c546124029803201f4010812d0066174c3279023015d008600c802100520e8c0198c5f0032174c2eb8c71221e0a8c02a8229013630ba014c0210ba6005c00c86090baa175c3038c6d071e0e2c6388c6b0246129c09482810192111460e8bf1077201ac8b38ff30f41008601485d50b7e16f42e98047003200ac010839f18d60e8c638803318be1b446178319045e14b455885d50ba6175c3e4402b8ba600a42ea80cc805317542e985d707f20fcc00b836700b631aa00cc019007e00a401986070c2616e200cc02900820ff400c802108e500660158029008216fc2de80190ab20e1c01f84d9006618242e185d30bae17041fe83f907e2138c01c800f0c2e0114548840b0b3e031425f83310512010c192805f05f617d4382405f807216f42e985bf003215640078a9118f2151c6214045807e00a402083f909c60fc41fe8583076900e601f802900820fe4271871c805700fc0148041011a0ff422b40198bae00a402083f907e200fc01985d50ba6181c022800f0056138c242821b043e2a4400e81d504ca40bc04089fd143a286451289f70a4a0a9c1a5801880570114014804107f200fc2df85bd0b8200e4278856b043600ac3884045805200cc30385b90cba00fc014804107fa184c01985d50ba6)) (q (ReplayFast.packedGroup 4 0x18c00c8003088a0044000802300f601e465e8f37004e166c82240038012041c0028015000a0b9c03180070022009403c808300f6000c01b80130c320c347b8859f052a007c005800d0176003a006c34b0035002e84d800b001a005a00dc3a91f621af48364007802201e4041807b09b200e42078063066a006c35b86e1022a1afc00380291f610046002806500220056173807e802300ac008806106f6006427d80010801004601584d3021600dc0de817b0f66162c25a8019002a454c04f825f1b4e1a548a2801106f6007200ac4d3021606f40bd813b02fe126c00a402b810a001200cc037020e008c00c804a80470b9c002c107006e00640028115000201bc2b4806a800b008c000806f00da01ac01580070009008e0318075004a0004011808c8057000404640238102008c8a9872f001a022479b401b8752006a014c34b001d005600a86dc804f0034014401f81160a6a00dc02f1f82404c7d84019803e009200bc5ef00be010200ac46f002d00462548154801b132400c400b88360062004c0090121000e0018114800f166c052854e800b160400b40038ad2019a000c0010be63f74004400180123eac0018009002a011401685010b6a00c42f38ea9000e091c301802700ae181407d819b0306030400080050036003431180190b5a) (ReplayFast.packedGroup 1 0x8009000e00140018400800b008400240038472000a002c00500b900267d58002800f32ac002cf93000700940018021020d000e0028085020e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25000 : (runProg 6 (evenMask 217) (s25000,get4 s25000 0) p25000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h75 h76 h84 h87 h90 h93 h99 h103 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4314 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z5223 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6234,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7355 u28 28) u99 99),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z194,Z4554,Z194,Z194⟩,⟨Z1182,(R Z5398 u90 90),Z1182,Z1182⟩,⟨(R Z2267 u12 12),Z6614,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3506,(R Z7827 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4938 u90 90) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1574,Z5596,Z1574,Z1574⟩,⟨(R (R Z2477 u46 46) u64 64),Z6800,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R Z704 u94 94),(R (R Z5112 u84 84) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1789,Z5860,Z1789,Z1789⟩,⟨(R u52 Z2685 52),Z6919,(R u52 Z2685 52),(R u52 Z2685 52)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4384 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,Z5290,Z971,Z971⟩,⟨(R u121 Z2126 121),Z6318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7491 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z291,Z4598,Z291,Z291⟩,⟨(R (R Z1231 u84 84) u87 87),Z5468,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u76 Z2286 76),Z6719,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3611⟩,⟨⟨(R u76 Z586 76),Z4996,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5674,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6823,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3860⟩,⟨⟨(R u71 Z746 71),(R Z5131 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1859,Z6014,Z1859,Z1859⟩,⟨Z2826,Z6976,Z2826,Z2826⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4414 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5340 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2187,(R Z6410 u28 28),Z2187,Z2187⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),Z4676,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R Z5522 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z6742,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3677⟩,⟨⟨Z621,(R Z5067 u84 84),Z621,Z621⟩,⟨Z1713,Z5715,Z1713,Z1713⟩,⟨(R u52 Z2618 52),(R Z6856 u99 99),(R u52 Z2618 52),(R u52 Z2618 52)⟩,(R Z4059 u90 90)⟩,⟨⟨Z798,(R Z5159 u84 84),Z798,Z798⟩,⟨(R (R Z1949 u46 46) u54 54),Z6086,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7096,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨Z88,Z4476,Z88,Z88⟩,⟨Z1121,(R Z5361 u90 90),Z1121,Z1121⟩,⟨(R (R Z2239 u75 75) u99 99),Z6502,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3430,(R Z7705 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4905 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5564 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2423,Z6773,Z2423,Z2423⟩,Z3738⟩,⟨⟨Z663,(R (R Z5086 u84 84) u90 90),Z663,Z663⟩,⟨Z1755,Z5794,Z1755,Z1755⟩,⟨(R u52 Z2669 52),Z6888,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4104⟩,⟨⟨(R u65 Z853 65),(R (R Z5188 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,Z6158,Z1975,Z1975⟩,⟨(R u57 Z3032 57),(R (R Z7220 u75 75) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4338,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5233 u93 93),Z926,Z926⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6250,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u126 Z3205 126),Z7411,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4562,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5405 u90 90),Z1197,Z1197⟩,⟨Z2273,(R Z6642 u99 99),Z2273,Z2273⟩,Z3522⟩,⟨⟨(R u76 Z477 76),(R Z4946 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1585,Z5644,Z1585,Z1585⟩,⟨(R u104 Z2485 104),Z6807,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3823⟩,⟨⟨(R u7 Z713 7),(R Z5117 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R Z5962 u75 75),Z1820,Z1820⟩,⟨(R u52 Z2692 52),(R Z6925 u99 99),(R u52 Z2692 52),(R u52 Z2692 52)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4390 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z977 52),Z5310,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨Z3324,Z7501,Z3324,Z3324⟩⟩,⟨⟨Z296,Z4630,Z296,Z296⟩,⟨(R u57 Z1242 57),Z5489,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z6724 u99 99),Z2295,Z2295⟩,Z3633⟩,⟨⟨(R u76 Z590 76),Z5012,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,Z5682,Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R Z6832 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩,⟨⟨Z778,(R Z5135 u84 84),Z778,Z778⟩,⟨Z1879,(R Z6034 u75 75),Z1879,Z1879⟩,⟨(R u127 Z2856 127),(R Z7037 u75 75),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5348 u90 90) u117 117),Z1077,Z1077⟩,⟨Z2196,Z6426,Z2196,Z2196⟩,⟨Z3385,(R Z7591 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),Z4686,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z5526 u93 93),Z1372,Z1372⟩,⟨(R u126 Z2384 126),(R Z6750 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3712⟩,⟨⟨Z632,(R (R (R Z5074 u84 84) u90 90) u93 93),Z632,Z632⟩,⟨Z1726,Z5755,Z1726,Z1726⟩,⟨Z2625,Z6862,Z2625,Z2625⟩,(R Z4067 u93 93)⟩,⟨⟨Z808,(R Z5167 u84 84),Z808,Z808⟩,⟨(R u104 Z1953 104),Z6106,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2957 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4490,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5377 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,(R Z6534 u28 28),Z2243,Z2243⟩,⟨Z3446,(R Z7744 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z389 1),(R Z4914 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5575 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2431,Z6782,Z2431,Z2431⟩,Z3756⟩,⟨⟨Z679,(R Z5096 u84 84),Z679,Z679⟩,⟨Z1760,Z5800,Z1760,Z1760⟩,⟨(R u52 Z2673 52),Z6892,(R u52 Z2673 52),(R u52 Z2673 52)⟩,(R Z4123 u84 84)⟩,⟨⟨Z864,(R Z5195 u90 90),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z6178 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4371 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z5250,Z941,Z941⟩,⟨(R u57 Z2095 57),(R Z6266 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3256 127),Z7419,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R Z5410 u90 90),Z1206,Z1206⟩,⟨(R u76 Z2277 76),Z6670,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3550⟩,⟨⟨Z512,(R Z4966 u93 93),Z512,Z512⟩,⟨(R (R Z1600 u87 87) u93 93),Z5663,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u104 Z2495 104),(R Z6811 u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3833⟩,⟨⟨(R u7 Z720 7),(R Z5122 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z5978,Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6939 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4399 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z986 52),(R (R Z5328 u90 90) u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2164,Z6366,Z2164,Z2164⟩,⟨Z3351,Z7518,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z308 7),Z4650,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5501,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6731 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5037,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u1 Z1675 1),Z5693,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u116 116),(R (R Z6841 u28 28) u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3931⟩,⟨⟨(R u76 Z785 76),(R Z5143 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1919 u103 103),Z6050,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u104 Z2907 104),Z7060,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4436,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1090 30),(R Z5353 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,⟨Z3412,(R Z7605 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z340 7),Z4700,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u75 75),(R Z5530 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2391 126),(R (R Z6757 u75 75) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3722⟩,⟨⟨(R Z649 u93 93),(R (R Z5078 u84 84) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1736,Z5768,Z1736,Z1736⟩,⟨Z2652,(R Z6868 u99 99),Z2652,Z2652⟩,Z4078⟩,⟨⟨(R u1 Z823 1),(R (R Z5174 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z6122,Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7154 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4506,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5383 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z6554 u28 28),Z2248,Z2248⟩,⟨Z3472,(R (R Z7753 u28 28) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z421 65),(R Z4919 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u127 Z2439 127),Z6787,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3760⟩,⟨⟨Z689,(R (R Z5104 u84 84) u93 93),Z689,Z689⟩,⟨Z1764,Z5809,Z1764,Z1764⟩,⟨(R u52 Z2677 52),Z6897,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z879,(R Z5203 u90 90),Z879,Z879⟩,⟨(R u104 Z2068 104),(R (R Z6194 u28 28) u75 75),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7275 u75 75) u99 99),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4376 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5266,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z6298,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7446 u28 28) u99 99),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z269,Z4584,Z269,Z269⟩,⟨Z1224,Z5444,Z1224,Z1224⟩,⟨Z2282,Z6715,Z2282,Z2282⟩,Z3579⟩,⟨⟨Z519,(R Z4977 u93 93),Z519,Z519⟩,⟨Z1637,(R Z5668 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3840⟩,⟨⟨(R u71 Z733 71),(R Z5127 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1834 52),Z5994,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2815 126),Z6960,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4404 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z5335 u90 90) u93 93),Z1032,Z1032⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),Z4664,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5514 u93 93),Z1341,Z1341⟩,⟨(R Z2342 u125 125),Z6737,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3663⟩,⟨⟨(R u76 Z598 76),Z5049,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z6847 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u76 Z791 76),(R Z5151 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨(R (R Z2926 u116 116) u128 128),Z7073,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z5357 u90 90),Z1112,Z1112⟩,⟨Z2221,Z6470,Z2221,Z2221⟩,⟨Z3424,(R Z7651 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z363 71),(R Z4714 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),(R Z5548 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z6767,Z2401,Z2401⟩,Z3732⟩,⟨⟨Z653,(R (R Z5082 u84 84) u90 90),Z653,Z653⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6884 u75 75),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4092⟩,⟨⟨(R u65 Z845 65),(R Z5181 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1965 104),Z6138,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3018,(R Z7202 u75 75),Z3018,Z3018⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4543,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5392 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,(R Z6574 u99 99),Z2256,Z2256⟩,⟨Z3500,(R Z7778 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z440,Z4925,Z440,Z440⟩,⟨Z1553,Z5592,Z1553,Z1553⟩,⟨(R Z2449 u103 103),Z6794,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3799⟩,⟨⟨(R Z699 u94 94),(R (R Z5108 u84 84) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1773,Z5841,Z1773,Z1773⟩,⟨(R u52 Z2681 52),(R Z6903 u75 75),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4140 u84 84)⟩,⟨⟨Z897,Z5210,Z897,Z897⟩,⟨(R u104 Z2073 104),(R Z6210 u75 75),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z3060 121),Z7299,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4304 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4316 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5228 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6238,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7370 u99 99),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4555,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R (R Z5399 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2270,Z6618,Z2270,Z2270⟩,Z3517⟩,⟨⟨(R Z462 u12 12),(R Z4939 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1577 u63 63),Z5606,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6802,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3808⟩,⟨⟨Z705,(R (R Z5113 u84 84) u93 93),Z705,Z705⟩,⟨Z1790,Z5866,Z1790,Z1790⟩,⟨(R u52 Z2686 52),Z6920,(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4386 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z5296,Z973,Z973⟩,⟨(R u121 Z2128 121),(R Z6322 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z7494 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z293,Z4600,Z293,Z293⟩,⟨(R Z1232 u87 87),Z5478,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2287 76),Z6720,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3613⟩,⟨⟨(R u76 Z587 76),Z4997,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5675,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5132 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1862 104),Z6018,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2848,(R (R Z6994 u28 28) u99 99),Z2848,Z2848⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4415 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5344 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2188,Z6414,Z2188,Z2188⟩,⟨Z3376,(R Z7588 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z327 71),(R Z4680 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R Z5523 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6744,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3707⟩,⟨⟨Z625,(R Z5068 u84 84),Z625,Z625⟩,⟨Z1714,Z5720,Z1714,Z1714⟩,⟨(R u52 Z2619 52),Z6857,(R u52 Z2619 52),(R u52 Z2619 52)⟩,(R Z4060 u90 90)⟩,⟨⟨Z799,(R Z5160 u84 84),Z799,Z799⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6090,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4478,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5371 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6506 u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3441,Z7708,Z3441,Z3441⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4907 u84 84) u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1461,(R Z5570 u93 93),Z1461,Z1461⟩,⟨(R Z2427 u63 63),Z6775,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3739⟩,⟨⟨(R u30 Z664 30),(R Z5089 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1757,Z5796,Z1757,Z1757⟩,⟨(R u52 Z2670 52),Z6889,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4112⟩,⟨⟨(R u65 Z854 65),(R Z5190 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6166,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z7223 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4350,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,Z5235,Z928,Z928⟩,⟨Z2083,(R Z6254 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z7412,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4564,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,(R Z5406 u90 90),Z1200,Z1200⟩,⟨Z2274,(R Z6650 u99 99),Z2274,Z2274⟩,Z3545⟩,⟨⟨(R u76 Z479 76),(R (R Z4948 u90 90) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u127 Z1586 127),(R Z5648 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2487,(R Z6808 u28 28),Z2487,Z2487⟩,Z3824⟩,⟨⟨(R u7 Z714 7),(R Z5118 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1821 52),Z5966,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2735,Z6934,Z2735,Z2735⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4391 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z980 52),(R Z5321 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6354,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,(R Z7505 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),Z4640,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,Z3642⟩,⟨⟨(R u76 Z591 76),Z5016,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1663 1),Z5685,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6833,Z2560,Z2560⟩,Z3868⟩,⟨⟨(R Z779 u12 12),(R Z5136 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1885,Z6038,Z1885,Z1885⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z7055,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5349 u90 90),Z1079,Z1079⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨Z3386,(R Z7593 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z336 7),Z4688,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5527 u93 93),Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R Z6751 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3713⟩,⟨⟨Z638,(R (R Z5075 u84 84) u90 90),Z638,Z638⟩,⟨Z1729,Z5758,Z1729,Z1729⟩,⟨Z2629,(R Z6863 u99 99),Z2629,Z2629⟩,(R Z4068 u93 93)⟩,⟨⟨Z811,(R Z5170 u84 84),Z811,Z811⟩,⟨(R u104 Z1954 104),Z6110,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5378 u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2244,(R Z6538 u28 28),Z2244,Z2244⟩,⟨Z3469,(R Z7745 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),(R Z4915 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5578 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u127 Z2433 127),Z6784,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3757⟩,⟨⟨Z680,(R Z5100 u84 84),Z680,Z680⟩,⟨Z1761,Z5802,Z1761,Z1761⟩,⟨(R u52 Z2674 52),Z6893,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4124 u84 84)⟩,⟨⟨Z866,(R Z5196 u90 90),Z866,Z866⟩,⟨(R u7 Z1996 7),(R Z6182 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),(R (R Z7253 u28 28) u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4372 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z5251,Z942,Z942⟩,⟨(R u121 Z2112 121),Z6278,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z3257 127),Z7420,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z247,Z4572,Z247,Z247⟩,⟨Z1207,(R (R Z5412 u90 90) u117 117),Z1207,Z1207⟩,⟨(R u76 Z2278 76),Z6690,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3570⟩,⟨⟨(R Z514 u12 12),(R Z4967 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1606,Z5665,Z1606,Z1606⟩,⟨(R u104 Z2498 104),Z6812,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3835⟩,⟨⟨(R u7 Z722 7),(R (R Z5123 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1828 52),Z5982,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2809 126),Z6940,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4400 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z989 52),(R (R Z5332 u90 90) u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2171,Z6370,Z2171,Z2171⟩,⟨Z3352,(R Z7527 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),Z4652,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5504 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2322,Z6732,Z2322,Z2322⟩,Z3649⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5042,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u65 Z1692 65),(R Z5694 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),(R Z6842 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3935⟩,⟨⟨Z787,(R Z5146 u84 84),Z787,Z787⟩,⟨(R (R Z1920 u103 103) u117 117),Z6054,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2908,(R Z7061 u99 99),Z2908,Z2908⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4440,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5354 u90 90),Z1103,Z1103⟩,⟨Z2210,(R Z6454 u28 28),Z2210,Z2210⟩,⟨Z3413,(R Z7614 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u75 75),(R Z5540 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2393 126),(R Z6760 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3725⟩,⟨⟨(R Z650 u93 93),(R (R Z5079 u84 84) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1741,Z5771,Z1741,Z1741⟩,⟨Z2657,Z6870,Z2657,Z2657⟩,Z4082⟩,⟨⟨(R u1 Z827 1),(R Z5176 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1961 104),Z6126,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7155 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4514,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5385 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,(R Z6558 u28 28),Z2250,Z2250⟩,⟨Z3489,(R Z7755 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z422 65),(R Z4921 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5587,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2440,Z6790,Z2440,Z2440⟩,Z3762⟩,⟨⟨Z691,(R (R Z5105 u84 84) u93 93),Z691,Z691⟩,⟨Z1767,Z5814,Z1767,Z1767⟩,⟨(R u52 Z2678 52),Z6898,(R u52 Z2678 52),(R u52 Z2678 52)⟩,(R Z4131 u84 84)⟩,⟨⟨Z882,(R (R Z5204 u90 90) u117 117),Z882,Z882⟩,⟨(R u104 Z2070 104),(R Z6198 u75 75),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7294,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4378 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5270,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2121 121),Z6302,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7461 u99 99),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z270,Z4590,Z270,Z270⟩,⟨Z1228,Z5448,Z1228,Z1228⟩,⟨(R u76 Z2283 76),Z6716,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3606⟩,⟨⟨(R u76 Z583 76),Z4979,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1638,Z5670,Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z6818,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨(R u71 Z739 71),(R Z5128 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 Z1838 52),Z5998,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4407 u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1044,Z1044⟩,⟨Z2183,Z6390,Z2183,Z2183⟩,⟨Z3359,(R Z7571 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),Z4666,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R Z5518 u93 93),Z1355,Z1355⟩,⟨(R Z2344 u125 125),(R Z6738 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3668⟩,⟨⟨Z599,(R (R Z5057 u84 84) u90 90),Z599,Z599⟩,⟨(R u65 Z1704 65),Z5700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6848,Z2613,Z2613⟩,(R Z4052 u84 84)⟩,⟨⟨(R u76 Z795 76),(R Z5152 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7074,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5358 u90 90),Z1114,Z1114⟩,⟨(R Z2236 u99 99),Z6478,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3425,Z7661,Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1427,(R Z5549 u93 93),Z1427,Z1427⟩,⟨Z2402,(R Z6769 u28 28),Z2402,Z2402⟩,Z3733⟩,⟨⟨Z654,(R (R Z5083 u84 84) u90 90),Z654,Z654⟩,⟨Z1750,Z5781,Z1750,Z1750⟩,⟨(R (R Z2664 u99 99) u116 116),Z6885,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4098⟩,⟨⟨(R u65 Z847 65),(R (R Z5183 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1966 104),(R Z6142 u99 99),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3020 57),(R Z7203 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4280 u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4544,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1146 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6586,Z2259,Z2259⟩,⟨Z3501,(R Z7797 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z450,Z4928,Z450,Z450⟩,⟨Z1554,Z5593,Z1554,Z1554⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,Z3800⟩,⟨⟨(R Z701 u94 94),(R (R Z5109 u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1779,Z5845,Z1779,Z1779⟩,⟨(R u52 Z2682 52),(R Z6905 u75 75),(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R Z4142 u84 84)⟩,⟨⟨Z909,Z5216,Z909,Z909⟩,⟨(R u104 Z2074 104),(R Z6218 u75 75),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3071,(R Z7300 u99 99),Z3071,Z3071⟩,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4330,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5230 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6242,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R Z3120 u128 128),Z7398,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4556,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5400 u90 90),Z1193,Z1193⟩,⟨Z2271,Z6626,Z2271,Z2271⟩,Z3519⟩,⟨⟨(R u76 Z467 76),(R Z4940 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1578 u63 63),Z5638,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u104 Z2482 104),Z6805,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3818⟩,⟨⟨(R u7 Z707 7),(R Z5115 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5954,Z1791,Z1791⟩,⟨(R u52 Z2689 52),Z6923,(R u52 Z2689 52),(R u52 Z2689 52)⟩,(R Z4156 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4387 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z974 52),Z5301,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2131,Z6334,Z2131,Z2131⟩,⟨Z3322,Z7497,Z3322,Z3322⟩⟩,⟨⟨Z294,Z4602,Z294,Z294⟩,⟨(R (R Z1233 u84 84) u87 87),Z5479,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2288 76),(R Z6721 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3620⟩,⟨⟨(R u76 Z588 76),Z5000,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5678,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨Z758,(R Z5133 u84 84),Z758,Z758⟩,⟨(R (R Z1868 u99 99) u116 116),Z6026,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2849 u63 63),(R Z7009 u99 99),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4416 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5345 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨Z3382,(R Z7589 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4682,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1368,(R Z5524 u93 93),Z1368,Z1368⟩,⟨(R u126 Z2380 126),Z6745,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩,⟨⟨Z626,(R Z5071 u84 84),Z626,Z626⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u52 Z2620 52),Z6859,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4062⟩,⟨⟨Z800,(R Z5162 u84 84),Z800,Z800⟩,⟨(R u104 Z1951 104),Z6098,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2955 121),(R Z7100 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5373 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6518,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3443,(R Z7714 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4908 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5572 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2428,Z6779,Z2428,Z2428⟩,Z3752⟩,⟨⟨(R u30 Z666 30),(R Z5090 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1758,Z5797,Z1758,Z1758⟩,⟨(R u52 Z2671 52),Z6890,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4114⟩,⟨⟨(R u65 Z856 65),(R Z5193 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z6170 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7224 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4362,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z5245,Z938,Z938⟩,⟨(R u57 Z2086 57),Z6258,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7413 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4566,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R (R Z5408 u90 90) u117 117),Z1203,Z1203⟩,⟨(R u76 Z2275 76),Z6658,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3546⟩,⟨⟨(R u76 Z481 76),(R Z4949 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u127 Z1589 127),Z5650,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u104 Z2489 104),Z6809,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3825⟩,⟨⟨(R u7 Z716 7),(R Z5119 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z6937,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4394 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z5323 u90 90) u117 117),Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),Z6358,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z305 7),Z4642,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),Z5494,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6727,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u76 Z592 76),Z5019,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),Z5688,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2576 52),Z6835,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3875⟩,⟨⟨(R Z780 u12 12),(R Z5138 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1893,Z6042,Z1893,Z1893⟩,⟨Z2878,Z7056,Z2878,Z2878⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨Z2200,Z6438,Z2200,Z2200⟩,⟨Z3388,(R Z7594 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z337 7),(R Z4694 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R (R Z5528 u93 93) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2388 126),(R Z6752 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3716⟩,⟨⟨(R Z646 u93 93),(R (R Z5076 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨Z2632,(R Z6865 u99 99),Z2632,Z2632⟩,Z4072⟩,⟨⟨(R u1 Z814 1),(R Z5172 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨(R u121 Z2962 121),(R Z7145 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4496,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5379 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R (R Z6542 u28 28) u99 99),Z2245,Z2245⟩,⟨Z3470,(R (R Z7750 u28 28) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),(R Z4916 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5579 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2434,Z6785,Z2434,Z2434⟩,Z3758⟩,⟨⟨Z683,(R (R Z5102 u84 84) u93 93),Z683,Z683⟩,⟨Z1762,Z5804,Z1762,Z1762⟩,⟨(R u52 Z2675 52),(R Z6894 u99 99),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z875,(R Z5201 u90 90),Z875,Z875⟩,⟨(R u7 Z1997 7),(R Z6186 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R (R Z7265 u75 75) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4374 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5252,Z958,Z958⟩,⟨(R u121 Z2115 121),Z6282,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7427 u99 99),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z267,Z4580,Z267,Z267⟩,⟨Z1222,(R (R Z5413 u90 90) u117 117),Z1222,Z1222⟩,⟨Z2279,Z6698,Z2279,Z2279⟩,Z3572⟩,⟨⟨(R Z515 u12 12),(R (R Z4975 u93 93) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,Z5666,Z1614,Z1614⟩,⟨(R Z2503 u128 128),Z6814,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3837⟩,⟨⟨(R u7 Z723 7),(R Z5124 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1832 52),Z5986,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 Z2812 126),(R Z6952 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4402 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5333 u90 90) u93 93),Z1023,Z1023⟩,⟨Z2173,(R Z6374 u99 99),Z2173,Z2173⟩,⟨Z3353,Z7535,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1305 30),(R Z5509 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2332,Z6733,Z2332,Z2332⟩,Z3651⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z5045,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u65 Z1694 65),Z5695,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R Z6844 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3947⟩,⟨⟨Z788,(R Z5148 u84 84),Z788,Z788⟩,⟨(R (R Z1921 u103 103) u117 117),Z6058,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u104 Z2914 104),Z7069,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4448,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5355 u90 90),Z1105,Z1105⟩,⟨Z2213,Z6462,Z2213,Z2213⟩,⟨Z3415,(R Z7615 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u75 75),(R Z5542 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2394 126),Z6764,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3727⟩,⟨⟨(R Z651 u93 93),(R (R Z5080 u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,Z5772,Z1744,Z1744⟩,⟨(R (R Z2660 u99 99) u116 116),Z6871,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4086⟩,⟨⟨(R u65 Z840 65),(R Z5178 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1962 104),(R Z6130 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7173 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z164,Z4530,Z164,Z164⟩,⟨(R u7 Z1141 7),(R (R Z5386 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R Z6566 u28 28),Z2253,Z2253⟩,⟨Z3491,(R Z7765 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),(R Z4923 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5588,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u127 Z2443 127),Z6792,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3763⟩,⟨⟨Z693,(R (R Z5106 u84 84) u93 93),Z693,Z693⟩,⟨Z1770,Z5830,Z1770,Z1770⟩,⟨(R u52 Z2679 52),Z6900,(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z885,(R Z5205 u90 90),Z885,Z885⟩,⟨(R u104 Z2071 104),(R Z6202 u75 75),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3058 121),Z7295,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4382 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5275,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R Z6310 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z7468 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z287,Z4594,Z287,Z287⟩,⟨(R (R Z1229 u84 84) u87 87),Z5449,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2284 76),Z6717,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3608⟩,⟨⟨(R u76 Z584 76),Z4989,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1640,Z5672,Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R Z6819 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3858⟩,⟨⟨(R u71 Z740 71),(R Z5129 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1855 104),(R Z6002 u99 99),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2818 126),(R Z6964 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4408 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5337 u90 90) u93 93),Z1046,Z1046⟩,⟨Z2185,Z6398,Z2185,Z2185⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),Z4667,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5519 u93 93),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z6740,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3671⟩,⟨⟨Z609,(R Z5058 u84 84),Z609,Z609⟩,⟨(R Z1706 u99 99),(R Z5703 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2616 52),(R Z6849 u99 99),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z4056⟩,⟨⟨(R u76 Z796 76),(R Z5155 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6074 u99 99),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7075 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R Z5359 u90 90) u117 117),Z1115,Z1115⟩,⟨(R (R Z2237 u75 75) u99 99),Z6490,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3427,(R (R Z7690 u28 28) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),Z4722,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1430 76),(R Z5554 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2406,Z6771,Z2406,Z2406⟩,Z3735⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1752,Z5789,Z1752,Z1752⟩,⟨(R u52 Z2667 52),Z6886,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4100⟩,⟨⟨(R u65 Z849 65),(R Z5184 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,Z6146,Z1968,Z1968⟩,⟨(R u57 Z3021 57),(R Z7204 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4546,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1148 7),(R Z5395 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u12 12),Z6590,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3503,(R Z7799 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨Z1555,(R Z5594 u117 117),Z1555,Z1555⟩,⟨Z2461,(R Z6796 u28 28),Z2461,Z2461⟩,Z3801⟩,⟨⟨(R Z702 u94 94),(R (R Z5110 u84 84) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1787,Z5854,Z1787,Z1787⟩,⟨(R u52 Z2683 52),(R Z6906 u75 75),(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z4144 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5220,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2075 104),(R Z6222 u75 75),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7320,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5232 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6246,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u126 Z3204 126),(R Z7404 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4558,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R Z5401 u90 90),Z1195,Z1195⟩,⟨(R u76 Z2272 76),(R Z6638 u99 99),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3521⟩,⟨⟨(R u76 Z470 76),(R Z4943 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1579 u63 63),Z5641,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2484,Z6806,Z2484,Z2484⟩,Z3820⟩,⟨⟨(R u7 Z710 7),(R Z5116 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u52 Z2691 52),Z6924,(R u52 Z2691 52),(R u52 Z2691 52)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4388 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5308 u117 117),Z976,Z976⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z3323,Z7500,Z3323,Z3323⟩⟩,⟨⟨Z295,Z4614,Z295,Z295⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2289,Z6723,Z2289,Z2289⟩,Z3632⟩,⟨⟨(R u76 Z589 76),Z5007,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5681,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6831,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨Z774,(R (R Z5134 u84 84) u117 117),Z774,Z774⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R Z2850 u63 63),(R Z7018 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5346 u90 90),Z1076,Z1076⟩,⟨Z2194,(R Z6422 u99 99),Z2194,Z2194⟩,⟨Z3384,(R (R Z7590 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z334,Z4684,Z334,Z334⟩,⟨Z1369,(R Z5525 u93 93),Z1369,Z1369⟩,⟨(R u126 Z2382 126),Z6747,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3710⟩,⟨⟨Z629,(R (R Z5073 u84 84) u90 90),Z629,Z629⟩,⟨Z1724,Z5754,Z1724,Z1724⟩,⟨(R u52 Z2623 52),Z6860,(R u52 Z2623 52),(R u52 Z2623 52)⟩,(R Z4066 u93 93)⟩,⟨⟨(R u76 Z803 76),(R Z5163 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1952 104),(R Z6102 u75 75),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2956 121),Z7106,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5375 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z6522,Z2242,Z2242⟩,⟨Z3445,(R (R Z7741 u28 28) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z387,(R Z4909 u84 84),Z387,Z387⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5574 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u127 Z2430 127),Z6780,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3753⟩,⟨⟨(R u30 Z669 30),(R Z5093 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1759,Z5799,Z1759,Z1759⟩,⟨(R u52 Z2672 52),(R Z6891 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,(R Z4122 u84 84)⟩,⟨⟨Z859,(R (R Z5194 u90 90) u93 93),Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z6174 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7227 u75 75),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4370 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z5248,Z940,Z940⟩,⟨(R u57 Z2089 57),Z6262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3254 127),(R Z7416 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4568,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,(R Z5409 u90 90),Z1205,Z1205⟩,⟨Z2276,Z6662,Z2276,Z2276⟩,Z3547⟩,⟨⟨(R Z491 u90 90),(R Z4950 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 Z1598 127),Z5661,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u104 Z2491 104),Z6810,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3830⟩,⟨⟨(R u7 Z719 7),(R Z5121 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1826 52),Z5974,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6938,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4396 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z983 52),(R (R Z5327 u90 90) u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,(R Z7515 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),Z4644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5500,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6728,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z5031,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u1 Z1672 1),Z5691,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z6840 u28 28),Z2596,Z2596⟩,Z3881⟩,⟨⟨(R Z783 u12 12),(R Z5142 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1894,Z6046,Z1894,Z1894⟩,⟨(R u52 Z2885 52),Z7059,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5352 u90 90),Z1088,Z1088⟩,⟨Z2204,Z6446,Z2204,Z2204⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z339 7),(R Z4696 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1388 u75 75),(R Z5529 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2390 126),(R Z6756 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3719⟩,⟨⟨Z647,(R (R Z5077 u84 84) u90 90),Z647,Z647⟩,⟨Z1735,Z5766,Z1735,Z1735⟩,⟨Z2639,(R Z6866 u99 99),Z2639,Z2639⟩,Z4076⟩,⟨⟨(R u1 Z817 1),(R Z5173 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,Z6118,Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z7148,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z141,Z4504,Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5380 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,(R Z6546 u28 28),Z2247,Z2247⟩,⟨Z3471,(R (R Z7751 u28 28) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4917 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5582 u93 93) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u127 Z2437 127),(R Z6786 u99 99),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3759⟩,⟨⟨Z685,(R (R Z5103 u84 84) u93 93),Z685,Z685⟩,⟨Z1763,Z5805,Z1763,Z1763⟩,⟨(R u52 Z2676 52),Z6895,(R u52 Z2676 52),(R u52 Z2676 52)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z877,(R Z5202 u90 90),Z877,Z877⟩,⟨(R u104 Z2067 104),(R Z6190 u75 75),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7274 u75 75) u99 99),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4375 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5256,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2117 121),Z6294,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7437 u99 99),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z268,Z4582,Z268,Z268⟩,⟨Z1223,(R Z5415 u90 90),Z1223,Z1223⟩,⟨(R u76 Z2281 76),Z6713,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3574⟩,⟨⟨(R Z518 u12 12),(R Z4976 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1620 30),Z5667,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2507,Z6815,Z2507,Z2507⟩,Z3839⟩,⟨⟨(R u7 Z725 7),(R Z5125 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R Z5990 u28 28),Z1833,Z1833⟩,⟨(R u126 Z2813 126),Z6959,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4403 u93 93),Z35,Z35⟩,⟨Z1025,(R (R Z5334 u90 90) u93 93),Z1025,Z1025⟩,⟨Z2177,Z6378,Z2177,Z2177⟩,⟨Z3355,(R Z7539 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),Z4656,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5513 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z6735,Z2336,Z2336⟩,Z3661⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z5047 u117 117),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u65 Z1695 65),Z5696,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z6845 u28 28),Z2611,Z2611⟩,Z3967⟩,⟨⟨(R u76 Z790 76),(R Z5150 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6062 u28 28),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u104 Z2920 104),Z7070,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5356 u90 90),Z1108,Z1108⟩,⟨Z2216,(R Z6466 u99 99),Z2216,Z2216⟩,⟨Z3422,Z7629,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z362 71),(R Z4712 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1393 u75 75),(R Z5544 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2396,Z6766,Z2396,Z2396⟩,Z3729⟩,⟨⟨Z652,(R (R Z5081 u84 84) u90 90),Z652,Z652⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R (R Z2662 u99 99) u116 116),Z6878,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4090⟩,⟨⟨(R u65 Z843 65),(R Z5180 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1963 104),Z6134,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7195 u75 75) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4531,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5388 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6570,Z2254,Z2254⟩,⟨Z3498,(R Z7769 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z436 u75 75),Z4924,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5590,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u127 Z2446 127),Z6793,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3789⟩,⟨⟨Z696,(R (R Z5107 u84 84) u93 93),Z696,Z696⟩,⟨Z1771,Z5838,Z1771,Z1771⟩,⟨(R u52 Z2680 52),(R Z6901 u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z887,(R Z5206 u90 90),Z887,Z887⟩,⟨(R u104 Z2072 104),(R (R Z6206 u75 75) u99 99),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3059 121),Z7298,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4383 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u87 87),Z5283,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨Z290,Z4596,Z290,Z290⟩,⟨(R (R Z1230 u84 84) u87 87),Z5452,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2285,Z6718,Z2285,Z2285⟩,Z3610⟩,⟨⟨(R u76 Z585 76),Z4992,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1649,Z5673,Z1649,Z1649⟩,⟨(R u121 Z2535 121),(R Z6822 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3859⟩,⟨⟨(R u71 Z745 71),(R Z5130 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1857 104),Z6006,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4412 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5338 u90 90) u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2186,Z6402,Z2186,Z2186⟩,⟨Z3373,(R Z7581 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),Z4674,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5521 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6741 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3675⟩,⟨⟨Z620,(R (R Z5059 u84 84) u93 93),Z620,Z620⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨(R u52 Z2617 52),Z6852,(R u52 Z2617 52),(R u52 Z2617 52)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u76 Z797 76),(R Z5158 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6078,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7095,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4474,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5360 u90 90),Z1118,Z1118⟩,⟨(R Z2238 u75 75),(R Z6494 u28 28),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3428,(R Z7693 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4724,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u76 Z1439 76),(R Z5557 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2408,(R Z6772 u99 99),Z2408,Z2408⟩,Z3737⟩,⟨⟨Z657,(R (R Z5085 u84 84) u90 90),Z657,Z657⟩,⟨Z1754,Z5793,Z1754,Z1754⟩,⟨(R u52 Z2668 52),Z6887,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4102⟩,⟨⟨(R u65 Z851 65),(R Z5185 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,Z6154,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4548,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5397 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2266 u12 12),(R Z6602 u99 99),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3505,(R Z7819 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z460,Z4935,Z460,Z460⟩,⟨Z1558,Z5595,Z1558,Z1558⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6799 u99 99),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3805⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R u52 Z2684 52),(R (R Z6910 u75 75) u99 99),(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5222 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2076 104),(R Z6230 u75 75),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3107,(R Z7322 u28 28),Z3107,Z3107⟩,(R Z4308 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25000 ok25000)
