import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 8043681236124437119030) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325111) (lf 1103512762401538096) (lf 12819325111) (lf 12819325111)) (node (lf 1827035) (lf 7674638250666331865110) (lf 1827035) (lf 1827035))) (node (node (lf 106507) (lf 12214951990) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 7822338331533634011208) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167501956) (lf 7231817306008113594376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245323) (lf 7453250305681208459296) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 5903651734897633214476) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8781587024572645507120) (lf 974931) (lf 974931))) (node (node (lf 87971199107208) (lf 7822320301741961707564) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015777091751) (lf 1103503964563554326) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933443) (lf 855768595756695572) (lf 5704933443) (lf 5704933443)) (lf 3162383))) (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 128655075131446) (lf 12013838499) (lf 12013838499)) (node (lf 106115288670369) (lf 1103492972534120516) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 954873081494143048) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8412697192288196706376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503777987) (lf 7674611221371986198536) (lf 15503777987) (lf 15503777987)) (node (lf 15906726061) (lf 7453277329477995986980) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 8634058094784834912280) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1103478674856214536) (lf 106114751783085) (lf 106114751783085)) (node (lf 936861435992506508) (lf 6493992581253686394892) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007221) (lf 7453376422963449479230) (lf 2007221) (lf 2007221))) (node (node (lf 120409073885339) (lf 136350985551916) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 1103475377931894816) (lf 136902151184567) (lf 136902151184567)) (node (lf 48384216547396) (lf 909820588183601172) (lf 48384216547396) (lf 48384216547396)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 1026904287253135384) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 9150503897146556252218) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 5534653800828964536328) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 747682206444732442) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385035) (lf 1053962168901124186) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 8043735291414593568844) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 7674737322161552801800) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143398363182) (lf 7674638259462424887334) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980732527781374738436) (lf 9150404801462079504412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 1103478675124649996) (lf 3691421747) (lf 3691421747)) (node (lf 14027448519) (lf 7674638245168773726220) (lf 14027448519) (lf 14027448519)) (lf 17248805055)) (node (node (lf 87971467575436) (lf 7822320306140008218676) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576050203) (lf 1103489671851704356) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899789974) (lf 999910174259494932) (lf 14899789974) (lf 14899789974)) (lf 3309863))) (node (node (node (lf 581639) (lf 11543085067) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 9150485886046581620800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342723) (lf 74772696432648) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040039) (lf 882806692369694746) (lf 2040039) (lf 2040039))) (node (node (lf 1695879) (lf 1117021359777448042) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 8855464092651374805076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99740291233317385855918090) (lf 855760899175251980) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 7453340383171314171946) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 136349911810076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557179412) (lf 16443179028) (lf 3557179412) (lf 3557179412)) (node (lf 12396576851988690042896) (lf 936825694213242892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3252619)) (node (node (lf 12819112095) (lf 9150566944242804670516) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 1103503965637296166) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 7453223278585886048278) (lf 122610245066955) (lf 122610245066955)) (lf 3277119)))) (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 7084274890716363292816) (lf 9150485880549023481910) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819292319) (lf 134703731900490) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 101165136805910) (lf 1826975) (lf 1826975))) (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 1515685) (lf 8486421118188385828936) (lf 1515685) (lf 1515685)) (node (lf 56630151028807) (lf 8781343808202534502408) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 909828290536620064) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 105563317338136) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 6493947545257412608012) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 909834889216999492) (lf 679987) (lf 679987))) (node (node (lf 101165808427144) (lf 8486403088396713525292) (lf 101165808427144) (lf 101165808427144)) (node (lf 100617327796375) (lf 1103473178505953306) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 84668301131796) (lf 1745107) (lf 1745107)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 9150611981338590085174) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231053472) (lf 1103512763743715396) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442819) (lf 7453205266386399789082) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 13422911560) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 9150566955237920948296) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453701) (lf 8781442887394336833544) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 7453340379872779288612) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 1103490769484300296) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695823) (lf 6494001588452941152268) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 891820484265033796) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 7527091336166825705524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288703129) (lf 1103489671583268896) (lf 106115288703129) (lf 106115288703129)) (node (lf 48384216432660) (lf 909823886718533652) (lf 48384216432660) (lf 48384216432660)) (lf 3293467))) (node (node (node (lf 2483200005) (lf 810733704162213916) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336097181763) (lf 6493884492663606050824) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007335) (lf 7231889373497756303386) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 15436144742) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 8191264170624869285896) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090831) (lf 101166210547750) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 7822320292945868685340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 1103490769752735756) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 891813890684928012) (lf 14966972619) (lf 14966972619)) (lf 17181687998)) (node (node (lf 2214846491) (lf 8486403092794760036404) (lf 2214846491) (lf 2214846491)) (node (lf 32438948806682) (lf 134701180977188) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865689) (lf 6125012669280108625942) (lf 66526426865689) (lf 66526426865689)) (lf 3244331))) (node (node (node (lf 1630343) (lf 1053936877918584843) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 8855392024062220468288) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 6124994647185017716744) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876169) (lf 7453340374375221149722) (lf 1876169) (lf 1876169))) (node (node (lf 7600842271574581133446) (lf 8486204919017992585240) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 9150666041026793046100) (lf 4228259887) (lf 4228259887)) (node (lf 129206509478091) (lf 936825693675880460) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129789599792) (lf 909828291610361904) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 48929945346069) (lf 9150666010240467468316) (lf 48929945346069) (lf 48929945346069)) (node (lf 134152768102578) (lf 134703730999316) (lf 134152768102578) (lf 134152768102578)) (node (lf 114912858317001) (lf 765694402843820052) (lf 114912858317001) (lf 114912858317001)) (lf 3178761)) (node (node (lf 14966579355) (lf 131953475846196) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 1103486373719425066) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244874) (lf 7453232285785140805654) (lf 122060489244874) (lf 122060489244874)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 864779649745617040) (lf 116560447045686) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362584112) (lf 134706147819630) (lf 4362584112) (lf 4362584112)) (node (lf 6778806339) (lf 882787996242837526) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155085) (lf 1116994971498381370) (lf 1155085) (lf 1155085)) (node (lf 1450121) (lf 8043735289215570313288) (lf 1450121) (lf 1450121)) (node (lf 12027736542807803314182) (lf 7453223270889304653832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071986469458690250) (lf 7674755349754201849888) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 8486403077401597247512) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605713) (lf 9150639029324633423974) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082885) (lf 7674539165976971395084) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 936857586492899398) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 116559775957036) (lf 50031738707987) (lf 50031738707987)) (node (lf 828762948696850582) (lf 1103490770692259866) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794259) (lf 101165807435796) (lf 1794259) (lf 1794259)) (lf 3227925))) (node (node (node (lf 1335443) (lf 702645114081869848) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9150449853951027707962) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 1103496271471706186) (lf 5033730115) (lf 5033730115)) (node (lf 6778798148) (lf 7453223280784909303834) (lf 6778798148) (lf 6778798148))) (node (node (lf 7527046280383705464964) (lf 1117004865827602439) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 936849886690279432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7674755351953225105444) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 8486276978811053899804) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 1103503963624030216) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 747674509863337996) (lf 7449747535) (lf 7449747535)) (lf 991320)) (node (node (lf 18143888236565) (lf 9150404814656219037748) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280857) (lf 134700912541728) (lf 136901614280857) (lf 136901614280857)) (node (lf 16376307908) (lf 111063023042580) (lf 16376307908) (lf 16376307908)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 9150620990736868098106) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 8781280757807751200776) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 8781415875692177211418) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (node (lf 26391299260428) (lf 9150639015030982262860) (lf 26391299260428) (lf 26391299260428)) (node (lf 936859236700815496) (lf 675616911396077580) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194287) (lf 8781532975879558823974) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256632915856606773254) (lf 8412670146501176623132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 1103503963892465676) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 1071957875780075532) (lf 16040845519) (lf 16040845519)) (lf 2105537)) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 1103478676869480486) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549304248486395928) (lf 7674539171474529533974) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3178801))) (node (node (node (lf 9740205138888510980100) (lf 954862086377865268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 125357211287616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 7453160220494521352200) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664420122824) (lf 909811793030365210) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 3288473613) (lf 94568200896536) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (node (lf 129206509461699) (lf 5682272791614206427148) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194289) (lf 7674728336952530599984) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143619751945) (lf 7379517379178834346028) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307680295) (lf 134706147213332) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 909809593067159572) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3293449)) (node (node (lf 1318945) (lf 9150639001836842729524) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 1103503965905731626) (lf 106115691405495) (lf 106115691405495)) (node (lf 999919527894007962) (lf 6494019608349008805910) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8412697182392592056374) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 1103496270666399806) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459491) (lf 909809594007109654) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000833945388945089052676) (lf 1053947875249963072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 8634031099575349706824) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512067) (lf 828753600028393480) (lf 13490512067) (lf 13490512067)) (node (lf 1071985919098699946) (lf 936836689329520672) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1103466580228128776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 828750301761896460) (lf 114912724033677) (lf 114912724033677)) (node (lf 134155586912434) (lf 114361558040656) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 102815008792731) (lf 119858310889516) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 1103503964831989786) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 909817289648668692) (lf 14698569875) (lf 14698569875)) (lf 3227927))) (node (node (node (lf 1089541) (lf 954846693215076376) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1103503968455868496) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 6494001596149522546714) (lf 15369543845) (lf 15369543845))) (node (node (lf 253969) (lf 14227767307) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 9150611991234194735176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897071) (lf 7453250308979743342630) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 8412526031313100505116) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 1103469879031496716) (lf 16174686353) (lf 16174686353)) (node (lf 6375989319) (lf 765688908372852748) (lf 6375989319) (lf 6375989319)) (lf 2007277)) (node (node (lf 17594132414484) (lf 7379562419573154644020) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622809) (lf 1103475378200330276) (lf 16711622809) (lf 16711622809)) (node (lf 14966907031) (lf 107758045659156) (lf 14966907031) (lf 14966907031)) (lf 3162407))) (node (node (node (lf 882795696314450053) (lf 810742500255236140) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 125906229436549) (lf 8043681241621995257920) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505150469) (lf 792708304429285384) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023753) (lf 7674638252865355120666) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433739) (lf 1053967664244621323) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 126458065109076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979639883) (lf 747674506507747340) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 7453277332776530870314) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671562903) (lf 125354795368476) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 134701180551188) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 8781541968785162420236) (lf 62127843434569) (lf 62127843434569)) (lf 3162371)) (node (node (lf 6375596055) (lf 9150539922645040398388) (lf 6375596055) (lf 6375596055)) (node (lf 102816283967642) (lf 1103490771497566246) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083914) (lf 720658409657204758) (lf 51683154083914) (lf 51683154083914)) (lf 3309873))) (node (node (node (lf 10268844169) (lf 12080021515) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 9150611986836148224064) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 6051225685288554807304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320979018) (lf 1071941381092212762) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 5435957257) (lf 8412526029114077249560) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (node (lf 8634004080183119200394) (lf 7305586270103599759372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952529) (lf 909823887658270768) (lf 17248952529) (lf 17248952529))) (node (node (lf 88520954929289) (lf 9150422824656682041388) (lf 88520954929289) (lf 88520954929289)) (node (lf 65424633159703) (lf 1103489670912180246) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080978823360086160) (lf 747682203089190932) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3244301)) (node (node (lf 10625612834976808763408) (lf 105565330604086) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691372719) (lf 1103490772168654896) (lf 106115691372719) (lf 106115691372719)) (node (lf 192420910940190) (lf 765694405930991638) (lf 192420910940190) (lf 192420910940190)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 106113677893785) (lf 109963377180726) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 134702926594110) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 792716003695263766) (lf 14967070879) (lf 14967070879))) (node (node (lf 221195) (lf 1116992771199516679) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 8043699260418551283784) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 7453178234893030866952) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 765699903489130528) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715085) (lf 9150404799263056248856) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921925) (lf 6051225687487578062860) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 1071953475720118320) (lf 974899) (lf 974899))) (node (node (lf 101165808427158) (lf 8043681230626878980140) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015777091735) (lf 1103512760656707606) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933395) (lf 882790193923571732) (lf 5704933395) (lf 5704933395)) (lf 3211535))) (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 131953610063926) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 1103496271069052996) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 6493974574551758274586) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479126669) (lf 13422362631) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 8486484168583169130568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15503843527) (lf 8781415865796572561416) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 792723700276658212) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 134702523547656) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062963875027697804) (lf 7453223273088327909388) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 7674755366246876266558) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 9150611975841031946284) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 1103478676466827296) (lf 12416639129) (lf 12416639129)) (node (lf 48384216547348) (lf 936842186350477332) (lf 48384216547348) (lf 48384216547348)) (lf 3195163))) (node (node (node (lf 1409392645) (lf 1035911486239457304) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 116560715481146) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 5682227753418909384712) (lf 15235375299) (lf 15235375299)) (node (lf 531485236082262086) (lf 8781397861293667696666) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 385031) (lf 1117012563684425818) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 116561923440716) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 891787498916200456) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 792724799788285990) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 134702523580428) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 792710506137124876) (lf 14966989007) (lf 14966989007)) (lf 16040845503)) (node (node (lf 10537353356) (lf 8043681235024925491252) (lf 10537353356) (lf 10537353356)) (node (lf 32439015923739) (lf 1103490771363348516) (lf 32439015923739) (lf 32439015923739)) (node (lf 122059885166742) (lf 1071967769371164692) (lf 122059885166742) (lf 122059885166742)) (lf 3326247))) (node (node (node (lf 1122439) (lf 11543863340) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 9150503900445091135552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 1071931485487005704) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892553) (lf 909828290133966874) (lf 1892553) (lf 1892553))) (node (node (lf 1433759) (lf 1117024658312331376) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 9150611997831264501844) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 882782497342128140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856716849) (lf 882798991359115306) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 8486529180390187106332) (lf 1253401) (lf 1253401)) (node (lf 3557064724) (lf 134702925594644) (lf 3557064724) (lf 3557064724)) (node (lf 101553901283135817486237712) (lf 8781587004781436207116) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260675)) (node (node (lf 14966595743) (lf 125356405981236) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 1103512761730449446) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 7674584207470803320854) (lf 122610245066907) (lf 122610245066907)) (lf 3309887)))) (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 725166411895472272) (lf 112162400469046) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7084410014100092207262) (lf 134704134553680) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 7453340372176197894166) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 1026922976333217803) (lf 1269899) (lf 1269899)) (node (lf 1351817) (lf 8633995070778330677320) (lf 1351817) (lf 1351817)) (node (lf 56630151012419) (lf 7453205256490795139080) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411962027) (lf 7453340377673756033056) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 9150449835259330035736) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9150621013826612281444) (lf 16040583343) (lf 16040583343)) (node (lf 43985633099844) (lf 828747003226963980) (lf 43985633099844) (lf 43985633099844)) (node (lf 64877763379250) (lf 936856486981271620) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1269787) (lf 8855337969871575646252) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 1103478676064174106) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 1071941381091704852) (lf 14698586323) (lf 14698586323)) (lf 3326223))) (node (node (node (lf 1204363) (lf 83571943604235) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 9150620988537844842550) (lf 12013887651) (lf 12013887651)) (node (lf 1153027619828400288) (lf 1103492972668338246) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772442787) (lf 720660608680460314) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 1026932871938015243) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964805) (lf 882806691161735176) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 7453367401470543560740) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 1103492968507588616) (lf 12953460909) (lf 12953460909)) (node (lf 5436465227) (lf 828753600296828940) (lf 5436465227) (lf 5436465227)) (node (lf 8121139288) (lf 936856480538820676) (lf 8121139288) (lf 8121139288))) (node (node (lf 8043618171440365453450) (lf 7822239241346715402292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184565) (lf 1103490771094913056) (lf 136902151184565) (lf 136902151184565)) (node (lf 134154714497220) (lf 936845484885409812) (lf 134154714497220) (lf 134154714497220)) (lf 3178785))) (node (node (node (lf 4630683653) (lf 864776899690758172) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 126456320278586) (lf 12148121765) (lf 12148121765)) (node (lf 46734412128323) (lf 7453115184498247565320) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911047) (lf 7453250302382673575962) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590002182) (lf 15435874315) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309604) (lf 136353133035596) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912455598217) (lf 8781559980984648679432) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090799) (lf 7453340380972290916390) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256524826167014998022) (lf 109961632350236) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550840499) (lf 1103492968776024076) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 909828289194442764) (lf 16040714443) (lf 16040714443)) (lf 15973728446)) (node (node (lf 2214846487) (lf 8855337974269622157364) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 1103503965503078436) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426767385) (lf 6272586621870053474326) (lf 66526426767385) (lf 66526426767385)) (lf 3260715))) (node (node (node (lf 1122313) (lf 1080958476085461003) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 9150539929242110165056) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 6272568599774962565128) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040049) (lf 8781532969282489057306) (lf 2040049) (lf 2040049))) (node (node (lf 1187857) (lf 9150287705672744402968) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (node (lf 120410282221763) (lf 76971719688204) (lf 120410282221763) (lf 120410282221763)) (node (lf 7583957040) (lf 101166881636400) (lf 7583957040) (lf 7583957040))) (node (node (lf 18143619768329) (lf 7379508371979579588652) (lf 18143619768329) (lf 18143619768329)) (node (lf 134152566751396) (lf 134704133701652) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178595533) (lf 792716001010696212) (lf 132505178595533) (lf 132505178595533)) (lf 3211529)) (node (node (lf 12819095703) (lf 136351522422836) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935505438) (lf 1103489672254357546) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489244826) (lf 7674593214670058078230) (lf 122060489244826) (lf 122060489244826)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 864779649611399312) (lf 8486457137089800208438) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 4362584096) (lf 1103489673596534846) (lf 4362584096) (lf 4362584096)) (node (lf 7181492323) (lf 7453376400973216923670) (lf 7181492323) (lf 7181492323))) (node (node (lf 42333143965709) (lf 918839882200645643) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515657) (lf 116561655005256) (lf 1515657) (lf 1515657)) (node (lf 12027736546106405347334) (lf 7674584199774221926408) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071986469458690218) (lf 909815091565248544) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 112160387203096) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 1103458883646619656) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 693631314334793740) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 108863999901766) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 8412670155297269645356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855785096552431766) (lf 1103492969715548186) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1728707) (lf 855771894291628052) (lf 1728707) (lf 1728707)) (lf 3277077))) (node (node (node (lf 1597587) (lf 774702708119928856) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 7527172404258653405242) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 134703731114058) (lf 5033746499) (lf 5033746499)) (node (lf 6778798116) (lf 738675007189975066) (lf 6778798116) (lf 6778798116))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964745) (lf 101164197281800) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 909817290588504100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801122323) (lf 9150359765465805717532) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 1103512759717183496) (lf 132503030833297) (lf 132503030833297)) (node (lf 5302214727) (lf 6494019602851450667020) (lf 5302214727) (lf 5302214727)) (lf 140754200461496)) (node (node (lf 18143888236557) (lf 7379535397975390371892) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 1103503965234642976) (lf 12953526425) (lf 12953526425)) (node (lf 14967005383) (lf 12348751892) (lf 14967005383) (lf 14967005383)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 1053928084040663068) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 9150666026733141884986) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 675614712372822024) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 828759098794573850) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 9150666036628746534988) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 693631310173995020) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 909818390100131878) (lf 16040943847) (lf 16040943847))) (node (node (lf 100615582834835) (lf 8486457122796149047324) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 1103512759985618956) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 7453340366678639755276) (lf 1712209) (lf 1712209)) (lf 17249018097)) (node (node (lf 4228112411) (lf 8412670159695316156468) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454634) (lf 134702523793446) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 8781343815899115896854) (lf 1794139) (lf 1794139)) (lf 3211569))) (node (node (node (lf 9740205143286557491204) (lf 981883683873701940) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 126456722931776) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 7674521149379438624776) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 8191264180520473935898) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 9150359763266782461976) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (node (lf 129207314800843) (lf 6124994649384040972300) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419363537) (lf 882802289893998640) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48930482233365) (lf 100067101294636) (lf 48930482233365) (lf 48930482233365)) (node (lf 30239992635415) (lf 1103469879702585366) (lf 30239992635415) (lf 30239992635415)) (node (lf 941365585509941392) (lf 936831191234035732) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326217)) (node (node (lf 35736342732825) (lf 9150666023434607001652) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405487) (lf 1103512761998884906) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 7231889371298733047830) (lf 1826911) (lf 1826911)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 9150566945342316298294) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 134702925807678) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 8191264178321450680342) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 1116998270033264704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 8855392028460266979400) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893181639) (lf 7453232278088559411208) (lf 13893181639) (lf 13893181639)) (node (lf 16175177963) (lf 7453232293481722200100) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812111379) (lf 8634031073187070640152) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1103469878763061256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323533) (lf 7010483400919983849484) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 999913478834339920) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 125355869110316) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974297) (lf 1103512760925143066) (lf 101717107974297) (lf 101717107974297)) (node (lf 1744981) (lf 1071946878649925652) (lf 1744981) (lf 1744981)) (lf 3277079))) (node (node (node (lf 872488965) (lf 981868290979348504) (lf 872488965) (lf 872488965)) (node (lf 55528357404677) (lf 8412616119798322495546) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161584323) (lf 1103512764549021776) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7231871359099246788634) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 14228217940) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 8634112164368642523208) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 7453367386077380771848) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 8781415882289246978086) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801187861) (lf 8486313007608072929308) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 1103472078054785036) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731143) (lf 8781415867995595816972) (lf 7449731143) (lf 7449731143)) (lf 17181868268)) (node (node (lf 17594132365324) (lf 105565196386356) (lf 17594132365324) (lf 17594132365324)) (node (lf 9150449853405433594008) (lf 1103478676735262756) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14899888326) (lf 909835981346619412) (lf 14899888326) (lf 14899888326)) (lf 3211559))) (node (node (node (lf 73735) (lf 819749699509993516) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 109964048269376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 101164196724744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 792718202718519322) (lf 1892581) (lf 1892581))) (node (node (lf 1695883) (lf 1080989262411497483) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 128657088397396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 58829979607107) (lf 765688905285664780) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 7674638261661448142890) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 126454307012636) (lf 12282175639) (lf 12282175639)) (node (lf 6863008549520194945170) (lf 134701314785300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418185) (lf 7674755338759085572108) (lf 62127843418185) (lf 62127843418185)) (lf 3187075)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 1103492970520854566) (lf 1564735) (lf 1564735)) (node (lf 51683154083866) (lf 6125057705276382412822) (lf 51683154083866) (lf 51683154083866)) (lf 3162431))) (node (node (node (lf 13490135177) (lf 12080734260) (lf 13490135177) (lf 13490135177)) (node (lf 1450151) (lf 9150620994035402981440) (lf 1450151) (lf 1450151)) (node (lf 8412634141899923931268) (lf 6125012661583527231496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320978986) (lf 7453223284083444187168) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 3288604689) (lf 8486313005409049673752) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 128658162139236) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478226456714) (lf 7453160222693544607756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16174948529) (lf 8191264192615101841456) (lf 16174948529) (lf 16174948529))) (node (node (lf 101715631349911) (lf 7379562415175108132908) (lf 101715631349911) (lf 101715631349911)) (node (lf 531458844581576742) (lf 1103492969447112726) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1080978823225868432) (lf 765696601867108372) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3260685)) (node (node (lf 88521357631641) (lf 9150449851752004452406) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575607) (lf 1103492971191943216) (lf 12953575607) (lf 12953575607)) (node (lf 192420910841886) (lf 7231916392896497319958) (lf 192420910841886) (lf 192420910841886)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 8486403093894271664182) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 134703329247300) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 8781442895090918227990) (lf 14967070927) (lf 14967070927))) (node (node (lf 352267) (lf 1116992772475125814) (lf 352267) (lf 352267)) (node (lf 1450149) (lf 112163608428616) (lf 1450149) (lf 1450149)) (node (lf 43435608825923) (lf 7674539163777948139528) (lf 43435608825923) (lf 43435608825923)) (node (lf 130307900334283) (lf 7453277327278972731424) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921869) (lf 6125012663782550487052) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 909831590682116158) (lf 811091) (lf 811091))) (node (node (lf 101165338640520) (lf 109962706092076) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107859607) (lf 1103469879971020826) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 909811792090447892) (lf 6107586627) (lf 6107586627)) (lf 3244303))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231119024) (lf 134703328460868) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 828750302701420570) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 13422878792) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 8634058121173113978952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 7453277314084833198088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 909828290805055524) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 1103486371437723656) (lf 12953460911) (lf 12953460911)) (node (lf 1062962225558880396) (lf 738667310608580620) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 909831584239665214) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 9150666019036560490540) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 134702523744288) (lf 16711622839) (lf 16711622839)) (node (lf 396363501956268052) (lf 93464394285076) (lf 396363501956268052) (lf 396363501956268052)) (lf 3244315))) (node (node (node (lf 2483134469) (lf 1053925885017407512) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 9150539925943575281722) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 6124949611188743929864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 6494019610548032061466) (lf 16040911075) (lf 16040911075))) (node (node (lf 385055) (lf 15301640199) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 7674755336560062316552) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090855) (lf 8781442903887011250214) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238650343447) (lf 7379562406379015110684) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 1103486371706159116) (lf 3557187603) (lf 3557187603)) (node (lf 16040730831) (lf 8781442889593360089100) (lf 16040730831) (lf 16040730831)) (lf 17181819102)) (node (node (lf 10738704524) (lf 109963242962996) (lf 10738704524) (lf 10738704524)) (node (lf 34088820293674) (lf 1103492970386636836) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526426865737) (lf 1071971067906097172) (lf 66526426865737) (lf 66526426865737)) (lf 3162411))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 116561118134336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 5682272789415183171592) (lf 125907571876035) (lf 125907571876035)) (node (lf 1974501) (lf 936849887898239002) (lf 1974501) (lf 1974501))) (node (node (lf 1695903) (lf 7822122132363240767512) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 9150621005030519259220) (lf 3288719403) (lf 3288719403)) (node (lf 113813212455107) (lf 891789696731086860) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584202832) (lf 909820589123387434) (lf 7584202832) (lf 7584202832))) (node (node (lf 18143619768341) (lf 9150611967044938924060) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 134703328296980) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226540220432) (lf 738672804676943892) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293443)) (node (node (lf 10671579287) (lf 126455917625396) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 1103478677137915946) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 6494001593950499291158) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 864779649745649816) (lf 8412634131997808754742) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 16443179096) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7453367393773962166294) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 1053944576715079738) (lf 1400971) (lf 1400971)) (node (lf 12416589961) (lf 8855355999663247949896) (lf 12416589961) (lf 12416589961)) (node (lf 12027628456416746422278) (lf 7674566185375712411656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411765419) (lf 7453376406470775062560) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 7822320290746845429784) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 9150639028225121796196) (lf 1450033) (lf 1450033)) (node (lf 43985633099788) (lf 7010456379322219577356) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007267) (lf 107764488273988) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 9150485875051465343020) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552530086) (lf 134702523695130) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295916739) (lf 738678302235164692) (lf 14295916739) (lf 14295916739)) (lf 3178773))) (node (node (node (lf 1335435) (lf 109960223064075) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 9150639002936354357302) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 1103496271203270726) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 6272631660065350516762) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 1053954470104891403) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 126457259802696) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 891813890416492552) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 882795692824231972) (lf 15906480301) (lf 15906480301))) (node (node (lf 945853788618670227) (lf 9150638986443679940632) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879686289) (lf 1103496267042521096) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 7453232280287582666764) (lf 5436465223) (lf 5436465223)) (node (lf 991350) (lf 936857580050448454) (lf 991350) (lf 991350))) (node (node (lf 8043618172539877081226) (lf 8043600170231632674868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1103492970118201376) (lf 12416622745) (lf 12416622745)) (node (lf 16376307922) (lf 96762929217556) (lf 16376307922) (lf 16376307922)) (lf 3211553))) (node (node (node (lf 4630814725) (lf 954848892238331932) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 136351925076026) (lf 11611185285) (lf 11611185285)) (node (lf 55530505150531) (lf 7674476113383164837896) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 7674611231267590848538) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 15704342539) (lf 1187979) (lf 1187979)) (node (lf 26391299309580) (lf 9150611993433217990732) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490495625) (lf 936823495189987336) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 7453367402570055188518) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256632912558071889926) (lf 9150485866255372320796) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170915) (lf 1103496267310956556) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 936849886958714892) (lf 14966972615) (lf 14966972615)) (lf 2105593)) (node (node (lf 4228128799) (lf 9150485879449511854132) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 1103512761596231716) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549287205720621080) (lf 6493947550754970746902) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3309867))) (node (node (node (lf 9739988966106397196292) (lf 1116987274916986924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 119859653066816) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 6493929528659879837704) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974473) (lf 7453376403172240179226) (lf 1974473) (lf 1974473))) (node (node (lf 1140957193) (lf 7379472332187444281368) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (node (lf 129206375243971) (lf 999876089398591500) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194349) (lf 7453340386469849055280) (lf 16175194349) (lf 16175194349))) (node (node (lf 48930482233367) (lf 98967589650476) (lf 48930482233367) (lf 48930482233367)) (node (lf 134152768102564) (lf 16442392596) (lf 134152768102564) (lf 134152768102564)) (node (lf 114912724066449) (lf 101165136265236) (lf 114912724066449) (lf 114912724066449)) (lf 3227913)) (node (node (lf 14966579351) (lf 9150611980239078457396) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 1103496269324222506) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489179290) (lf 747680007421476886) (lf 122060489179290) (lf 122060489179290)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 9150539923744552026166) (lf 1335331) (lf 1335331)) (node (lf 35738289045536) (lf 1103490773108179006) (lf 35738289045536) (lf 35738289045536)) (node (lf 6913024067) (lf 891795195497594902) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217805837) (lf 12886040640) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 8412670170690432434248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 8781388844198808289288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071986469458493610) (lf 8191264183819008819232) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252833928) (lf 116558433779736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 134699301371912) (lf 62125695672337) (lf 62125695672337)) (node (lf 112713566560397) (lf 8781343810401557757964) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 936859785516154954) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 8486457131592242069548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 1103496268250480666) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728659) (lf 909815090625380372) (lf 1728659) (lf 1728659)) (lf 3162391))) (node (node (node (lf 1597603) (lf 810731505138958360) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 7822320309438543102010) (lf 55528894275619) (lf 55528894275619)) (node (lf 3615931174303144902723) (lf 1103503968053215306) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 55531914428452) (lf 8781388854094412939290) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 7527046286980775231620) (lf 14227767303) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167022243) (lf 8634103157169387765832) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852101) (lf 1071957875511640072) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 8191264186018032074788) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29139004497941) (lf 7379508363183486566428) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 134699569807372) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (lf 2105589)) (node (node (lf 15944730714125) (lf 102266661453876) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1103512761327796256) (lf 16711688377) (lf 16711688377)) (node (lf 14967005335) (lf 909831583300042772) (lf 14967005335) (lf 14967005335)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 1116978477548142599) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 7527172407557188288576) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 693629111150739464) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7231916395095520575514) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829174317131) (lf 720652908340871180) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411994831) (lf 936839987864404006) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10268893331) (lf 9150539909450900865052) (lf 10268893331) (lf 10268893331)) (node (lf 12282388627) (lf 134700240912404) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 7453367388276404027404) (lf 44535523156041) (lf 44535523156041)) (lf 17249018049)) (node (node (lf 6375596059) (lf 8486457135990288580660) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454618) (lf 1103486373450989606) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 6272613643467817746454) (lf 52232909840411) (lf 52232909840411)) (lf 3244337))) (node (node (node (lf 9740205143287027277830) (lf 981883684142137396) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508069) (lf 128655746220096) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 675614716802023432) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076801067) (lf 8781559990880253329434) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731785) (lf 7379508360984463310872) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9150612001129799385178) (lf 7449468967) (lf 7449468967)) (node (lf 129207314768067) (lf 6272568601973985820684) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507191877809) (lf 7453376415266868084784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 9150404810258172526636) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 1103472078725873686) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855378520966094717072) (lf 82469277843476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3178765)) (node (node (lf 87045020344130017658339344) (lf 102266795671606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405471) (lf 134702523875376) (lf 106115691405471) (lf 106115691405471)) (node (lf 192420910940238) (lf 7453250300183650320406) (lf 192420910940238) (lf 192420910940238)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 125356540198966) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 1103512763341062206) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 936831191771381782) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017453136398098442) (lf 954873077803057159) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831861283) (lf 9150539933640156676168) (lf 58827831861283) (lf 58827831861283)) (node (lf 15503794375) (lf 6494019600652427411464) (lf 15503794375) (lf 15503794375)) (node (lf 15906726117) (lf 7453250307880231714852) (lf 15906726117) (lf 15906726117))) (node (node (lf 3422724115) (lf 9150539907251877609496) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333678096) (lf 1103472077786349576) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886822541) (lf 7453205258689818394636) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 130854232637528) (lf 2007269) (lf 2007269))) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 1103472079396962336) (lf 12953526455) (lf 12953526455)) (node (lf 48933972369429) (lf 909818389160312852) (lf 48933972369429) (lf 48933972369429)) (lf 3293463))) (node (node (node (lf 1409359877) (lf 10201653272) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8486403096093294919738) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 134706147213400) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7453232287984164061210) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 14630871130) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 9150620998433449492552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 7674728314962298044424) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 7231916401692590342182) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801122309) (lf 9150395794262824747036) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 1103473177566429196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449862223) (lf 7231916387398939181068) (lf 7449862223) (lf 7449862223)) (lf 17248936159)) (node (node (lf 88521223397517) (lf 9150449850652492824628) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 134702523777060) (lf 1531963) (lf 1531963)) (node (lf 14899888278) (lf 936859778536783892) (lf 14899888278) (lf 14899888278)) (lf 3227943))) (node (node (node (lf 188423) (lf 918828887084204043) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 8412616123096857378880) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 909801896485748744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974503) (lf 8781442897289941483546) (lf 1974503) (lf 1974503))) (node (node (lf 1302663) (lf 1117018061242564708) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 131955623329876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99739700883462732043010058) (lf 792710503452540940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 792726998811541546) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 128653330300956) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 134701583253524) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 909804096448970764) (lf 62127843418129) (lf 62127843418129)) (lf 3195139)) (node (node (lf 10805829787) (lf 8486484157588052852788) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 1103496269055787046) (lf 35738356244535) (lf 35738356244535)) (node (lf 51683154018330) (lf 6272631657866327261206) (lf 51683154018330) (lf 51683154018330)) (lf 3211583))) (node (node (node (lf 7379382255801213173892) (lf 1116991672963498036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515687) (lf 9150639008433912496192) (lf 1515687) (lf 1515687)) (node (lf 8412670170696942895236) (lf 6272586614173472079880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320782378) (lf 7453232291282698944544) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 5436088337) (lf 9150395792063801491480) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (node (lf 8634058123378647646346) (lf 7674521151578461880332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445818464107209818288) (lf 8781560002974881234992) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715094462601) (lf 9150449846254446313516) (lf 101715094462601) (lf 101715094462601)) (node (lf 531458844581576726) (lf 1103496267982045206) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1728595) (lf 792718200033984532) (lf 1728595) (lf 1728595)) (lf 3293453)) (node (node (lf 106113677910173) (lf 7527172402059630149686) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 1103496269726875696) (lf 12953575599) (lf 12953575599)) (node (lf 1576312102422429726) (lf 7305703369191469744150) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 106113677861009) (lf 8633977046484216512566) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819292335) (lf 134703463465030) (lf 12819292335) (lf 12819292335)) (node (lf 1827023) (lf 909828289865531414) (lf 1827023) (lf 1827023))) (node (node (lf 614411) (lf 918836583665713163) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 8412634141893413404744) (lf 12416491657) (lf 12416491657)) (node (lf 56629748359235) (lf 693629115311538184) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307900137643) (lf 8781442900588476366880) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 9150422813661565763608) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 891820490707484740) (lf 811059) (lf 811059))) (node (node (lf 828750302635278472) (lf 8412616112101741101100) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642841239) (lf 1103472078994309146) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586579) (lf 936833390257324052) (lf 6107586579) (lf 6107586579)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8855464076158700388406) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231119008) (lf 1103503967650562116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007331) (lf 7010483408616565243930) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 13422362635) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 8855419050058031251528) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 7674638242969750470664) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 101166076330020) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 128653061865496) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 1103489669972656136) (lf 16174686383) (lf 16174686383)) (node (lf 1062963875027648652) (lf 6272640659568023879692) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798647) (lf 7674737355146901635140) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 7379517383576880857140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1103486373048336416) (lf 12953526453) (lf 12953526453)) (node (lf 46734747664404) (lf 1071950177184858132) (lf 46734747664404) (lf 46734747664404)) (lf 3277083))) (node (node (node (lf 4630618117) (lf 1116976279800709144) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 828755800259641370) (lf 15504007367) (lf 15504007367))) (node (node (lf 647199) (lf 15301640203) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 909801897425715208) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 909828290939273254) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650327059) (lf 9150449837458353291292) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959873587) (lf 1103489670241091596) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 882806691430170636) (lf 13893198023) (lf 13893198023)) (lf 17181819070)) (node (node (lf 1302559) (lf 8412616116499787612212) (lf 1302559) (lf 1302559)) (node (lf 34088820293658) (lf 1103496268921569316) (lf 34088820293658) (lf 34088820293658)) (node (lf 48933972287513) (lf 6051225692985136201750) (lf 48933972287513) (lf 48933972287513)) (lf 3195179))) (node (node (node (lf 1368199) (lf 1035922481624170540) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8634031095177303195712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 6051207670890045292552) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 101165405241370) (lf 2040037) (lf 2040037))) (node (node (lf 1695919) (lf 8412417942723020161048) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 9150639019429028773972) (lf 3288719399) (lf 3288719399)) (node (lf 120410416455883) (lf 909804095509004300) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584202800) (lf 936842186887659562) (lf 7584202800) (lf 7584202800))) (node (node (lf 13745439023113) (lf 9150620974244193681436) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 134703462531092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12396716465226540187664) (lf 747680004065902612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3318163)) (node (node (lf 12819095707) (lf 128654940913716) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 134702523826218) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 7231871356900223533078) (lf 120410684874907) (lf 120410684874907)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 9150503894947532996662) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 134705074077790) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 7674728322658879438870) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 1116994970222804999) (lf 1663115) (lf 1663115)) (node (lf 1515697) (lf 9150503904843137646664) (lf 1515697) (lf 1515697)) (node (lf 98531217785703672605851654) (lf 720650713075810312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 891800693055733792) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 109961363914776) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 9150666049822886068324) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336164282380) (lf 7453178237092054122508) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007251) (lf 909835988728627270) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 9150503889449974857772) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552530070) (lf 1103489671180615706) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14295916691) (lf 765699900402040852) (lf 14295916691) (lf 14295916691)) (lf 3195157))) (node (node (node (lf 1597579) (lf 136348770959367) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 9150666024534118629430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 134703462678598) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 6493992588950267789338) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 1080976068271767563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 128656283091016) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 909828288926007304) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855504637150434525356) (lf 7453376408669798318116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944596496403) (lf 7822194192156302082076) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174686381) (lf 134699301928968) (lf 16174686381) (lf 16174686381)) (node (lf 6376005711) (lf 7674593209172499939340) (lf 6376005711) (lf 6376005711)) (node (lf 8121139288) (lf 8781587038866296668234) (lf 8121139288) (lf 8121139288))) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1103496268653133856) (lf 16711622837) (lf 16711622837)) (node (lf 134154714497220) (lf 1071953475719790612) (lf 134154714497220) (lf 134154714497220)) (lf 3244321))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 9150611983537613340730) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021443) (lf 8190984947447971807240) (lf 55531042021443) (lf 55531042021443)) (node (lf 15503777959) (lf 765696604954247194) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187975) (lf 15704612970) (lf 1187975) (lf 1187975)) (node (lf 24741830492172) (lf 9150621000632472748108) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027399305) (lf 8781587002582412951560) (lf 14027399305) (lf 14027399305)) (node (lf 16175194319) (lf 882796792335859750) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256632915856673923078) (lf 116558702215196) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12148170899) (lf 134699570364428) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 101164465717260) (lf 16040714439) (lf 16040714439)) (lf 2105585)) (node (node (lf 6375612447) (lf 9150503893848021368884) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 1103475378334548006) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 7453178242589612261398) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326251))) (node (node (node (lf 79791760533807327459983364) (lf 819754097556504628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 9150566950839874437184) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 828744803935240200) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 7674755346455666966554) (lf 2040009) (lf 2040009))) (node (node (lf 2214731789) (lf 7822194189957278826520) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (node (lf 129207314784459) (lf 1071933684510261260) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194321) (lf 7453367408067613327408) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945346057) (lf 9150395803058917769260) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 134705073340436) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 882787994900283412) (lf 132505178579089) (lf 132505178579089)) (lf 3260681)) (node (node (lf 14966841503) (lf 9150620987438333214772) (lf 14966841503) (lf 14966841503)) (node (lf 11732412989545260630046) (lf 134701583630378) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 8781397859094644441110) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 1103492972131467326) (lf 4362469408) (lf 4362469408)) (node (lf 7181459523) (lf 7674755344256643710998) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 1026926274868150283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8486457146985404858440) (lf 1400875) (lf 1400875)) (node (lf 113812943986883) (lf 6494001586253917896712) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062978719843958954) (lf 8781559994178788212768) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 8412670144302153367576) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 1103464381204840456) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871693) (lf 6272613637970259607564) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 111063023157322) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 9150539918246993887276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719541) (lf 134700509888538) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569923) (lf 87966836064276) (lf 14698569923) (lf 14698569923)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 837753102903230488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 8043681238323460374586) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 134704133767248) (lf 13356277955) (lf 13356277955)) (node (lf 6778552356) (lf 6272640667264605274138) (lf 6778552356) (lf 6778552356))) (node (node (lf 139275) (lf 14228185172) (lf 139275) (lf 139275)) (node (lf 6862972516324592599178) (lf 8855464086054305038408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 7453340364479616499720) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 936838888352776228) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46731190542357) (lf 7822230220953321111580) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 1103466580496564236) (lf 16174817457) (lf 16174817457)) (node (lf 7449731147) (lf 7674611223571009454092) (lf 7449731147) (lf 7449731147)) (lf 2105581)) (node (node (lf 18143888187405) (lf 9150422829054728552500) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184537) (lf 1103473179177041956) (lf 136902151184537) (lf 136902151184537)) (node (lf 14161600663) (lf 909834881834975252) (lf 14161600663) (lf 14161600663)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 7822320312737077985344) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 765686706262409224) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7453277323980437848090) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 125358553464916) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829979623499) (lf 738667307118788620) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 1071947978161979430) (lf 16040943823) (lf 16040943823))) (node (node (lf 100615985504407) (lf 119857237147676) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 134700912082964) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 7453376395475658784780) (lf 62127843434573) (lf 62127843434573)) (lf 17248952513)) (node (node (lf 4228112407) (lf 8855392017465150701620) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 1103489671985922086) (lf 104466155389082) (lf 104466155389082)) (node (lf 50033349713947) (lf 7453205264187376533526) (lf 50033349713947) (lf 50033349713947)) (lf 3260721))) (node (node (node (lf 10268778629) (lf 12080701492) (lf 10268778629) (lf 10268778629)) (node (lf 1368229) (lf 136352327729216) (lf 1368229) (lf 1368229)) (node (lf 8412670172896167502018) (lf 8781325793804024987656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 8781587012478017601562) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (node (lf 8043708269824413548682) (lf 6493929530858903093260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177937) (lf 7674755358550294872112) (lf 16175177937) (lf 16175177937))) (node (node (lf 48930482233353) (lf 7379535393577343860780) (lf 48930482233353) (lf 48930482233353)) (node (lf 65425170161703) (lf 134702523662358) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080978823360118928) (lf 738675003700232212) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195149)) (node (node (lf 10625473221738958618640) (lf 9150422830154240180278) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953575611) (lf 1103489672657010736) (lf 12953575611) (lf 12953575611)) (node (lf 1576312102422429726) (lf 7674611229068567592982) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744801) (lf 1103490773510832196) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789635) (lf 6051252716781923729434) (lf 15369789635) (lf 15369789635))) (node (node (lf 86321394720901) (lf 954873077803057163) (lf 86321394720901) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 119860189937736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165251) (lf 7453250292487068925960) (lf 13893165251) (lf 13893165251)) (node (lf 15906726093) (lf 765702102512386084) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570207763) (lf 119856968712216) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697860) (lf 720652912099065868) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007253) (lf 7453367415764194721854) (lf 2007253) (lf 2007253))) (node (node (lf 120407060603027) (lf 128654404042796) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719513) (lf 1103473178908606496) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972254741) (lf 792726996127137812) (lf 48933972254741) (lf 48933972254741)) (lf 3326231))) (node (node (node (lf 2483101701) (lf 10201686040) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9150485882748046737466) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 630578715964833800) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 7674593216869081333786) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253963) (lf 1026940571136852058) (lf 253963) (lf 253963)) (node (lf 8633913991695749628042) (lf 9150639012831959007304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512069) (lf 882780299661443080) (lf 13490512069) (lf 13490512069)) (node (lf 13503521126143666798638) (lf 7453277330577507614758) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 83417800140907063963435012) (lf 7822239228152575868956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 1103475376589717516) (lf 1466419) (lf 1466419)) (node (lf 14027448523) (lf 7453277316283856453644) (lf 14027448523) (lf 14027448523)) (lf 17248936127)) (node (node (lf 10738704538) (lf 7527172400960118521908) (lf 10738704538) (lf 10738704538)) (node (lf 34638576115739) (lf 1103486373316771876) (lf 34638576115739) (lf 34638576115739)) (node (lf 14094483606) (lf 111056580591636) (lf 14094483606) (lf 14094483606)) (lf 3260711))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 8486403099391829803072) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 936823494652624904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711999689) (lf 855785094605422618) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433735) (lf 1080992560946429963) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 136353669906516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 101164465160204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 909828291207708714) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282224791) (lf 131951865233436) (lf 12282224791) (lf 12282224791)) (node (lf 3557179428) (lf 134701985955860) (lf 3557179428) (lf 3557179428)) (node (lf 62127843385361) (lf 8781559983183671934988) (lf 62127843385361) (lf 62127843385361)) (lf 3227907)) (node (node (lf 10805829783) (lf 8634058110177997701172) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244527) (lf 134701315194918) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033282596890) (lf 6493992586751244533782) (lf 50033282596890) (lf 50033282596890)) (lf 3244351))) (node (node (node (lf 1138699) (lf 12214919222) (lf 1138699) (lf 1138699)) (node (lf 1368201) (lf 9150666030031676768320) (lf 1368201) (lf 1368201)) (node (lf 8412670172895966150788) (lf 6493947543058389352456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830449360938) (lf 6494019613846566944800) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5436219409) (lf 7379517368183718068248) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 8634058124478159274122) (lf 8781325796003048243212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 936845485422542896) (lf 974947) (lf 974947))) (node (node (lf 101715631349897) (lf 7527172396562072010796) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957911) (lf 134700241453078) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107603027) (lf 101165404733460) (lf 6107603027) (lf 6107603027)) (lf 3326221)) (node (node (lf 106113677910169) (lf 7822320307239519846454) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 134701986283568) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 7453277321781414592534) (lf 14967070927) (lf 14967070927)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p30762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c041805f05e60dd46ff8c711bea33ec07b83c1043600ec16282a50f921f1c3e68825105220543b687830fa61df4036807101960c6c18c8097013607cc25385290dc215642808dd71c2e04442ba47e3902a1f8a854cec7214f0dd470348018fca2002852c7752147209c3d050a1810203c41648045012d427e04581e92115427603381df070a058284dc1df01d142660ac85bea12f12742df501ba0360a927a4c08d1e91132e02884caa12b3fd4849c05f04c53fc60318ff0a12303fc29780ca8f0f1e1c065508f80be0dd47ef508d82261504074508b822642262a180e89ff73fec04d5087842e09823c9c81f0f2542163718562a1070214806508182ce01b283fc7ed0ed11fbe7e587eea0fb06bc10447af8f5e07e282bc43320ad3f7e7ef80caa0f70bb47d450798fde1fee41487fa8fe3023417c80e889f7023c27d478180b6032c3c088270ed201c40038fac86670ccc074478581961e043c28827104a1da43f8806f00121232839c0cb0f021e1441388250ed21fc4839848c89ff023c27f507780ce0bec0745075896e1582809d01303f141be0e9808320dd41ce0048070a0e30dd47dc506f824241b61ba900ca0d70a940098192a0d300ec04d506786ee1c2a31fc63f0e15419680887c8a0c314ac02d843320c1418e02d90618962123a82fc56f01d11e2e3c580caa0bb1f24412879920b1416e0658781104e1da4038505980b605ac0a550578cee138a82ad0111009414e3c080ca9f5b3eb413147c18f8220543ce8150a09b016c8264fbb9f761f22828d0110fa91e563b488270f2a052a827c0f500eb016c03a504d807e01b2825c16b01ea0b9c7dc4fed881e0c727dcc05b1fda20543e082610026001c7dc4fed80b61dc43ce8fec9fbf3f7c13247e1903e1f827e1c01901963f0c3ae5049902a1f32822c1d301064112823c8250fd51fde3f287f6a08b0fa40c987e3102a1ea27fdcffb0195410e3c180caa0830f047e2c0cb1f8a064a81fd01303e940f602d80ed012e01bc81dd0110ef140e60908148853f021414f47af9fc21eba81bc81f0f951dfe40487e50efd40d61509033812e40c63e688150ef940be044810505aa40127d1c0cb1f4601ba816c57f0b92168a3c4c789019540ae1a18360a0530a241704f718f8a3dc418c5001843640047d4427384e60e32813c78f10521daa812c54501d1408e0808962a04301940f5838302c1407e0bf841b0212082280ec34306bd406e0658fc30f8d406641387c4a02f07bc0745015904a1ef2809c7af202320943b6500980be4022807c16b03e9403602e80cb0f0a1d863b0879902a1402e3e38fe70635402601e806c8eef20a43bb4fa59f4a0c6a803c7810f8a032c0c782a4a00b014c0565003810a017c10d8ff320030a843dd8fff90521f1a7efcfdf0f793ff602f8ff29ff71e0441387749fb703c4164831a92c7022402780ac926324c449d823912c51d9e02781c28eb71ee43e0875b0ece1da43fa8fda9ff31e140654fdb9fb601c27fbc8250fe13fd63e088150fe93fce10d82629fe3133c03e4fef886612527f6c06d000a05227f5c09706323fa63bb8fe790521f4a7f2c08f1fc714fc0744fdd9fba032a7f0c8250f313f7e41287849fbb1e1c7b481488fb31d9c3ec4fdb8012123a7ecc8270f293efe02e8fbe9faf017401f80f502d63f560368fd381963e8e7d187689fa3207c3d34fb59f6a1ee27e7c1d102913f3641387b89f9720a43d147ed904e1fb27e4c0cb0f0a1d843f8848c9f8f032c7e2c7a31f8720a43c14fc18f5607da0d4c08b03513efe0908fbd81961e147ddc7610f32052a3cdc79b103e1efa7dcc14900da3ede3ca8fb5904e1da27d9c8290f1d3eae0468faa9ec7023c7b14fb18ece1f027d7c60f0cf13eb63e080cb0ece1e227d5c303057506b604581ac9f53086c13041ad824606b27d3c3191f4b032c3e88fa3904e1e027d0c08b03593e7e3a786cd0e8d16ae38f846b0b551cce38f87328453089c11487189f3b01e40c34f9b82b60e427ccc0a30a4d3e5e391872a9f2b06340dc4f918e423e427c9c30d08213e461a483689f1f088401b4f8d8afe176a7c5c71f0b1216b27c4c7550e360ed43994f878ade1bf27c2c3d507ae0d5c15c462d8c5a1c62194c33b065203a2316c031006618b27c1c22d060a0ae27c0c303056d3dfe18082b88af71a7c277851e8ae315c406a857a9efb007c01984789ef70f541ec808d043e0c0c15c4f798b7216cc0964f51887e3d427bbc08f0a8e10fc27f4f758e420e9c1b34f738f723dc641387d08fb7209c3ed4f6f8ea21cea7b6c0d501ca082a7b5c7f31ed3207c3cd4f67894a191c38c4f6586960d9a111c0db01c200da110c22104461c627b1c54909fd3d8608481df02f208227afc55101d13d7638985bc901f04240ef81790415084e413880e841b084c068820c9eb71c6c3994f598a8615e27abc0e3041d3d56087833c9ea715843f6882710053d46047854709ed3d3604784391e993d3e2a08069097a10dc25244c58a821312265c063021a132c03e4f4d8a2214fc27b44c5898a15e27a5c4d70bb13d2618282ba9e8f089415b4f458d5a1cea7a1c717074609bc1c84f4189ae177a79fc12b037d1cbe392872e9e7b16342c780369e771cbc381835e9e730c4c3754f37868e0f741e24f35844a0c041384f3386260b2a798c55b1595) (ReplayFast.packedGroup 6 0x45c3f590bb01ee032c7f985290c7a42f40da803d003201c424584a7094a355a85ec63d0a52339c01d801900e2122c25384a51b7542ee62e81b5189542e60428d2d1b3a0b1408d81b5054640dc0c947dd88921f7472b8ebf1db2020c0e983c105e6086c15287cd102a1ea47748e6d216f3a146d490678106046c0d881929cdb01940ef817b02c2045c85547dd821211243ee8e4b1d72327c0e98e6d1d02103c8338da0a16b18a401b508782ee3b92833c0f702e206c481f90089cdb39b40bd8ede9cdb077c75c8e6d101d404e0ba8ee49cdb077c03281611b4206bc08b8ee502ea00f407b81d301060ba480487690ed6209c41487590f421ee43c78193032a050409f83bf0afe098c10b901c84c7017c00c826104c6185483347dd8212112473690870fba320c7148d85081e073407b8171202640223eec0650fba4006174808504360f0415287c710521e0c3e488250f7a1db43af81d300be046c3f581b1191603dc01e80cb1fe6006403885290c7a10b424384a7094a3a323eec2e9010a086c1e082a50f8e20a43ee81d320023652843c2e9193638f473e80f703a60f042078d9d03eb05c40d887a303e939b604282e902121124843821b1cda058c0bd90b3104a1f2415283c11cc542ce3b68caf1b6242c607b90089cdb086c0ef82e900ca058401981172156320c6c280f7007a39b48588e629cdb086c02f808503b639cc2dc8e6d1ce212cc0388769104e1ee43e28fa907ce0a92858cc83007a03dc10d808505d2019485782a105860a2471850af8436017c04287c90f8e2094414875f0eda1ef43c1801900e23fcc0658487094e18f429484a51cd942ae08187eb035e082a843c1090892326c71e9087212305ec763508783be01940b090871b393b4e01e80f700b6077c042840d1da60822843c03d022e0f040e980f700b602144078ed3835e064c3d288250eda01b40ba8ed2901f040c10541098212203a83ec06503be05e40b050338106045c0c981b51b51203e1498ee882131124084880f12c70a4c76f480f85d2021410d880f12c640cc6878e29058a41ae15087c710521f4c7f3503384360ba48358d4b1d1203c416281b320653a6e74d81b30362339a835c21b20d60b1416182871a4541ae174808507820a943e388290fa63f9c68e80f11d3640ce04283c1054a1f3440a877d0fd6001404b4fe785d23f9a74dcd1d036a36524b1ce9b0436021417483c1054a258c3f5811b052636c24b1c101035e258c16082930f8e20a43e982e91d123f9e07d840f06313b3615087c70f9a20a440a87d30efa0c6404b840d20f9203e032817903be058408b821b05d2203c0d787eb1d370a4c73147eb810a074c1e090b1032504261748eb91c7a074c1e081091cfa103c07d83c105d21fac76347a3810a1ec43d6881f10521f2c3d1906a8fd702141438e9b04320b0c7b882a48f833f9c3e34109810a01940ef817902c200c4015801f022e04946ce81091a5a03c41628043036a1e9e81982a2821301940bc810900fa203c2538109010a2f6c0d781930f4a1e9c412881f0fd61f2c15282a3002e001c10c82c11d3602c4143850106d2096c317846d08ba3b32224c4490f823c8282ecea9050e3c12790c2931e091f063e08e571d7e3b646ff808303a60f04090805f05e6086c1ba8f208f830ba4709905d1c9637d40e983751dbe048402f87c100be0a1c8438e9ca0bb0ba482e8dcf06ea086c042805f1f521ef441287c905420b0c840ce31050e398a82ec21b010a0ba41e082a50f9220943de805f05d23ea414990a8a073074c02f837520713eee02e8fba9c270a4c763444988923b2c7768e69196e382c709816f1e49384e6da8799824207443cac0f700be1e548044761810642ca224c4490ec23afc75c8c9b1c7a37a404283c103a6048470690a91c26064c3cc8e7d20ba021417482a5043240161448e9a8f3306bc02d82e90206386c3e488250f3242aa70dc08501120a9415182190582401474d4e1381ee0f0404282e90f4a1e9c412881f0eda1f2c152800700b642046ce4e0d8242074c02d83c105d21f8e0a8879d0fc60fba3b0c44900be0bcc3b083751b9e37fc6388df50106074c1e0821b054a1f243e387cd104a20a440a876d0f7a1e0c3ee87a904c618f47068e1b1c26375c800c40f07d5384e07b81d30206078c709840d1e3e08240b190091ae13c7e04181af0326046c6b84e1385e60faa706c0f70196424429c8e171c263d3c706804100e212e470c476185e63c7c6418e571b9e03dc0eb8fb902ce3612224c4490ec2400475f8eb9193638f46f48d2d05d202141e081d302420b1415187c9104a1e6402d90ab829605bc769500186ea42ac6e7476188924004224808303a63c7c75f8eb9193637a469682e90782016c09082c50ec20a8a78fc1d30106017c1798f1f1db237fc1e0821b02423c8615287618ec21f2278fc2f300be020c78f83c104360a943e488250f7a3ea278fc2f303a642bc6fa44859fc21f7a224cecb1dda39a47708cb71c16354c02f82e70106086c07b81d1024200ec16282a120061f243e387cd0c7a209441488150ebe1db43c187d30efa006403880cb0636026c22484850ab23c7c7908f4f1e45400671e8e571a1e392c02f82f301020b1480050b3832e42c681b82a4a15f327c07b8fb902de3b92856c6a105b940de81b87a6a157)) (q (ReplayFast.packedGroup 6 0x102a64dcd2d1cfa384c6ce8c9aa0c707240d8803d0ed936768318d9ca0df10dc23e506b82d6048403687691fb220a2834c219007e419e150906500d9418e07d81c9036205c401e905980da415e3b790538f6207da825c045043240fe04b903105413eee7dd82a0a00b3f840a55003810a0b0c10c87a69a5b032c8018ec707b634b481f9004a08b4194038503f81e20b140f88085043210f620987a6887710f421d8718a07b014c16b851d0161400e8018ec6a06b1b8c2988562a0671d347ad50039c26326c07b80cb1b3a407c0bd90031bd1407e20d90098206401e0f08210a00700f408d81d102ce40060368ffb8ed23f640a54ff38f6a1f2270dc36f1c353c860da8f209faf03c402282c91fad3fbe08885729fdb156c2854eed8afe11442d042639fc205420fac7bf1ed20542065c1f501960dbc1318eec92c705ac734426392c607d40658fed04c6327a74ec2891d39098e1b782631b420b9c1308fb10ee2404c8588da09fdb07d44b180cb06de3fb465b8ee11f621dc46da87bd21613fb61b7821b05ce3b843dd8fb11ffe1dc415283c1190636148588feb82ea39c2790c11b0fd5258e0fa80cb06de258c776ceed1cae3b6417783c10436386e15287c9202a09824b1ce1b12c53b4e160850101613b2e7fa848e9c3707d417380cb06de086c77087bb1ffe0a9415082c31e420f0484041f59c7a3b2c75c8ebf07820bbc0e981f521713836090815083eb38f47658eb905de0f0475f80cb06de384c64d80f71c1a39f420781f51b39383671e8e0d1bd242446ce8e3d0782074c7068de903be3b4c08182ef0412386c20687cb0fc20fa2769ce3d0236040c7068de903a60bbc1e081af1da641123f1c1db0fc507d60e481f49fbf07547df47a785ca1e9a7ebc0811fd53f3e0408ffa9f5b017c7d64fa980be3f7a7b3c0691ecd1d6e030875a9f07072c7eb47eb85de1faa7c0c0f920e93dfe1748fec9ee3021c82b4f658a7a17f27acc2f320dd3d1e29a8fee9e6b020481e4f2580d24232414c1cb20b1209e0e5904a904b14b48314823810241a2410c2ed200501c602d807080db016c036407380b601ca037c05b00dd064e041819284c3017c130409b8102026a150c085054106560418194832f020c0cb449180c21242247c061091d025e040809689bf021c26f448d80c2123224ac0610929124e030849284cf017c133426580be09920a8c05d02a1052e02e814a829b01740a6414f80ba053a0a4c05d0291137604384dc89c3021c27040998102026204ec08101390a9604282a489c7021c27142a3810a0a8a40fc17b21391d7e412875e8f6b20943da4791904a1e4240cc82720a51d664138758902f209c40c47f9904e1fe23f2c7e5104520563f2881690131f944044813902a20823dbc8150f6d203640f88128fd3207c40647b1903e1ec23aec8290eb91ece41487e88ecb20a43d940198eca00623b1c76300311d7e3af80188ebb1d7400c47598eb200623b6c0f500b61db2770c05f20f539a6090805d1f9d24860e490668fbb078480f47d3811a3e0a3e6c08d1efd1f1e0468f80898b043426247c582223d6227bc08f09ed02d604480b481630224058436b8e420daa27cc08f09f113f604784fc84e3019c13842bf811a0afa15bc08d056d0ae604682b88577023415d47b9811a3d1a15ec08d057916b638f85ac894b01a4252416180ca058203ec06300f902be04480ae815b022405640b3811202ca31dc71d0c7516c638f85b08b5f1c7c2d743698e420da21b6c72106d90d9e3908366834f022c0d341a5811606920d5c08b03551ea63908f648f1f019c79a444986164092065c44901963b2c776878f1d1639a47708f21196e1e846da47a79ee20a823d0c0fb0392086c04182e700be046c0b881b1007a40243b488270eb21e843dc80190f4e419a3c7cee1043639a40418eed05ce36d43c78d5301e20b1402181b520691e3e3c7817b1e091e3e6da8e691e4232dc01e8eed01ee046c0ef8ee10436020c173805f182e01940b08031003e049c092880f035e17bc3d480c71e4a1c640ba90090ed21dac41388290f8a401c3c782a1124204fc16082c30c3a0d7412d8ea88f531ea43dec1751e491ea601e80f70236086c04182e700be40243b488270eb21e843dc801903261e9e0ca8ff31f5218542c283c30f071c9c38541098d521cea065c44902121f740658e571d7e3b6469f808303a60bcc1e0821b054a1f3440a87a920663ba409790b6877f05dc0fb412f80ca077c0bd816081970ba4065812f1c7a343c7258e2901020b1410d906a825f074c097805f077e327c69a8e8101ee00ec20781b3210e1db681f806c877f020c17480650782086c80082a50f8e20a43e98d9519ce0b147f3412f81060ba475c8c9b1cfa34b41e080f7036600ec16287a68197032c7258d351d72327c6d0812f04c7085c74e82891dbd04be80981b501ee017c0e98083007a046c17490090ed2209c3ac87a10f7200640c981950b0a0efc13140cb83be0ba403280850196361471e8c831a1e00f402f821b01ee0b1415087c90f8e1f344128829102a1db43de87d30efa42c47d48319012e058c09783e302c200cc85740cb810a077c174806503a60f0485c821b054a1f2441280cb02c2058c0bd90b281970ba404283c104360a943e388290f061f2441287bd0eda1d7c02f81d30066) (ReplayFast.packedGroup 6 0x86c17283db1f81366621e81031b32113a379d0c10ed1113e20f8e28887b36fc749829301960f6c37990531b7e1bcc749843d089d36ee25d8074887b058c21e46f382c63a4c10d82e50526107c6418e29211a05ec7188d851b9e36ec029803d2162046416087690ed602b480c8fb3035e1bca6dfce930526032c1ed8efb1b7e414e6418d8504360b947e0c17121621da47e6901904c20a9477ec347078d36fe77d8d999d26113c21e817102ee36fa21ec289211a10f40d88d989df7032c20f8eb31c513a4e64d8e3c9c2714bc70981ef1df5384e294853101d20c2c77e491b90323f02267c41f1936133c0b18e131235356e2cf8140923703ec0e4821b05ca0a843e587b11b6206c40fb44cf809e01f4267804f083e03ec0e481f11936086c02f82e5010a246c3c4904905420b046ad491b80c6022420f80cb1d26246c0b98f169237107c065808900c63a4c0d8804f1936086c0e4905305820b0c058828b1235414e07d82e520a60a82227c41f089e326a859c7410e7541d60e49053a0a61f2a749c5291b7a14bc2988dc11b8607bc83a47a786de0e0c83d8c70889f1e9c2274d5b837e02b23d3c29318ba05cc663479982821e4c3b1444f852631740d8811b089e0a24648441f9936086c04280cb07b6107c07b87a721661e9c20f8c9b01961e6406981111ab6086c17290c51a960b147499019054143160f0821b05ca106c8608e931abb339c0ba8d5c9d271da43ba80f7058a00ec4118097212201c40da855b1b79356e07b821b05ca356c74950c380da00ec6a54d5b83c203dc172841b21821da403680750076356c25d8d5ca183086c7e69019217b0984152836f20cf0ef42054e939a960b1401d90668f331e9c20f8c9b217a058c749816302f636ec1628ce70f3233ea6ddc21b05ca2084150863d0f9240446dd50bd9936086c20f80cb03c23b343d390bd1a953b3607b82e5010a0b1401d8ecca17b078420d81c304113a4e10d82e51a9636c416290b120ca0a823d3c7a7083e42f46ca81751d2542f63d3841f217a3a2285fcffb00e942f684682891cf5400e0c9903705491e9e20f8c9b01961e9c80190b99b6205d478b509da13a42de0b381751c3142be8088070a13b35c40b78dbea03f153c407c43709491e9e3d3880f203e014c8468103213940d607b84bb2069427610d82e51b62046c858803d0ed21dac80c8fb305420a9416080ad035e1332407d01f00a6040c07b821b05ca05ec84e87bb1f623ffc3b882a1216201d440782c11b7e12ec05885191b794276846810304360b947fe863d1b761da43b590191f660a8415282c1015a06bc84e811b007a133284ecfd9215e35c26ddc0f7216201d44078dbf097612cc6de8f4f1b75407e8468ea5211a05ec6cc87991bc11e9e0f0901f0f4d203e07b90b100da01046db47a7a11a086c172880f1b6206bc3d3508d81ee0b9416190689d6707847594d9d8e421c6c1dd443d84360b9421e82c31b321e9e08d90b1007a1da43b590191f661bce15284cda03a04fa21ec0f704360b9483482a11b321f2480890b0883f326c065841f087a03c462582931a9510f610d808507b61e9c21e8c4a883f367420f80cb099a1bcc6579003820607840b18eb3883608423dac40b06161d12379c10302c6013c03e80ff21391336065841f07b613343798c91051232ba379c4132005133664d828b0206058c027807d0526131c26686f305863a92379c21b00be0b9404282a10f9236c47528f0f1e12046c024908c883f032c3da80f1083e34743798c4a94cf10bc24746f381e2352c0f080eb083605fc108441f8f6a367407f80eb1936032c3798b2b198a3acc02990b705820c44058851b0a321cec20f8cbb18ba331c2d8859f14ce1cfc34a50b78196326c37980b901d6086c17282a10f923f8465781e10836317408d90b704213ace10d8c5d05ca324416182a10f923f8405c811b195e3acc85bc17b029631c2759c41b03c203ac1084a69877a039c20546f3809e03fc07580cb216e0b041618311062a02c437982871c251bce6cc8bc51d62146c28c8eb30e763aac2d8841f0b3e29a453386f30d2942de64d821b05ca0a843e48fe1017242dc0bc817f1b62381c08d814aa16f013c07f80eb00fa427614984cf1e291ed664d80cb0f6a4272859cd1d087b0b1421e509d84360b943d38c4b058a0a84824877d213942be0e881210295427662590bb213a31723d3c3db0f4e0a1c6a582c50436021421e47a787b6086c209808520061e9c1628d22a13b010c04b47b58f6a36766ce8c8aa1230b9480582a0a11b10bc3af444f84360b941618821089e0a826cec2931d111ed664d80cb1b3a1ed46575009886e12fc23e47b598ba046c595810300be0b9404283db08361ed416082c31922014c058900902f631c466381d1211a331428d85190e7632ec2d8873f0b3e1a542098a66a11b3ef4840c52f0a6233243a18cca9cfb1a7c39d47b58836046c10d82e505421f247f0900902f631c43c8c1d10295113e10d87c90f6a1e44824805f010a113a6cece7d1b39384e1618e129cfb0b0c1498e129237013c03e8e7d099a133c75985b10a3e167c34f891aa0f73b843cd8e68a0eb0c2c0744d9d8196367464d4e7d809e01f414584cd1d55384e1458ea4889f012400c823f0282185422786309b3b086c04287a707b6104a696c3bd081a))) (q (q (ReplayFast.packedGroup 6 0xa940d787c91ffe40bc80890152086413403680751ffa14a402084a7091218f4755880f1d5d112e08d81b50eb2065404c81410c2a122c2c2844b086933167908db08df30bb410d8cc51c160f0475f82a5035e1f24808904d00da378401d86f8998b0bb477a8fb906ea3c140908e810f4f0a0475446f9a05e33ea141ce93008e0a0c3d386f899171b5c3a246f58a7a14bc73a86f51cdd1e9e176821b0f4e03440858105021e044c6258c8b198a06cc0e48cc918e232bc7778c5d077a046c8014cc983920bf4176821b010a017c0909003077a3324205836f1cd23da48408786999310646574c918832102a3d3c2ed04360a443d38c71195e07ac20c8eef18ba0ef415287cb1fa224846cc8c8a8f4f32bc17687a71896332464581b30f2a0a046484cc9a1761e8a3d3c4190242074417e82ed043602147b08c8b1ebe400c1de907505420b0419e87a7081607bc6648fdf0a7a14bc66586f519893d7e20c8f6102420744176821b1ebe0b047dd4f618f4606bc77bc1e1041d3bbe0f582fd08320e0c2054e9b8d36375e3638694996f07240e88dd6906f0bb410d808500be3fe43c49015209242f23d1c1e1083a0bf4176821b03a2048480183bd08160dbc83d42839d260bb40238283021604140878c83196e322c6258fc1078206cc3d14283808e0a0c37ccc83051a398a141ce9305da011c41b86f91f823a6c1418cb719160f043d1c7a303ed0a0e176879505060a347524e9b81223a6a37cc21b1dde1be465b8f2118b91be6176879520ba0bb410d83c10fd60a9408b87c9202a3bdc37c907c9ddf02440d781b521763bbc176821b07820a943e490151dee3d842108db09def0a348548ee0906f20dc749821b1dee32dc3f5811b18b93bde023828d106e3a4c782821b0fd6046c6d84837808e20dc1488ef69ddf0a3478248379dde06bc74982ed0436021402f8837196e312c1e081d301120a943e48fff1fc2410c81c852918e23fce032909a906f3a4c176821b010a017c02380631fe6354c1e081d3054a1f247ff8fe1208640e42948cfb03be05e407483d7106d3fce176821b20460b0415087c91fc20cac7b0828d1e0a40e47034ef583a607447054eef835e011c7778ef71d3606bc77a4fc183a607247454f5f835e408c77bcc8b03623172777c04701c63bbc1074ef5863e408a777c3210842352c8118cae9dd303b401d806c9db3174c0cb4ecd8ea21d1a763c1ef08153afe75f876900da001400387ea9d7f0f0417790a320323a7400982a485ab107417e810500a60b54058833d1d731a94750c74f0e753a761e081d303253a4e7638e29851e011a709c35107b10fd61fa80e89b430bf40f7908a994b07bc21e4c9f84320a847f9823e94d3188c34b45ab8b1216aa065c42f0919011e06580471dd111260f5806508911f7631e84a48df30dbc77046f783ee02643bb87ac808f032c0238ede8aaf10ec23e44cd807606cc3b644cb870e1c6221ec30b1ebd107e30e8696808f032c73184cd02c61bdc10d82e7087a0b1415090490efa03c4042805f0196107c0e481b30fba1e2437c809d008e32bc78484cb1e2a155c84844cd8196398c37b821b05ce10f416282a10f961ec4078841f039206cc0fb443d8196398c0658d4b083e1bdc065843d099a32ba3d0c1771e2d133e25d905700e913363d08db0887b040426780cb887a032c2668ebe8f2b0b1c82544cd9db2395c69f8293194a36a426681751df11be601d80ed207d13360da811b007603b410d82ed00da1da43b590191f660a8415282c70999032e21e80cb0dee0b9c37c8a691c96343c10d8d8501f606dc021879494d329a464f8d35210e00ec0d980fb07b601b43b4876b21463ecc6d0811b1d25327e173821b193e00ec3ee4c9f8f42339a534ca690526327a64dc509013129a653482931896010c62e4a6984360b9c3ee829318951f7607d81b30f2b0b1481f46f98dee0b9c21e80cb0df2392c6878e2904360b1407881e105421f2482490110efa1e54641803b00da01c4411909102c6156c76681111cdd1e5614387dd1c6206bc82546f9887a107c69a8293193e1be48098da08df30a4c64f803b01e201b43b587771b4206d404b82c91d391bde71e8c9b1d7110f60658293087a3afc72b8ed9194a1bdc74287950df23bdc3ca80f50392020c176821b07b629a403687691f9a40647708ffd054a0d1c393837d02424002534c10705da086c02f803900823bbc28c80b105820a8441087c91ffe18f480890431e9e01d42448ef48f2b05c46d446f981ea072404486f91bfe07ac6d4803d01ea072404182ed20c601b420687690f2a034c86046f98242400401f82891d411bde72b8ed91b7e37fc6d48167007a020c0e88e1302420bb410d907b06de1bdc7fd80728def106c0f08bfb094e1be40d7900314d21bda37cd05300aa3f0237bc6f70df1414e08180af0a323f0677c84b91ddd3bee2a085728df3040c2bc46f78df21bdc39d4e138836040c0f080891dee1e5607c82ed00be01b43b490c11032037c709443d8526032c21e8eb9193e1e546d04e819ff641323cace4b07b6046c01e87951d0206c40b890b10ed21dac8518fb31d27248409f8df586860f123cace4b023636fc6fa81d102ce1e526dfc41b020607846ccc17b04210b5e16b873a889f0104036443d887a040c74982930196113c6cc8c831b0a) (ReplayFast.packedGroup 6 0x412e172821905860a82820c5050592026c7f4831a9ed7151c7b5503f83ce0f3c181840aa0730f3c3e3502f87e20d441e9501b81560712809c60d0c65401e1d78368a003092c1b34ffb87520da27f5c7550e753f7e34d873a9f83041c2bb4fbb8eaa0ede1db8f5a9ed710fc25247538d561cea240c7530e7511de23b802309013d8608380b09ebf015428a843908f13c8e1a0835e9e430ee47ad4f1f8b1616b2787c34b07b13c162c585ae9deb0d2c1b54eef82b6170a76fc25306d93afe03d81889d6b11c431d4eb1855e0f62757c61d0d213aae27785e89d53111c2d74ea582b616f274bc757066e10aa74ac71d02113a4e2d187010e553a46125836a9d1b1bfc3184e8b888e18c2744c6210c3e00da740c1a1066716442f5432386460cca73dc6d101d139ce18982cc9cdf0c2c3a44e6d8d021cea731c2af0d2538c638f873a9c530abc1e94e1b86860f2270cc087010a370270bc3a706d9381e19584249b83183c33f4dbf8afe177a6dac05f0fea3fdc7d88ff9001e424a6d8c0870a6e20626cac089020603a26b8c055015d35761e083ee9aaf04441074d5581f203b407b8d409a47123c68ed07f00e133260f181112111331602e8f471ed6054265bc1b7012d32be311869096f741fc03747eb824641f23f1c5ff0f9716442f447bd83ca048c0d244cd8d5a1492243c40f039a1db220fc1d706ea05221b9c2ed043642c43b48fcd20323b84152837306ea0f1a141c18902c106a634e841e816f06940d4812b0bd1011e02380b705050fa63b48070816f02dc0238e9307d2133407a80ed090e42e43de8feb1b091ef684e8d5d05da36fc3f587bd1b691e8e05581c08f1b00fc03843e987d2011c05b878d09991e8631590b48f1b0a3c3d08e888ca3194438c43e9808e355402384cd1d2602dc08781630f1a2dec0ef83e9083a08421f4c78d16f6077c3f1810f05da086c02f81631e0a0f040e98387054a14a43e58fd107d232bc3d18cc487d3086c1f48cc48f1b043c0b18421200e108465b81df03c642dc176805f1b6a35c43c68dc0996f043c0b18210995f043c0b180e304212dee3f18e0687d3086c17683c1054a1f2c3f081d3081a0fa48538db103be046c85547e382ce36c23d1c089041203a40328f1e8f1b0f0409083750fc5166e3fb848c891702141779040870f021417783c1203502de02380b705070a3c76f40b7808e355414184cd01da011c05b828f1a9502de14184cd1d26011c05b80f5070e121e1478e88870f03e41478db11e2a0bf40f080891e4a02ec20e90c10ed200f403984a702361e3410d80b9091606bc3d190030282381c1de8c091e1e166c20584ad070e121c784448b83c21074075820e890f015428c843b08f102de14184cd01f203d4749821b016e02ec02f848b1d16365474883c1023600f415287c9202240543af842d00e63ff425384870c7a1bd4746448b8506133407c80b7017603ac749804709160a3c6d8811b007a2dec782442388461cea5bdc21b00be0f0415287c9202240543af80731ffa10b425384870c7a1bd478747eb84360f0470d8e6c8deb1504252448b84363c8c6de83c102360a943f587c9035e3f8481c8e1709163c52266c04705220a3c657443d8d9e1d121e1c57f0bb10a0e1418e291dbd0cf610b904d1f6a098216ac34906cd0a0e749804705060f0c16a833d1a1e00ec176821b00da1da480c8d56867b0b54731810505fa0bb420c82811c62413419e8769038e430219ec2fd05da021402f9069209a0b043b4833d1032430437a81ef1ce50b5626681d503920bb416a843d196e347474a803b00da1da47e68ffd0e863a5c32085b91d1910f616a828f099a071c17e82ed083a332216ac28f099a07440ea81c705fa0bb40448d23087a1074860876900ea2dec03282d51b42386473742d59d6a30d416a4b7b9d4a2dec16a4e19820a022417e84b10976386470582851d6a15347574e6f9d6230c416a443d820a02240ea81c9018e071c17e82ed196e3a540328e0b087a36842a68e971d223a346afc64109621d6c7fe4d238392071c17e82ed209a1da4860841d1d11332e25f84a48de714c46af44cd8de6332c26647a78a5e2062266c7a707b60c346a58e8908221332665c6f30f4e0bf4176841d03c23326860876921851e9e10d82ed0f4e0a941de8eef19920a0410d82ed0f4e0a847378d230ede1ec473d8ccb03ed39be01f82c719f641ac68e4d23a09a01b401d8d2299933bbc20c82fd05da0784860840b05021da41b7904d20f63782379c6f3051e3a246648db09c1701940f580e88de70bf4176841d03c21bcc826806d051e00f47528b6905a90f0e1e18d55008d355e15082c71c620a047314d55851e398a6a9c03b096e1424037903b0131332e69181b31cf533166628d4a8917077c24546f983da0582245c421089705ec10443c385063a4c02386f90286112c0e982ed043636d401e83c300d9112e749828305da086c042805f09161e9c15283c11aa600ec03687690ed63f3440c87771f663ff46da90a308951e9e176808500be1f247ff9011202a410c03680751ffa14a4020803b094e122431e8d55101e355a245c0471d260a0c37c848b1e0a122c0a18ccb0f4d366634f869699970bb410d904d07871da47e690191dc23ff4152872707860df2664c03d03624162245c2ed0436021402f83c11d7e)) (q (ReplayFast.packedGroup 6 0x14dc69084a71a8234fc02b851108f10dce0a58f690ede0dcc6288c4d01fe34421b9cd551a7600f4858806f1a6212ec697414786ca106c38b817b0b7a0a8c2df817f028e0784635889903c201a42a684031b29051e02e836f03c231ac3a1848302c61c4420582e3060e0bf418186010e82083c0d78f8b18da1cec28e83730f26051c7228e391afa396c72a8e57010a086c08c803d0ce91e4e02e8c55190631f46438c7b19020464043821b009619d62cf84310f31145e3c9814086e7145c7a8414781ee01741b98d831b12362c6bd8d851af2010425c8431010a086c03787691b62051c3ac437381ee046401e8c7121621dac7d983731c9205042cf8e4e86e703dc08c8c7121621da401e805d010a086c1b986750eb239d42188e6a98e300f47208e3b18d312e42cf8c6900dd19d6042803d0232017433a86771c7a39c4858821b0ed21dac3ac8fb30282167c2ce843498db341c6848cd3188634546828ca706e531ae09483cd103718047d0481782320484669436586de078420d871702f616f415185bf00d215341b28817103633dc17e840b079a226240dc2a30e2e05ec2df80690b7a15340bf8163083607846ca82fd18da380c01e881b01f238046ab81af037a373408d8c6700aa37ec25c859f00e631a6813814098cf1c448598c538a3602c4353857685af1c44029874105ae1cec28d8f60903705ec0bf87170b7e01a40f085bd0a9a365417e8c6d007a0c0c6f883071bca0b8c0b1833f07b6206a40bc1e11ad6334417e8d9486cb0dbc38b817b0b7a0a8c2df80690a9a05fc0b1881705c60c1c18183651ace33446b48c5301ee1c4419f83db103642cc01f80411aca40f46b7481b903601b21b2c36f02f61c5c2de85bf0a9a01a4151881706060c1c17181e108361d0c0bf816307b632243008741041e3e2c1b28c6582523e821b2c33f18ca35cc1b24c65988233d46338cf286cb06bc38b85bf0b7a1534388873b06ca37e46358dcb007a319408d876b1f6605042cf8df30a3b10dc02a851d01621aac23f43658e2e16fc2de854d067e0d9401e8c671b9237bc6f6811b18ca1dac63486730cee3ddc6f44c65807a3194037851b094e15ca634cfff1f66412c0a08ddb0b3e40f46f34c67a162206e3b48fcd1ffa1c9c1be43658e2e16fc2de854d18ee31a410d8d5318e61b8c29883650ce619dc7bb8c7086cb1c4438b86bf10363ffc150904b0582319c110805306ca02c4354825a9ae71c5c2df85bd0a9a1c4407f80f718e6310439d8d538a36130c2b94c8982f61c5c2de87431911205e0f0841b0e861c5420583cb102d32261e5871702f616fc03485bd0a9a1c54201881698cb42c40378deb097637b262cc75d0ed522660e1820e902f106c0f081f107b636540748cff19ea023c34c8cfb0cee104c44c42a38e2e05ec2de85bf02fe058c20d81e106de033406980eb0222040c087840b0c021d0c1de83cb079a0d641ab8c5919120a8c6688cf5188233f467f82e51bbe1b8c2988769102e1afc33986771eee33ea151c0691ae6010c1518df718e638746e882e5058a06d479a809709721dd47079019086e36b401b80571bc50a8e0218069054637e46358dcb097606d46a98f351be60b2421b905d1bb90a8e02182e5058a361c15187c9209240443be806d012e06d46324d87858a19cc7bb8d8718ee19dc6384d87808601b43b587771046025c28281b51b9d35ce6ba8d691ae6314c25d82e5058a00ec0378769203236b414f8d65043609d46b34c89991234ec0408dc31b46361c6e282e5058a0744090814b1c6a1e5c29b8fff1c7e36f26e1c0811b8635ec6d381d102420bac6884dc381020b941628dc31b12315425d803b00de1da43b8877320321f644048dad1cb235dc13a8d789b870744090814b1c6a1e5c298852b1ffe370c71fc2a30ce63dda69dccdb19de334c674808505ca07440908d118a6238d2644c1191912344469d8d371a0e0bac298808303a238d2688c119010a0b9468881d1029638d47b4876f1bbe31342988c509bbf00f40364d1185ca310c6888d15007a01b437185310ed2205c35f8ca78ce619dc7bb8d0e9913329c6ef900518fa322417282c50dc6402c63ccdad053e31e410d827518f538d602e8fbc9bbf010c08c8ca11c6a3212653cca71bbd38d60da81d1058a064c85280969bbf401473b8e4d1bbe0bac162821b2162419414f4ddf84fa38fa653c043023201b43b487710ee640647ec87d91012052c06281d1194e39646ef82751c8638d46d68e509cb3390c72882c504360a7a721c6e3206a0c6c2808505058a3d447254ddf9c8640d428085051ea238f2653ce791c9e1b8c162831a98b33164653805b1bbe3c0c7018edd1a863bfc72d853105e2046404281b503a23f12653cc7f1892329c6368ca9193a020c0da811b03a2017429882f11f89377e01e8e59097601bc3b490a31bbe34cc7228df1036a046c0e881929cb335047008e59200b04640da8fa383a240143d281929bbf01a480c8fa31c0a0bc467b8dad1c02414c6ef843720bb015c01b4fa3902e3f6480c81190296031406381d11cba3e8c15286c3043618f41388e389f4719cc33b8f771cad36b610c82c7053d316662c8dad1ad636ac66e8daf1b3e35f402d84bb010200ec29882f103a23e8a82cc6250e31414e67b8d6b1bf637340da8d528f830b9418c87c1053d) (ReplayFast.packedGroup 6 0x22c1ec45558a0a140c671451d8626104225ecb7b09190d96675816f19a10d6e34c869f09ed05fe2a78744828f04440818ce8813b14b42588d1d0925002e20d81e106de051c04e817f0016084216bc2c3053d002e041805b08361c5c1ad834b06b204bc1b283cb077a1c540758111020609f425e85bd0e86180410681af001638047608f011db6074409082d705da086c3d28fd10f0e400c80a86bb1ff9002e005812105ae3e8c7e8816f0ef616fc44c8d431df2136601d85050131002e6f88cf71bca381401d82ed0a62002c6ff88991abe37f225ec41b0776040c08880eb01aa04bc1ad83bd09b21d0c300820d035e147425e81d10aa912f66f58cfd1bee0b9c25e455580b6048416b8fa31fa205bc3bd863f0076155231fc2d70f4a40547e881210106358c6978d370de6086c7fe87870d76400a2aac097058a3b9a28ec1af0106016c28e803b0c7e074416b87a51fa23f2c808877b00e2026404b8555058a410c17382eb1d7518fe01d85bf11320a243378661094a10dc31f80710ed61ddc04c80970a0a0b246f0463f897612dc708451d835e016c31f81d10a3a22642df463f8c7e1bcc0418ff9208640547e582d719ea33cc67f851d1ffa22643208cf88c7f14b4298863f11323562379c2e505ce349a31fc52b0de5147667a8cf319fe33ec172821b0a621b8c33b82a50d7e1f943e744d9825e16f20bfc09d06de106c38b814706b60d640978365079a0f2c1de871503c2084410680eb0222040c0d7817f0b7912f601d82c50436025c818829e889f1954138417f8e8618042df8899051209f4227817f1a12395c7228e391cba38bc17686770f2905fe0bf82e505ce38da0bfc4bd1a0e39447268e2d1c9600ec0bf44bd89b200ec25e44d99a2a344c6878d030cee05bc84644bd858a025c3bc8775202240640368dad02de38ca227ccf11b9e374c6e58dcd1ba2371c01d82f102ff1b8c820409d86de106c0a3835b06b204bc1b283cd0526078404e817f18860de6081821086cb0784087821086b7078420580d3042105fe0418293083607841de83cb042208340758111020606bc6208c49188e313402e81d105ae0b947e887870a5e14c4627874318a102761b78147013a106c0bf820c85af0744090819282ff062c0bf409d8526106c0f0809d0422083406680cf01a603ac088810f035e102c1de83cb079a0d641ab8c7d190a31fc2828509058a0b946418c8118f210e482480370efa00e404b409d88360784108820d01a603ac08781af08160ef41e583cd18fa31fc16282e5013a40c463c400b8a6e19dc17880f30a0a02643ba90190ff2137c270800b002e36c40c782a4854715fc7a541478e2e05ec2de82a3028e078420d8c6b02fe3bda150d03b012d05fe04881c2828f078438b817b0b7e16f42a6806905460dcc1b7841b18d61d0c0bf81630e2a0d940a3808303a204840a587970f3a3ffc7e5881305423654171863f06f2113c3ee835b097a03dc71a853709b2369c6e2904b05ae366a25ec06903c215346ca82fd05c60dcc3a18daf1b3e36ac29b86771aae319c05486bf0dc215da1adc16300d207842a68d9505c61f7417e814b1ed21dbc3ce8fb10f2e3ecc01e851d21620d6c3c98eff097a3bc23eec0f90a5638d21adc06903c215346ca81631aae06bc6338403027e008400f835d06b51e4e0b18055086e01a40f0854d1b2a0bf4171837318ce3b6c0398ffd094e1f7228ec03d00d207842a68d9505fa0c1c171816302961e5c7d98fe100ba1d0c3c984bd0a3a01546228ec50a6e3fe407c8c671d8131160a58f690ede19d228ecebd0a3a3b4225ec03d0b3e12f40a047939d863b5c28ec0f70a6e38d2227c3790e2a1c5c0bd85bf06de078420d85bd0e86153403482a306e6051c1b281d10242058c0a587971f9618fc2e9889902fe31ac15085ad1b2a0bf47b4876f1f6617cc3888741041e06bc39d851d089e00f41e18140889f36a46db80f7089d0de61b781e108361c5c0bd85bd0e8616fc2a6806905460dcc38a814706ca0744090816302961e5c7e5863f0ba622640bf8c6b054216b43ce88131f663ffc7f0837918ba331c0f087110e82083c0d7873b0a3a146c65d463f83c2065425ec1af041d0de603481e10a9a365417e830705c604840e8808300ba0dcc1b7874302fe0cfc2eb84bd192e327465483790cee14dc31f86c2897b01a40f0854d1b2a0b8c1b9841b0e8605fc3c98ff901fe12f46508ccf0cee412c1448c92897b01a40f0854d1b2a0b8c1b9874302c61c446ab8c67035e01542018741097a1cea3c9c1e10a9a01a41b987430a6e13642958ccf1946412c16b8c94897b02f407f84bd197a333462f851b8096356a25ecc530a36008400f80390aee0d6c370835d027e315c63186770d7d0dce046830301d10a860b1812103a2052c3ce88130f2e3f2c7ff8fe1010601740f087431dee06bc7c58fa3032a0ef42e9840b05c60c1c17e84bd06e61e4c6288c45188e086c44c8c4b0cee14dc15086bf062a3fe244ccf771ea21e6634f86928f2704840e8814b0f2e3f2c0ca85d31ed21dbc04180f71c6a19d4020803d19de338c29b8f4d19cd19d607b806c897b052c3ce88130f2e3ecc02e8d2919ba350c6998c491a8a00f410d81410eba167c2168d3d0cea02f46aa8f4f097a1f1431e86e10d8119d60a58f690ede38d4826806f0a62)))) (q (q (q (ReplayFast.packedGroup 6 0x4e42d4401b98ce210c2448d0920660ed406e80cf042219bc03480630052006c333883d1a1a330c2548cbf1a0a11f2686c06900ca12c470a816b1d1d342633788a49a0741343b4825f1031210e633866f1a05122681983b9091120ae828831a89133e2481980e101ba033c034806700ca018c108866f051e0a24330866b0af2340c6668e1d1daa3cb475b8e991dfe05ac45282e71056210c2448f829a0720f46818d0580d201942c485be9a0722dc2e388a483eb07d41334d0187ee10a267fc76f0fe612c467ec48d001201ba67dcfb7029d33e61738fac8eb71d6c8494cf786a20f5267ac42f09561232679c21719e30bd48494ccf8ac2332e8578804998f008c014802f006a32ee79e85ae89bb14ac28184dd08b6411c3fe422384461292654c54f0949329e3118698887b1d3c21e4ca38a2a328621c84f68bc7178c7d0481b87ee206a3ffc4df0d7a204c3ff4c9d8baa065a64bc1db05ee0fba64ac1d11c19324e2c984430e3132262f28f50990f0bb41334c8583ae054263fc4e70fc50c56043867704363eb484988210f860c543f286bc91f323e438c49d383e2104a49cc0ab0d5a148a48bc1f3082523e62a58689088613e2473c8f9122e239c09c8950922f04d409d891691f323e449c813713a531ee366874498e3162438c4635874a3d6a2d2c4550b4a1c1431a4c5188aa29a6307863091bb0e6c7c848bf87f6320a444c4530c61221631988818dfe1cb243dc7030e5921d60f0837290e31834318486f8c3a0aa43494863869e0daa42fc6b30c2619e242dc6ad01560b7242cc3ad00f60612429c05501692146047808d14d1213618686e6909708c4319484981120234355825505bd2116125836c908308e416548398e4e184c385407f907201fc46b483b8c1a1c2a03fc75500fe3d6a41cc895110120d634d88629067115c31848318d461cea26ac089011631ea1f2ce8b0b5d01fe1da807f07ca222426a885b074e21641d98833068e3e2c42f882f82720d8226ac32b0112023416c8231074e1cb4392901d10dd108e1a0836087cb0f9444443e7826a0d821f2cc6b07660f9406b80cd04150f961d983a7076e023c04683e510920f9c14c885303522144210c23920390f9e418808d07ce363c6b4816d1b490f9e418808d07ce37540b48e8287cf05940b98df887cb0ecc00e83a705820edc0478089011a00b404583e705320f94210842319e234040b28845106a06a412d88410472340a1f2c3b3074e06346298875031a00741f382990582023c044808d005a0f9441d81a9026a096c45f82391b1a06cc66b4423858a0b1c0db8e230502387a210c0890116334c16282c71afa0a046bb43e7811a31441f381b3036a363a1f3cc510112023466d81b11a2d0f9643d88528383135c33c40938126070441a813b1071070609b813510e1024e41888490272213203fc89100fe31ac638885680ff0224045807f10ae0e9c43e83e5038221b4049808f0112023404583e7047223740d488e10532341c1648e4487cf0224046808b1a0638b41628e2e87cb0e9c43e823120390706044808d01160b64049c421038101fe03f80930112023404583b3074e211c43e813519a635dc1638d7a81270224046808b07660a041d3884710fa04d46698d7d058a35ea03fc885068e0f1c1f283e7076621b4044808d190a211c436882f081a023c044807f011a022c140824b05ba21f435086ad026a23844598cd31b0a35f404984d51f4d0ede06b802b02c2212c1d9884b111231ac21183b718a6318c42b888518fe230a642c32b05b1320e3a8874898bf17cc2ed484b876e108c63588890056035c0b080d90816317c42583b910ad31ce322871898bf40cc62f885698e3063462988c298bf022c62988c3031a397a425c17b10950ede21188890056035c0b083b718be319e3a68f2098bf22141ee889a876f1d4406b802b02c2108c1db88d698bb1a9c16e4c51811202340458d071c4206dc6bd48cf85323882460c7010e592256392872c90f706344604863811e02346eb484f8c1e18ca425c0890116212c42744238846314c45e484b98ba364c0da8d1a8847035c635888901b2108c205888118e6050c425818d0112022c6c08d0d036e31c444a484b8e4a0d1c425484f98be389a211cc6b1112319c045802b1f1604bc427818d117621ec6288d7f0b3e3984045808d1c8e0224685836d0e4200bc00e8edf049611fc43182c50532394c467869f0845319e44488810ea2035c015816102860ecc6338c8290f7022c42788bb10f6063409d8d7e99070d1c640c72506f931fe1a3818d078d31f62bc85229097212c1ee837c98a7023c0458c5298f7080c0e04c79868e0d8263bc7210e7531ce44a83dd110131c61ee841298db022404581c098d7022404581c298cf0f6c2134c518112022c6284c638eaa3d6a62fcd81036e343262ec1b10366338262bc1b51a3d31562eb860b0e15314e2c886010be131466d98e67036a353a627c29907893136115822d0e31312e04282e50f1131262998433092a41e4271475980be085c3ac4c47886e332a622c5370866190424a4c438c82124a620c33309fd2b060438535103122662cf850315811f7610b823c8f9f0ea41b6479582de053a3c9c1e7079e06923bec10f03c203a23bdc10f03c603a2379c2f905a6087c15b46bb8c1e18d231fc37301d2) (ReplayFast.packedGroup 6 0x13ec70685c29de30fdc2134379837e0de40e14e1d9c3a1492773c5251db7041c2bc4ed78ea20fdc7c283d71dab0c143a3439586a2100473083949da31cdc3a34ea187a61ee438c46a38e3a1a8c7504ec5887213e2761c71d06ae188438c4ec196122b2c55984d71fd93af610284289d7715f42d74eb783160a5c4664e498316177a1f8c3f11c9240ba757c35108020f5274cc2971d270d4420083d29d1f19a423c4cf787b633da71bce370e953a0e35886e69cf30c4c3734e778e9a1d1273ac1610b8539c611c8e6b9e462882733c327052939863e683d29cbf0f641ea8303057138663528e189cbb0e8c72c4e47861a391a545c45708aa2a2a72dc05708f939661378dc29caf08e479d4e5582723a4a2d2c5c70b490e861a8902f07e20e843e6838c9ca70d043c14e5187b63e4a2f3c5e70e31393e5128e431341393605181c29c931f347244e4b82763482724c39d1b85391e0f884169c8b08e44274e4384723c8a720c2391a5e1cc42cf86ba9a27115c6e0850f058e344a71fc3411c6538f618682da9c77183c4194e3986c21c242d34e3787b61042719c23106bd38be29f854b0df938b604882e09c5710043a44e27887e151c27c4e23849e0b6a6e6c4391b9938861e981e7034d387e29f85789c3b13fc29f85269c331c7c7504e15873a0e4a707c74d0e91383607281609c0b1bfc33f4e0380623e826fec46d1a2115b62b680e8805300a46fe4e01827240b26ffc1fb01d137f607084fe9bf710043a54df98ea21d126fbc71d1edd37ce1ed874a9be304ec81548cd919a19fa6f7c5c5155d37b62e28ab09bd707946f4c123034d379e32d8ad89bcb04442bc49af912a26ba641c3f719053486690872c9bc700dc1ac8de18b2a1c62240c71b0901377e24e8d8a9bbb1c6c7f54ddb88e6095c31d4dd7851e0b826eac1dd01d1374e23985269ba304ec1b04dcf82760d8a6e6c24f0c7508961128301057d372e33688429b930cb41704dc78b461c241b04ccf81f2333a3ffc5370ffd0a0e0f682828917074c24544cf81f2133a1c3c1d3070d35fe2a58d7e8def03bc37b4cff81f233fa26ec43109b937162c88ea49b6f114c43843bf81ea0efa6d7c52f0bf5027607c809c998b07646624d5d85de35726bbc6a11aed050608d81408137011404d4c9d83aa3272638c71f18e11f7601f87dc988714ec6214c9b81e6326a3bec2fd0ef932de0218cb69b5303ec7bf4d698a663dc26abc1db1ec935560308f4698f707a46b448df80863552437c6a110dd113e184844e91b7078c6ab4897874e3b7a411c0ed1045222e3a88da890f30d2c1e9486b8d3a3aba2f1c1e90bc51f4e3a78c7a8f731a2c3e9467d8e9a1d1a1e4c3010f710b3e1e4869b0cfa1a7446d88790d4221ac11c82ce90d3014c12d42cf81020214167886a90c3197433684a4879321e433e886107921404434888b10f219f444b48d98c821d6a44bc89710c1233638285de915f17ac38b83d890d321a4430c081010a237c43086a31b8a2362456c55111570c140744897810e021432e88cb1127184c33f488b8d5e021c042867f0c26221e32d88ca90d31aac3538e1911b5218646f86a710d119f643c867d10c1219639b874490c3020404288cd0d421a744308dc5118d217615380e88cfb0f2433e8e19118e1aac430467d810e021433e80870102021416686e30a190f2639b8087010202141e4869d0d561a8c35488ad115e217433e867f0d621c1c3a382cd07b60c4c4498c4f110d0f266d787370102021445586ad0d4a1a7c43288db11b20b3418988970106021c042867d0cfe1ac4383874707920fdc4454daf9b8e36dc35086ad1b5d371e04280811b8b08e41674db790ba1a7c6db4dc386a20e326dbce1910d136be70c88ac910f0fdc4434dad8c021d126d5c3f70e8d36a61fd87468f0b1e14001801109790d6e1ad86929b4f05ac68d4da59f6a01b26d1c7170721367e7db806e890f05c401e84869b370d2c1ea4d93885e12426c7c107016536361618fe69087152c182868d0dbd1d6e421875a990f086c6434d8b8b2218042dd4d878c020cca689c4570d75315e6898c571c552b961ec82d31ef52b3e5728457159d0a8601d82a08bc704ac2f14d85842e0bcc1304d838b1617aa313c627006d36063258ca89aff1a346204d7d821a3fc23e6c2250f990a8607682a100d9206e0f383cf06060e0c091840b1f42164440d85ba9af7048c8104d798d3e18a427686908ceb00f433a421d843a09c26bbc2af05b535d602a80ac8243020c09081d11f8535ce391872c9adf0d043854cf18c8233c26b5c57f0b411bde02186f69ad317940d34d65839635926b3c36f207d344e0db81b11a25359607d8e349ac704640a54d5f83b2052a6adc313082d35660eb8d1a9aab06dc07780988283010c0da81408def06dc37b4d538e2616ba6a2c375104d026e164809a9a8301942e14d3f8f1620542fb4d3d842e098269dc2991e6d34de07b82e71a67206471a8769000a01b2698c21b1f5934be11c83629a530bb47fe4d278d4e1cea691c1a119ed341682b904c916f341400d88d3116e17143984d218e060d8268fc7130b7d346e17990709a2f12b47854d1582d635d2688c6ad0156149a67cc21719f1343e0e88fbe9a1b08e431b4d09891232b2421c017000e348a41ec341107116a63d9876a891312c425b8f0681bb)) (q (ReplayFast.packedGroup 6 0x8ee6e0860f0cf614dc62883131e6639cc53486eb047603cc64d84570efe1582484c9f90c3224244d6c5c90e61244e200834b0f9a27e44898a21135a1cba489c40107b60d2c390851d18be3ae450585c91225282e53a872f1415244e7028d131356244a702c9ab123d317e51187250e5617244d5892893f322544fc465f87ee197a399cadb13221ccc72289d08e67169462f88950e66284262fc4011ee116963e6819315e63d1c2d28193160e183c57e89eb0c1e393c3d4ceaf0f523a4a57ecd9b10f21ea60c582970bb61ea433d45a5832610042d28e4f13d516960c98adf0f9a064c1fb8a770e420f6c4d085a50a3a3ae45844a7588ae0dac11886ba918f181c3a248c5909e1b9c1618fc48b4f0fdc2d347a98be61ac43a547338732398232fc34b0b4f21e4719821f1ee916965838af31342344c56544818da20ca41d0cebd01d10e5622b84551509064e2d2802903260e543998ad6872b064c3d485a50052064c1d08a1d15f62bac2bf865f200e064e38d83950b4a00a450e8a750b4a00a42408ac9133629c457d88c7118a06bc1de87cd15d6135c2d3857f1d02062c77689e306823c8c1b082c31c0a064a240c0290b4a1c6c24083951439120601485a514e2266c57d848115fa0c4c3e68aeb0b4e29d67c58ad68b4f15fc2d3865f93c60d0441c866115f1169e20883db1b36062c3a68c5f0e9116962d2899f0cbe279c11c85a7074239aa3d4c1a11079197e80385a78052169c2408f028b4f169453a899f1fda2c122d2cf4b204e3eec1d087a90f9a20f4641818b033a06642f981610cbe1ccc2d2896d133223c44c28991027211542bf85a68b4b3eec2d285db0e1215fc7cc89d08b4b276c48f8a9f15aa08e409c85a49cc30d447308dc2a04f1ea4240871b0e9a0e547c5902712da26444b9834106c204e479088f08f531ea442750279c8a26ec7f689e8a01702a40e2500786960eac1b44d1389ae344a802c1391b8d395611883668f5308c43d444818d4a1202399c74d076a1cca32fc3f71f7e19f40d0874d0e361cec352865f0dbe395417f83d308521c5c0de85bf098612fc7bb8520a00708e47fec35f0e0e18ca7f8c34b200d3fb6189851d07b63a0c33e4feb8e9a3f861d78f5a9f8b183c33d4fbf8e9a19f47dec5510e913e8e30284e70bd915b62b4856c9f3308e41af4f93888e16c27b0c13908453d2e0148f038e9a1c6c33586af8d5e1cea776c34b1ef61ea61d787a89c670fdc43c8e55057100a671980289daf171c4e24ec18d6217cc73b4e55860a3b32719c34b1e051ba618986e908221ac41ed867c93c30f6c14b8878935b172449389ab875a0da24d4c54909f523362c987188dd30c4c37448a780aa070a451c33f1c651ee63598e78872b1d341a88401072a3a4c71587b90cf900a633387cd005120f61fb8ed68c33056c1ca46178b923952014c6690051064e7918049068235bc30c819284670ecc0c441939e961c2c7a081d50c2e046c0c94029805208cc7c58f35107a273c4e689d91dda278241ec23300523e2c4668f35107a228c39789ac9147228c776872f134d228e39789a8907b08cc7c588cd1e6a1cbc4d54233919a00a41de81af1f163e4c1198acb15663d1c5798b07107a11447a58ec10be61f4a119cf610b8a37bc7618a85153e261445188a709ae0d04392857f1b7e0d841af8f4b0e16046c09e823303aa185c0c94f939f163dfa7c2c89513fd3dfe56f8f71912a28420c9c1931fa21d8a7b0c72f1416280c7768a16919b00a44668f8b1d5e062c5658f4715e63d045834eb7837e070c08180b09d2b3abc75b8e929d0315fc7a04479804200d423c48cd80520e5446687310b8a17240ad890e919b3a4c757829703163e2c46647b98f7216d438c48cd95862b5456d887b89ae2332439c87b06bd1f363008e80805319a401489eb1f1600a4351cf350e6100a635180291b0e3abc7b846a39f162b7c32d8f8b00523abc6a040df88ce18ea014c6a90d4631f474a8f8b0e3a06847b28029088e119c06f87cd1ec23dc479a85a10afa15fc38c887306ad3dc632d8f8b107a196c7bf4f619f161f3432d8adf1a83284c39647cd9d2a1aa43518c7d03423d94014846701be111c7c5871d06a21f341d187190afa196c6a08adf0b423bde7b0892a9a83091439889ef8b8a127e2e4890e848b35cc56c40df8e261c54310861b1a82037c3a083d2805306847b2818b0d521a8c63e8f8b0e3a00a41228ef70c3e164c31d8719067e0d4424f84d30462196c7b88adf1f0a27bc4f089f1136215fc41c4f859b7e3c8c50d449f8b26149428f84450146127c2bc4f7184623dc47bfc7310b8a35cc5564f7194260d7c79a872a94271c943918a129ba71aa40548dd29ecb1aa401180a908e6387241eca2516063d1c41e8b069ec3171c5594f4795e615fc56f4f3593d627142e289d09d8728442e28a029a8306740458ec30446350477b4c7d8112023c06680db18f91f362008dc300ce1f34158c35707a508be013822f056203a206fc0df1ded03860888f988053033c07080290af2147a122c621048a18ea783c5490a9639da781c25306d53c0630986b30cf5037e06f82b89dff0de41ea81e1037d3be61ea83d7011a0d5a636c08b011a0f5a06bc0cd01ae08446364ef786ae00dc0ce8e5e9d833b04579435786ae0d6401b4ed787ae023476b4e0d9eee) (ReplayFast.packedGroup 6 0x1d9404d823f0c22113431850d3a0961acc69450d187320b52362c6c5195d433e04683051ded43360db8d0a91b314ec46c50cb81da01c2864c1cd01fa1e2a7decfbd0dbd431e18282bea18b1d4476a87489b2f365c5c281b7166d365e0da81b116713626148842a836733ac6c481b31b2d346629d8d18a18714ec10b8d19885e12ac7654d0b9a3206c468550c1895610bc85ec21b0a763b2a712c1b51c4942ee62682b684b718e412d50b9989a1f1a85bd051063142d63a186568b9b1fa42e650b1886614cc2474ec58a7e3b12857c1e903491f0610c82c30f811ebe0e587af029105960b28cdea157085c849490992120f4a0fbc0fd03ed42a61bc81df037d429e6da848f00230044852c0171f59412634e9048905703dc4158070a13b14ac2b1425b80ae096a84dcd9b0b854246300908d8a9213da478c8f10b922642844c69f1bb938be14b8df48d9338bc3648690a02f15bc80b508789ea17a2842c3971f2142061cb82d49f8b183c7e286329f83144c7e047cb8c021f2a797c5350a5e14f479742b385660a9c0144fe383ba022c0888fe2a0fb03fc842507b8b66313282dc05b20b541e63278c46a0eb07646b1506b8a5a33d2834c10d00c607bc8445065811a0c0407450638a6610cc2465059823607240ca422d85760adc1168690877f073c1df4c7b824631ea27cc53f0a26363c057802300a635dc27c4c69807a31a282bc1d902a1414e21784ab0b3e116a824c61d0d2541063638692a07b03dc038503187be1042656c76f00dd234e3118e62919314ec10b8eca914b08e4809401b8036234c4528d731191229645b86631149326638a83908eb332643208cac87d300fc3ac83e8a05b316403850278e9e1d1a1bdc34707ba0dea7e2cfc504620a5c16d50078d56354c31d4e638d42398a6aec1d31ab93bc63a88ef09bff1a6c6ff44cd815613326edc6ad1bb53ad63548eb4813703c404d4cb781de32da737c74d1cdd340e02f8d029fbb01747ee4f7b85da4302682c0f51a093b2e3208ecb19e13d2e25b804100dd33fe3df876f00da001c84944bd82d633fc2588f691052005400284bc86430cc419080e89cdf39bc3a24f3b8fca1b0a781c34f06d13bde08890249cf71d1c182862707ae04a40d346cf8d9e39ea776c57f026e168a76ec4250ef70bfc3bd4ed587fe0ff40744ec380f63a8e0ad81849c1337bc56d4db39b6632cc0b38e089d3f0f2432b4e978112023c2924e8182ba16fc64d85bc9ce7288c6f04e7182a60e42735c717071d22a608080b08fc71f8c074483f907e172c4544e619f961daa727c3a3135939067618a24944f11d45134e3383ba3e82706c19f0385381601b819d1df1380e14c8e1a9c030b0c2084cc788d2331a6ffc6c50d25350e045808d07b134e670182b6991f023c6474d259a4a3b746a182c71d45349669282c3059234e2692cd25058a3a7a3ffc4330cee19043ff48af833e22ba6ecc2f9056d37361a583689b37079409181609a2b079c7d04c8f887200da63aca390b8a290a630cc751b2e34546304c75991e31d40b88dd8991f05940b38c8e9a6f0c0c15f4d13888213da484c7170e2a242264dc54d0949317e1a48718825b16540964b05833617aa57eca7506d12bee21b8222951f10dc53a49f1936e0a644f84a75869a0d3c01b4a2788d2218a511c35306aa00da50cc5430ae5127e24f8a92862b0bd418a4a0d80be34da4cdc99b06f1282e77b8ade90c7218c1b5834d006d27e62ca83550e3116b679e85ac93c307140e181fb1f4126be0ad8ea50b82164c25249ad82b60e4a4d5ca7714ca171452d478580c21e124d4c0d501ca08424cfc2011bfd266e0f181be870f086c1c348af8b3217aa1fac61d0d420abc34983f5034222bc3a183d687eb0fd435082af0156093c16f49738d423dba1fac2af0c3a1a8434b86930a96373427b43f387e60fd2477c8ef0b8a172447648ef9302172c47749278b7e1be42dd4913852e134c33f4909888a0d5a462c503199d21fe2008f9e90f3090c1b3477f88ae1dfa43bc9a5047227ca41ec27707211ea6202819907a91dfe22a8a8e8e5f115c3974733a02629ea397c4551505197e35988c48c4f100c76a83d28c4b225450e461993523832194c757065210aa2d3c7170b59169638c86250c4d12066b989e480533e2c01442438486094401b43f187663a5a11dc59320b1064e118884e805308ec014819315ae0fc44f187cd15d6225450e86191c02248a1f8c34b0b4e0d2c0148afb133629c43e68aeb0afe26ac49185c90e561bfc1f8840115f90fc6397834b0e421f3450c836b04623dec0c58e81141a3ae45138f3313c214720c9c23b0052064c57f423b8f9a1ccc11d883d07ee320c766808b031606642f986070cbe0fc42408f8d1331120648486b10ea223143bf848110ee390c43f423b8e6616943e6823b0f52267c4b689990c1e15fc690813911e218644b987251add1ea611d87330b4a1f3443c87a913ce08e47218f3b1442172430c89268f53183c72089db0afe1ea44d748798476100443c89099ce2279a43cc5a50e6608ec2008e41135d1dfe5118e4313d108ee39985a504761dfc4b98619135a23c23bfc8950b4908ee39985a50f9a244c6cd818b121208ec577857f0bb617cc3a4874b0e9e1ac473c8b048477183c43c8297035e19ec35887470e9e08ec578857f15f9))) (q (q (ReplayFast.packedGroup 6 0x126c24c870d0e2212fc13e8289051e01642618115045e00da150cc27077e2ea20a0c001038a01ec0c0870f0906050463d85ba828300046cb8163094e00f4039876b1f6601ec0c48777036a046c09f81c50282167c4ac820f168e2ce426481c9099e2d32107cd0d054106d65c28b3705120a3c65b8b8705922e2a0a0c03d00e61dbc3f4871f0b9e2254454400180f6129c0ac81630e1e43cc87b90f50b9a10d42df90f102aa05ec0008c07164600f403987690ed61fb47d99063181215240da8b4302822e343138c7a836b15240818fc10ffe1342000c4350b9a01ec87a84a70b3e06d400080030012001c01e804300922ca45938b13163a13240818277050a2cb41078b1f164214b40de82e71d9603fc2468b1916663fdc3a18ff903a62c920dac70f086a16fc0bd807b036a2c8a313c99f03861c4439a85e50c4e27820dac59f086a173403d84a702b2058c03987690ed61fb43bb81b509a2307c088854311b615dc83181af0a0230847e08b4701da02620dac5cd0c0e10d438785bf02f6301c03d843502c6129c03987690fda1324331877310121dac3bb870f0b7e05ec87b90f10b9a43d4879871d0e3e1ce43ff80d301d6040c087820110d22b8423f85010a4631ec5bc8b4d172a06d404c4b798a5a15824f6c71d0e361c844f6813b12c92b86831842d087212342968c3090d3008402b827105291ffe3b487ed094e418c10780e90ffe302438e871f0872328423f85e5114d1ffe25387110e6a1e4428a81c30bca189c0d647918fda418c60444358b9a43dc03d81630b7206143ff859f0b3a275c253803d00e61da47e68fd92032016c24184bf098609f4144828f16f2308c5eb8bc117ee04646b1879110d203e410b82e7017e2e3c609902d212640fc3a1861517d630a482586770869275e25f8b268fff1ffc01e871f093a43dc25381630ffe01cc3b787e91a82173a434c1d71ac51ffe03d85cd0b7206140ac84a702c62c5c261827d05120a3c08c8b2d163e2c7459087ff1ed21fa40a688950b9d1ffe07f821705ce1c7438f87210f7e1f5c1308375164a1d0c59986e315c2275c11c831a8b9b01ec25381630e1e16ec2de817b0ae715cc591803d00e617343b745738b3e12fc60243f1898616ea193c70f0b750c4609d894c834f069c60f8c0509660a4c59341a7895612e46038293165105660d3871d0e221cd438d871f0e721c84387866d21e619741f881590b7a16fc64d8f6b0a9a00d40198437087a43e407482e3064e189c36786010e8e0ff47d086fd0606101c4d5820f0ae6216c72081c310d21b2c149889521f626845dc8bc517822e1c5dd8b75163a0c44042804b03a212e482d853717991b2e38687390d221c7c5de8be71812304487d86771c1110f60c08293030505660ac825b8c0e10f20acc15907e243cc0d386cf04b616e416ec7350e89096e0d383f102b243cc07483270e6a1ce438785bb19021b2c16e86fd0ae6096c1b9874685bb056416e425b806a1c3c2dd83f102b243cc074832702aa1c3439a8ba1088a1ffc12d83070e8d1ffe0ac83f105bb43cc367425b8a020c9c17186e10e6a1ce439086fd0ffe14640bd817905ba096c7334ba181d21c4439a8739087213ac31386cf0dfa1d1c289830707fa278446d8bab176a2e845cf90c117511b2e0ac90f301d20c9c38785bb02b243cc07482e30dc21cd439c86cf0c021bf43a3857306060c1c28086cb09fe1ffc0bd8179180e2c8c5fa8c1117a603dc25988d88fff2eac5da8ba1173e1ffc5d64c818e421c6c38f8f3502b639041a0815902860fc487981a70e221cd40f886270d9e18043a381ad07b606fc64087210e361c7c79a8ea392c204ec56f43f18e1e00bc06d88610b7e056c87841a78cda0fc403c80d501a6033c066871b0e3e26ac6ff8e411d4607c44cf84130e3e1c6c388873507b60f743a48601034e0f5463a8a4c834f0354068870f1bd6069c2df803310c143ee390871b0e3e3cd438e89a104722bfa751c71f0e3601e46ff8e41112a3a8a84cc5c515ad3a8e03c81890e421c6c38f8f350e3a2b7c57f859f027625840e280a101460a244d0847704722f021f8c20707e137fe1d18ea28d9743cc38687390e1e1a4c6ff86cb094a4264074506f8e3a1c7c83750f98e1e078c0ef85bc92ab1724492493d92aa04e449e40938e3e1c846358092925317244944233840608ca1bec3dd0682050c1be50f787463b0a87ac70f02b216f40f1818092b31c744ac50f18e2243c2879c70f00ca01a42df50f19a860eda877c477164d3efe02590529de3188c3494edd87ee3efc707867d0ea23b7477850ed8c461b4c34950db8cb6248c330892b0cc61cb437f90da9c7b0f7479b8411052e38f2875c1e50c0e18040748de921d30cb405082e09adf183c6b750e7861a3f12872c2991e65436e48787310c62111c86d50e38ea20fec70350dd8472221286dd0db0b8a4372870c2ab07b1437e369888aa1bb16bc48a4e739ce600da3bdc5510ef5436e2e28589122943663698e76a1af18243a450d58b22344a646c0f701f603fc64650cd80b603dc17287869faf103c1748fd6804f00d4016802700420ac285bd0b7209924fe2c488e582b616fa454c8e5127e25241d18ebe809f013c4544ea58b123a922f3c5e707b138963118dfe9a1743347128d0a8de31bc442146118592005c00487bb0eee) (ReplayFast.packedGroup 6 0x1c7c38e84770a02058c0768141097608bc0da8f5f041d08be387817b0b7d06d638d871f0e420714099c1331e6905060b18159002a111c076804b0ed61ddc3b4871f0e3a11dc2808c2d09660a241478141178e2ff4150809b169903b638f871d08ee14040ac801502c61c6c39c872120de015402b85231ed603b40c081c50b723cd409984bb175e2d3461c81cf0ded04ce549813b129503b60b1817b01da12ec03987690ed61dcc7ec8fcd0eee20240998b751ac6192c14780c7179a41f45dd41338c9e18f4325828f02662f446798c008267026c81a8b5281db18f402d8b7d178e2d34327864b051e046404080ed17ba30ec5fe806d042e33cc3088c58823b010c0ac8001002a058c08e813280971c7438f807300da12ec25980ed185a307c0258b4882833f343f6871d0e3619c431e809d20c6124c24880c90a7214ec00b9093028230ec3268bdc82831c7c38e84770a221f1461a41338e3a1c6c38f8c050ce211dc31e8133180e12cc04e807318161da42888790826718f4837864b0c9e015402b8c1117a62d0c5de8cf301da369208ec04300021c6c38f859f09722a746ff8f848087000402c804316462c9c2cf8b1d02b21c7438d86710c7a1c7c39c827d051e2c7c59082e7042e424c3dd87c30eee1fdc08e8133096a2cb40a08b1305c20b2404d8453132505062a08eda82671c7438d86710c962ccc590871f0e721c8454d8a9d13822a5437184a321ba2cb408fc9810af215c405282e0823b2c9c59481a71b25010e02c8b1d02b2000438e871b0ce218f438f84770a022c8c13e828f163e2c84173821721261eec3e187770fee026c589805500864024594405985122c8a021c71d0e3e010c25584af164e2cb4025c51908ed010e38e871f1b261244593842d08f9005638e871b0e3e00e4003803d0086012c0248b2716262c74338847720123d7c13b82850c7a14645948b2b163e2c84596853305ce12bc84a8492800301ec00081890512005401e80491639005603d816302b200040c08189074643c402c827d05120a3c0a080150cc6047408f84d10e3a1c7c02a84a7054211fc216871b0e4206d456f88d511a217444f58aff1606202c099875d046a404a0dac71d0c4a1c7c39c87211ae6279456c8a73143e43742ce8725133a35bc1be82db16020abc525411f897e16e44eb8ba91782309c0e78d04823b1c6c0c090f100ca1c7438f87390e42111c2cf84d1129e284456f8ad714ca274487a849b142643741be899114860b6c050885c802b129c08384c3099204740258014823b2c9c5d48bd717ee307c07a82e711b2121c6148449182500562cf81b516522eac5fc8bc317b201cc07a82e7042e0cf43b4876b18d23f343d98015023e0474849845f0c1a1e0a0dac59f020e10bc0da85010a26116c28d87e700e61fb48318b2a836b06d40398b1f163a085c68c8b330a8a15da0dac7690fda33d42948576828301ec000818900b20a3c144827d0cc60e8c0c090f1094e05640b18141036a041c264822f17562ea45d18b9f16362e742cf804b01ee0b9c10b8d19067a01cc5da876f08921fa45d385cf06ee1cb2117c107035e43c403284a70e1a1c4438781b1064e14042b48513088a133c0f287bd024608bc01b80390a3601cc5938b2b165213e483187ed0fcd146e3b4876b0fda1ecc27c8c1f20c6308227cc59f20a6116c2188c2a899f2e3c58c8b91009610d682985a900e50c9e08390f10e72363c05782c105b600e41938b8f17122e1c10b843500e62c6221ac7690ee21fb43ec84cf20c62e4c4218d1917350c9e083806503ca1ef46f484f9054e1f8a0dac15900f600040c483a300b20a241478141035e060487884a702c61c7438f873909a2015419381b503620a846b8885308fe034c16082db086a00f403987690ee21fb43ec8ae1099f2fe45c88fe7207e305221ac0650e7243ac58c42a18a0214541078b21165a2cac5948c8d0a5a3d4c831420f807a01cc3b487ed041e418c616852b199d083e6158c310a5a333a0dac0550e3a1c7c5d58b1b007a01cc3b487ed20c62b8409f8bac828306bc0c090f100ca129c39c84bf098616e40da85010a3e151c87a820f02820a8416d80a510ba1ef2107cbb317522c6c5d7804b041d0a860d88b19172a2e6401e820f8a5e333a0dac1af0e1e06d42f48deb041e06c458c8b93172a2e645c7803d0a5e2312107c70f0bd21c7c5d98ba9175a2e145d785d5113106d60d7870f1c4e3d442f587bd1aee050638d871d0e3e1c840a089d115be2b5c86e899082831c842cf813b17ee25b44f48313137504fe28a847e80b3058c253807b0002062409f803d00e61dbc3f4876b0eee1da43f68059038a06043878289051e05046cb81e51bd218042f441418e720b8401e84a70e3a1c7c39081410b3e173c49b895121ba24ba0a0c1b5041e03b40a0420f894e2d1c5a584bf20c62d220a0c099214205020dac4a7178a2f0483184bf041d05062538bf717f6132425f90630a0a30b209fc1c50e3a1c6c39c872116362c4c3318289051e06dc58e82e1164224c41648d731265016603d800103120e8c0c084a702c600f4039876b0eee050402c8d97036a04fc144828f0b72083e5a48bc321422fe209fc03d094e01cc3b58fb3023604fc28d876f0f6207141508959097e083c5a44059838a43c4032870f03ca31ec3de81230b76)) (q (ReplayFast.packedGroup 6 0x324466f4b7d99be09d466b4b7b8ce60afa143c28719ad2de63f987f51ed23ec40a5810b8026424a031c063021603a25bac1cd05d220625a9c43b20b91fae10b82e70a5a018407f85510a9633b467380870fd633540e78b519ff23fdc58090628fd7021c29680611602418c3fa8ff71f623fe413081d903aa0dbc66887eb19a52d2e5808cdd01fe00fc03887690fda237c677854b20c6339a59bc2c319b5264e29c899319d92cce07c8070963333741468cde960312bc6754ae185860c6a567c38519bd29ce1c08cde942702146984a0b99b640fc66949539376254a4f7c6410a763fdc80a848f13af005c67849bb81fe0bd425888d8933b144476249938a6614b46738ce9011e41a24b6c5e51eed2566173805f1f5a1e247d282150436204c1608cdb0d7a40e43e386730796397a4a9cc3f050f0a1c66f495199a224ee2dc8cec926f35ec66f493199aa04540e68ca519c124be668836520e1249640d8cde922b103c67048e984ea337a46fccdd05d603fc25888d911a33364462c27d19bd22a60f5889902c2007c67584af096633a46be8c3e9133337c0bec17d111b30fc42ec4b319d5206e0e3881b19aa04bc0bd81250246334c0e98ce108363acc069840b1dfe083240dc1c70392073c0e68cd319da33846cd816302fa16e461f8ceb19ca12cc40d8ff7202233f240dc5b91036336c6cd87c910ba3364183827504f20ecc66b8cdd0816086416183bd053d21762dc881b19b633946cd817d187e33ac259816310ba21a63a18cee90bb42f4621800916f5208e6788ce4903b0a4c66f480b85ee14c425285b90c7a33b40ed86c11b5e203440e47ff8c8210bc29d84948fdf21842bc47e781fe14c437185651da60c6a3f1c4bf1b011e4605081c48def1bdc65f84b11e551bde25484ad19991b2e505849f893e27bc2e589148ceb172456b46278d4e0cbc0ac46258b6608a22e7c0f5201d1736590840f164916a65358947027626f22cec8f1134115ce3a790d68ad3342c6c8451b8a3636f42838ce88a3714242818ce689f30f04152449b81f2332c24d44cf979200045ac44c5959e2c2a23fc53108fd04fe02a871d0e3e10e409f449b8a06427223fc0f90976159c82a806e88bf0154837445b91d2254c09c893a87e704a40d243bf827638e20e0c61303810e8613789ac86fb07cc0dc40958532023c044808d0116025469a8d0709ae063444641b398ae06ca1a2c089011a42b2193c23300fd0c96047808d194d0c56044808d18b90a863548c7d08da3a5a132c08d0116384a11ac4330a661252119c08d01163c3a117cd550fde3272107cf6b0dea148a0ffc4711aa63ad20c4c0330b2e17bc85785e8820b023404781a8815f0abc6bb82df020a02ba0bcc621048e3ad20acc24b05b504c61a2813106c1047e81d8822813b02744ec411d8e22350c03f40ed8cae19c204ec457139d01ce07c80f717f9010e828831c802b0c841d040018086000400a813900e601e686d892480e7010c0008015027235cc38d892a809703fc18c40158e361c844f587210b8a172400a88f480871c7c000871b15be24542e5849f0cc6091200ac7210e3623f43318d7311f5000602180010766005403d81851d8643c2021c01500020ecc03d90f30312081c39a804301ce0c9476a84248087005403d804300020ecc0c28189040e43cc0ef80e90e1e181c2dd4043802a00041d9807b094e058c2b9401580020ecc0ac871d0e1a1cd438d8739002a01a4021807900ee41bc26286710c960a2c14884a3085610940ff820306e60b6c34990230a4e389c3654043876608cc0c2818903be081c6ff85b902aa43c438d80690e3a1c3439a87390ce2193c325863d094612842bc80e9064a10941b983f30d2606946208c0f17a630445fa8be7171a302479781d50629005600083b302b21c7438d870f180e19c431e8043002a0624591809d18161f142dd404387661cd46c4870f02f216fa000c043000201dc025906f0e3e1c7423e8439052610b40ac871b0ce20a2c13f82910c7a2ef45e98bf5180e302410b82e70a66424c7fa84948097010c14981590086012c60284ab096a301c2628c0a8097010c02582931809012e02180010e221c6c38f859f153a0a4c13f8f9b1f09010e0b1804302b2000400a811d0096047c0da80730ed23f343f683a30e3a1c6c38f867104fa0a24147863d01da083c2cf8f851539083e31e8c1f17ae2f04325820f215506d625c84bb1845047e0008043023a012c0ac81630e3a1c6c0da811f097219c4327864b05120a3c31e8bd718522f045fb8cf31f6a19d208fc16300860564000801500e61da47e681b50a820474025871d0e361c7c39c86710c9e192c144828f0c7a08bc5eb8bd10b3e2a6c52b8313023d08be38d871f041e424c13282171782167c44a8a9c841f0bd41738c00836b0004021811d0096056400a81630e3a1c6c0d380730ed21fb47e6867104fa0a24147863d01da2f645e18bf90283085c099c2e7212503b66c9849309222f5c06480172125012e0ac80150e1e03b4025817b0f8a16f2025c71f0e3a11dc28c8501088e058c09984b30282012c5d58b490ed61ddc46f41418e3e1c7423b8519038a0604288850102c61c3c2a085b921ea17a42bc8de901d6365c036876b0ede1ddc3d8809916720efc5a841338e3e1c7423b8519038a1c6c390813281db) (ReplayFast.packedGroup 6 0x13fc0b58ce7209a398464e4331966a31ca169ccd905da336c06180330056009400f82f519de00c459a868b1bc5030e66c82e719ba003401582e301820bcc670802501d20bb466d82f519de00c459a82bf0f8e1a2c19889f90815030666c82f519de152c673854f19ca10cc2a88ced05da336c1738cdd05e6338406180c105c6045c01886d705720afc16983bd079e335c6698217193a1e943af803f18751ebe34587188f3f152c3448c408beb058c02d852f0be603e40068ceb06ca05dc2fa8cdf19aa334c1c1841b2042020c01981171d66034c087840b19ba0ef46d78811101a3f2c3c390cd193a0bac66d8ce71afe33ba2fbc0c503b6206c1c18ce0897b129c29780f9101220542b085011ea212fc2e98ce3097a17da27ccf6b187e14bc07c84bf19c63d2c25e87690ee6084c40485f71f02174c2808f50897b129c07c81d903aa076c6688cd319c217d47a58773101213e425e45f582c624da27cc52f01f23d2c3b48773042620247c085011ea2174c2fa447f80b614bc07c881910063e0425e85011ea2174c69f43ed8a6214ec29b8ce919ca339c0478f2480d733540e5836f01d6033466e800d00d605ac08a8cdf07023384611840f07da1f7c808827518510bde29882f71ff1107e40a87f719c6107c8358ce4883f129c07c847f19da14bc0e785610a02107c7a8447f99c6131c27c8c3f19de01040bb86e308fd13e625381f101f2154c2a78069061a131c3258c47187e045467181771e961dbc3b987b1101212f40478931194a24540fc44bd81f2154c673851b0a56158220fc5d30bed097e17f902483bf03d40bb806e82db3ec4643400d9876003427c8ce9097633aa006c4f919d203e4006852f19da05b46348c3e82db33ac4628cd909f233a4006852f19da07bc67081ed19a20dd40f18cd503d2205c07c816d16321eba006c4f919d2071c12f8cd5001a33840f581e703de334440b8ced03be052c3cf88151b5d077e0b68cea801b13e467480f903be003461f841f04be33544628cd900be071c17987870f6212f46688b1912c607e258cc40f1631258e61c8cea897b231466c84f919d203e420f81c705e6423a20fc4f919d203e44628cd90106030466981e503ce33440098ce0801b097c66a84f919d203e44628cd9097a020c001800d19a607940f38cd119c205ac6cf841e897b097c66a84f919d203e40ef88c519b2071c3c082f305ce338464880750ede1ec420881f884bf13e467480f903be231466c81c7103a07740f08c3f19a6338404182f30f0103e607c8c3a83bf30ec0ef88c519b20bcc12f8ce11922329c4b141df8c7a077c67280e5097a28366238ce2897b010463e40cb8952032a0efc4f919d214b425e8cd103ca334c04181c7118a336402f81df19aa03f40f58ce105e61e1c40681ed0f5736bc67644bd89f233a43d58cd50a5a03f425e8c3a8f5713e4674852d118a336440e81dd03c230fc6698ce101f23d6227ccc3b09f233840f081eb03ce335466888170f561eb67b488288f5713e467081ef19da32440f58cd103ce205c0f08cd501ea1eb45068ce50f56334c04188c519b2017c0e3876f209a335c61a87868f5714f429a8cef0f56339a61ac8c519b20b9c65b4a0d89f233840f38cd30106078466a80f503de33b40f58cd1102e32444628cd9038e14e46af8a0d1ed233743b7904d199d1eb625384c919c601046cf8d5e89f313e45f547ab887e360227ccc3518b233440ef8cd501ea071c20781f918b233440ef8cd501ea0794669808303da33b44628cd905e6017c0e387ad0f563ffc40c8c810a7233bc27c8ce499971b946d44c59986a231466c837505e6333462c8cd501ea351419e8cca999f0a1466b4ccd8f3a3ec44628cd906ea071c68d8d8501ee332e66b8cb7850a3372653cfb700e932460f081eb19aa05ac6684c7d986a231466c805f038e3f540418cd303ca079c63e4c8d989a0afa634c8c519b2071c0f681ef03c633446348ce0990302f406488c519b2071c29e8ced03da07bc63ec92f19c131ee15f84ff077a3b62634cda719a913e605e80c9118a33640e380e50be614d4673843f125e07946698c411afe19cc66d821b09f1317607b8c3a98b3077c0ee8cd11cd2334a4b1c1e103d6079c66a896319a129ce5398ce098af364c6714c3b903a30fa61cc1df187233523f9c80d0fe530e666f8177052630fa61acceb06ca05dc0ef8cd4985709f466c496392c6334a614d04d19ad09e613c8cde984f03e482d4c2385d20bdc66e8cef0226151483b4c21821e3fca600c52b0862137a5fdc27b19b92fae66e880b851e337a360c3c1032d07d667786e30a6203fc31e82e301ce12744058cd100ba075c0098cd90602336c62588130d81004e0eb805d06ea07d47fc900d202a004c13341f5801a003c0fa4bd38dc603fc17183070606336466d895319ae34a47b98ae0901712844054bd185c60bec17e8cd919c2086c1ba82670f3632525d9ccef01ce034c298853b0a7a14dc6748ce519da339c24e8bb31c4a15e25d9c6011eed2e9e0898ce90a5a14bc49d8ce497473ed40384ba1966a14b42978ce50c4a33b25cdc16302d62e660b08cd0830333540c08b938b7233b429781cf0bf52e4617282c3216e34b414f4b8f966a04a438c8031060e194c5398270971b129c0758ce9028e043466a8c3f19d62e2e0bb8074970b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc678438782a6048c6698083017601f40738127024a00cc59a82e30673129c7b342e38f02416c31e804114190ae61e78c5d1876054c02f812319a6020c05d8ff90b72339442e89ee82a701f4069812319a602ec012802b017207540e98ced19c2329440e830719de30fc66c85b919ca217446c407d8246334c1c38ce500fa075449d407d80560094006807d01d20b8c66a814702a633bc6108cdd0dc614c4075833919c20ae466c812319a6020c224895885c7054c67783cf0246334c0e4844905c6339c0a98cef00560094006807d01d203ac15c8cd900be020c05d8117006600c43c387891fa2204c50986c319b619cc63d4449870e339403e812319a6020c09280bb006618f42528f79094e311c26184c719da338c674847f187d0e1e0a98cef00560094006807d01d203ac15c8cd90246334c04180bb0c8214ec1c38cd5039236d43294377802e1252171c15319de00ac012800d00fa03a4075833919c20ae466c812319a602ec29b82e319ca19041c38cd503920dda1c3c0eb103a051c1c1cb0111b230fa171c15319de14dc0158025001a01f407480eb0572336402f812319a6020c09280bb1ef233b40ea82e286ef020c7d490a706de22a20a9c02b004a003403e80e901d60ce467082b919b2017c0918cd30106049c09280bb00662cd43a1871919da07540a98ce70a6a0b8e2ea8d3e82a71a243f9407d85723364171807d19b6086c294833919c2017c0918cd30106049c05d8117001a054c672854d0a8e153c67685f119ce33bc0ea85d51b6219dc3c4878b070e1da43b088371f6220047708377112e31e44ef4153870633a415c8cd905c601f466d852900be048c66980830176054c67785510a9633b467381d516a1054e10d85290246334c05d8cf10c821f0c50987f703aa054c67684330a92339a1c1c2e300fa336c29480d50672338415c8cd90246334c05d802b0a8211242a18ce519de33b432081d514250b8e40e8c3f01ee2faa03ec5290672338405d807d19be0e0c40d407d8a520ae466c805f0246334c04180bb0f0e1e247fc878b1fa23ec47fb880105c633bc03e85470a7e3394674864113ae054e2948b01091d01f60918cd3010602ec29482b919b2017c3c38fd10f1620041718cef1ff23fdc06a833919c2045c00f803119ce0e1c15f83bd193a33b42a6854319ca33a4320843320c2123c61f84a71152054c03e438799ce33bc29480830176017c3c588011ff240447fb8789102619cc43583770baa33b42a6854319ca33a432084330d7a123c2ad84de86ef14a4019801f09c6138421984310a023394671854d0a8211ec6768ce9094e130461f85f500e90b8e29481170062153c2a8854b19ca33b467385d5193a10cc17143398572336402f812319a6020c09280bb022e00c41ed81d3089e19243df8fd1067214a42a785510a961e2c6728ced19ce20042ea8c9d08660f0437a84e286731efc7e8844f0c92048c66983db05723364093812500622cd419c863d0ca2339446f81d30176045c019821b0782284c69481970a661eec2e98ce71ffe13fc33982a4867300ac012800d01d21efc7e8844f0c92048c66981d307b60ae466c8127024a045c01980310fae20441bb8ce70fbe0ce47b18cdb0ba61b021bbc033089e19240918cd303a60ae466c8125024e00ac012800d01d21f5c3df87e11fa20f6c08b8031166a0e1c19c8cdb0782357438c819706ee0dc462a438780be2cd433987190d160e1a408c44f0c92048c66982b919b200cc09281270056009400680e90fae1efc7e883db022e00c459a8ced1022339c64e83c111bf336c3d783389023334c3ef87f38bd613fa3efc05f0ce61a341c3c38719b51f5e59a87d719da14d4673879f8f3e1c623ebcb350b7233942968ce90fae14cc67347d7902215bc47c47bf889e19240918cd303a60ae466c805f0106049c09280bb00660094015800d0ede1e1c29480e90fe633b43df852d0b7233923dfc033024a049c227876f0246334c0e9808301760ae466c805f0c921e1c0158025001a14a407487f319da1f5c3df83db00622cd467481472116335466e840f063a1b843ef8ce50a66339c408863d1a52336c346833890231b7c406c6890e311f7e59a87de8fe72cd4297853919ca1f7e3288b8d19511926012802b001a03ac07c80e90a8a33a2227c12319a60ae466c802500560034677844f01d603e40748ce90a82150c29f8ce519da339c2ea86488deb19cc19c8cda8c9331143f98d56889f33bc0918cd303a60ae466c805f010602ec22783cf0f0e3fe44068ff70c9233943208653a14a1252324c12319a6074c0198025005600342dc8ced1aae36bc2e985d519d2339c37a856d1ea1113e31e8cef0246334c0e983db057233640938125017600c459a87190c460ce466d8a13079f0494091853d0a7633b47bc8ce486730f5415f42b9959e0ae2198c27b11bd0b8e27183bd16f50ae60938125006209c459a86490e3102ee17182b919de00c405d83310c9a09c2198c0bb04f233741748a72864700c4227868913f10ae615c80ba85a70f3c66942b985d62fea061c3390dbd03063298718817702ec17181170066007c012802b0062003466c82f505e60b9c1768cef19c2337466d80c10efa018c66a8c3f01860ef41ab83cf19a60b4c15c8ae50646335c3a186df19da0cc4093859919a2) (ReplayFast.packedGroup 6 0x2c0424640c399ba317403e8cd103a202ec041805d032e1e2c40a88c519b2030c1ba8ce1029a33bc3a18ced00fa33440a68cef03a200cc59a873f0bfa174c2ea8ce71cda13fa0cbc07d19a2231466c80c306ea33840a68cef00de339429c81238e8633b2061ccdd0246231466c806f19ca01f46688025005600340cb8ce1018614a4296899301d2051c61f882719a9030e66e8c5d0185065e0918c5d118a336403e8cd11eb201bc672807d19a20094015800d0a5214b40748ce9021a051c61f8d4519a9048e62e814d19de231466c807d19a207440378ce50176045c01980e706160c146708cdb06ea0f0409180c3032e14cc2e98ce70db213fa0a6c8c519b201f466881d100de339405d86410a7605341178cdd18ba0ce41ba826719c108be0a6806f19ca231466c864100fa334417c8bd119b505360378ce5118a3364320807d19a2045c012802b001a05341bb80eb01f231740a480e919d233741ba85430a7e338466f8ced19ce1064833822e86ef01bc672853b118a3364320807d19a20744041805d01761e243c58fb10fee0dda19cc06f19ca14ec03e8cd103a202ec04188c519b219047d4414d80de339429d88c519b2190403e8cd103a2020c05d836f1f5205260378ce500fa334408b80250056003407580f901d233a42a1853f19da3314673412d8c9a33ba061c07d19a2020c0e8811701764032037c14d0186207461f814d0c7a01bc1b7807d19a200cc59a8375025a338466f80b903b2072c0e8814519da3354669854d083604a4095903f19b634a47e68769067201d2096c0330056009400f807d19a201bc1ba8ce10176053431e814904ce0dbc0068cdf070e337420c840b06ae3c9467480f91426336c81f812c870f02ec62e8149029a18f45098cdb00fa3344037837519c2099c0a6864700de0dbc019801f004a00ac018800d166a16546f1840b217225cc15f426785fa0c0c66e8cdb18ba284a0a4cc3b00fa0d9405e80c7029a18f403e8cd10176045c0a4814a84bf33841b98cda82ab01f46688025005600346d0811319c241dc1ba8cd8829b00cc0aa84a5029a130c674414d8066055425284a700fa3344012802b0aa603e40a68ced04be30fc1b28267018e072c0eb81d119aa3384669877d19ba12fc6718f4b0ee6202419185630a02322428d43238dc621a2143c04101f2126c2b18ce70a023222133c03302aa01f412f8c3f06ca03e425284a719a2045c85f425f80660554227414d81f200cc0aa84a500fa33440ec852f029a131c61f414d8066055425284a700fa334405d8117029a052c71a8f69000632b20a6c07d0299055603e8cd10176045c294854d0a8e15046768ce719d2076404380f91c6a053640e8365187d01be03e8cd10176045c03785290a9a151c2a08ced19ce33a40ec808701f24032037cc3b00de337462e803302aa129431e807d01760d940a681499ed233fc061c64f19b101be0378ce9006605542528025005600340a481131e4a097c3f88bb280df00cc0aa84a50c7a01f405d80f919d6207461f8287029a0d9425d8cdd0f3a3da40618fb10ede3364037800704cd0a1e675807d029a3da41b284bb0ede0ae20aac07d094e05547b4876f103a30fc1438cd9018633741b282b998ba01d2061c02b001a2cd40a482fb20ee3c941f680c319d10a1e40e8c3f02aa3da43b7879d1f62129c05d826d050e337405e8148850f129c05d826384c601c2136d03d04c7001c1304155903a30fc0a6c07d19a2045c1b2814c829301f4668805d0176045c019814905f60bf417c8cd919c2336c0eb808504c63fe407c8ce90986129431e8c8502a71e6c643414980fa334405d811700660094015800d166a03a403180eb021e30fc66a816b039605247ee8f690106000c3b78cd300de04a40958338824f09e466c40c38a5633bc67386550646030a092c27106de3252091c7a5202a086c1ba826080fb02ec08b8033166a048c092812719a6020c03e815302aa33bc17f830b060a0c2466e8ce119b6336462e83c100be09b467285b919da1e7c6738c9d0a6a3f1a136c07d02aa33bc17f8cdd0246334c1858ce1060a336c1e08c5d02a602ec66f8293187e09b40b1817d02f601d466a8769081e1f6c1f5426d80fa0554677830519b6034c17f8cdd0616338466f812319a60f0462e800d0512335c3e0840d081e084466a415580fa055466e82f905f6336c66c826d0f760a1c31e8d28850f09b43dd807d02aa337417d8cd905f2336c10d882300fa055466e82fb19b2017c0a9812319a6020c05d826d079e410c07c8ce901ce00cc26184a484db048c669807d02aa337417e8ce105f2336c1e082fb19b2086c0a980e70176045c0198fff1f960a940cb86730cee174c27f8ce682ab0e1c672828719b2207461f805b0246334c03e830719c20c0466d83c118ba054c07380d3010602ec08b8033001a09b41e784a51ff2122c0aa84a7202206bc6758075057205dc206820919a90e1e1438cd9103a30fc02d812319a601f41838ce10602336c1e08c5d01a6045c006853b091606bc15c840d081e33542258cde857331743e08b7c850f31740a9807d01ce048c669808300660ae4676853d070e30fc2248ce5050e18f4227c4c709490a1e62e828688933174320828799f20a1a1c3c15300be048c669808301763fe47fb87891f620e1c672864106ef)) (q (ReplayFast.packedGroup 6 0xc1c180830919c2336c67781d7010a0bda0b6c28319d9053e0b68013001a337466f807d02c60d941c2816080fb09d466b87710fb21da480c8013032e33840a78cd1070a207c03e81cd19a9053e3b49019032e338413a8cd70ee21f647ec81d700fa0dbc0a7407d81d6034c03e82710f1e2e8466d81471b1a33520cbc0d304ea335c075800d070209c43c782151722336a0b6cb7d02cb00fc075807082ab089c1c4827082a7004c0b183652042337a0a8c2e718ba004c0069011202a01d4136816306ca05361b78160829710dc62e85670dc61f8c677414999c6010425d83230936339c005c77310121da47ec84bb05ce317459a85471ed6311c671841f097a335467685b90b6633441b2811719c20c8c0a487950296337c00588170e3225b434290b28293031c0e8828719a5045e66881d7125d043625984b919ca3d3c67140bd8c3a18ea05dccdf1856202c66e8cdf0176335462e86ef0d62154c006805f05ce0a4c1448c3f19ae085c6758177067a41341b787690ee240647e687d9212602f4665863d19c21d0c5c88ced19b600b44218ce681871e4c66940bd8d620c2c6658ce0817733ac0888c5d0dde151405e810d19b61da480c80c319b20c2405d410d903a30fc2a28013166a043403a807106ca00e4020803f025e338c66b837f099218e47c58556821b12e42598ce319ca192c62340c3802600347e68d291dc218f41b7812f19a20dd4670830b08361b7c3398f7a817b207461f81110dde1514006808d060a433c7f98069116e33941b2807520fe418c67388430d1a18f44ce8c5681770034033864d20ca09dc36f8cdb19ae19cc82540b9886e1f8a03ec05b0f1e087466d8cd7010a0bbc01f8fd480df1a84170406b88661252031cfa119a500b60e78ac0804b335461f816b004a030405e80c700ce346c66c40258056003401282ff211500ae009802d003a00bc0478ce70a66339432584c30445009666a8c3f19ba0094294800d01d200ac66c874300d633842078c3f02d602f406488e919ae193485b878f166d00ae6a280c0804b0c241858cd91a8a3382009cb35006601bc672806319a604a409580130a5214ec29c853319de33b467385e5101a13fa009c06319a601f466880bb022e0094015800d029233b400980b919de065c2a880e9018633a40a3909f021a335466e8c3f02d63592061c06f19ca2c0405c8cef029233b440e8c3f00fa334405d805d002605340cb907303ae03063a18ce08173004c0a48ced004a018c66980b919ba427c674806f19ca030466c814d017620741c140b980de33940608cd90c8205246768013029a01f466880bb004a00ac00881cb19aa20746648c3f137633a2009c0c119b201bc672807d19a202ec06180b902a633bc320801319c20bf41818cdd19b62f4c6948ce90f861fdc62287ff19ce3d3467140b981ce030466c814919da01bc672807d19a2045c05c80f918ba33a466e815505fe0be40a88cef19b61e74320816c82a7030466c807d19a202ec08b830b060a338466d81d706ea420a061c0c119b20524676806319a601f466880bb022e179467380870186054c677830b19c2075c83641538186018c669814919da179467385d3018233640378ce500fa334405d86410026312467086770606336a061c0e7029233b403e8cd1022e02e407c8c5d19d233740aa82ff05f205446778cdb0f2e1fec0318cd300de33942e985e51ad2339a060c81d187e030417d8cdd18ba01f4668830719c2075c1808cdb010a02ec06140c1829233b40318cd3025604a403e8cd10176045c0188b35029a054c67780c1032e09c41b7900d03ae2e3c670415382a609fc61f806f066233920a9c14919da053403e8cd1004a00ac0068ce91992150c66a80e90396043461f816b029233b40318cd300de339403e8cd10176045c71a8785010e12b46738ce30bca3d320a6c0250056003407580f901d2150c674414991a2052466a814d19ba01bc672816519de190403e8cd10176337c0a980f50345054e0ec80108293053466e806f19ca0594677864102a601f4668800d04ce08bc0a4836f06ea2e14670415380fa334408b82f905fa336c670837502a6415a133c16519de053466e806319a601f46688117077a067413382fd19c20dd464b848520ad099e0a68cdd021e01bc672816519de190403e8cd103b2018c66980bb004a003411780f9029233a41ba8fe319c2337c67384191aaa08240b18b78845f01bc672816519de190403e8cd103b202ec0084165829a337403e8cd103b2018c66980bb022e003417f8649032e38d4806816502c60dbc1ba8cd519c21074087840b033a08220cbc06319a600cc0188085010e336c0cb8ce682cb053466e82ff0c9201f466881d90176045c71a816b02ca068e1468c3e829b30ec62e807d19a207640378ce500c6334c05d8033006200443208cef029a02140438cdb19ce0c140cbc54b0d1a0afc0d184fe829b01f466880bb03b2030e08b83651c6900466da80110929018e061814d19de01f4668808300de339405d80250056003417f8649032e03a4031810f022630fc66a8ce902d614b46874197829a33bc03e8cd103a2020c0378ce500ba02ec294854b0a8a1e2c6738ce90fee08ba061c14d19de01f466881d1010601bc672805d0176337462e81970f161fdc061854b0a8a339c674822f8866) (ReplayFast.packedGroup 6 0x338a008c00701d6033c066881d187e004c59a811119aa05dc03a904d00da043466b803909423e3a005cceb103a30fc00584bb002233a2005c00319ca16e46768ceb103a30fc66e802b19b2001c0758151100a0044674852f0ac2159c0a585550dc6338c6738cef00c6192c00540118426000c67285b919da33740158cd905ce207461f800701d6016c0888cd5039e00b467385fb0bf214f426185d319de3dac3698f76800733740158cd905ce000c3b487ed1f9a004403281232126005c248406580061da43f6801119ba00ac66c82e7103a001c7e6801319d20454296848d002e09841b7812f19bd004640e888c8007207461f800701d6004c006800302c2058c44c80748007207461f8cdd0056336400380eb019e03340098b3506de000c67685b519d612cc0b2807100ea335c02080f904422d4c671400385ce207461f80070a72000c0e78cd5028e2c0410a826d0012166c3e14003800e03ac40e8c3f00b600440918ce90962000a015c013001a00ac5678160800741cc00182148057001c0698b3502b600ac67285b70452193c138402b82c6001c075881d187e00ac3b4904d16f900ae0b18cdd000e03ac40e8c3f0fda337c0be827519ae413403e863d092614ec096400797d631740328ce5005602ec003854d043a33b2003c00719d201946728069103a30fc5f588c519b23174006814d19c20dcc66d81490c7a34a47e6876919d6054c6dd4149829a338405d800719d20194672881d187e2fac4628cd918ba060466881d919da33ac1b284bb00ea311c0a44181829a33840038ce90056019467288c519b22fac62e881d187e16e46758ced02a612ec27c815119ce20142b0814b0aa9053605d806504c6339205dc00719d200ac0328ce500d22fac4628cd905ce207461f8c5d002600340a68cdb0176338c02084b700c6416c3b48087001e3f341098ce704c2151c1b7837319c20dd466f8cd102c204bc0c040bb829a336c046800719d200ac0328ce500d22fac4628cd905ce207461f8c5d00b6003421b80bb1ff2021c673854706e603a4670830503ea0194672808719ce151c62340bb829a336c046800719d20194672806917d6003405d821b094a0dcc0748ce1060a07d210dcbeb118a33641738c5d103a30fc02d802b00ca33942a38ce7010e1e2c40a800719d215343d5414d800e33a4015806519ca2fac4628cd905ce207461f8c5d00b602145098c4b1ff218f4409901100c6338c21b80bb1ed632a46738cef0cee1b8c35f40bb903a30fc5f588c519b2129c0a84063808212dc599400781760194672854100d2207461f8beb118a336462e800d000e099c1b98cdb00c618f47a78ce3008205343fe9011202a01b40a28ee0829b08fc0328ce50a82018c31e84a5085a08bc6738cef001a01a4003826706e6336c33b802b09be140477d4063845e339c677806519ca15040068069047e001c133837319b619dc4628cd9043600ac5f582e7002634a43dd87c31ffe1fec3f282a50d7a0ef437085750a0213842e9818f00c5001e1178ce7010e01946728541005601a45f588c519b20b9c62e800d029a284c003825e829b2fac4628cd905ce31741178ce7010e207461f802b00ca33942a082e30c7a0434675400780562fac4628cd905ce207461f8c5d00b6004c0068fad1f52001c1b783751faa0534668426799c2098e0eb81db12a108fe03284c319c908be0328ce5045e0194672849d00ca339421f85410fdd03e6009800d02c605841bf8cde8057019467280f919d200ac11f8cef0a6e339c117c4c31ed503e61178ced17d6231466c82e718ba207461f80f9022e33840328ce500d214c42958cef19ce023c652423f801a01946728069005633bc29b8ce71fca14a45f588c519b20b9c62e881d187e03e408b8ce106e62eca015c22f19da2fac4628cd905ce317440e8c3f01f2045c670806519ca01a40158ca4845f2fac4628cd905ce317440e8c3f01f2045c670806519ca01a4006852f0a7a14d46748cef19ce0c2c7f240f980ca33942dc8ced0a5e14f407c8ce8828b0dbc009800d02c605145cc41238c8203e2032c81d187e21740328ce917d6231466c82e7103a30fc62e88d901f302ec677406589062fac4628cd905ce207461f8c5d001a26ec07c84b10a5a33bc3ad863d0246336c046830501d20194668822f047e021c4168dcb19cd08be0eb826719c1048e4628cd9103a30fc5f589bb19de120c07c822f19c20c2c131826719a2382c0458cd303aa048a133c1d90245098e4628cd9010a14b440e8c3f09622fac1738c5d047f016c839422f918a336410d80850a5a207461f84b117d60b9c62e805b20e614b440e8c3f09622fac4628cd905ce08bc13087c31f9a1da481e80090b3508be0eb8cd117d6231466c82e718ba0dbc492421d843a337a113c2c10635088e1728ae0843b17dc0ec8cd0842b12c459941a3973633520cbc217007e2ccc11f87b70ee1053e01f8ba2829b058c0b041258a5a12a453340f999ca336407c8cd7024a33bc4dd8c3a81f30b9c03080f90a52254c677854b0aa2339c676808708662c047e48013001a0764668881d187e418c3fa87f71f621dcc03a826302c60532092c30d0fd62d2c61f406784f233ac25d854d00ce016c0068b3519ba16e43128cd106ca0ae43b490111fb2065c0928cd30116053c074419781f2))) (q (q (ReplayFast.packedGroup 6 0x10cc830826319663bac08087e6801319046798fcd0ed2098c004821504c1098e3208cf30f861fdc4128261852232ca01cc0390dee12cc25784ab197900e601c8261097212d466042619e4e12ec65c403980723ca212fcd091e2108fe39686ff07c908f618786b90dcd08be2d087050c6108a67a280288443062c6c3421d873a05ae3a8816a84371c74418421387f610920fbc26b04de1b7a0fac18d0bb5075e1378e1483a31c743a941cb87ba14741bd88211e6d00e601c8f2c82631aac1958e2281031aa427584670a49017e10b805f0592011404087bb0c221ddc3b2875d214204c411e41c98c062c120d1c6d3195e1a6435083c883270ec481941738eaa05ca0c0c29502fb0c1c138417387563d6a0b6c60d106502fe1fd80be82d705143a4416587ee0514641414d840e053205ec69d017901f6766869307b601f20a9c6011b89054630085911d55053619a842a829705cc0fb41499daa15cc36741478db61d120a2c751084e10943bd874680d301a4547412d860e3b1a093c45b024e04dc09d88fa824f246409a89d48167040c05941238f6a1d2208bc4c31df5043e256810e80a7014c0e1410f9a3a418a086c2691f35042e14c8f0081f3081c7ce40eb874609ac1fc89ac819f0ebc80040c78d8e409a061c69705be152c65140bb806a0adc15e83051af1020e35082af05bd005600a872315da1c9450b826f0cc62a7c39885cb1c9e436a00ac0150e4a285c4458a6d07b6104c0f887310e4a285c3918aed0cc62a7c13788bd003617142e58ad521b6056c1d1893f030e3e6c2508077144501f614b83c480cf0d241cd8f9a802b1ac4033807d0dba1b6c3668af115de020c54f80c3002a1cdc3a880bb14d9030e45e8725142e006c20483fb018603a2062c24b21a1005603e86dd00ce1b3457888bd00361b6c86b80e901062a7c57786b1002a030e53686e50dce156c1868313158e2664052865b15d6064c060c6ad05c1005686b8725002a285a05fc34921020e5c1398424802b22f400d80e90e061bfc33d86e7052e0c348178a470532266400a8429084a255c1038397123e0f9c4ed40bb8dce0c3418989991f8a196c57540838cc601f63918aec80cf1c8c3698aec80cb255456c40639b66018c6b6817518dd018e0b7816918b500e637b84b7198500b6355863a80571d5c63b40258d62213200bc6a1055e1a5a009c4ef1b3100460f983131d0a3a1c33b8e7e801f14bc0ed8818801b06dc7eb400b81fa1e9a003c51301650016274869f195d000e4688cdf00060b9c1478cdc8007000c00380eb103a30fc0058005028e14bc298802519da33bc66c811701810016005881d005a001c08a800f19ce335400b8ce50006334461f800d19b200143b48fd91f9a130c7b5863d021620a2007c00319a2207429b85350025001666a800d19b2000c668881d187e05ac0168007022a00ac005801719ca03ac0368011000a338c7a7863d0f5a33fa006cb7d0006334440e8c3f02d600b466e802b000e03ac069800d209a1da43b890190fb200e466d8d8d001e338201cc02b0016005c672864f0f1d00b600580c70006334400380eb01a6207461f800d0226043c1f68ce919aa33bc297802502d633b466c87431a363382015c00b06de00ac66c80c70006334400380eb103a30fc1b28fb880570dbc063800319a2001c075881d187e23a466b8025028e33540b58cfb2099009600b8ce5103a30fc297853119da33bc32a8066802f000c6688007103a14b429d853919d2051c009ccef004a33b2005c00b11a1003e10c8b908017002c0018cd1000e03ac069881d187e004c006802d19ae085c01c87690ede40647e687b104c20dbc66f800f002e33745c88cdb0056103420d8cd50396173c7c181af0106030a015c81d187e00340168cd7042e001c07580d3001600e43b48fcd04c20dbc0079019002e33745c88cdb2126000c668802b207e340c0e88cd2801f000c668802d19ae085c01c87691f9a098466f800b000e03ac40e8c3f00b605ac0a28cd51032106c0074039805a335c40e8c3f007e000c00380eb06ca01b2016c28919bd003e0428083001e336c6698d6704c100ae0018cd1000e03ac40e8c3f010a020c05f8cdb19a6359c7dc40178016000c668800701d6207461f810f19aa072c7dc8cdf06de106400b80850106282a00bc00319a2001c0878cd5039603ac40e8c3f00b634ca008c81d187e010400380eb103a30fc009800d00c601b40a381a2801723440018cd119c2075c00380eb103a30fc68d881d187e0d94001c007103a30fc001810f19aa002c0bb8cea8017004400b8cd90056002c179840119c1002e00b8cd900163f34008836f1dc2336c0038003005600b40878cd501d6207461f805b067a098466b800f050220646e181c905a500b60038ba7000500ae00b8cd900163f34008836f1dc2336c1098007000603ac40e8c3f0de6335c19e8d85174e031417a8ce119de1d0c2fd8cec802f2b3c008c003024e002c10980070006043c66a811319d200445c98ce48023002c3f680070006043c66a811319d203ac40e8c3f002612c42968c4320c6124c6778ce70c7a1bc466d82ed0f0a073c40d816c80171da40038003021e33540898ce901d6207461f8ceb09762e2a001c81d187e33740018ce50b6e16e46758ced00161da4401801119d214bc25d80630296) (ReplayFast.packedGroup 6 0x3d042ee87090be637cc1e3418f831e06447e141cb8aba0c5c37540ed94d22a9203ec0471556115c53480ed157d011e02381cb00fa2a040f48a83034715fc115407d8396011c0f4807d0916106452b8a95152e062c04583b50036404c11881a307ce0f1a20cc48b152a011c0e581e9152e2a6c548807d0e9a062c29c89810a5239e438486b108321d1a245c1cb1f122aac22b807d008e072c0f4874d0316122c4388a5e8917115c43882870c6a281220cc3db078d01f602381cb03d201f451941e98e36436431185e303d2319438c41cb8a6a011c33884af091618f4339841915362a7452b89ff0e4a072a29ac419146912be369862304de195c7a8869109fe146c35081e7080e34e220cc0470ce22a7c0c5841889171b4c31187511bf21d1c0f785e31a2a31940198719211a1ce434844198da6188c7c685f31b7e12bc269841883470cfc1a18367138103b64408832808f011c38781a30e9a143c07690d90da60b4c27f851b09161a8483d87c681db011c0d1857d01da08ae3a6822a81db068c023874d0afa03b45488a9b152a2a5c29c89810a523e2452b452990e21ba428182b881db03b40d1407d947601f451a41a3808e1c4c33886d30a520b4c0d187370cae16cc25745298e26344c7a883b101ce039432b874b04de0f02287cd130762322a16cc1eb024508ae5438a890c1a3f844df8e530c6a27f203ec4570a69011e02384d300fa1c6c3a6866104562a0c540857f0e761a0473b85f30bb10ae673c8ec10bb108ae54980ed9556115c3a685390a7901f654280471ea219c411586d30c46195c13786870c7a19cc0768a3515362a744ff83470e4a072c03e8a568457006c3118f510da6195c137808f09221a4c84685490e6e00cc3a3812d1daa053449340ed8c461b4c32b827b01da134c1e48aab08ae143c04882d8808f08ac28d85290e9a14e40238a8d12fe2a2415c8f8914a90ae65438e7920261ac411882390d3215344df40478a361d3429c82b90a3619cc555854b146a2a6c4c0854f14ae006c54b88a1202608c411c83b513820d9c0a2833f069a05ac4ff83db02fa1c9c1e380470bae20ea2a7c51b152e0c4c37488710a120b4473c823104721ac44e086990a9b0ebc38a83668a97115c29ecfeb10e2262468689c88a731c6c24d453590e228f2294c22b0ce2146e31186d30d3108ae115851b0e361d3433e86830e75146e115867109ff1b4c76882d285732a845488aa30e5e21c2115c30304561ce435090ba84570c0c15c82b7045a08ac36987af0e3619c215cc2b90e361d3439d42b989fe1c3415c869089ff0f6c14b873b0e7e1a4465787151d2213fc6fa8a3889ff273479a8f97139113e63a68f5b1c1e43641dc85911b1616f47b58d7b0bd9138e54e877f157109d63a7827489c3006c1c59087006d132e72b8984898f006c3d0431186222a72260c6d311a512fe00d8878897b18a484644af8da61d1224ec6011c1d126e350873a892b1d345828122892718042de44918c461b4c4328692891f38cc0e2448d921a2a5c4ff8e5d146900c601882ab1c65122e31186a11d3e1a62142c3a7050a0db2242c42f1191120e12a82e088ff080c3a8842a889311241b5447b8d4a00aa236c5a706d5116e7e687692079113e2e984f688970a2477a44498e2e16ba219c3dd1c023cda213c6b313cd030605580c0883f1a9c63b441d8c461b4c32b44198e6e1a420b2c3f718da05921fcced502d505361d9814c87e7169c7fd40ed84ee03b21f6cab5189e261a1f5c6910d2e0c1485d4273860609ca1f3c3db02d50f9626585c285e70bcc2df414982923b5481342d985b201bc11243d3811637521e7c37313410f366f68adc878337e420543b18bc215246894397919a39ca1c5c5990b2e00da1c4ca2f14fe0f745294085810a021c7724387802e152c73143858d4218ac156869287070abc8564381811a22b21bfc1e7079a0fca1bdc0f700b60bac29d8fd486ef0344072857886eb0fdc1e9428d851a3d721b9c5c513090d961c5817c867b07ac0b04339810a0b947fc40099e3a3a9c78c8f1300123b22199c7511a01051645f83fb072e0512198c3991f210c8e38b858d0b1e090c1b5431b9aea147a185c0ab0d5a3872183c24f00590c063338aea85fb23dc76b89d085f7063414342f788aa21c2179c43702fe1292176c15b07460e3a171c09b1fd23f6a169c6d3195d0ae63698670830707c41d18182854b11b405e4015802a1cb2146cc9b1a3d015e02b863920110906120824d006d04d6146893d026e04d44ec428d923a23ac09d88fc850f0f7477e4283868620ba0d2c3f30c5a0692140c5910c020ccc13cc7bd0b7909d63638dac84e71c4438b8c8c82ff181c0bf42718da60d6a0d5c1290355068e31181a2845339f411440f9876603e20c4c4eb031109b634d86c884cf140c60040cb8a5a032a131c6ad18ed09861d6884484bb0e74871403b8076432a0b4c16920e9089e0d89058842b1a6c82041e58d361b120d6c1e5035904862018e7a80bb017409041258e42317a080c6910d2e153c455404f8df21d2a004c04f0012353a027c21719e23f343b48045042a32cc02f82911dd5002610b8cf10f861fdc32081251e1a40543ea82f5046209740808f170a2a0024775829501fe1b8c113804e8203085c67887c30fee19040928f0d00aa40543ea880905ea)) (q (ReplayFast.packedGroup 6 0x3bda22cc01b15f9113600d8e04883f006c4cf44198036323a1f6c01b0b590f9e00d8a7487cb006c51343cf8036218a1cdc01b14450e5600d856c8653006c19442438036090a1abc01b06ad0dde00d8ef8865f006c43a431580361fc215cc01b0c7d0a7600d8d9484db006c66440e9803603a201bc01b006d08b600d8f3c8373011c6b988950371087e35883db204d06e6501887f1559064e3a7841e819f033c54940ed808e2a740768163077a22544ff8d7308021232076c29d1539033e52d80ed019e044c633874d041a252c0c988f50276108c31a88fe832707cc09b81b90376062c04881f3138a108c50183a50ad1033e55881130326044c023821f019e243c0f98d5b1309087e4a580ed9562044c38d80470e9a08a4555821f01da08b44e284571a1a2612116c9bf12fe08e47218f331d3227f2076c21f02261c6c023874d04522aac7908a85008e05b407682af09823a4c50289111ec2272210fc1131fe2011a10ac6291199033e1a580ce8227044c55941f586a2100417641e99e46051611880c11c8e406a089caab0e621b2c44a822d1c82237479a40b7898e398a023c047016e164430087cb0fa63dac2dd40b79472011c0a281e903ea2a5405b81131302085421089c0842b006c844874d11420eac05f821e816f07d454d8a9503d2051402385d3042a02dc54c8a69109e01343308a970d66217c26e86e4816f13bc34f82d3152e21c4223857b04da0ddc30280b71f45087e0b583fd043d09b634f84ef1dce15ea0fac1451f1207d210fc74d0b22180463f8fbb1b5a361c36f864b213507d655881452066087c51c814503ea25146f883af137107d60a2804703ea07a41e38144843f011c0a281e9042b1d3438d85910c02054463f8dad092a39bc70786df0c9619141f241f583ea0f6c24e41f58a3a26120f4c0470c022a4c5558047028a13e41ca8a69155d079600d80ab203634442668fe3038505160238ab3112a1cc436581531c81044e3568ddc808f011c3358112808f2a4c02381130d4a1d3c63b8a39028a079479a83cf08422aaa0f2c1e50d4a1d3c63b81e9139a10844c641e989961a943a78c77138907963988ab8828b28e408980471556063c0f48a9f03ca1a943a7873b03ea051455941f5803620d436386a50e9e1c3419780c70e8a085413686fd03de0c0c82f41e98e9e0cbc060885b043e07a415f90c706061d1a0f4c01b0e9e3d14197831510b61c3435286c7018e09b415486fd202e1d120f2c57f1ad6111c0fa81e5068637440f441f5815613340e184d31c91051612d86cb0afe37bc4a5860f03ea05142f98e410fa626ba143c18b052e386a0f4c731129907962bf89cd126a07d42f98f970fa627220c7c6a50e9e31da089c1132066044c1da81130e9a1c6c02381e515362a540f489c11e8a260411c9013031d07a6023874d04c626047f68a5683cb044c02381e91fd60f1c1438aa1154e29644e18983047239e472286b1154a1a7c0f24287850e2adc4c5900313950a1e2bf839b050e25ec80189b8850f1d347f6896b050e3d8479088ec850f15fc3a686350e9a1c6c4d38287057208e472284d32026281c502869f05a50e6e52e8987138e0ae473c834309a61ac433e83db07da0e6c6fa43c78e9a1c6c7a2439b852e1a7c34a41e98e9a1c6c51d8feb13663d144bb8661047207a210ec01b07f60872089cab302262ac43a8822b07f6222c35886e7061a10941cf829d8d961cc2143cf4512e107a68098a3c8227044c54941e59e6618cc14b860b0d25044e0f2811315422aa45528895140208b442789c304624342089c04703ca28e4555829d157e213c1188a61050e2824534844703d243444e68113068f167c1b041138afe044c2d14287868e0f7479b8287189e0a5c0c6898d129a0c5e35680ab05bd0c4687386e6853b0794555822b045a1a8c1a48731155e1b2c427839b1ca908b6116829b9d1a1cb2115c895045508b6690859f0e6108ae720873083cb2a7c2bf8047155628e434f81e5045608b455e862305a61b4c34984d3052e17642f9874b07b60f14383884b03d108b611687311e6a3484396859f1d1908b639888dd0d9508ae6b98ab2822708c486889cd04720c444c68d11099a03040898e1e83d30cfc1a1836b139907962bf869f03ca07a41158a610e4a26ac395422b9e6e0a5c44a90ed157907a65028a090c460b4c369869309a60a5c2ec85f30e9639041ed872b0e060f120f2c57f0c1a280c1a38782839731d439841a381c206fa03ec303045a143c85c404780fa19ac02341919d3612f410a407d80fa2a120a2c3470e4a1c2a03eca9f008e2aac03e80ed15322a7426b8d73152e1f4c2f988c10bb103b671d8aae80fb01f402380ed153a35cc54b87d303ca3e7c71285f309a60f6c14b85d90e120f12076c0470cba2aac22b8871155901f651d8a3f146e28d422b8c751ad5011e03e804715062a0433081a2808f011c555814515221cbc0764145955601f40a28e3b1536135c7d786b3031f198454b41459556011c03e8a99151621c43308aba80fb01f454241158036051203ec04700fa2a4451a889f15322a6c44e8a9509ae063c52b8dc11f5e0a6435889811bf217cc2ee818d1292006c3a888a11bf23b3430486070ae20c8476a8205014210ac1498114831f135c5348dc11f5e113422c829d05361ac435a81cb031e) (ReplayFast.packedGroup 6 0x39e453c43c194f605b453143a795ce265c5228a151a7629aa19ec1f312650cde4a18907122e28c2194cf6b203e1a420acc6a102b10c9e53c831313450bd6527829913450a166288b0684bf387c29241e18d9608bc56f40d183c22902058c34f075201a475b80b101a23e820f0ca63141e263c69d8ad0837329a4588418184a602f20a6caab21322bfa05fc0bf029a2b8a0b5c0bf02cb404c35d8b10829b114422a8acc817f114c22a8ac481773cc455940ad83e629da03fc5a706d101a61a583e7017601fa015c751017e00aa021c84f20262c42015c02b03c2010c1018560808707840dc80690b1e0c9c22c802b0cd21d440a6807b02ca0e9c021824b015a0604230816b07f20ff41ff858d09ca14820c0c02b00f61d440a686690b1e1164021824b0e421aba021c75100560e9c3908f7503021c5c38a832b07f2125c02186ae82cb0c9c1d3816503c1086e36b88c682cb05ac1ff83fd02ca169412c86d7078107861d381e106d1082e8098afe80ff1c5403f83e683c3385c128802b064e123a0c0d0d100560e9c331818080ff13b46cc40698cda00aa031c6290d31010e23084e5088900ae1d3802b05160db2015d085112e0e9c0158043064e0ca2021c3a706d20a1401583a708fe0d3c38b8285064e00ac1d3856d00d21d54031842503fa081425481e1008601fa0f0c7550e2a1c5c1fc8f0702fe11120becad708a22b220b9c45308aa2b0a03fc5050b8501a649384a10ce100ae1d38c63210a01a423d802a80d301fc1938069074e12842b641498c9e0a52034c327074e0da438b8068805742140b9802a80d30d3c49385a50b7500ae015806900ff225c3384069864e01a40158571074e0db41b4889704a211dc02383e70942097a034c02b074e225c338836d04a20c9c13b836907e605ac1f3834f067a0bd2015c66b066e00aa021c59b00d100ae1d3802b008642041a4815b1079010e3ab83a7085600ac1038dcd00fe0522015c757074e109421581e10416033408a8757074e109421581e104160334015859b0bae0da2015c757074e109421581e101a612a47b68fef053a16c4365821b0056011c01c86ed0cba218401a817d008512a678181608913186401984fc875737842658036863b23bc4cb85c711e50bd62cf84a10e861532031c3ab0eaa10aa021c063008506061b3834d0301010e19b86e1081a010a036c0f7063a414403640d381a6038c10541818302109212fc25f0912345c658405f842e017c09940439e3a32cc7758ec91a9e0bd407b80431dd1122624484a9195508be22a822e8bef13042fac39b18e112be44a84af1441048e3e68122895f12bc2f8c8951f161cc43948e410e5a1c8c32c8a1e895f225439484af0bcb1cb439887231c82198c50f44af912a3e4c5348a1c88e319b4023417983fe11c40bc8257095d178e046808905bd095612a86ad06d6178c38a80de8bc70954424836b079e1c546ed4273869a09ca2f0c715069e0d3431d846708e600da139d0c704e61d1a224ccc7089211d41e745dd8052290a2ebc0690491173e0f9895e8833344420c89388b97015403445b78e9e349a247c24909320f9a1f2c609091d0c8e19185ae845b094c116428d8c360a320c8c6a5032108b61f28c6b045909ce1e582728187030c349449598da1252090c0e30241043e020810e8b6703ec5ba400b839e002a057c6a1015d16b607b90b686e70dcc4d042b198da0ac2266c317122613321b9c37313210f9663583e4814b1ab40528dc88a53164430085291b0d167e38a859f07cd0afe17082df063e0afa2d2c60704b1168633180468b3f128432b459b84a20db22ccc4a104910ae62028403057111661d684588b2f22542bd45939d9a1416303848c84b31d44282422d889216bc12c822c87a7070c4d483d28b1f09443e7458d8a8615141e0454b833a00da194c25b0292034410283288247152c30081228af724042e48a108aeb19d4491437f86fe0da22b9c36908df11bc23183e68adb0db412884588ad7152c2c888af1ce915a60198593124d15861d68ebe84931c5c1a78926845b092411640198fb200620a3c7510a1e05340a3848c8abb02ac0e14557880e1b44813455592522b72241c6ab09050e4e06980e70aed055e0ab8392851b187c146454f8ade15ac074454d8b12170a2a5c591039114f645f855111150d561aa8e708a73100469145358dba1b6c07444cb8b26132a191cc6b064514a66cd85bc86770a3c06040c7989a0af203ec74f0d8e1a6c03e80c683230cec7c3407d80fa0642287c3b31c0d14267de87468a0b05341fc450387f60e7c0b5423f8b1208fa27cc0d31ead1376369874a891f181c07443b5876a123c28285031a8d123e78485091a950ed66a68f150a0e3c2a0a3c607028d0ea624781c2870302ac4f040479f16011a17fc2ff0e9503b636f874a819f366c8544047808e033c1fb8c6d01da044e1da84dc81db044c076414984b605220dcc3f718da0ea40b540cf819e19ac06781b91565006e00d838087a7006c1e943f980360fe21c5c01b0715059600d8164872f006c1cb432380360c8a120c01b0481040600d810089bb006c76e416b803605aa265c01b0b49052600d8148898f006c5a944c180363a2225ec01b218912be00d8cba893b006c86742b180360ac224ac01b12110c8600d8320891b006c76a448b8036)))) (q (q (q (ReplayFast.packedGroup 6 0x404c4b2406382b2404c5278a2905f62bd2010c0191f220082027c1e1008d00861408021045600ac04a402180c600ac008822b04a619a40ff807a803300640c980110e4201f4010815118fe16446c38601034a079c07180ec804300ac00c80110d5a092c1d68399045601fc027802112560cf409b83f880ff01f4031c063002101f600c82550021013e19b80ad03760c347164019851200443908eb900fa01fc1d68399002208ac015809502a2013c00c4095818e251c51883fd14de00847ca407f80560eb41cc8011045638640b2404f9256033c02785ce80fb00440ff8669075a0e64115802b0cca01ee14086cb018e251c4858a6b1dda29ba010c947121604dc53540118042004403d834b200208cc2b68721042a00a203dc011108a01ec390807d0cce19ac3a686ae80fb0cc4015822b00f601fc11882531f16048c238816b023101ee0088845002200841b4836d069a0d3c128807b18d61804270407b86d20db412880b0804300446e6802080df02fc271402180222114008802b0e4201bc3a7825b00fa008430085910e920dfc2f68e271882110c2e1812505b10086115872100de01f4335807b0cca04bc008802105aa08c4336816b008d0086015822b00de19ac390807d0cca04bc010847080f700447c8806f04561c8403e866b012a1994008807b008e00ac010812e80ff00441b640438462010a03dc5890ae616ba037c06f00223e42037c02b045601fc0b0866f00223b7c0bf828100de0adc0ac860d00f600ac2b0885909f23d54319823106ce055414a417f82c219bc015822b02cb031c53b416180223b7c819867080ff004403f415994a2259c57b82fb1455048e091816520261312091cb0d161e2c2c0918f00825f2b345868a4f12ca2bd4091818d10f5046608c8a7882470bd4586411994522c345278d3b134502564708857112221b44598095118502b619e892b015a105a068c20b1605033e20983e70711031e0278b08816b0f744bc406f80de29e2042c8710371008606888891b6e183c588401994fe29e41f98a7a802300841448ef500221d3c00c862704e60daa00cc399002219943a782891dea00841d6802b018e033c00c8123050100661cc82891dea1d3c11583af075a0a4c332866d008e02fc05a825b08ee1b8413e828f09f60dac36582491b7232fc7678ead1de63b8c0428e1110c2012402d821701ee088c08c842d0031033e39084f1019e0d3c31640c787320eb4008874f05120dac1a780c7019f1be427240c78b1219b42d785890e9e0bca05acf491f561d1a037caf512ca293c17d8a2880230e64144801106d60eb411583af004211b4147806f0cd204bc565406f869e1c5438b8671124e212424185cb005900461448ef500420e641d683af045600ac008836b069e09d429480cf016a0a4c03780c70cd20344097caff160e38ec56f40c78d963182037c717025e38cc4cd85bc80230a2477a8021051e0e641d683af045600ac390836b0e2e0d3c0638011050201ba05ac90711e6240c4858d3b125901be10687150e2e06ac5848b03030219a4365892702b218ec39b817f094a008c05a81b300dd00461448ef5050200ac1d6820d00421c841cc828906d61c5c77a80c704560ebc1478489002211240b0401181b2036c42b8847113621b447088e30dbe00420c0c18106b50566429847903660af4037cd2512650086147828900420e641b581c902b20aa41a2806f01421a8438a80a7079e125c07483ad005612a20ddc33d03761144495433d928638f44a04337928e28c453783fd1f290726144802106d60cfc1478159052e35dc1cc83ad075e08ac0158a77039229341ee8a2483930f1419b416188de19c2027c04f06790086010828907320eb41b58717069e0edc0e4816109250ede1448ef5050200861448ef500410d6e4c7899702da268a19ec51d067a104a058cc6b016109d611682750ce1060615b851d009f0f9c22884ca80430ebc3908399030200ac1158289075a0dac38b8715069e0edc011835b0b7a408402787490e6e00821adc35b211a0fac39b8452876f00ac1158399075e0eb4390846b03020a241b586710e2a1c5c23d835b0b7a0edc247435b88d6181c1e086b106b61a6421f856888f70e641d6808d091d114e341845288db0a24236446f88de16ba0c0c1810d3a19a430e83290c3a0a24334869d030204141cc83ad06d611241a6834f08f50ade15b8a7887cf104c6ad897907ba25d21e0cf8b1612268456f83e71cf20f0215bca7b14c605b453540218046008436c86d7056e13dc34b44f18b2a16d4272d0210e91132e48383dd12050cf619e88f287a70c7c1e981c48953182438b80cf0b79125e278847f8dae1a4223dc47b0d261a4415b892701ce435223dcf7d08f21b6436b82b703524354493432399261492115c22b06463e42031c5ab0ce100d601586d30c460c941e4856d0cae00d421f80630f8e13fa115c4630e52198c23d822a8793188c36983c909221a4c0968ed088f70c8c03f44638e5a22543918a1e88a742e43a343239f16114a13acc6b0646118c237824306d501f63a786c704ea01f2235c74f0d8e01f603e874488a70e641d6845288c31c843a78fde88a7165c398445183e62582222c66d0d951096235832287ff02b44b043fd921602b44a343f9948a38f450a43f394fa197c4be43e79346) (ReplayFast.packedGroup 6 0x2a4c7a2807682f31d446d540f580b612e407a8fd302f107966d485b30fa1077e32e8f6a830717540ca41798082077a0afc55101d1056602d81cf0a5e0ce4808904e82a7174c650412b8cde2712093c66115b104160a98ddf0d95038e14381c28103056c0ac404f87ba0782019c167008500c609a8d73024d00be01586de8013406c00483f5005e00cc071402f8156070c0ee8009020a18746ed871d07ea013c1d48c6502561c62004c6ab001207ec100802f1ba6093c05581c30a460c5c060831509ce00c415f819d083100be333815f005e02020afc24f067502060048665054205e410080ab0d56060c04080c104f619a40af816b1f35020625780090cca0a840bc81fb02c602ac28082c103060c5c06082f91e4a09ec32d8b03093a020465a80431aa102063ac80430101060e055863903663834185417988ce187c18340819a92190469540098cca020415089a9078e038c0bc81831bfa1b2c6fe8d1101561aac31c80c1063e0a3c13d865b0dbe083c0044183810219a40c140e381021aac23380e10422038c0f241f38c1e064a0f3c73721d107864e9901a8393239c0688134815b1354056416182c225ba0ddc3511a86087206fc72901bd042638e87510211037e7c58f3480ab10047578e930a72067406f8055056a0aac01440df88e602f47b240558d52130406f844c806b08c443940138d5618741fa82af017a0154009803483730e9472c41b384ae091c01b41ad8af62892043c061010e14cc7fc41ab85ce34f20d2c0290575064e534884f088e08c426641919d621c5400b418f8d660c420c4c2390311063611c90e4831300444d841858cce011a0c1c9a91bc90206195824f018100ce01980ab01020e020c0c2971e0105fe1a18299189e087c33d417d8c2619ea0b9c6d3083a1e64248851b09424242080c547020105ae233847307350596186841482c3265c09d893282bf097c2b840bb81762c220aec351080238a20acc7291e6a425c4f2410d86a60432013c2ab004d055e204854e80d334dc112838c80cf09bc0ad839106a61c4464c8355135a3d0c0ab840700d2029403384a301d101a6126824100d2128485a402f85220a2c060401d803a00bc23e8e9682af10240ab4155a01611f20a4c4ed006d04de7c580ce825f1a7c27485450a3d04a63a885930e8904966bc8799056a00da091c8f70b92274203dc07b185d01f61d9807c81af035c226411f9af606fa066c33f0462033208cc60d1ca5035e15a82b081a308fc067c7290e5a1c942f240af8ea202ba066ce291ca235da063c5d31ea102be10d80ae818b198c4f240c38c52125a058c757032102be1d98258815b0ecc2d2407b895a3092011c2af015e00d400f80231e0a01ec38a8e211d6101ee00b838709ed01de0b9817c80a3196c0284067815a3bba028c66900ee17c4033805118d601ec803405180ce1ca42f8871d0e621b2c0ad828d005a27e423c8dff074609fc6d18050815b0f94203826b1359019e7c5866500ce1ca42f8873106e60f344d586cb02b60256189841703e210f203bc0950be21cc43348077107e01ec2d8409580221cb439189e515b2392c4ad40858306356a041c3b10d2101fe1a882ec80fb080c21540678cd21ca42f880670e620fec445853d0cca3e2c365839f03ee26b203dc58908d23a0423a84690bed01de2c48ea5127e326c23485ae80d30eac01b87170942170a028c15b030a23940288afa80cf17c430e8067017a11a408284750be9019e30e80bd0d3a17c439486690cb60e7419487310d96056c47285c11cd60ec43a1886a80c71a746fb4055855e030a027c4ef00260ab401b838b0bde04a438c4043823e3ba201ac0af00aa020a015c10500431b6436b80e880332b7c22b8aca802300442258dcc8023004433080190056314c010402b802200641a4872100560e64137823b00ce00d406b856c806b00641cc8349002209bc1c881ad02be019c062822b00560084046808f019a215c43688911136211c461851b041207cc0c688cf11c1008600883490e420e6413783910476057425f401980560044021860118a6164401083ad0456211400c8f1f0bd20db42b6803509d608c4331811900de18da021c02b045600841d6884500323e2c0218119074e013c3318010809f0a140234043875a2114008802b0c461b4c1e483250cae128c250827100860d341a7859f1bb2090c03b814880871c841b38de10485008601080430502180462980110ada12842b5404380420044015804301ae15b42cc836880873e2c1158021108a00ac008865d01290086008846d0cb608ac57f8663009d006632d80119fd6006400882891b99006677a80118022006403483310456018c015807b023200841d6804306d90086010807b045608c4068402180c60084115836b067e14a45128b03160e3d1c41c4063802200641158c6b00d201ec068823100c60daa03dc011003231ac12986a90bc20daa034c02b0496098405280ab07a60302031c69f0e421c5c38a834f00d20fac05484ef075100860088019084a08b40c7867080330044010874f04c600647c8802100561184031822b0cca19b408c83a7008e115404240638042386400840218032211400c802100c6019c13b82d480c70084008822b0056006476f836d04620944031818918a61162031c0630e6629e2031c15900c6)) (q (ReplayFast.packedGroup 6 0x196c0988181160505ae07882c90631056e03b8123160e00444f3862f0cde011c22a83bf12b904be13e8c0c816f02340478d9881170abc350812f05be0e0c196824d01160644047824081170abc350812f05be09341c1832d011602da097c0890142029c12080b7833a066405b4123805e033a070c0df1bea055a02ac69d0c3a1c7474982b51d5e06741a887a904ca0154263812f01d2028c07081c4822b171403b410d802225bc4f381ff0c2619ec14b837513e103e60bf8a2c81d7293c11c89b6816308bc11140958e9215443a3408588760c8a040c7510e8e02c424640658022037a028c6fb0dde045201ac035037100be7c58731005e0144331849e80a300bc32d815b005e1cc439687030dfe021400887291e6a01440a6402f805e004439687230e061bfc39889e515f201460408076805f00bc398872d0e461c7435580650cd2056c1468095049e014431d85e302d604341cb409584ae376c028402f812a1cc439480f9005e0dcc075859c81f3025413887310aaa0f34075c15b010b3d0c84b402f818a00bc39687230e621ca403b85c900f2056c04289ab0cd229c2042c72d0e46021403c4095805e09c4398872d0e461ca407580650cd2056c1e68373012a26aa075c0110e5a1c8c39887030dfe2be44f281e501030d1c318402f84e21cb43918123073e056c12e80110ea20fec445853d21ae39ac07581d701f2140c040802f15f2437443341238e621ca424f80110cd2048c2ba90dd04ba1672138c7310cca3e2c03b85c508e1079657c80c51329020639687230e620204091401b80362dba033c06703c903d603380f484c7019c48d426180ce0dea005c0670015003e033800e84bf019c613425b80ce416a12cc06707d10956033876284a7019c821425180ce1d7a125c0671f0509260338fa68487090c60640159f1601dc124801508aa319c112891e8493004400a845510e219844ee42478cca11c200ac01515e619bc0c24245848a0b1c1648be4848b2ee41628bba848700045b0416f8e6a10a46ce414996da2c540b78b54826f0c4c7419048819b37440668dce81a7034c1364067848605243968723119616840a481370e6217143948f8b00cd090e0a482430e5904de09b8148825f1a7c274812f0d21090e39188868293052446a42419d620abc1ac83d7080a02da0a4c74d0e361cec00882ce81531a7c28f852701520522062d0dd0536111c2d880110e521cb43988723018a3cd2115cb6b16be1b8c5b842078456037a0fbc1f701bd04863a88c8307ee1804304860718da048419083e5040e0cca11fc03706ae43820a4c08f029108ee1ff892a8467093c2f14027804e00a2117c751066a3af2111c223097a04a436c83e482bf078c0af422d802227a2115d02b02ad089609c8e388447035406d86d70251087e172821905ad087600883ba8437104480e830d046238bc16d421581e613620b9c62302e5001e0838006841b044450c410d87460432002c6d500090826253831c83970a5c79941ab9a86152c72f412b807e116c0d540df81be27ac09581cb01be319c4f541cb894e072c17e82088397072c4f280df13d6162433389e304173aa4438420981be27ac03b822f0cce278a0e5c0df0cc227aa06fc4810cc6037a0dbc23906260b441b181b71ab5055e1048157095e082a0abc20b041227d400889b5039608345248e3f02ad083606882098412082e526866f0395082600889b51f1601dc30b890521ee072e7c5820903962932104c667041229341058f8b18e9082e10487311499082651c8a490cc2292c7c582f700ed02d64ba80b512f9080e479896f0272265a0ffc42713e507de2118a24816f008405b4189831225d20dcceb500a1037e06f87308363187c31d4189831228a20bfc1511435055e1528050824f062c67b41158aae1d3c35286fd02ae1d1a071c0ab01c60c5a089c0f7209600fc82241058d4211fa03bc077024e01dc00881f713a101de56f8f7100cf2b7c396872315b2196c56f811315b61cb43918ad90e6204144c888bb15ae29a43318a930d9601dc1d1806682272b7c08289910d42044c14b90ed0489044e56f8113148600444e8872d0e621c8c56c8df504de198c1ed8e4f0d95044e082815d132104160828a65022a044c0bf8adf0e5a1c8c86f8ad882ff04145328113037606c45214113942200444e881ff022608245214113820a299445d8112822b06e456f8f7115b606e456f817f15ba041453288bb0e5a1bfc381811511162744358835f0cf60b0c37341b984062b6a082c1b9020a3dfa0ffc89515bd06e60828a110022274472181fe820b0414521820b02fe2b74189801113a210441ed81b915b207de0fb81fe84172b7c00889d121ba2b5c39687231bcd041608288b5117205fc56e831303622b7c39684111cf21bac3918d5b07be14c479d90c8836306c4104d01d047207fa0bfc66b15be05fc0d8c01113a105fe86e866515ad041608281b104122b7c39680110dfe05fc4e842098cd606c6082829915ba0c4c00889d110823c046f38ad6820b19cc16085dd129e082456e831304062b7c6b986e708222b6439687310d620f6c00881050e021c0c6ad874b13a22b541b085f30362176a104ca430cd62b7c39684011f3e1c8c56c42038022274472281ff8cce2b5a0fbcffd10e235cc56f871b04722644317874d0cde) (ReplayFast.packedGroup 6 0x1345968b1f00ce2c9c02c8b1d0ce2085c31e813300be1f0c58987f708be04fc5948b2b0a5a01aa02cc04d00b1019e003804d165a12d4597404d800e013403381b5186d019e003804d094e019c1448c0a80cf1c7438d80070ce218f40338c2d00762f740628bc70282017c3e18b4d0fee04fc11a8c3080cf1c7438f8477000e00ec5ee80c50e7210dc22f8e5b041e2d345e3863d00bd013625380c500761c7438f84b7096201345eb8bd908ee117c02b80b90a022cf45db8be305d61b8c171404d896212dc0268289180a1c7c02b8c06809b031425d84a70e3a1c6c3388bc90c7a12c425d84b7094e05043dd8777184a1c7438f84770a02026c617845f169d012e38e871b0e3e27b45714047824624aa022c03b000e05fc5968bdd17fa2f1c039814f028100ee003803b04fa302a01dc27d04ee05fc003804500e6011c38e87350e3619c4253803b0f1e019c5fa8bbd17ce01343c6811305ca30443b487710ce60c2480c87d90dbe3ef410f804b01ca34b2033c17f04ee011c022800700e600ec3c78bbd17ea0b0c5f3403b805e1c7438d86710e362c0c5de817f17ea09a413584a70e3a1c84033809500d20c4c01d8a78812b05fc39a821280d305fc5fa86e318221c6c58184a7177a1e343b887d90ed61ddc3b487f91fb200fc38e871f00d2012c06489a3014a265c04a8b4302da026a052c743014a303c297825a812b05fc5fa87110e6a0e3c60180950e92103c0f680aa81932ef401f817f17ea1cd439c82e105b6210c604852b04be071c0528c03012a103c055c29d174902961b2874316ee0764607406982fe2fd43718c110e221c6c38f87210e1e0ba4172830f18062f9c03b89bd06ca10043a1884316ee01a45188c0f0bd230243398af3205605a41338d6a80cf1e343b98809007e1c7438d871f0e4227a45748b0f047220ac064816d0ac5011e02280070c9e011a026c03f0e361c8437189e905d61c7438f882b0472048c58740478cc609f4023803480872f345df8743179500360bf824516822cec1618b3e800f00342538007037201345e484c909863094021812f17bd010e617870f090a010c61e406182220cba026c00d098606e4003800d09920134000806104fa090a030cb6716b22d945ad90c316e1013638780438e8616ea006c1b90e3a1c6c01a86710c7a010c5978b1d001a2c9c255804d1651003658e8b2f02fe1c7438f873908ee1464170800c808706e4267871d0e3606e4338863d0086013632785410099010e01a817f0e3a1c7c052804300c1011613e8b22800f001c3318067000e18f40dc817f0e3a1c7c01a80a5008a2cbc030cbff185e12b461284770a322d3c606805f04fa2f7a022c035037205fc38e871f00862c845928b2905d201842558b2708ee144428c850116562c4c299804501e20b247e781cd03b62c6c3e28b30808700d40bf871d0e361c7c39c84b90966307c5fc84770a3214041708b490592010c0b18208814b2c745e184b31791019e003864b00cd021e5ad805f0005019e39a8746809b05fc2bc8571014a041c0068bff17be017c5a7400d806a1c7c08a90fa800f001c38e871b0e1e0fc433840078e1a1cd439c8007011a023c06c86970a11001e0dc81d7009a154c38e871b0ce2129c26180ab018a0344003800d01ee01c43b5876f0ee21ddc3d887d901a603dc280809b010e019c5d48bab1672144c0878bac810f304c60a8b450a26043c60b406782ee03dc0e6840f03f100ee11c89bc801b1c6c0bf871d0ce2140426184a7037201345938b1b164a2ca458e80fb0b9a0ba40e6803b00c210bc5898513165614cc043806704a609247fb90470ff642c422e865f09bd001e0dc871d0e3619c426180c5001a001a069cbc3177e2e740e68da902ee098437240d197922cbc60d8c2f176203dc17481cd00e2096c3b8853b0a661f6461e8c331b1a210c5f7400d80022f245978c1b17620ba4207800d090e05c42d68b4f035e0b046c74007809a2d645b28b6716c62d5c58a8b6d05d20734207817701ea16b43b6853305820b240d78b69000e000a062c17f17fe00045af40ab8e361c7433884c3094e06e40eb804d02fe09b41c9850101562fdc5fc8b2117fe2d7c0ba843481571c7438d8671098606e40eb804d015603145e140ab8372075c026871d0e3619c425380d101ee01c43b5877704da0e4c28084c30e6a026c06980ab1691034e0dc81d7009a0312068c71d0e3619c426181b903ae01340628b28809b0644593804d1639031613683930a021c6c38e8671094e075c0dc80c5163a2f045e480f700e21dac3d98fbf16b1031613683930a0204440eb81b90e6a00ec06280ab81a209b405580d30a1e13e2068c71f0222048c38d871d16062bfc388871b0e4221dc4d08313047226f4111810c818b140438d871d0ce2129c0dc817f0e721c841708525168e2c4c5a7842f01ee01c43b587b308ba031443b89a106260b0c11c8b3f137a210c09440c5818a03441d18b4280771c7c38d871d0ce2129c0bf873901220b2404d82e10ef2404401d8b2f0b3a268459183a308c5075e38e871b099219c20dcc28904850646020803f178106166ac8b6283031c7c09140c58e3a1c7c2ba80c511e105fe1478242808f302c2588c06806b061401a8ab3005e12ba01ac047156600bc55980110c3a05fc4d38035024505fe44a8ab28263))) (q (q (ReplayFast.packedGroup 6 0x17e6c3800680bb3e2c03b405b82462ba201cc03909a200d202cd01d0462038a000c0010109015e000849a80a30004649404d800216da025c001072d011e0008228808b00042f3404380023a82020c001087500fe0008f6e807b000439d403b80021c62019cf8b024500c63bb8252805f05f414b884d05b500760008eb88037156c01a401588aa00d2007c917024e0df2003c007001e285c44a8af2801f00bc0038af2801736dc1234007802a0c02001c61d1aa6187c310847503550006000829304850006000866d000500060058035003612cc003800302fe1cd439c870f003a16fc00086fd017206d2000c00b0e3e1c6c3878007006a006c259801d0b7e000438e814d0e423cd43658031041a045c0c381071a5e003c1b94031801600d400d871f0e1e001c259801d0b7e150c00084b902fe2d945af8519101e015c83c863d010e133a00ec0010b722d9a00dc0590015003e0bf87392051002e597800702fe1c7438f800f00362ffc612847708be10dc2dc8501169e396c5bf8b6d00162f2200dc17f17fe003c00181df000e003c01a84b7186e000c2dc8b7f0dde30f417580410dc2006c206806d02ce052200dc007001e00d425b8c370006006c3778c3d186614dc21884470e72149407b85b916fe0bac0208c0d051209f45e48bdf0496085c5d8805d11b606f45cb401b806a1c7438d871f0e6202fa007c0350e3a1c7c00d8477001d006e617871d0e3e1ce400e8035096230dc00186ef187a15bc00385430e221cd438d871f024602040288747057204b432e8bdf0c822c0a007c1a700f5001e00180070dde0b72005c2c90065001e0058007165d002e0038c370006091c0bf80030e6a1ce437e80070e1e12dc0058c24801b048c03740078e1e001c0a185bc800f05fc006800700e603fc590400d80062cb439a817f0e721bf4387866d006a06d4005c0b90b75001e0038b31001a201c3d8871f00ee1c8406f8b171646002c0bd8b1b162a073c09d814a801b14bc00186e10e3a1c7c2b38565094e12ec25a850121dd002e001871b0e3e1112003c0030976091a001c70f0486000c005817b0b7a090c001800b02f6058c035817f000e017c03980c5007600340008c3717be2dfc3718c3d1ab21d0c60d400d82fe01cc5ad822b16aa1d0c0c2400b8006090c1d1800b0e361c7c39080cf03ed002e1218289000e013401a800300be05fc039816300ea1da43fc824307660e8c03580c500761c7438d8663001a00c4581800b173e2e74095800f064e001c026800300d6031439386e300be05fc039816300ea1da43f6860d10e2032c321400f8dc62ed45ce817f0e720b0416d8197052e210c306867b175a099c318400b80621c6c58186e302fe01cc0b180750ed21fe438f87390e42006c00585a900960c4c2078161001e0b6a018c71f019d006e38f81230dc61c6c38f87211606002c2d4804b062605840bf873905b60c0c14b860d0e3e1c3c33d815b055e102c0f781eb0b79003e39a8c1d060a210c7de8c170ce6099c438400b82fe01cc0b180750ede1fa43b481af037e121c005903f0ba2306a005c6e300162f8c5ea8bcf0e8605645f0400b82fe1ce416d86e300b60b9c005800f0036010a007c00f17d1006e38d82c31341003e5f9874317e10036026817f0076017c00380730006058c03a876b0eca1da47e690a32032090c1d983a300d603145ee8baf178e060400681af037e121c60c903f17da434c372400d978e05fc38d871f0e721c842d48313081e05843ee8c1905b640fc5ca821b1241000e121806b000e017c02680c500761c6c38f8003001e0a240068bdd175e2f1c0b8812b12560dbc067400d82fe01cc01e80710ed2016c38e871b0e3e1c84371801b173e2e74173812b06de05bc0e4811f001a059c067892a80371c6c38f8171008d003e12182890006090c035800700be0134062803b16b62dac0bf807300b60b9c1158b5716b21e34095876906de002c0b7874316dd00365b98b8300161d0c5c04003800e000c5b580c5000e00ec0018bdd05ce090c0bf805f00e6013438e871b0e3e1c8401e80710ed21dc414490a30fb22f1c022812b06de1c9c10e81c9081a106c0d7816b18322d341b881bd172a046c0e98259032a18542c2870a8007013401a8663018a01ac371824302fe001c02f804d00760a2401f80030456000461e400382fe01cc038876b0eee1da4851800316b62edc0bf871b0e3e1ce43908093001a06bc8508b3d020606f45c4811b001e2f3c16d82c300cd003e182884302be2f6c5f081d50305003638d871f0e4200c2001c17f00e601c43b887d90ed2016c38d871f0e420b9c006800316762d64018810301123f3485181af037a2e1c08d800f17720c14421815f178a2f2c0ea8ac0801f1c6c7708e9d06de2efc20d821c80070b9c0bf807300b61c6c095836f043a0474206841b06320b041618003040a07f4007801b08c624ac0ba8bee80370c1401081a4801f2d8c5ae800f0035000e38e871b0e3e1ce439081c900062d7408180b310860c6a006c2e700e21dc43ec876b0eee1c6c006812b02d60dbc206821c801b1c7438d871f0e422d6400681af11ce221409a400d8122025c10a800d10862f12035c71f02461c6c584403f807a00fc5ac406982460272033c1230405017e597805980022c52026c0c50076001c38e871b094e) (ReplayFast.packedGroup 6 0x1ac406880d91cf2047a00fc00109a6001c0028135002200a40d48038800300040038f8b004200a42ef818b07ae0f6438a8693001b1cfc01e4001800e3e2c0108029001617642f98c830bbe062c006801f0c52030c34886b1000219a401386390512022428f81a30af1009e049863b0176111c372850b0221000600382971f1600840028001004d007e7c58007004217642f985df031600346418001000a1e3c159808d0052002c021871506ae1a4402986d7003d010e0088f8b000e00842ec85f30bbe062c0068005026a00a41ea803d0e7e010643580398072052a01dc0a913d204cc791403981b200b645280de804f04d400580110296037c08c80ab028202a479980f4803f06fc3b38f55083e087414a400d800a001c01482b3011a002c421868f0e9610141e58051001a13a472680e8801b113c0bc80db1d6e1d9c4538038800b3e2c003802921da0b4c269802f004217642f9800509ba0f2c0284005800e3e2c0178021002200a4005865b05a6134c42890ed001a00142ef818b056a1b4c08a8623003e0d5c05b80d70f5200ec15c837904023cfa010c57f00ed007e00f80050bb2177c2f9818b09ba06fc0308044801b052c2698663017600340ac8636800702ec375400180020d440038c710c16000c2d88e8b02950006005800704ca3abc0af801100523a4c15a818b06a21ea420080271bf61ac43458021008615f400085df005a012c03f8669013e052436585710176043c6b086e50a0e016c11289e8805b001c20080271bf600a400084dd0296043c016845700ed00b609a88710295000613283510f520084749868d0566015405180010a4614941ca848b0249009e757815f031617cc7c68076800f00b4013800703e6052a016cf8b000e00b4013402f82be017a016c14b003229a2013c08b0129001e355803f07ea001c013802f049e00b41a88e2b1d2637ec3d48297008204d40f3853480831ac40be8094805b0fd40088665012a037c003824f004e00240d7802d043a196c0b181350c26010426d84d70222043408b86b306823c8c41c84230cf608642bf8587009201b2020c65b026a0024020885f0221010632d81350d56224c14b81c105b60c34080402d849e19940038027005e1aac004801101be0fd404a807b010a0b840538041005a06c4260816f033a19a404440418cca001c013802f049e0fd4008809501be1aac03d808505b600240478041087211941e880898ae20222047c665000e00bc12783f50022025406f86ab00f6021404782e1014e0024747408f8d560b8405382db05560fb2042c0d501ce0024186865b026a044c08b8341107215fc7c5811a80f7093c3328007004e1aac1fa807b011e0b8418680850cb60f6c076408f8d56001c013824f00f60fd400481710cca00bc05380a10aee03a40cc840506ee06c42328089817605ec78a40858822047a03dc2b308060bfc16d402f8d5608ca013cc6b00f6009c0a686650be60fd404a802f09ae217c151805a805f0fd404a866500120444359802e804f1aac1fa8e3108ea1d0401383ec80f70fd404a808f09ae00240bf866500f6024404480a70142021405d850c810b0f941598403092a1264158407b811e0fd4004817f0cca021403d408f80120fd404a8665022200bc359814c810b1aac1278dd680f70ed43348570800f057c0e8800702ce05843a08c6d07ae0a9c07480a10385001e0af807b010a001c047871308820392089c3e50382040635886b31c6e0472017c0090cca1aac088865b049e00bc09a40e58d5608fc0d988a70c7501ee0af807a81b7039406a80db0201006e4f4801b022505fe2a4817082f73c6c2ea8e6482b3142c0ac41798a7e113a01ac559006905de2af803482eb171c01a41718ba613ea0b7c5d309f9001e2f5800682db13cc003416b8336001a0b4c4f5000d059e2ff800682c3180c003415f8342001a0aac591000d04c63338130824b055423b40b7816e04920a8c151000d050e32d814a822b1b4c0bc404d828600cc06f401d847239e435881cb1de1002e335801d009a19940a580110cba04d40058113114a0452005c66502961974005813481071c4c041415b86860d040624159822608e408a414f833e001a0a6c65b026900ce0198ea2829700cc57f40f9806603e2075c03301d504c60198130829300cc4954143806607da0a0c033031102d601980b4827f00cc11d413580662c0a099c03310ed00660198018817700cc05d412f806616a2096c03310f904ae0198882825300cc42a41278066235a091c0331461047e0198a76823b00cc53f411b80662b1208bc033141d0456019898e822700cc4e7411180662b4a087c0331595043601988b0820f00cc4b04103806625a207fc033137903ee01989b681ef00cc4d840f5806627ea078c0331429038e01989a481b300cc4d040d3806625f2068c0331611033e0198a24819700cc4bc40c98066294a062c03313ed02fe0198a44817300cc44840b38066223a055c03312e902a60198a2e814b00cc4a3409d806625ba04dc03306823e6457f40978442001a04ac033160d024e35484670361021e3008006810b22bc00340818b16001a022c8a70151005e01d8387002e344c00b82af008901ee2f6800680eb17a400340739b06001a038c30f206101be12887c880db145c12a406b8ea2015a033c4332039)) (q (ReplayFast.packedGroup 6 0x1402e817500160026003892300030004004400b802a21c2000c3b9000100268198000800f199c00040058cde0002001c66100033e2c03280030002002c00480b9015e003a001c001000a0024005800d01960254098814b0172000c00781470d5a001a004c01700120004090800e801b0b0400b815700170d0c1b08033001300140008751001e02b403e80251bf10016005800100060024002801113d2003c0908016801308b4064805b00260324001800900b208b2004c0090296032400889e902664072004c0010212000a000c00b01a200340048065000200a2004c06506ba0004006812f001240ac091815d084603d2006c00d0002041a006c00900ca01dc000835d02760efc815844706c608c405e814b036e0034066801a801b005c065400980ca0254004860f0296184c0a6400980ee0254004857d0e1215fc2c0858306c2000409d813d02520d7c00c8087077a005c03a82c109a619fc33c82f1003900260068008803b0864037829e801b000409d81068013004400085a30046006c04a8003002e1ab433486630296001e0c781348003000c002803900020dbc0d78011000e03ec091800f001a07841ed83a3074200240a58135028a404a006c01101f6003c0b180bf01960c4c05980fb0a0214746ad81cd001a03ac32d8669026a08f479c80fd006a098a006c1cd06c60b2c168813d05de03bc04c83ef0fb61dd2003c065203a016401c811f01b208c411c8d5b029607c40df81c50316386c7018297012a009c0d44001801a001c000800b0006007408e80a9003e052c027835d0075007e054811d0006002403380e2803b01dc0008003000e007400f805901a5007e000801d01ea026c00e80070002007c04a80030cd2008411880bd088e26ac6b581508043000480e8006803f00bc069810b026a39140a1401d8002001c0ad801d0afe007c0158021107204d432d814b0cc60054534402181560a640108f328057000c004802b02950086160810b029a050200fc57f0002000c28081af012a007c0958021052e386c6fa818b03a60f7c016802f01560c4c11b82cd1e7239e407980990a6200c2017c059000500b6799855d01550086001901d04620c5c05581370281007e00180950d3e0f747918f37084601c428e8049052e327c8768020803b00040038003003a03e41ee8efd1e463cdc21184110826089c81b904a803b001c00f813502860004003802b031a0072015c60f0326000a00fc003021600743568009031e052a00ec0ab016a025c77e40078002002c09180c9018a001c1ae81af003e032c00e80951e4603ac32d87b90269007606580030d3e00ac00e81428057032c0078163018a02cc09a88a5029619a42088e790dd60f841f186b702ee098c20b401f83d2000a003c003061a0c4c0658e3f018100060158001002203ea000c02b0002007c003402b802203fc07b83dd1dfa062c79b82970056000c3d1885b03e20592015c0ff01ee002c4f483dd0a3a0272014c077014a37c400b8122804f145405e402380223cd4365802303ea006e01982068033021c0aa827900bd003e0a48077001e003400c400f8036052403b81391b8e3d840d68107001e06ec08f401b829201dc00cc28302ad004e6f881028007002c0688003012a002c0098a691f160062009c14b0cb604d43598669006d000e0168011000e0ef400186a10026052c00d86d31de20a5c07083db010e137200dc135004e21c40408ea88027004406f8013000e4074118802d024e000c30e802b005e015c0f3801b00520524108828303c607740398076805f001c00880df20563e2c019402d8006015c0018013000e047c00880df005a04d4350800b04360f6c017874b0d6200dc334814b1f16009a01bc0bb0dc900be0018013005a04d4350873d010600bc435814b0416009a017c5f309a615242ec83c302a63aec03b402d800e047c35086d305a63bc40638297083a3cdc13780ce802701ac001c00700ca036400184210295000e031806501b2047c001814b047222947998f23026a0a5c067826f02e5000e06c8313001619a40014007800e005c0ab40078026055c7c58007005a389c017402d82aa00b2003c095000e135c08740079d2a001c011c0110099004e0ab86a10002004406f8013004500be0aa80870b75008e008815d01be052c7fe8231004600cc017402b82da0412014c20103f6107c015886e803706fc3c881c5029e05ac01580a710d60e140b48036801b00340038028802f005c00d80398016034200dc6e10072036401e81f5027e006a01ec1bb0073033c0328341020e3e2c6e88076805f108c067402d810e01d200bc029001b003434e80008027187400b88a30025009e00c88708037047c6ad80d0801b009c00880070052000434d802d000a003400d814a805b004409a814b005a0032013c005004e3e4c01c8011000e00a409683f70161009e00880df037600440138149007200340a58069005e04e472180f08073052c686800c805f00340a58d2f00d1009e003802909aa02ba00dd00313d203fc331801b1e71008608c8134803f001c34f8028801b001c06c4005808e1cdc000c02f000e002c014800109a6001438a803f004e1a42002c03f000e00a400084d3000a007c1ea800d026a0044020401f803e001c0148f8b056a40e4010800b0316176c2f9874b004f) (ReplayFast.packedGroup 1 0x14008800700060174004800115f2002406f801500f205d406e4009801a00140058f8b01be01dc802800880173e2c0058076801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30762 : (runProg 6 (evenMask 217) (s30762,get4 s30762 0) p30762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h74 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z795,Z5446,Z795,Z795⟩,⟨(R u127 Z1592 127),Z6530,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7243,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4344 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z5653,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1764,Z6771,Z1764,Z1764⟩,⟨Z2748,Z7428,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4806 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R (R Z5843 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1924,Z6917,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7726,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z5248,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1372,Z6222,Z1372,Z1372⟩,⟨(R u57 Z2091 57),(R Z7059 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5490 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1649,Z6606,Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z4476,Z287,Z287⟩,⟨Z1046,Z5681,Z1046,Z1046⟩,⟨(R u107 Z1805 107),Z6824,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2807 126),Z7516,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4879,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z5986,Z1210,Z1210⟩,⟨(R Z1972 u110 110),Z6948,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7776,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z635,(R (R Z5296 u48 48) u112 112),Z635,Z635⟩,⟨Z1427,Z6302,Z1427,Z1427⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7112 u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5540,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z6714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7328 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z309 7),Z4636,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5709,Z1076,Z1076⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,⟨(R Z2850 u63 63),Z7583,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z462,Z4964,Z462,Z462⟩,⟨(R u57 Z1239 57),Z6058,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2010 71),Z6987,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5353,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1461,Z6370,Z1461,Z1461⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7160 u74 74),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4227 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z5596,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1739,(R (R Z6744 u74 74) u108 108),Z1739,Z1739⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7354 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4716,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),Z5776,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1895,(R Z6892 u74 74),Z1895,Z1895⟩,⟨Z2878,Z7654,Z2878,Z2878⟩⟩,⟨⟨Z540,(R (R Z5040 u48 48) u112 112),Z540,Z540⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6130 u28 28) u74 74),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2052 u48 48),(R Z7027 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3322⟩,⟨⟨(R u71 Z739 71),Z5395,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z6438,Z1558,Z1558⟩,⟨Z2332,Z7209,Z2332,Z2332⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z805,Z5452,Z805,Z805⟩,⟨(R u127 Z1598 127),(R Z6546 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z7253 u28 28) u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4396 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5658,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1771,Z6778,Z1771,Z1771⟩,⟨Z2757,(R Z7447 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4831 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R (R Z5850 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1937,Z6921,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7742 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z5253,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1381,Z6242,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7064 u74 74) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5497,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1656 u94 94),Z6626,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2550 121),Z7301,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,(R (R Z4488 u48 48) u112 112),Z291,Z291⟩,⟨Z1053,Z5685,Z1053,Z1053⟩,⟨Z1819,Z6838,Z1819,Z1819⟩,⟨(R u126 Z2815 126),Z7533,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4886 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,Z6002,Z1217,Z1217⟩,⟨Z1977,Z6960,Z1977,Z1977⟩,⟨Z3071,(R Z7799 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z649,Z5316,Z649,Z649⟩,⟨Z1432,Z6318,Z1432,Z1432⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7122 u74 74),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,(R (R Z5566 u48 48) u112 112),Z899,Z899⟩,⟨Z1713,Z6720,Z1713,Z1713⟩,⟨(R u116 Z2643 116),Z7335,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4654 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R (R Z5732 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u116 Z1856 116),Z6871,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2854,(R (R Z7593 u28 28) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z514,Z4992,Z514,Z514⟩,⟨(R u121 Z1265 121),Z6074,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R Z6994 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z707 7),Z5358,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6386 u108 108),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2258,Z7175,Z2258,Z2258⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4239,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),Z5614,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,Z6751,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7364,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4746,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5786,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1900,(R Z6896 u74 74),Z1900,Z1900⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7691 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z550,Z5054,Z550,Z550⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6146 u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2057,(R Z7041 u74 74),Z2057,Z2057⟩,Z3351⟩,⟨⟨(R u71 Z746 71),(R (R Z5400 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,Z6458,Z1574,Z1574⟩,⟨(R (R Z2342 u110 110) u125 125),Z7221,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u112 112),(R (R Z5466 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6566 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),(R Z7268 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z247,Z4416,Z247,Z247⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5664,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1789 u43 43),Z6800,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2766 u125 125),Z7474,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4844,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1196,Z5864,Z1196,Z1196⟩,⟨Z1951,Z6927,Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z7749 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z618,(R (R Z5270 u48 48) u112 112),Z618,Z618⟩,⟨(R Z1391 u123 123),Z6266,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7072 u28 28) u74 74),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5519,Z864,Z864⟩,⟨(R u1 Z1666 1),Z6654,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7314,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z296,Z4545,Z296,Z296⟩,⟨Z1060,(R (R Z5690 u48 48) u112 112),Z1060,Z1060⟩,⟨Z1825,(R Z6843 u28 28),Z1825,Z1825⟩,⟨Z2825,Z7552,Z2825,Z2825⟩⟩,⟨⟨Z446,Z4932,Z446,Z446⟩,⟨Z1222,Z6018,Z1222,Z1222⟩,⟨(R u7 Z1987 7),(R Z6967 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z653,Z5325,Z653,Z653⟩,⟨Z1436,(R Z6334 u108 108),Z1436,Z1436⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R Z7131 u28 28) u74 74),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z5579,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1723,Z6730,Z1723,Z1723⟩,⟨Z2651,Z7342,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4665 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5748,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1866 u108 108),(R Z6884 u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2860 127),Z7611,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z519 u43 43),Z5015,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1274 121),Z6090,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),(R Z7000 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5375 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,Z6406,Z1490,Z1490⟩,⟨(R (R Z2267 u43 43) u48 48),Z7183,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3545⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4276,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,(R (R Z5632 u48 48) u112 112),Z969,Z969⟩,⟨Z1755,Z6758,Z1755,Z1755⟩,⟨(R u116 Z2713 116),(R Z7384 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4777 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5820 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1909,Z6901,Z1909,Z1909⟩,⟨(R u116 Z2911 116),Z7707,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z557,Z5210,Z557,Z557⟩,⟨Z1352,(R Z6166 u74 74),Z1352,Z1352⟩,⟨(R Z2077 u112 112),(R Z7047 u74 74),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3357⟩,⟨⟨Z758,Z5413,Z758,Z758⟩,⟨Z1580,Z6482,Z1580,Z1580⟩,⟨(R Z2347 u125 125),Z7227,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5482,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z6582,Z1637,Z1637⟩,⟨(R u57 Z2525 57),(R Z7279 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z269,Z4456,Z269,Z269⟩,⟨Z1032,Z5668,Z1032,Z1032⟩,⟨(R u107 Z1793 107),(R Z6808 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2771 u125 125),(R Z7479 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5966,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1963,(R Z6936 u28 28),Z1963,Z1963⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7759 u28 28) u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z628,(R (R Z5285 u48 48) u112 112),Z628,Z628⟩,⟨(R u84 Z1422 84),Z6282,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2128 121),(R Z7089 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,⟨Z882,(R (R Z5525 u48 48) u112 112),Z882,Z882⟩,⟨(R u65 Z1692 65),Z6678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z7321,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4563 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5696,Z1072,Z1072⟩,⟨Z1833,Z6856,Z1833,Z1833⟩,⟨Z2832,Z7572,Z2832,Z2832⟩⟩,⟨⟨Z456,Z4946,Z456,Z456⟩,⟨(R u84 Z1227 84),Z6042,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1995 7),(R Z6978 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5340,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1440 84),Z6354,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2233 107),(R (R Z7148 u74 74) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3498⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4192,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z910,Z5590,Z910,Z910⟩,⟨Z1731,(R Z6737 u74 74),Z1731,Z1731⟩,⟨(R u116 Z2695 116),Z7348,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4679,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R (R Z5769 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1885,(R Z6888 u74 74),Z1885,Z1885⟩,⟨(R u127 Z2866 127),Z7637,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5036 u48 48) u112 112),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1280 121),(R Z6114 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2036,Z7021,Z2036,Z2036⟩,Z3317⟩,⟨⟨(R u7 Z723 7),Z5380,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6422,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7198 u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4287 u48 48) u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),Z5641,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,Z6765,Z1760,Z1760⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7394 u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z341 7),Z4793,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R Z5838 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1920,Z6910,Z1920,Z1920⟩,⟨(R u116 Z2921 116),(R Z7719 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z577,Z5233,Z577,Z577⟩,⟨Z1361,Z6202,Z1361,Z1361⟩,⟨(R Z2081 u112 112),(R Z7055 u74 74),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3375⟩,⟨⟨(R Z783 u48 48),(R (R Z5436 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1584,Z6506,Z1584,Z1584⟩,⟨(R (R (R Z2424 u43 43) u48 48) u63 63),(R Z7234 u108 108),(R (R (R Z2424 u43 43) u48 48) u63 63),(R (R (R Z2424 u43 43) u48 48) u63 63)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z796,(R (R Z5447 u48 48) u112 112),Z796,Z796⟩,⟨(R u127 Z1594 127),(R Z6534 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u107 Z2440 107),(R Z7244 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4361,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5655,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,⟨Z2749,(R Z7430 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z362 71),Z4811,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R Z5845 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1925,Z6918,Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z7729 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z5250,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1373,Z6230,Z1373,Z1373⟩,⟨(R u57 Z2093 57),(R Z7060 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5491 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1652,Z6610,Z1652,Z1652⟩,⟨(R u121 Z2544 121),Z7296,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z288,(R (R Z4485 u48 48) u112 112),Z288,Z288⟩,⟨Z1047,Z5682,Z1047,Z1047⟩,⟨(R u107 Z1808 107),Z6828,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2809 126),(R Z7518 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4883 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5990 u28 28),Z1212,Z1212⟩,⟨(R Z1974 u110 110),Z6953,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3020 57),Z7782,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z5301,Z644,Z644⟩,⟨(R u84 Z1428 84),Z6306,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7113 u74 74),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R (R Z5544 u48 48) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z6715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7331,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z312 7),Z4644,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,(R (R Z5710 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u116 Z1850 116),(R Z6865 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2851 u63 63),(R Z7584 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨(R u57 Z1242 57),(R Z6062 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),(R Z6988 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5355,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1464,Z6374,Z1464,Z1464⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7162 u74 74),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4228 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z5606,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,(R Z6747 u74 74),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7356 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4724,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z5777,Z1129,Z1129⟩,⟨Z1897,(R Z6893 u74 74),Z1897,Z1897⟩,⟨Z2888,(R Z7663 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z546,Z5042,Z546,Z546⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6134 u74 74),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2053,Z7030,Z2053,Z2053⟩,Z3323⟩,⟨⟨(R u71 Z740 71),(R (R Z5397 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z6446,Z1559,Z1559⟩,⟨Z2334,Z7210,Z2334,Z2334⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z806 u112 112),(R (R Z5457 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1600,(R Z6550 u28 28),Z1600,Z1600⟩,⟨Z2507,Z7259,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4399,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5659,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1777,Z6787,Z1777,Z1777⟩,⟨Z2758,Z7455,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),Z4836,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5855,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6922 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7743 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z599,Z5255,Z599,Z599⟩,⟨Z1384,Z6250,Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R Z7067 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3895,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5501,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u94 94),Z6630,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2551 121),(R Z7303 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z4531,Z293,Z293⟩,⟨Z1054,(R (R Z5687 u48 48) u112 112),Z1054,Z1054⟩,⟨Z1820,(R Z6840 u28 28),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z7540,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4887 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z6006,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1981 7),(R Z6961 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7808 u108 108),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z650,Z5317,Z650,Z650⟩,⟨Z1433,Z6322,Z1433,Z1433⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7123 u74 74),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z5567 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1717,Z6725,Z1717,Z1717⟩,⟨(R u116 Z2645 116),Z7337,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4655 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5736 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1857,Z6873,Z1857,Z1857⟩,⟨Z2855,Z7599,Z2855,Z2855⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4995 u48 48) u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1268 121),Z6078,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),(R Z6995 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z710 7),Z5360,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,Z6390,Z1484,Z1484⟩,⟨Z2262,Z7176,Z2262,Z2262⟩,Z3522⟩⟩,⟨⟨⟨Z141,Z4243,Z141,Z141⟩,⟨(R u84 Z948 84),Z5615,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,Z6752,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7376,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z334,Z4749,Z334,Z334⟩,⟨(R u7 Z1139 7),(R (R Z5817 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1902,(R (R Z6897 u74 74) u108 108),Z1902,Z1902⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z7693 u28 28) u108 108),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z551,Z5196,Z551,Z551⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z6150 u74 74),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2059,(R Z7042 u74 74),Z2059,Z2059⟩,Z3352⟩,⟨⟨(R u71 Z748 71),(R (R Z5401 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u63 63),Z6462,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7222,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u112 112),Z5468,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6570,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z7272,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z262,Z4427,Z262,Z262⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5665 u48 48) u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1790 u43 43),Z6801,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2767 u125 125),(R Z7475 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4852 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5954,Z1197,Z1197⟩,⟨Z1954,(R Z6928 u108 108),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z5271,Z620,Z620⟩,⟨(R Z1392 u123 123),Z6270,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7073 u74 74),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z869,Z5521,Z869,Z869⟩,⟨(R u1 Z1672 1),(R Z6658 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7316 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z297,Z4548,Z297,Z297⟩,⟨Z1064,(R (R Z5691 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1827,(R (R Z6844 u28 28) u108 108),Z1827,Z1827⟩,⟨Z2826,(R Z7553 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z450,Z4935,Z450,Z450⟩,⟨Z1224,Z6026,Z1224,Z1224⟩,⟨(R u7 Z1990 7),Z6971,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z654,Z5328,Z654,Z654⟩,⟨(R u84 Z1437 84),Z6338,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2226 107),(R (R (R Z7133 u28 28) u74 74) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z5584,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,(R Z6731 u74 74),Z1724,Z1724⟩,⟨Z2652,(R Z7343 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4666 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5750,Z1103,Z1103⟩,⟨Z1871,(R Z6885 u74 74),Z1871,Z1871⟩,⟨(R u127 Z2862 127),(R Z7619 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z522,Z5016,Z522,Z522⟩,⟨(R u121 Z1276 121),Z6098,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z7003,Z2030,Z2030⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z719 7),Z5376,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6410 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,Z7187,Z2295,Z2295⟩,Z3546⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4282,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5633 u48 48) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,Z6759,Z1757,Z1757⟩,⟨Z2719,Z7385,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z4782,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5821 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1911,Z6904,Z1911,Z1911⟩,⟨Z2912,(R Z7708 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z559,(R (R Z5215 u48 48) u112 112),Z559,Z559⟩,⟨Z1355,Z6174,Z1355,Z1355⟩,⟨(R Z2078 u112 112),(R Z7048 u74 74),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3359⟩,⟨⟨Z770,Z5415,Z770,Z770⟩,⟨Z1581,Z6490,Z1581,Z1581⟩,⟨Z2401,Z7230,Z2401,Z2401⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,(R Z6586 u108 108),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z7280,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z4464,Z270,Z270⟩,⟨Z1038,Z5669,Z1038,Z1038⟩,⟨(R u107 Z1796 107),Z6812,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2800 126),Z7495,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5970,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1966,Z6937,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7760 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,(R (R Z5292 u48 48) u112 112),Z629,Z629⟩,⟨Z1423,Z6290,Z1423,Z1423⟩,⟨Z2136,(R Z7094 u74 74),Z2136,Z2136⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5526,Z883,Z883⟩,⟨(R u65 Z1694 65),Z6686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7324,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4564 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,Z5698,Z1073,Z1073⟩,⟨Z1836,Z6857,Z1836,Z1836⟩,⟨Z2837,Z7577,Z2837,Z2837⟩⟩,⟨⟨Z459,Z4947,Z459,Z459⟩,⟨Z1228,Z6046,Z1228,Z1228⟩,⟨(R u7 Z1996 7),Z6981,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5345 u48 48) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1443,Z6358,Z1443,Z1443⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7152 u74 74),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4196,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R (R Z5591 u48 48) u112 112),Z915,Z915⟩,⟨Z1734,(R (R Z6738 u28 28) u74 74),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7349 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4683,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R (R Z5770 u48 48) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1888,(R Z6889 u74 74),Z1888,Z1888⟩,⟨(R u127 Z2868 127),Z7638,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5037 u48 48) u112 112),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1282,(R Z6118 u74 74),Z1282,Z1282⟩,⟨Z2042,Z7022,Z2042,Z2042⟩,Z3318⟩,⟨⟨(R u7 Z725 7),(R (R Z5390 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7202,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3606⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4288 u48 48) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5645,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1761,Z6766,Z1761,Z1761⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7405,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),Z4794,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5839 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1921,Z6911,Z1921,Z1921⟩,⟨(R u116 Z2923 116),Z7720,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z578,Z5235,Z578,Z578⟩,⟨(R (R Z1363 u28 28) u155 155),Z6210,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2082 u112 112),(R Z7056 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3376⟩,⟨⟨Z785,Z5441,Z785,Z785⟩,⟨(R u127 Z1586 127),Z6510,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2426 u43 43) u48 48) u63 63),Z7240,(R (R (R Z2426 u43 43) u48 48) u63 63),(R (R (R Z2426 u43 43) u48 48) u63 63)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z5449,Z798,Z798⟩,⟨(R u127 Z1595 127),(R Z6538 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2441 127),Z7247,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5656 u48 48) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1766,Z6774,Z1766,Z1766⟩,⟨Z2751,Z7438,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4819 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R Z5847 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1928,Z6919,Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z7735 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R Z5251 u48 48) u112 112),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1375,Z6234,Z1375,Z1375⟩,⟨(R u57 Z2100 57),(R Z7062 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z5492 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1654 u94 94),(R Z6614 u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7297 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,(R (R Z4486 u48 48) u112 112),Z289,Z289⟩,⟨Z1049,Z5683,Z1049,Z1049⟩,⟨Z1814,Z6833,Z1814,Z1814⟩,⟨(R u126 Z2812 126),(R Z7525 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4884 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),Z5994,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1975 u110 110),(R Z6955 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),(R Z7783 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z5310,Z646,Z646⟩,⟨(R u84 Z1429 84),(R Z6310 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7114 u74 74) u108 108),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5549,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z6718,Z1706,Z1706⟩,⟨(R u116 Z2640 116),Z7332,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4649 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5715,Z1079,Z1079⟩,⟨Z1851,Z6869,Z1851,Z1851⟩,⟨Z2852,Z7587,Z2852,Z2852⟩⟩,⟨⟨Z499,Z4979,Z499,Z499⟩,⟨(R u57 Z1245 57),Z6066,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2013 71),Z6991,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5356 u48 48) u112 112),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6378,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2256,(R Z7166 u74 74),Z2256,Z2256⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5610 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,Z6748,Z1741,Z1741⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7357 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4741,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5781,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1898,(R Z6894 u74 74),Z1898,Z1898⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7674 u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z547,Z5045,Z547,Z547⟩,⟨Z1316,(R Z6138 u74 74),Z1316,Z1316⟩,⟨(R Z2054 u48 48),(R Z7039 u74 74),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3325⟩,⟨⟨(R u71 Z742 71),(R (R Z5398 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,Z6450,Z1564,Z1564⟩,⟨Z2336,Z7216,Z2336,Z2336⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u112 112),Z5458,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1606,(R (R Z6554 u28 28) u108 108),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z7266,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4408,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),Z5660,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1787 u43 43),Z6788,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2761,Z7468,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),Z4839,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5858,Z1182,Z1182⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6923,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z609,Z5256,Z609,Z609⟩,⟨(R Z1389 u123 123),(R Z6254 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2117 121),(R Z7068 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3927,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5504,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z6634,Z1659,Z1659⟩,⟨Z2556,Z7308,Z2556,Z2556⟩⟩,⟨⟨Z294,Z4539,Z294,Z294⟩,⟨Z1056,(R (R Z5688 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1822,(R Z6841 u28 28),Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R Z7542 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z436 u74 74),Z4899,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1220 84),Z6010,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1984 7),Z6965,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7823 u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z651,Z5319,Z651,Z651⟩,⟨(R u84 Z1434 84),Z6326,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z7124 u74 74) u108 108),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R (R Z5570 u48 48) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1718,Z6726,Z1718,Z1718⟩,⟨(R u116 Z2646 116),Z7338,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4659 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5741,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1860 116),(R Z6874 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2856 127),Z7606,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z517 u43 43),Z5000,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1270 121),Z6082,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),(R Z6996 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z713 7),Z5361,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,Z6398,Z1485,Z1485⟩,⟨(R (R Z2264 u43 43) u48 48),Z7177,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3524⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4248,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z5625 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1750,Z6753,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7377,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4772,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5818 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1903,(R Z6898 u74 74),Z1903,Z1903⟩,⟨(R u116 Z2905 116),Z7699,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z553,(R (R Z5201 u48 48) u112 112),Z553,Z553⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z6154 u74 74) u108 108),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2069,(R (R Z7043 u28 28) u74 74),Z2069,Z2069⟩,Z3353⟩,⟨⟨(R u71 Z749 71),Z5406,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u63 63),Z6474,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7223 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z5471,Z811,Z811⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6574,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),(R Z7274 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z267,(R (R Z4444 u48 48) u112 112),Z267,Z267⟩,⟨(R u84 Z1017 84),Z5666,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u43 43),Z6805,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2769 u125 125),Z7476,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4861 u48 48) u112 112),Z386,Z386⟩,⟨Z1198,(R Z5958 u74 74),Z1198,Z1198⟩,⟨Z1957,Z6931,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R Z1393 u123 123),Z6274,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7076 u74 74),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3988,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5522,Z873,Z873⟩,⟨(R Z1680 u161 161),Z6662,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7319,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z298,(R (R Z4561 u48 48) u112 112),Z298,Z298⟩,⟨Z1067,Z5694,Z1067,Z1067⟩,⟨Z1829,(R Z6847 u28 28),Z1829,Z1829⟩,⟨Z2828,Z7554,Z2828,Z2828⟩⟩,⟨⟨Z452,Z4940,Z452,Z452⟩,⟨(R u84 Z1225 84),(R Z6030 u74 74),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z657,(R (R Z5333 u48 48) u112 112),Z657,Z657⟩,⟨(R u84 Z1438 84),Z6346,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2228 107),(R Z7139 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5587,Z908,Z908⟩,⟨Z1726,(R Z6732 u74 74),Z1726,Z1726⟩,⟨Z2658,Z7345,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4667 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5761 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1874,(R Z6886 u74 74),Z1874,Z1874⟩,⟨Z2863,(R Z7623 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z523 107),Z5019,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1277 121),(R Z6102 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2031,Z7010,Z2031,Z2031⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z720 7),Z5377,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6414,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,Z7190,Z2310,Z2310⟩,Z3547⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4284,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5634 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,(R Z6760 u108 108),Z1758,Z1758⟩,⟨Z2732,Z7387,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z339 7),Z4787,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5826,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1914,Z6905,Z1914,Z1914⟩,⟨Z2914,Z7712,Z2914,Z2914⟩⟩,⟨⟨Z561,Z5220,Z561,Z561⟩,⟨Z1358,Z6178,Z1358,Z1358⟩,⟨Z2079,(R (R Z7049 u74 74) u108 108),Z2079,Z2079⟩,Z3372⟩,⟨⟨Z779,(R (R Z5424 u48 48) u112 112),Z779,Z779⟩,⟨Z1582,(R Z6494 u28 28),Z1582,Z1582⟩,⟨(R (R (R Z2422 u43 43) u48 48) u63 63),Z7232,(R (R (R Z2422 u43 43) u48 48) u63 63),(R (R (R Z2422 u43 43) u48 48) u63 63)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5488 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,Z6598,Z1640,Z1640⟩,⟨(R u121 Z2538 121),(R Z7283 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z271,Z4473,Z271,Z271⟩,⟨Z1041,Z5670,Z1041,Z1041⟩,⟨(R u107 Z1799 107),Z6818,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2803 126),Z7506,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4866,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1207 u20 20),Z5974,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1969,Z6940,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7765 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z631,(R (R Z5293 u48 48) u112 112),Z631,Z631⟩,⟨(R u84 Z1425 84),Z6294,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2140,(R Z7101 u74 74),Z2140,Z2140⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4022 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5527,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),(R Z6698 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7326,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4624 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,Z5700,Z1074,Z1074⟩,⟨Z1845,Z6858,Z1845,Z1845⟩,⟨Z2848,Z7580,Z2848,Z2848⟩⟩,⟨⟨Z460,Z4950,Z460,Z460⟩,⟨Z1232,Z6050,Z1232,Z1232⟩,⟨(R u7 Z1997 7),Z6984,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z3245 127)⟩,⟨⟨Z680,Z5350,Z680,Z680⟩,⟨Z1447,(R Z6362 u28 28),Z1447,Z1447⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7158 u74 74),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5592,Z917,Z917⟩,⟨Z1735,(R Z6742 u74 74),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7352,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4688,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R (R Z5771 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1893,(R Z6890 u74 74),Z1893,Z1893⟩,⟨(R u127 Z2869 127),(R Z7639 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5038 u48 48) u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1288,(R Z6122 u74 74),Z1288,Z1288⟩,⟨Z2046,(R Z7023 u108 108),Z2046,Z2046⟩,Z3319⟩,⟨⟨(R u71 Z733 71),Z5392,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z6430,Z1554,Z1554⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7203,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3608⟩⟩,⟨⟨⟨Z189,Z4308,Z189,Z189⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5648,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1762,Z6767,Z1762,Z1762⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7417,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z343 7),Z4797,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R (R Z5840 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1922,Z6912,Z1922,Z1922⟩,⟨Z2928,Z7722,Z2928,Z2928⟩⟩,⟨⟨Z580,Z5245,Z580,Z580⟩,⟨(R (R Z1364 u28 28) u155 155),Z6214,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2083,(R Z7057 u74 74),Z2083,Z2083⟩,Z3378⟩,⟨⟨Z787,Z5443,Z787,Z787⟩,⟨(R u127 Z1588 127),Z6514,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7241,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z801,Z5450,Z801,Z801⟩,⟨(R u127 Z1597 127),(R Z6542 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7251 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),Z5657,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1768,(R Z6775 u108 108),Z1768,Z1768⟩,⟨Z2755,Z7443,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),Z4824,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z5848 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7741 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z597 u108 108),Z5252,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1379,Z6238,Z1379,Z1379⟩,⟨(R u57 Z2102 57),(R Z7063 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5496,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1655 u94 94),Z6618,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2548 121),Z7298,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,(R (R Z4487 u48 48) u112 112),Z290,Z290⟩,⟨Z1051,Z5684,Z1051,Z1051⟩,⟨Z1818,Z6834,Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4885 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),Z5998,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1976 u110 110),Z6959,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3033 57),Z7798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z5315,Z647,Z647⟩,⟨(R u84 Z1431 84),Z6314,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7117 u74 74),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4044,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R (R Z5559 u48 48) u112 112),Z897,Z897⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z7333 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4651 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5725 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u116 Z1854 116),(R Z6870 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2853 127),(R Z7591 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z505,Z4989,Z505,Z505⟩,⟨(R u57 Z1248 57),Z6070,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),(R Z6993 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z705,Z5357,Z705,Z705⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6382,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2257,Z7174,Z2257,Z2257⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4236,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5613,Z943,Z943⟩,⟨Z1744,Z6750,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7358 u28 28) u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4745,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5784,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1899,(R Z6895 u74 74),Z1899,Z1899⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7678 u108 108),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z548,Z5049,Z548,Z548⟩,⟨(R Z1336 u94 94),(R Z6142 u74 74),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2055 u48 48),(R Z7040 u74 74),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3326⟩,⟨⟨(R u71 Z745 71),(R (R Z5399 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,(R Z6454 u28 28),Z1565,Z1565⟩,⟨Z2339,Z7219,Z2339,Z2339⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u112 112),Z5462,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1614,(R Z6558 u28 28),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z7267,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4413,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5661,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1788,(R Z6789 u108 108),Z1788,Z1788⟩,⟨Z2764,(R Z7470 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4842 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,Z5860,Z1191,Z1191⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6926,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),(R Z7748 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,Z5266,Z615,Z615⟩,⟨(R Z1390 u123 123),Z6262,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2119 121),(R Z7070 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z5506,Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z6638 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7309,Z2560,Z2560⟩⟩,⟨⟨Z295,Z4543,Z295,Z295⟩,⟨Z1058,(R (R Z5689 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1823,(R Z6842 u28 28),Z1823,Z1823⟩,⟨Z2821,Z7546,Z2821,Z2821⟩⟩,⟨⟨Z441,Z4927,Z441,Z441⟩,⟨(R u84 Z1221 84),(R Z6014 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1986 7),Z6966,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7836,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z652,(R (R Z5320 u48 48) u112 112),Z652,Z652⟩,⟨(R u84 Z1435 84),Z6330,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7127 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4096 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5575,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1720,Z6728,Z1720,Z1720⟩,⟨(R u116 Z2649 116),(R Z7339 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4660 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5745,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1863 116),Z6877,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 Z2859 127),(R Z7608 u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5014 u48 48) u112 112),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1271 121),(R Z6086 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z714 7),Z5371,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z6402,Z1487,Z1487⟩,⟨(R Z2266 u43 43),Z7182,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3525⟩⟩,⟨⟨⟨Z163,Z4256,Z163,Z163⟩,⟨(R u84 Z952 84),Z5630,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1753,(R Z6754 u28 28),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7383,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4774,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R (R Z5819 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1905,(R Z6900 u74 74),Z1905,Z1905⟩,⟨(R u116 Z2910 116),Z7706,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z555,Z5206,Z555,Z555⟩,⟨Z1341,(R Z6158 u74 74),Z1341,Z1341⟩,⟨Z2072,(R Z7045 u74 74),Z2072,Z2072⟩,Z3355⟩,⟨⟨(R u71 Z751 71),Z5410,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1579 u63 63),(R Z6478 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7226,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5481 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6578,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2524 57),Z7278,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,Z4447,Z268,Z268⟩,⟨Z1023,Z5667,Z1023,Z1023⟩,⟨Z1792,Z6807,Z1792,Z1792⟩,⟨(R Z2770 u125 125),Z7478,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,Z4862,Z387,Z387⟩,⟨Z1202,Z5962,Z1202,Z1202⟩,⟨Z1960,Z6934,Z1960,Z1960⟩,⟨(R u121 Z2963 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z5275,Z625,Z625⟩,⟨Z1421,(R Z6278 u108 108),Z1421,Z1421⟩,⟨(R u121 Z2126 121),(R (R Z7078 u74 74) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3996,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z881,Z5524,Z881,Z881⟩,⟨(R u65 Z1689 65),(R Z6674 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7320,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4562 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1070,Z5695,Z1070,Z1070⟩,⟨Z1831,Z6850,Z1831,Z1831⟩,⟨Z2831,(R Z7557 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z453,Z4942,Z453,Z453⟩,⟨(R u84 Z1226 84),Z6038,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1993 7),Z6977,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z663,Z5338,Z663,Z663⟩,⟨Z1439,Z6350,Z1439,Z1439⟩,⟨(R u107 Z2230 107),(R Z7146 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z5588,Z909,Z909⟩,⟨Z1729,(R Z6736 u74 74),Z1729,Z1729⟩,⟨(R Z2665 u123 123),Z7347,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4668 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R (R Z5768 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1879,(R Z6887 u74 74),Z1879,Z1879⟩,⟨(R u127 Z2865 127),(R Z7629 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z525,(R (R Z5029 u48 48) u112 112),Z525,Z525⟩,⟨(R u121 Z1279 121),(R Z6110 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z7016,Z2033,Z2033⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z722 7),Z5379,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6418,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2313,Z7196,Z2313,Z2313⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4286 u48 48) u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5636 u48 48) u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1759,Z6763,Z1759,Z1759⟩,⟨Z2735,Z7391,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4792 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1919,Z6906,Z1919,Z1919⟩,⟨(R u116 Z2916 116),Z7718,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z564,Z5223,Z564,Z564⟩,⟨Z1359,(R Z6194 u28 28),Z1359,Z1359⟩,⟨(R Z2080 u112 112),(R Z7054 u74 74),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3373⟩,⟨⟨(R Z780 u48 48),Z5429,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u127 Z1583 127),Z6502,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2423 u43 43) u48 48),Z7233,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5489 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1642,Z6602,Z1642,Z1642⟩,⟨(R u121 Z2541 121),Z7293,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z284,Z4475,Z284,Z284⟩,⟨Z1044,(R (R Z5680 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u107 Z1802 107),Z6823,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2806 126),(R Z7508 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4876 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),Z5978,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1971 u110 110),(R Z6942 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7770,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z632,(R (R Z5294 u48 48) u112 112),Z632,Z632⟩,⟨Z1426,Z6298,Z1426,Z1426⟩,⟨Z2151,(R Z7107 u74 74),Z2151,Z2151⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4024 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5530,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z6713 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z7327,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z308 7),Z4628,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1075,Z5703,Z1075,Z1075⟩,⟨(R u116 Z1847 116),(R Z6859 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2849 u63 63),Z7582,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z461,Z4956,Z461,Z461⟩,⟨Z1235,Z6054,Z1235,Z1235⟩,⟨(R u71 Z2007 71),Z6986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5352,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1459,Z6366,Z1459,Z1459⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z7159 u74 74) u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z5593,Z935,Z935⟩,⟨Z1736,(R Z6743 u74 74),Z1736,Z1736⟩,⟨(R u116 Z2700 116),(R Z7353 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4711,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R (R Z5772 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1894,(R (R Z6891 u28 28) u74 74),Z1894,Z1894⟩,⟨Z2874,(R Z7646 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5039 u48 48) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6126 u74 74),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2049,Z7026,Z2049,Z2049⟩,Z3321⟩,⟨⟨(R u71 Z736 71),Z5393,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1555,(R Z6434 u108 108),Z1555,Z1555⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7204,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3609⟩⟩,⟨⟨⟨Z194,(R (R Z4342 u48 48) u112 112),Z194,Z194⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5650,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1763,Z6768,Z1763,Z1763⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7423,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z344 7),Z4801,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z5841 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1923,Z6916,Z1923,Z1923⟩,⟨(R u57 Z2939 57),(R Z7723 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z589,Z5247,Z589,Z589⟩,⟨Z1370,(R Z6218 u108 108),Z1370,Z1370⟩,⟨(R u57 Z2089 57),(R (R Z7058 u28 28) u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380⟩,⟨⟨Z790,Z5444,Z790,Z790⟩,⟨(R u127 Z1589 127),(R Z6518 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2438 107),Z7242,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30762 ok30762)
