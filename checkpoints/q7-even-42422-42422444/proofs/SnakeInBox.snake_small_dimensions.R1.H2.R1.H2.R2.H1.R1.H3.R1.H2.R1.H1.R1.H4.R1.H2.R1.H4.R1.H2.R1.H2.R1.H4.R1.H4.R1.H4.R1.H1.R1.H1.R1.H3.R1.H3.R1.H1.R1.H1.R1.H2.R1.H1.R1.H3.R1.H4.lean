import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053942377423388726) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 94563637755948) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 1026930672914825288) (lf 16040730831) (lf 16040730831)) (node (lf 1040503) (lf 138000118513706) (lf 1040503) (lf 1040503))) (node (node (lf 13490135177) (lf 1080973870792310856) (lf 13490135177) (lf 13490135177)) (node (lf 7449468967) (lf 98961684267060) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1080992560946430036) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 747672309632122888) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 12013723795) (lf 12013723795)) (node (lf 1116998272919437464) (lf 1026920777310175286) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 141302345490593) (lf 1103496267042521096) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211591) (lf 76971720097804) (lf 3211591) (lf 3211591))) (node (node (lf 14698111123) (lf 981868287690899480) (lf 14698111123) (lf 14698111123)) (node (lf 5839052867) (lf 1053965465221333050) (lf 5839052867) (lf 5839052867)) (node (lf 7584211051) (lf 1130525562327777302) (lf 7584211051) (lf 7584211051)) (node (lf 83571944095768) (lf 855775194571587622) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 1335429) (lf 117653516009483) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 8412679162496524402732) (lf 1450151) (lf 1450151)) (node (lf 132506252353681) (lf 119852807913548) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056381) (lf 1130514569895690302) (lf 2056381) (lf 2056381))) (node (node (lf 11611021453) (lf 131950724382796) (lf 11611021453) (lf 11611021453)) (node (lf 12953460881) (lf 98964502904884) (lf 12953460881) (lf 12953460881)) (node (lf 6107521051) (lf 9150639020528540401750) (lf 6107521051) (lf 6107521051)) (node (lf 3211553) (lf 936823495189987336) (lf 3211553) (lf 3211553))) (node (node (lf 810731505810817156) (lf 128652189614186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956091) (lf 8634103147273783115830) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1103478675124649996) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 720658409657204758) (lf 3490135) (lf 3490135))) (node (node (lf 4228128799) (lf 8855401009271242670104) (lf 4228128799) (lf 4228128799)) (node (lf 5973286981) (lf 8855337980866691924032) (lf 5973286981) (lf 5973286981)) (node (lf 131957436268750) (lf 1130494776672829472) (lf 131957436268750) (lf 131957436268750)) (node (lf 819749699509993516) (lf 7453367404769078444074) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 2483101701) (lf 131948912001035) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 7084369478396991160372) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933445) (lf 1026943867054456908) (lf 5704933445) (lf 5704933445)) (node (lf 17248821441) (lf 138003608223814) (lf 17248821441) (lf 17248821441))) (node (node (lf 113259362467974) (lf 136347495596043) (lf 113259362467974) (lf 113259362467974)) (node (lf 169328347742228) (lf 963870381587251254) (lf 169328347742228) (lf 169328347742228)) (node (lf 696397) (lf 9150666047623862812768) (lf 696397) (lf 696397)) (node (lf 3457325) (lf 8191020978444014092300) (lf 3457325) (lf 3457325))) (node (node (lf 963870385950048390) (lf 774702707247513624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575613) (lf 1026926274868150330) (lf 12953575613) (lf 12953575613)) (node (lf 6644359207) (lf 1103469879568367636) (lf 6644359207) (lf 6644359207)) (node (lf 3482023) (lf 882787996242837526) (lf 3482023) (lf 3482023))) (node (node (lf 10805780625) (lf 6715425585324827770924) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 1116998268757901376) (lf 58829979639883) (lf 58829979639883)) (node (lf 9445818464107209818288) (lf 1103475378200330276) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 94567329153068) (lf 107758045675588) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 73735) (lf 1026926277485690944) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 98964502691892) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804653068439) (lf 1117010363385823316) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 5903624711100845686792) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 117657073336406) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 9150449851752004452406) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 1130488177992351752) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 738667310608580620) (lf 3522871) (lf 3522871))) (node (node (lf 84122774184073) (lf 1116976278525132824) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 131948912148538) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 1130534358286712852) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 7453250305681208459296) (lf 3408255) (lf 3408255))) (node (node (lf 15235080355) (lf 94563100737580) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 9150639008433912496192) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 137999849930790) (lf 2023635) (lf 2023635)) (lf 1116991672963498036)))) (node (node (node (node (lf 548869) (lf 1080963973643681803) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 1026915279751970860) (lf 125906229502117) (lf 125906229502117)) (node (lf 1071978771065200842) (lf 109959619182664) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7986667575) (lf 1130511270421233712) (lf 7986667575) (lf 7986667575))) (node (node (lf 221195) (lf 9060384844) (lf 221195) (lf 221195)) (node (lf 62126769446959) (lf 1026919677798481972) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 131949851967572) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 765686708141637640) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 1080989263955099748) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 100064014532662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668512) (lf 1130525561388253192) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195211) (lf 5903633724897170210836) (lf 3195211) (lf 3195211))) (node (node (lf 12684894363) (lf 1116976278525280280) (lf 12684894363) (lf 12684894363)) (node (lf 44535120453701) (lf 1080989262411497530) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574799) (lf 1130494776270176282) (lf 69826572574799) (lf 69826572574799)) (node (lf 1008889888475185176) (lf 91265371258918) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1335431) (lf 119856096297018) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 8412697176895033917484) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 131948912214092) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 1130534361105285182) (lf 2007277) (lf 2007277))) (node (node (lf 139271) (lf 117656804573268) (lf 139271) (lf 139271)) (node (lf 3691421747) (lf 8412697181293080428596) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 5682263784414951669772) (lf 3195173) (lf 3195173))) (node (node (lf 47832447000599) (lf 131950456062064) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705583) (lf 8855491097756464660534) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 134699570216972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293535) (lf 7010510428015306260502) (lf 3293535) (lf 3293535))) (node (node (lf 6375596059) (lf 8855446045267516456984) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 981890277923455040) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211025) (lf 1130507970812559392) (lf 7584211025) (lf 7584211025)) (node (lf 94567060308012) (lf 8191210149419573297200) (lf 94567060308012) (lf 94567060308012)))) (node (node (node (lf 2483200005) (lf 9329164346) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 123153758814284) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 138002265997386) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 981902375571374166) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 1053942375476838454) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 9150666049822886068324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 6272568601973985820684) (lf 3260721) (lf 3260721))) (node (node (lf 48929945346069) (lf 819738700702728216) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691323553) (lf 105561572507706) (lf 106115691323553) (lf 106115691323553)) (node (lf 827465) (lf 1103473178103300116) (lf 827465) (lf 827465)) (node (lf 3539315) (lf 909809594007109654) (lf 3539315) (lf 3539315))) (node (node (lf 15100813457) (lf 810742496564248620) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 1130507971080994852) (lf 974931) (lf 974931)) (node (lf 98961147199495) (lf 130849266401350) (lf 98961147199495) (lf 98961147199495)))) (node (node (node (lf 1122439) (lf 1116998270033264704) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 8265006135112823734324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135254360342678) (lf 1080983764853276756) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195149) (lf 6124994647185017716744) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 12953510041) (lf 900819989488533558) (lf 12953510041) (lf 12953510041)) (node (lf 123160269340878) (lf 1130493675550572552) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473723) (lf 8781397853597086302220) (lf 3473723) (lf 3473723))) (node (node (lf 10268893321) (lf 8043645190834743672856) (lf 10268893321) (lf 10268893321)) (node (lf 55530505183301) (lf 131948912214074) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224444023324234498250) (lf 1130493676490096662) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539327) (lf 7010528450110397169700) (lf 3539327) (lf 3539327))) (node (node (lf 1351717) (lf 864785691555921964) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1116998269160849472) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 134701315194918) (lf 1859795) (lf 1859795)) (lf 100064886734902)))) (node (node (node (node (lf 548875) (lf 100064887291958) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 963864884029325356) (lf 1368103) (lf 1368103)) (node (lf 101553901283135817486237712) (lf 1008916276150272072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 1130514568956166192) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 117657073008716) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 98964502839348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 8191210127429340741640) (lf 3408153) (lf 3408153))) (node (node (lf 46732801155093) (lf 125353386295396) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 8412697182392592056374) (lf 12953559213) (lf 12953559213)) (node (lf 827491) (lf 1130485979237498892) (lf 827491) (lf 827491)) (node (lf 3211601) (lf 8781325800401094754324) (lf 3211601) (lf 3211601))) (node (node (lf 12684894357) (lf 1008889885857841176) (lf 12684894357) (lf 12684894357)) (node (lf 48933703852103) (lf 1117021358502264890) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324271) (lf 1130511268944838682) (lf 69826438324271) (lf 69826438324271)) (node (lf 1080947482513244184) (lf 999890383050309670) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1597579) (lf 125351036928007) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 1117010363385823308) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 138001863344196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647199) (lf 123154362794068) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 1053941277307781172) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331803290) (lf 8855491117547673960538) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227943) (lf 6272559594774731063308) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279848181766) (lf 7084324427007554584600) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1573055) (lf 1080963974583681078) (lf 1573055) (lf 1573055)) (node (lf 9003074083391570215076) (lf 1130517865075179532) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 8781397859094644441110) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 9150611964845915668504) (lf 1318945) (lf 1318945)) (node (lf 13960290500) (lf 1116998268757835840) (lf 13960290500) (lf 13960290500)) (node (lf 1657386792661942320) (lf 137999447277600) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 981879286095626284) (lf 8781650074967428808752) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 11074084997) (lf 105562445021248) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 9150404814656219037748) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 125352782102604) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 1130525566220091472) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1026938369496236043) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 864791189114060854) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 1080992561886003306) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 8781325796003048243212) (lf 3391797) (lf 3391797))) (node (node (lf 18143619751945) (lf 8633895965198249279512) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595480224) (lf 1008916274136809530) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121098341) (lf 1130500273425743892) (lf 8121098341) (lf 8121098341)) (node (lf 3424633) (lf 7010510430214329516058) (lf 3424633) (lf 3424633))) (node (node (lf 1335331) (lf 810742499382820908) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 981890280339488832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1666396739890462770) (lf 134701180977188) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965375320116))) (node (node (node (lf 40133852209157) (lf 109960223096904) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 9150449850652492824628) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 1053965465221333076) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 8191029983444245594120) (lf 3162383) (lf 3162383))) (node (node (lf 5570207763) (lf 119856096591962) (lf 5570207763) (lf 5570207763)) (node (lf 16711606425) (lf 1026920777310109750) (lf 16711606425) (lf 16711606425)) (node (lf 6510338129) (lf 1103478674856214536) (lf 6510338129) (lf 6510338129)) (node (lf 3350935) (lf 765688908372852748) (lf 3350935) (lf 3350935))) (node (node (lf 10805780617) (lf 864774699795087384) (lf 10805780617) (lf 10805780617)) (node (lf 125907571875973) (lf 1026938369496236090) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444022773874507946) (lf 1130500273559961622) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 819738704125280280) (lf 8781505953182282924068) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 55528894341157) (lf 8855301941074556616748) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1026930672914759752) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1130534359494672422) (lf 2040053) (lf 2040053)) (lf 100061195714571)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5100748811) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 1080958476085788716) (lf 100066766635142) (lf 100066766635142)) (node (lf 132506252353743) (lf 1053952272424058952) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056427) (lf 1103503966308384816) (lf 2056427) (lf 2056427))) (node (node (lf 9887652990688889487364) (lf 125351037075467) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 1026919677798547508) (lf 11879686289) (lf 11879686289)) (node (lf 6376087627) (lf 1008923972731666518) (lf 6376087627) (lf 6376087627)) (node (lf 3244315) (lf 936823494653034504) (lf 3244315) (lf 3244315))) (node (node (lf 10268876947) (lf 1080992562758418538) (lf 10268876947) (lf 10268876947)) (node (lf 1548461) (lf 8412724203990356328502) (lf 1548461) (lf 1548461)) (node (lf 15772459235) (lf 1130493675819008012) (lf 15772459235) (lf 15772459235)) (node (lf 3490133) (lf 81369766608916) (lf 3490133) (lf 3490133))) (node (node (lf 103364428988556) (lf 1116976278525345816) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933166964745) (lf 136347898544186) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090831) (lf 1130525562596212762) (lf 132507192090831) (lf 132507192090831)) (node (lf 1116976278524854283) (lf 792726998811541546) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 7158066364012550996100) (lf 128651921014842) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1053936879261270060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 1053962166686400588) (lf 14430134467) (lf 14430134467)) (node (lf 17249018097) (lf 138002668585030) (lf 17249018097) (lf 17249018097))) (node (node (lf 1187975) (lf 131950455947348) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 864791188308705334) (lf 29140480991253) (lf 29140480991253)) (node (lf 745557) (lf 1117012562812010586) (lf 745557) (lf 745557)) (node (lf 3195179) (lf 666609715362562060) (lf 3195179) (lf 3195179))) (node (node (lf 118209782145171) (lf 8264916047727113371672) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356162593) (lf 105558753935418) (lf 35738356162593) (lf 35738356162593)) (node (lf 909383) (lf 1130534357749841932) (lf 909383) (lf 909383)) (node (lf 3457387) (lf 855766397270605846) (lf 3457387) (lf 3457387))) (node (node (lf 10625612834976808763408) (lf 1053925884144992280) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1663051) (lf 1008911876090396736) (lf 1663051) (lf 1663051)) (node (lf 141303419117745) (lf 1130525562998865952) (lf 141303419117745) (lf 141303419117745)) (node (lf 1080958476085460999) (lf 1071961172301365310) (lf 1080958476085460999) (lf 1080958476085460999)))) (node (node (node (lf 13221601413) (lf 963875879145439243) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 98961684119604) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 136347898544204) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 1130534363252768862) (lf 3383707) (lf 3383707))) (node (node (lf 10805715085) (lf 1080981565829988363) (lf 10805715085) (lf 10805715085)) (node (lf 16577388711) (lf 8265006136212335362102) (lf 16577388711) (lf 16577388711)) (node (lf 105784551419033653416149022) (lf 1130480481410842632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 7453178237092054122508) (lf 3522869) (lf 3522869))) (node (node (lf 10330573015638421454868) (lf 83568521330712) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5570650179) (lf 119852807847994) (lf 5570650179) (lf 5570650179)) (node (lf 1925227) (lf 137998641971220) (lf 1925227) (lf 1925227)) (node (lf 3219847) (lf 7453250302382673575962) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173196812426) (lf 8855464081656258527296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007251) (lf 1130496976098770982) (lf 2007251) (lf 2007251)) (lf 1008905281906409524))) (node (node (node (lf 9740205138888510980100) (lf 963880280480464968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 8265042163909842763828) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1053967664244621396) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 720650713075810312) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 1053965467436007520) (lf 10134659219) (lf 10134659219)) (node (lf 1581209) (lf 100064014467126) (lf 1581209) (lf 1581209)) (node (lf 53332689952801) (lf 134699301781512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473729) (lf 792710506137124876) (lf 3473729) (lf 3473729))) (node (node (lf 10404224882845061103626) (lf 8265042148516679974936) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026930679425286276) (lf 1053962166686400570) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 137998776188950) (lf 16175177957) (lf 16175177957)) (node (lf 864774700667502616) (lf 7453250308979743342630) (lf 864774700667502616) (lf 864774700667502616))) (node (node (lf 10773348927599370608644) (lf 8043681230626878980140) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449731143) (lf 109959619117128) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 138000118366250) (lf 8523817079) (lf 8523817079)) (lf 1008906378532012043))))) (node (node (node (node (node (lf 90117) (lf 1053942375476805643) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 963864884029259820) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 1053952271081701448) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 1130525563669954602) (lf 8523800663) (lf 8523800663))) (node (node (lf 7379382255801213173892) (lf 1117002667811340360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 963869282075770932) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 1117021358502264916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 747672310840082440) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 1117015862219309152) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 1053942375477051446) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345375905) (lf 1130517864806744072) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227975) (lf 999876089399001100) (lf 3227975) (lf 3227975))) (node (node (lf 119857170497674) (lf 1026904284635693080) (lf 119857170497674) (lf 119857170497674)) (node (lf 5839118407) (lf 1117015860944044090) (lf 5839118407) (lf 5839118407)) (node (lf 69826572574827) (lf 1130534358420930582) (lf 69826572574827) (lf 69826572574827)) (node (lf 83568521052171) (lf 8191210143922015158310) (lf 83568521052171) (lf 83568521052171)))) (node (node (node (lf 1597573) (lf 117657073008698) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 8855401020266358947884) (lf 11879637129) (lf 11879637129)) (node (lf 1008921229322158224) (lf 123151745450060) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 1130517868430622782) (lf 2105589) (lf 2105589))) (node (node (lf 11610988677) (lf 136348502523980) (lf 11610988677) (lf 11610988677)) (node (lf 16174817457) (lf 8412679166894570913844) (lf 16174817457) (lf 16174817457)) (node (lf 52232909905947) (lf 1053959969005453398) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244321) (lf 999873890375893000) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 1117024658043895920) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 8855464076158700388406) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806309) (lf 1130500272888872972) (lf 6778806309) (lf 6778806309)) (node (lf 3293533) (lf 8191075027137100775446) (lf 3293533) (lf 3293533))) (node (node (lf 6375612447) (lf 9150548914451132366872) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 900825487046672448) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085454) (lf 1130496975696117792) (lf 16108085454) (lf 16108085454)) (node (lf 94561892663303) (lf 909820588183830570) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 4630585349) (lf 131950724382778) (lf 4630585349) (lf 4630585349)) (node (lf 128654404575370) (lf 7379517383576880857140) (lf 128654404575370) (lf 128654404575370)) (node (lf 5704933397) (lf 1053965465221333068) (lf 5704933397) (lf 5704933397)) (node (lf 1157561459784024256) (lf 134706147213382) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1187857) (lf 136348770959444) (lf 1187857) (lf 1187857)) (node (lf 12148056213) (lf 981884780365168694) (lf 12148056213) (lf 12148056213)) (node (lf 1567305452923551820) (lf 1117015861346893920) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3178801) (lf 8781316788803793485836) (lf 3178801) (lf 3178801))) (node (node (lf 1253401) (lf 810731500911099928) (lf 1253401) (lf 1253401)) (node (lf 106115691421857) (lf 1053947873035026490) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449665575) (lf 1130491477332590612) (lf 7449665575) (lf 7449665575)) (node (lf 3359091) (lf 82469278236694) (lf 3359091) (lf 3359091))) (node (node (lf 12953329817) (lf 810742494819418156) (lf 12953329817) (lf 12953329817)) (node (lf 58829979607107) (lf 105561572671552) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731607728) (lf 1130496975964553252) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 819754091852234763) (lf 1071967769371164742) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 188423) (lf 1053947873035026443) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 7379562419573154644020) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254830145746) (lf 117656200593492) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293449) (lf 666607516339306504) (lf 3293449) (lf 3293449))) (node (node (lf 14026940553) (lf 1026940568519524359) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 900819986133090358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 1103469878763061256) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 7010510422517748121612) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 83571339903000) (lf 10268893333) (lf 10268893333)) (node (lf 1017928978064244931) (lf 136347495530554) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407411962059) (lf 1130488178931875862) (lf 131407411962059) (lf 131407411962059)) (node (lf 3441023) (lf 87966836375584) (lf 3441023) (lf 3441023))) (node (node (lf 12013887651) (lf 981879282807029804) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1053947874377547840) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419)) (lf 98964502642699)))) (node (node (node (node (lf 286727) (lf 1080963975456096310) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 1080958476085723180) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 8855401035659521736776) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 134701986136112) (lf 16712130775) (lf 16712130775))) (node (node (lf 352267) (lf 9328820300) (lf 352267) (lf 352267)) (node (lf 35737416605713) (lf 1053941275965358132) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972287513) (lf 136347898544212) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 7453250292487068925960) (lf 3277079) (lf 3277079))) (node (node (lf 29138736029715) (lf 1080989262411497483) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414164371814563866) (lf 8043744286519220420662) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564843680) (lf 1130534357481406472) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342667) (lf 6272568606372032331796) (lf 3342667) (lf 3342667))) (node (node (lf 10403094669) (lf 83571340050456) (lf 10403094669) (lf 10403094669)) (node (lf 48933166964805) (lf 1117018059967332410) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574767) (lf 1130496975293464602) (lf 69826572574767) (lf 69826572574767)) (node (lf 1026904284635267079) (lf 999890383050162214) (lf 1026904284635267079) (lf 1026904284635267079)))) (node (node (node (lf 1597575) (lf 123151745236999) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 8412724198492798189612) (lf 1351817) (lf 1351817)) (node (lf 5839167571) (lf 136347495596108) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 134703328313412) (lf 2007229) (lf 2007229))) (node (node (lf 253969) (lf 117653516222475) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 1008926171754922074) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 5903624713299868942348) (lf 3227941) (lf 3227941))) (node (node (lf 47832447049751) (lf 131950724497520) (lf 47832447049751) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 9150639002936354357302) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260036) (lf 137998105100300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 747680006213517334) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 9150593950447406153752) (lf 4228112407) (lf 4228112407)) (node (lf 5436416009) (lf 1008911876090331200) (lf 5436416009) (lf 5436416009)) (node (lf 7584210993) (lf 1103489671583268896) (lf 7584210993) (lf 7584210993)) (node (lf 94567328743468) (lf 96762929397808) (lf 94567328743468) (lf 94567328743468)))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 1053967664244621388) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 1130525565817438282) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 1008923973335646294) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 1080963973643714614) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1080989263351119972) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 6493929530858903093260) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 7896026202248525037592) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744801) (lf 109956263641146) (lf 141300197744801) (lf 141300197744801)) (node (lf 991345) (lf 1130494775867523092) (lf 991345) (lf 991345)) (node (lf 3252619) (lf 936831191771381782) (lf 3252619) (lf 3252619))) (node (node (lf 15101075617) (lf 7896017206044386557996) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439491) (lf 8634058116775067467840) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 134701180829732) (lf 974899) (lf 974899)) (node (lf 98961147199499) (lf 1071978764487606342) (lf 98961147199499) (lf 98961147199499)))) (node (node (node (lf 1237127) (lf 105561572507655) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 8412580087702768582708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135254830145686) (lf 1117012562409111636) (lf 135254830145686) (lf 135254830145686)) (node (lf 3244301) (lf 7231799291609604079624) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 1080983766665396314) (lf 1204243) (lf 1204243)) (node (lf 16711688375) (lf 100061195894838) (lf 16711688375) (lf 16711688375)) (node (lf 122610177982670) (lf 1103473177297993736) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522875) (lf 7010528436916257636364) (lf 3522875) (lf 3522875))) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042054213) (lf 136347495596090) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023324234498218) (lf 1130494776001740822) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 774702701744422923) (lf 765702102512386084) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 29140078338083) (lf 864785692092792876) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436465227) (lf 109956800544840) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 137999850078246) (lf 1859763) (lf 1859763)) (lf 864791193341919286)))) (node (node (node (node (lf 286739) (lf 105562444922938) (lf 286739) (lf 286739)) (node (lf 3691307043) (lf 981879282807242796) (lf 3691307043) (lf 3691307043)) (node (lf 101553901350691461298454544) (lf 8855464086054305038408) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147481) (lf 1130517867491098672) (lf 8121147481) (lf 8121147481))) (node (node (lf 1400971) (lf 119856096297036) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 963869282075836468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426767385) (lf 981902374967394390) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522841) (lf 882780298453483528) (lf 3522841) (lf 3522841))) (node (node (lf 46732801122309) (lf 125352782102539) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581245) (lf 8634058111277509328950) (lf 1581245) (lf 1581245)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 720657310145576980) (lf 3244369) (lf 3244369))) (node (node (lf 87971266199692) (lf 1026904284635758616) (lf 87971266199692) (lf 87971266199692)) (node (lf 5436416071) (lf 128651317035066) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 137999044624410) (lf 8523735119) (lf 8523735119)) (node (lf 1080947480969019403) (lf 1071947978161979430) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 1335443) (lf 125351036928011) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 1026915281496997932) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839151123) (lf 117656200593484) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640414) (lf 134703730999366) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 647215) (lf 123154631229524) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 1053962168028708954) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260711) (lf 6493920523659648335884) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279781031942) (lf 774702703892070424) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12886466742) (lf 1116992771602710582) (lf 12886466742) (lf 12886466742)) (node (lf 1099008066820014244) (lf 134699570364428) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539301) (lf 6494019608349008805910) (lf 3539301) (lf 3539301))) (node (node (lf 35736342749209) (lf 1026904286380720152) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490487432) (lf 105561572606016) (lf 13490487432) (lf 13490487432)) (node (lf 132507192107185) (lf 1130514567882424352) (lf 132507192107185) (lf 132507192107185)) (node (lf 1008900883859898412) (lf 882809986475393086) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 13221568645) (lf 105562176651328) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 819754096684089396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 1117021358502264908) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 1130534362313244752) (lf 3449251) (lf 3449251))) (node (node (lf 5436088337) (lf 1026938372113596502) (lf 5436088337) (lf 5436088337)) (node (lf 12282388647) (lf 864791189650931766) (lf 12282388647) (lf 12282388647)) (node (lf 69825364451359) (lf 1117021358905032810) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424565) (lf 6125012663782550487052) (lf 3424565) (lf 3424565))) (node (node (lf 48930482233365) (lf 8855256894083166552088) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 1080973869248479290) (lf 1597507) (lf 1597507)) (node (lf 7584129097) (lf 1130507970007253012) (lf 7584129097) (lf 7584129097)) (node (lf 3449251) (lf 747682205236772890) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 819749695282135084) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 8412724209487914467392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1103503965503078436) (lf 2023669) (lf 2023669)) (lf 963869285364187188))) (node (node (node (lf 40133852274697) (lf 109956263641099) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719399) (lf 864790092957876276) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 1080987063388209236) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 6125012661583527231496) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 1026943867054456839) (lf 1812127763) (lf 1812127763)) (node (lf 1581237) (lf 1053942375476985910) (lf 1581237) (lf 1581237)) (node (lf 6510338081) (lf 1130500272620437512) (lf 6510338081) (lf 6510338081)) (node (lf 3375425) (lf 8191120057635816423436) (lf 3375425) (lf 3375425))) (node (node (lf 720660063086346376) (lf 900803493458673688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125357748953282) (lf 117656200593466) (lf 125357748953282) (lf 125357748953282)) (node (lf 16175177963) (lf 1130507970141470742) (lf 16175177963) (lf 16175177963)) (node (lf 83566776221707) (lf 90165859631140) (lf 83566776221707) (lf 83566776221707))) (node (node (lf 55528894275589) (lf 9150449846254446313516) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989323) (lf 1053952271081635912) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1103478677137915946) (lf 2007269) (lf 2007269)) (lf 100064886947894)))) (node (node (node (node (lf 1106053) (lf 9328754746) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 1116987273641623596) (lf 11879637157) (lf 11879637157)) (node (lf 132506252353737) (lf 9150666034429723279432) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056411) (lf 1130525564072607792) (lf 2056411) (lf 2056411))) (node (node (lf 9887797105876965343236) (lf 125353654517836) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 1053941275965423668) (lf 16174686381) (lf 16174686381)) (node (lf 6376087579) (lf 8855464093750886432854) (lf 6376087579) (lf 6376087579)) (node (lf 3277083) (lf 74772696842248) (lf 3277083) (lf 3277083))) (node (node (lf 12147925139) (lf 1117021359777448042) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 8634085132875273601078) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130494775330652172) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 909808494495481876) (lf 3359063) (lf 3359063))) (node (node (lf 103364831641740) (lf 83571340115992) (lf 103364831641740) (lf 103364831641740)) (node (lf 4899528713) (lf 900825483691229248) (lf 4899528713) (lf 4899528713)) (node (lf 131957436268750) (lf 1130534358689366042) (lf 131957436268750) (lf 131957436268750)) (node (lf 1116976279800709144) (lf 8781442906086034505770) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 1089541) (lf 128649974464523) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 9150666019036560490540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134419) (lf 1080983764853276748) (lf 14430134419) (lf 14430134419)) (node (lf 17249018081) (lf 16442392646) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 131948912214027) (lf 1695889) (lf 1695889)) (node (lf 169328347856932) (lf 900819985864540214) (lf 169328347856932) (lf 169328347856932)) (node (lf 745549) (lf 9150612004428334268512) (lf 745549) (lf 745549)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331))) (node (node (lf 819738705199775878) (lf 8412490000317058220056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 175926223028272) (lf 963875879145439290) (lf 175926223028272) (lf 175926223028272)) (node (lf 909351) (lf 1103464382010146836) (lf 909351) (lf 909351)) (node (lf 3285391) (lf 855766398478565398) (lf 3285391) (lf 3285391))) (node (node (lf 10625756950164884619280) (lf 9150666008041444212760) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 50033081294923) (lf 1026926274868314176) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011731837136) (lf 1130534359092019232) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 1080958476085461003) (lf 999903577189843006) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 11074183301) (lf 963875882702389312) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 1026919677798334516) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151174) (lf 1008923970718318676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 5460866824533992112136) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 1117010364392734806) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 8412580088802280210486) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424664121374) (lf 1130484879457419272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 8781343810401557757964) (lf 3359031) (lf 3359031))) (node (node (lf 10330573011789929414664) (lf 1008889885857628184) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624713411) (lf 123151745384506) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 1130514567077117972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 765696604954247194) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 8633895976193365557292) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 9150611986836148224064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 1130500274633703462) (lf 2007219) (lf 2007219)) (lf 1026919677798285319))) (node (node (node (lf 9740205143287027277830) (lf 1008916276754251848) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 8412616116499787612212) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 1080989262411497556) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 8191075019440519381000) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 1080987065200279648) (lf 10403094675) (lf 10403094675)) (node (lf 2040001) (lf 963870381587464246) (lf 2040001) (lf 2040001)) (node (lf 6510288929) (lf 137997836664840) (lf 6510288929) (lf 6510288929)) (node (lf 3522881) (lf 7453340366678639755276) (lf 3522881) (lf 3522881))) (node (node (lf 10404368998033136959498) (lf 8855337958876459368472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125357547602052) (lf 1080983764853276730) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177901) (lf 1130514567211335702) (lf 16175177901) (lf 16175177901)) (node (lf 900803497418096664) (lf 8781415882289246978086) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 15369281699) (lf 8855337969871575646252) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 963880277192114248) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 1130514568553513002) (lf 991351) (lf 991351)) (lf 1026920779659116598))))) (node (node (node (node (node (lf 155653) (lf 1053942377691824182) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 981879282807177260) (lf 15369412773) (lf 15369412773)) (node (lf 16040714443) (lf 1080973869248577608) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 1130534359763107882) (lf 8523800631) (lf 8523800631))) (node (node (lf 1138699) (lf 1117002668079775816) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 981883680853688372) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 128651317035092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 8191102041038283653128) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 1053967666459263076) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 1080963973643927606) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668560) (lf 134699301928968) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260743) (lf 8781559983183671934988) (lf 3260743) (lf 3260743))) (node (node (lf 10805797013) (lf 1053925882802569240) (lf 10805797013) (lf 10805797013)) (node (lf 98530627489893313900199942) (lf 123153758814266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929871) (lf 1130491477735243802) (lf 62129856929871) (lf 62129856929871)) (node (lf 963853892201398296) (lf 8781505954281794551846) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 1138823) (lf 119855827861562) (lf 1138823) (lf 1138823)) (node (lf 1368201) (lf 9150548925446248644652) (lf 1368201) (lf 1368201)) (node (lf 1080978823360086160) (lf 125351037141068) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2105581) (lf 138001460691006) (lf 2105581) (lf 2105581))) (node (node (lf 774698310208405636) (lf 136347495530507) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686353) (lf 8855401024664405458996) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1080981566769725526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 1071931485487562760) (lf 3277089) (lf 3277089))) (node (node (lf 30238247673875) (lf 1117024658312331376) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823350956087) (lf 9150611981338590085174) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 1130507969470382092) (lf 6778560549) (lf 6778560549)) (node (lf 3211615) (lf 6272631657866327261206) (lf 3211615) (lf 3211615))) (node (node (lf 2080595991) (lf 981868290106933272) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 105558754033728) (lf 4899512329) (lf 4899512329)) (node (lf 16040935630) (lf 1103478676466827296) (lf 16040935630) (lf 16040935630)) (node (lf 94567328596012) (lf 1071950177185087530) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 1409392645) (lf 1409392645)) (node (lf 1053936882281627786) (lf 819754093328646196) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5973385237) (lf 1080987063388209228) (lf 5973385237) (lf 5973385237)) (node (lf 3187075) (lf 138004682096710) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 9060728916) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 1008906378532044854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 9150639028225121796196) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 6051207673089068548108) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 810731501447970840) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575601) (lf 1080969471201902650) (lf 12953575601) (lf 12953575601)) (node (lf 925797) (lf 1103472078591655956) (lf 925797) (lf 925797)) (node (lf 3391859) (lf 999881586957139990) (lf 3391859) (lf 3391859))) (node (node (lf 15100813465) (lf 7379508371979579588652) (lf 15100813465) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 963875881829974080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153054011597390000) (lf 1103478676735262756) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 98959939239947) (lf 114355115524166) (lf 98959939239947) (lf 98959939239947)))) (node (node (node (lf 319495) (lf 1053947875249963072) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 864790089602433076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122060220809366) (lf 1008926169741606996) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326217) (lf 666607517547266056) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 1026940568519524363) (lf 11879587985) (lf 11879587985)) (node (lf 1499317) (lf 900819986669961270) (lf 1499317) (lf 1499317)) (node (lf 123160269373654) (lf 1130491476527284232) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803))) (node (node (lf 88520954929289) (lf 864774696439644184) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 123151745450042) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 1103469879702585366) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473791) (lf 999887084515426336) (lf 3473791) (lf 3473791))) (node (node (lf 15235113123) (lf 1053936877918699564) (lf 15235113123) (lf 15235113123)) (node (lf 5167996941) (lf 9150666030031676768320) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 1103496269055787046) (lf 2056403) (lf 2056403)) (lf 98965375664180)))) (node (node (node (node (lf 548871) (lf 1116992772475125814) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 1116987273641558060) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750363153) (lf 9150548940839411433544) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 138000521019440) (lf 16712130743) (lf 16712130743))) (node (node (lf 614411) (lf 117656804573260) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 1080962874132234292) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 8412697199984778100822) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 8781415865796572561416) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 1117018060974129252) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414162721943142426) (lf 9150548930943806783542) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140752589553824) (lf 1103463281961631756) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391821) (lf 7453160227091591118868) (lf 3391821) (lf 3391821))) (node (node (lf 12684845205) (lf 963853888913047576) (lf 12684845205) (lf 12684845205)) (node (lf 4899528773) (lf 125352782102586) (lf 4899528773) (lf 4899528773)) (node (lf 8523735147) (lf 1130500273828397082) (lf 8523735147) (lf 8523735147)) (node (lf 1026904286984699928) (lf 1071947978161831974) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1204363) (lf 123151745237003) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 9150593961442522431532) (lf 1450121) (lf 1450121)) (node (lf 6107603027) (lf 8456405068) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 138001863196740) (lf 1941693) (lf 1941693))) (node (node (lf 647185) (lf 117657073008724) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 9150611980239078457396) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 8634103167064992415834) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162407) (lf 6051198665889813790732) (lf 3162407) (lf 3162407))) (node (node (lf 84022336846697872777953286) (lf 136348771008632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886466742) (lf 1053942376819408950) (lf 12886466742) (lf 12886466742)) (node (lf 1099008066820260004) (lf 1103492968776024076) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342687) (lf 747680007421476886) (lf 3342687) (lf 3342687))) (node (node (lf 6375596055) (lf 1008889887871205400) (lf 6375596055) (lf 6375596055)) (node (lf 5973286921) (lf 1026926274868248640) (lf 5973286921) (lf 5973286921)) (node (lf 62129856716849) (lf 1130511269347491872) (lf 62129856716849) (lf 62129856716849)) (node (lf 94567060373548) (lf 1071953475719970864) (lf 94567060373548) (lf 94567060373548)))) (node (node (node (lf 9463472261) (lf 105562176585792) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 8633895980591412068404) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721043) (lf 1080989262411497548) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260675) (lf 1103512764146368586) (lf 3260675) (lf 3260675))) (node (node (lf 3288473609) (lf 1008923970718318603) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1116992771199549494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 1117018060370149476) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326257) (lf 675616914617319436) (lf 3326257) (lf 3326257))) (node (node (lf 48930482233367) (lf 8264961083723387158552) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559217) (lf 109956800512058) (lf 12953559217) (lf 12953559217)) (node (lf 925769) (lf 1130496974890811412) (lf 925769) (lf 925769)) (node (lf 3375481) (lf 999881586957287446) (lf 3375481) (lf 3375481))) (node (node (lf 123705863905425) (lf 8412526040109193527340) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314800843) (lf 8855419045659984740416) (lf 129207314800843) (lf 129207314800843)) (node (lf 811059) (lf 1103492970386636836) (lf 811059) (lf 811059)) (node (lf 98965375254580) (lf 8781650089261079969866) (lf 98965375254580) (lf 98965375254580)))) (node (node (node (lf 1368199) (lf 105562445430848) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 8633941016587685855284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951382) (lf 119855223881812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293453) (lf 675614715594063880) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 1543675923) (lf 1543675923)) (node (lf 1499289) (lf 981884780365316150) (lf 1499289) (lf 1499289)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 765688907164893196) (lf 3211583) (lf 3211583))) (node (node (lf 10805780629) (lf 8412580072309605793816) (lf 10805780629) (lf 10805780629)) (node (lf 55531042086981) (lf 8456405050) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023324234301610) (lf 1130496975025029142) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 774702708119928856) (lf 7010555471708161441828) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 55528894275619) (lf 8412580083304722071596) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465223) (lf 963880277192048712) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130525563401519142) (lf 1728691) (lf 1728691)) (lf 900819990092513334)))) (node (node (node (node (lf 548883) (lf 109960223064122) (lf 548883) (lf 548883)) (node (lf 3691372583) (lf 1008900880974118956) (lf 3691372583) (lf 3691372583)) (node (lf 123709085573321) (lf 9150611991234194735176) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 134701986283568) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1663115) (lf 123154362794060) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678096) (lf 981883680853753908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 8634085150467459645526) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 882780299661443080) (lf 3162395) (lf 3162395))) (node (node (lf 10182836929063844724740) (lf 125353654730852) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685058221) (lf 8855419040162426601526) (lf 12685058221) (lf 12685058221)) (node (lf 876643) (lf 1130491476795719692) (lf 876643) (lf 876643)) (node (lf 3342673) (lf 7453250299084138692628) (lf 3342673) (lf 3342673))) (node (node (lf 103364831690900) (lf 1053925882802634776) (lf 103364831690900) (lf 103364831690900)) (node (lf 44535120453641) (lf 1117024657037197370) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 1130514567479771162) (lf 8523735087) (lf 8523735087)) (node (lf 1116976278524854279) (lf 8781650069469870669862) (lf 1116976278524854279) (lf 1116976278524854279)))) (node (node (node (lf 1597587) (lf 125353654517818) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 8855491092258906521644) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586627) (lf 1008926169741606988) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640382) (lf 138002265882694) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 81605370723245044590002182) (lf 125351037141003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1080962875072053300) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 9150666044325327929434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 100615582834835) (lf 774702704428941336) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564854) (lf 900825483422728250) (lf 1564854) (lf 1564854)) (node (lf 909411) (lf 137998105247756) (lf 909411) (lf 909411)) (node (lf 3359083) (lf 765694405930991638) (lf 3359083) (lf 3359083))) (node (node (lf 35736342700049) (lf 8855491081263790243864) (lf 35736342700049) (lf 35736342700049)) (node (lf 13960290440) (lf 963875879145603136) (lf 13960290440) (lf 13960290440)) (node (lf 132507191877809) (lf 1130517866417356832) (lf 132507191877809) (lf 132507191877809)) (node (lf 1026915279751708679) (lf 104459510792254) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 10000375941) (lf 105558753935371) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 864790088797077556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 1117024657037197388) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 134706147213400) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 1053959967663112203) (lf 5436219409) (lf 5436219409)) (node (lf 12819292327) (lf 7896071254737473241142) (lf 12819292327) (lf 12819292327)) (node (lf 69825364418639) (lf 1117024657439916144) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717))) (node (node (lf 48929945329673) (lf 9150404799263056248856) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 109959619084346) (lf 4765294659) (lf 4765294659)) (node (lf 8121000009) (lf 1103489670777962516) (lf 8121000009) (lf 8121000009)) (node (lf 3539321) (lf 8781397861293667696666) (lf 3539321) (lf 3539321))) (node (node (lf 2885984291) (lf 819749695819005996) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576127045770) (lf 9150593972437638709312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056437) (lf 1130525563267301412) (lf 2056437) (lf 2056437)) (lf 963869285632622644))) (node (node (node (lf 9739988966106397196292) (lf 109960223162440) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 900818886621462580) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603545) (lf 1117015860944044116) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 693629114103578632) (lf 3244303) (lf 3244303))) (node (node (lf 5570224147) (lf 1026943867054456843) (lf 5570224147) (lf 5570224147)) (node (lf 1482905) (lf 1080963973643862070) (lf 1482905) (lf 1482905)) (node (lf 53332690018385) (lf 1130507969201946632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 7010555458514021908492) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 900803493995544600) (lf 1269787) (lf 1269787)) (node (lf 109964384813188) (lf 1008926169741606970) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726117) (lf 1103489670912180246) (lf 15906726117) (lf 15906726117)) (node (lf 83572212318232) (lf 7010528451209908797478) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 10773348927599370608674) (lf 900814488574951468) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449731147) (lf 1080973869248512072) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 1130500274902138922) (lf 2007221) (lf 2007221)) (lf 963870384875814966)))) (node (node (node (node (lf 1138821) (lf 5637619723) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 94566456393772) (lf 1368229) (lf 1368229)) (node (lf 123709085524113) (lf 1080973870188331080) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105595) (lf 1130534360165761072) (lf 2105595) (lf 2105595))) (node (node (lf 81000834017446539126980612) (lf 131950455947340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 1080962874132299828) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586635) (lf 1026938371241181270) (lf 6107586635) (lf 6107586635)) (node (lf 3293467) (lf 999873890375745544) (lf 3293467) (lf 3293467))) (node (node (lf 12147957909) (lf 128651921178730) (lf 12147957909) (lf 12147957909)) (node (lf 35738356244535) (lf 9150593966940080570422) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1103475376589717516) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 1071938082557329428) (lf 3408215) (lf 3408215))) (node (node (lf 2214846491) (lf 8265105198911463276568) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 900825484228100160) (lf 48933703852101) (lf 48933703852101)) (node (lf 16108085482) (lf 1103472079396962336) (lf 16108085482) (lf 16108085482)) (node (lf 83571944439832) (lf 7453340383171314171946) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 872488965) (lf 128652189450298) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1116987274044571692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 1117012562409111628) (lf 14698569923) (lf 14698569923)) (node (lf 17248952545) (lf 16845045830) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695883) (lf 131950724382804) (lf 1695883) (lf 1695883)) (node (lf 169328347856916) (lf 100060658876470) (lf 169328347856916) (lf 169328347856916)) (node (lf 794709) (lf 1026943868799320160) (lf 794709) (lf 794709)) (node (lf 3260715) (lf 7674512144379207122956) (lf 3260715) (lf 3260715))) (node (node (lf 963853893275631750) (lf 8855211858086892765208) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 175926223028256) (lf 981890277923356730) (lf 175926223028256) (lf 175926223028256)) (node (lf 581671) (lf 1130485979774369812) (lf 581671) (lf 581671)) (node (lf 3309935) (lf 8191210135125922136086) (lf 3309935) (lf 3309935))) (node (node (lf 10625756967207516225552) (lf 1080947481909264408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 50032947060803) (lf 1053947873035190336) (lf 50032947060803) (lf 50032947060803)) (node (lf 1153054011731837104) (lf 1103473179177041956) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 1080958477897957420) (lf 1071961172301512766) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 13221666949) (lf 981890277923356679) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1053941275965210676) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1026938369496236116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 630578719320277000) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 117656804900950) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 8633941017687197483062) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 1103464381204840456) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 7453205258689818394636) (lf 3408183) (lf 3408183))) (node (node (lf 10330573015638421438472) (lf 1053925882802421784) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 125351037075514) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 1130517865612050452) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 8781415875692177211418) (lf 3359103) (lf 3359103))) (node (node (lf 11476983971) (lf 819749698637578284) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1026926276613275712) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 1130507971215212582) (lf 2056439) (lf 2056439)) (lf 1080962875676033076))) (node (node (node (lf 13490004101) (lf 1026930675263766600) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 8855337974269622157364) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 1117018059967332436) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 6272640657369000624136) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 1117015860944044039) (lf 14161191059) (lf 14161191059)) (node (lf 16711688345) (lf 981884780365381686) (lf 16711688345) (lf 16711688345)) (node (lf 141302345490641) (lf 1103492968507588616) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 7674701295563557027852) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426501148682) (lf 9150485864056349065240) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125357748953220) (lf 119855223881786) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906676909) (lf 1130517865746268182) (lf 15906676909) (lf 15906676909)) (node (lf 83571944030232) (lf 855775193363628070) (lf 83571944030232) (lf 83571944030232))) (node (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 981894675970031688) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 1130517867088445482) (lf 8121147479) (lf 8121147479)) (lf 1026920777309929483))))) (node (node (node (node (node (lf 286725) (lf 1080963975187660854) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1008900880974053420) (lf 15369281669) (lf 15369281669)) (node (lf 16040845519) (lf 1117002666804412488) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 1130507971886301232) (lf 974903) (lf 974903))) (node (node (lf 106507) (lf 109960223506504) (lf 106507) (lf 106507)) (node (lf 35737416622125) (lf 1008905279020564532) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332377) (lf 1117024657037197396) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 8781397851398063046664) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 1080989262411497479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 1116992771199762486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709957996704) (lf 1103503963624030216) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342663) (lf 8781650055176219508748) (lf 3342663) (lf 3342663))) (node (node (lf 10805797005) (lf 1080947480969445400) (lf 10805797005) (lf 10805797005)) (node (lf 1646665) (lf 1053967664244621370) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 1130493676758532122) (lf 8523751535) (lf 8523751535)) (node (lf 981868290979348504) (lf 909818389160575014) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 1204359) (lf 119852807700491) (lf 1204359) (lf 1204359)) (node (lf 1450149) (lf 963864886713696300) (lf 1450149) (lf 1450149)) (node (lf 1080987069898670224) (lf 128649974677580) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533))) (node (node (lf 139275) (lf 136348770959436) (lf 139275) (lf 139275)) (node (lf 1080969475564863632) (lf 963869284760207412) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610245066907) (lf 1117010363788755030) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 5534689831825006821388) (lf 3178789) (lf 3178789))) (node (node (lf 30238650343447) (lf 131949851967495) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705591) (lf 1026920779055136822) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 1130511268005314572) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151))) (node (node (lf 4228112411) (lf 8412724187497681911832) (lf 4228112411) (lf 4228112411)) (node (lf 5973352521) (lf 963875879145537600) (lf 5973352521) (lf 5973352521)) (node (lf 1974385) (lf 1130500274231050272) (lf 1974385) (lf 1974385)) (node (lf 864785695783780396) (lf 909820589123387434) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 2483134469) (lf 8456192011) (lf 2483134469) (lf 2483134469)) (node (lf 128654337392778) (lf 819754093865517108) (lf 128654337392778) (lf 128654337392778)) (node (lf 48933972254741) (lf 1117015860944044108) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 1130517869235929162) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 9329164372) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1026920777309962294) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1053967665586847844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 6124994649384040972300) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 819738700165857304) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575585) (lf 1116998268757737530) (lf 12953575585) (lf 12953575585)) (node (lf 991333) (lf 1130493676355878932) (lf 991333) (lf 991333)) (node (lf 3424627) (lf 1071939182068809750) (lf 3424627) (lf 3424627))) (node (node (lf 12953329809) (lf 810742496027377708) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385855918090) (lf 8265123235300205346880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 1130500274499485732) (lf 974947) (lf 974947)) (node (lf 900818890580885556) (lf 122052099637318) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 581639) (lf 1080969471201902599) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 864790090139303988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108007568553951382) (lf 1026940568519524436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 5903633718300100444168) (lf 3178765) (lf 3178765))) (node (node (lf 14027071633) (lf 1026940571136852058) (lf 14027071633) (lf 14027071633)) (node (lf 1581239) (lf 8855337975369133785142) (lf 1581239) (lf 1581239)) (node (lf 123160269373646) (lf 1103472077786349576) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440955) (lf 8191102043237306908684) (lf 3440955) (lf 3440955))) (node (node (lf 10805780631) (lf 864774696976515096) (lf 10805780631) (lf 10805780631)) (node (lf 46734412161093) (lf 125351037141050) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 1130491477466808342) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506559) (lf 7010510435711887654948) (lf 3506559) (lf 3506559))) (node (node (lf 8338730055520019054755) (lf 94566456180780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12248998395249496195084) (lf 1080969472141819968) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056371) (lf 1130517866820010022) (lf 2056371) (lf 2056371)) (lf 100059450884107)))) (node (node (node (node (lf 155659) (lf 100064014286859) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 94566456328236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553310987325458780586000) (lf 981894678385999944) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 1103492971191943216) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155211) (lf 117653516156939) (lf 1155211) (lf 1155211)) (node (lf 62126769446929) (lf 1116991671688069172) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769417) (lf 8855419057754612645974) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 855758700689211400) (lf 3326231) (lf 3326231))) (node (node (lf 29138736029701) (lf 1117018061242564708) (lf 29138736029701) (lf 29138736029701)) (node (lf 11584834533905444192282) (lf 963870384271835190) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 675621313871790100) (lf 3178833) (lf 3178833))) (node (node (lf 10805747853) (lf 981868287690965016) (lf 10805747853) (lf 10805747853)) (node (lf 40136939708425) (lf 1080992560946430010) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 1130507970409906202) (lf 69826438324303) (lf 69826438324303)) (node (lf 1026904284635267083) (lf 8781559997477323096102) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 1335435) (lf 123154631229498) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 8634103141776224976940) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107619411) (lf 1080981565829988428) (lf 6107619411) (lf 6107619411)) (node (lf 1153058959936815292) (lf 134703328460868) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 253963) (lf 119856096297044) (lf 253963) (lf 253963)) (node (lf 3959840787) (lf 1026919679543509044) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868826) (lf 8855464095949909688410) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211559) (lf 6124985642184786214924) (lf 3211559) (lf 3211559))) (node (node (lf 84023517438318590189256710) (lf 6715389545532692463640) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886466742) (lf 9150666024534118629430) (lf 12886466742) (lf 12886466742)) (node (lf 1099004218327990436) (lf 1130514566540247052) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 8191102048734865047574) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 8855464059666025971736) (lf 6375858207) (lf 6375858207)) (node (lf 114912455598217) (lf 1080969471202000960) (lf 114912455598217) (lf 114912455598217)) (node (lf 7583965233) (lf 134700912394272) (lf 7583965233) (lf 7583965233)) (node (lf 963864887586111532) (lf 1071953475720118320) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 10000343173) (lf 105558217064459) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587159) (lf 1117018059967332428) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 1130534361910591562) (lf 3293443) (lf 3293443))) (node (node (lf 5435957257) (lf 1008923973604081750) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 9150666053121420951658) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 675616915825278988) (lf 3375413) (lf 3375413))) (node (node (lf 48929945346057) (lf 8412535036313332006936) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460897) (lf 981894675969933370) (lf 12953460897) (lf 12953460897)) (node (lf 991305) (lf 1103478675661520916) (lf 991305) (lf 991305)) (node (lf 3408249) (lf 1071939182068957206) (lf 3408249) (lf 3408249))) (node (node (lf 1008911880453030032) (lf 9150395803058917769260) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 129207314768067) (lf 9150566950839874437184) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 1130514568150859812) (lf 679987) (lf 679987)) (lf 98961684070411))) (node (node (node (lf 1122313) (lf 109956263641095) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 8855301945472603127860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348821) (lf 1026943867054456916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 675614716802023432) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 119855828156506) (lf 1812111379) (lf 1812111379)) (node (lf 2039991) (lf 1008906378532192310) (lf 2039991) (lf 2039991)) (node (lf 6510338137) (lf 1130496974085505032) (lf 6510338137) (lf 6510338137)) (node (lf 3309887) (lf 7453250294686092181516) (lf 3309887) (lf 3309887))) (node (node (lf 10268876937) (lf 8855301930079440338968) (lf 10268876937) (lf 10268876937)) (node (lf 125907571876035) (lf 981902372551442490) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224435015574619766954) (lf 1103478675795738646) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 810731504870522904) (lf 792723700276658212) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 29140078338053) (lf 8633941012189639344172) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449747535) (lf 1008916274136842312) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1103512761730449446) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064886882358)))) (node (node (node (node (lf 548899) (lf 109955995090955) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 1026915279752036396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132505178595529) (lf 8855491107652069310536) (lf 132505178595529) (lf 132505178595529)) (node (lf 140754200477940) (lf 138000521166896) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1155085) (lf 123154631229516) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 1008905279020630068) (lf 12953460909) (lf 12953460909)) (node (lf 6376087635) (lf 9150593984532266614870) (lf 6376087635) (lf 6376087635)) (node (lf 3195163) (lf 909801896486158344) (lf 3195163) (lf 3195163))) (node (node (lf 10182981044251920580612) (lf 1080992560946429959) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548469) (lf 981884782781349942) (lf 1548469) (lf 1548469)) (node (lf 811075) (lf 1103472078054785036) (lf 811075) (lf 811075)) (node (lf 3391829) (lf 765693306419363860) (lf 3391829) (lf 3391829))) (node (node (lf 103364831690892) (lf 1080947480969510936) (lf 103364831690892) (lf 103364831690892)) (node (lf 5973286983) (lf 131949851967546) (lf 5973286983) (lf 5973286983)) (node (lf 110621361578709332567638062) (lf 1130517866014703642) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1116976279532273688) (lf 7010555475006696325162) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1597603) (lf 128649974464519) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 9150638997438796218412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 1026940568519524428) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 134704133701702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187979) (lf 128652189450324) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 1116991672091082804) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 1080983765792981082) (lf 794715) (lf 794715)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 118209782161559) (lf 7895981166252251250712) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581121) (lf 105558217064506) (lf 1581121) (lf 1581121)) (node (lf 811047) (lf 1130525561656688652) (lf 811047) (lf 811047)) (node (lf 3391851) (lf 8781442895090918227990) (lf 3391851) (lf 3391851))) (node (node (lf 53330676293657) (lf 9150638986443679940632) (lf 53330676293657) (lf 53330676293657)) (node (lf 114362699776136) (lf 981890277923520576) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507057660081) (lf 134700912541728) (lf 132507057660081) (lf 132507057660081)) (node (lf 1053936880133685292) (lf 999903577189695550) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 11074117765) (lf 963875882433953856) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 900818886352912436) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470487) (lf 131949851967564) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 138004682096728) (lf 3547567) (lf 3547567))) (node (node (lf 9731940489) (lf 1080981567373705302) (lf 9731940489) (lf 9731940489)) (node (lf 12282290327) (lf 8043645207327418089526) (lf 12282290327) (lf 12282290327)) (node (lf 69825364418591) (lf 1103458883646619656) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506485) (lf 693631313126834188) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233353) (lf 83567984459800) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033746499) (lf 5637767226) (lf 5033746499) (lf 5033746499)) (node (lf 8121098313) (lf 134700107087892) (lf 8121098313) (lf 8121098313)) (node (lf 3187075) (lf 765696603746287642) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 8043600165833586163756) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398212746) (lf 8634103152771341254720) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007267) (lf 1130534359360454692) (lf 2007267) (lf 2007267)) (lf 981883680853491723))) (node (node (node (lf 79791760533807327459983364) (lf 109956800512011) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 900818887158333492) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 123153758814292) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 720650711867850760) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 1026943869671735392) (lf 5570256915) (lf 5570256915)) (node (lf 2039989) (lf 1116992771199696950) (lf 2039989) (lf 2039989)) (node (lf 53332690018337) (lf 1103489669972656136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440961) (lf 7453277316283856453644) (lf 3440961) (lf 3440961))) (node (node (lf 50031738740763) (lf 7896107267041817853976) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026930679425286276) (lf 1026940568519524410) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726061) (lf 134700241305622) (lf 15906726061) (lf 15906726061)) (node (lf 864774695634010123) (lf 765703200816054310) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 10773348923200854310916) (lf 900814489111822380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 1117002666804346952) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1130507971483648042) (lf 2023543) (lf 2023543)) (lf 1008906378532012039)))) (node (node (node (node (lf 1204357) (lf 9328820282) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 8043744281021662281772) (lf 11208532105) (lf 11208532105)) (node (lf 132505178546321) (lf 117653516222540) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056429) (lf 138001460543550) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270128132100) (lf 131948912148491) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030833297) (lf 1116991671688134708) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586587) (lf 8855491115348650704982) (lf 6107586587) (lf 6107586587)) (node (lf 3178785) (lf 1071931485487415304) (lf 3178785) (lf 3178785))) (node (node (lf 12147925125) (lf 128651317035019) (lf 12147925125) (lf 12147925125)) (node (lf 35738356244511) (lf 1008906380545622070) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 1130496974353940492) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 6272586621870053474326) (lf 3424599) (lf 3424599))) (node (node (lf 2214846487) (lf 8412679151501408124952) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 8043681241621995257920) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436268750) (lf 1130493677161185312) (lf 131957436268750) (lf 131957436268750)) (node (lf 83572212875288) (lf 8781505956480817807402) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 1409359877) (lf 131948912001031) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 819754092120686644) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 119855223881804) (lf 14698569875) (lf 14698569875)) (node (lf 17248952513) (lf 134705073340486) (lf 17248952513) (lf 17248952513))) (node (node (lf 1695879) (lf 136348502523988) (lf 1695879) (lf 1695879)) (node (lf 1387137825643986964) (lf 100061195747382) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794701) (lf 1053965466563592288) (lf 794701) (lf 794701)) (node (lf 3309867) (lf 666609716570521612) (lf 3309867) (lf 3309867))) (node (node (lf 963870386017198214) (lf 9150359763266782461976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1441187619047604256) (lf 1008911876090232890) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449894951) (lf 1130488178797658132) (lf 7449894951) (lf 7449894951)) (node (lf 3457393) (lf 8781505945485701529622) (lf 3457393) (lf 3457393))) (node (node (lf 87046201075363972919787536) (lf 1116976278928293912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979623499) (lf 1080969471202066496) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919390896) (lf 1130494776941264932) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1116987274916986924) (lf 8781650082664010203198) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13221798021) (lf 1026926274868150279) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1116991671687921716) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511405016791359471638) (lf 1080981565829988436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 5534689829625983565832) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 117656200593419) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322663) (lf 8855301946572114755638) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195735) (lf 1130485978969063432) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424567) (lf 7010501415318493364236) (lf 3424567) (lf 3424567))) (node (node (lf 88520954929301) (lf 1080947480969297944) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235326147) (lf 128649974612026) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 134700107235348) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 747685504979615776) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 864785690750566444) (lf 12013854883) (lf 12013854883)) (node (lf 5436448843) (lf 8855491103254022799424) (lf 5436448843) (lf 5436448843)) (node (lf 2023651) (lf 134701315047462) (lf 2023651) (lf 2023651)) (lf 1080962874132037643))) (node (node (node (lf 13490069641) (lf 1026930675532202056) (lf 13490069641) (lf 13490069641)) (node (lf 4228243495) (lf 900818889976905780) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 125352782102612) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195157) (lf 7010510420318724866056) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 2039961) (lf 1008906378532257846) (lf 2039961) (lf 2039961)) (node (lf 123710025113761) (lf 1130514566271811592) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162439) (lf 909804095509413900) (lf 3162439) (lf 3162439))) (node (node (lf 85232590957989897410068490) (lf 963853888912982040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5839069255) (lf 1026943867054456890) (lf 5839069255) (lf 5839069255)) (node (lf 1957999) (lf 134700241453078) (lf 1957999) (lf 1957999)) (node (lf 83572212465688) (lf 7453340380972290916390) (lf 83572212465688) (lf 83572212465688))) (node (node (lf 12148121765) (lf 900814491930394668) (lf 12148121765) (lf 12148121765)) (node (lf 14966989007) (lf 1008916274136907848) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 134701583630378) (lf 8121147447) (lf 8121147447)) (lf 1026920779927552054))))))
set_option maxRecDepth 524288 in
private def p27056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x293430c82f913720bcc558903f0122175430d85e30c3e060c07d8b1b0a5a331c0f88d471b3d2c6e118834f030e435c691824f1b8d29360f486210c3a186411382fb05e60be41a88cd3156226e415d81cb0db232fc37e87551fc5254681f8303063618842f385dd0c3a186488d8321149a07a410e822705c62b7488a82fb05f20d445958951057617e436c81cb0dfa2c6c3aa8fe0949b186452682e505e62b72526d03f223617542f1861f0c3244745268add05f60be459589510bf2447c890c1f10a5a2c8288fc61905761b6437e87550c2a1234581511d8baa178c30f861905ce0bbc5f0852d0a8e2f5a88dc5d50bce178c2ee861f0c322cb417182ef043a334c29686b38a8e331a157c30906160abc15682ab046619fe33f904b0d65445e116822b1b1a092c6c346b39b1e33d481f8d73222e34940c581871aa636a40a2903f1ae6061c6d4819f0316354c031812d0d0a1a2c3ab873b0cfa1acc08a90410092377410f8dc8a22f093c1268dc90452381a33fc61b222e363c048903f1ae6446c6d48183030e03ec6928d53018a051c33f511ba07e35cc065814b0cff446403080750cb619743ab87590d5a19fc8208ddd022a3494127824d1b92086c7034115831604546a95119807a00fc692818b1aa5445e1988619222b0b9c1798a4ca2270ab41938308a223052c0a38d43030e343a3aec75f0eba40b2887c67f0eb21972886cd8b0ab636527f6cfed19c1134e1f484050802101c269903d01aa394472384a51b2d134e0bb84d31b31442e30e861f0c323fa420391098b8a1682883c0f321cd441630c85a4a207100406051019bb214f46fc50ff86ae006287ec0fb2065351e6a381451ad1436686c8d63033a359a87dc0b520c61ae2877c7570d6d435e87790d71a3d192e04986190486091c12481d10c9543e619b8294a10b421482050f78e961ac287acd6d1a9a33bc879c147025943c606680c719b143be128824d1b85197e3a5865ea1ab019486a50ed8ab6378a875c14b037143a61fc8de0a1cf018c05a90870265439630d844b08b213ac6f650e381aa02d2870c75f0dc5437e1cc8e48a1bb186c30c90bca1b703440668ce4a1b3067c0d28d84a1231ae48488292a1af092c68c416b809e05aa86ac03f00e9434e06885ab207543466f185431c69433e3ac8668a07740ec14950cd858e4102865c53b1b11432604790c0a18f186c06880d51b423fa46f350c58a8637e2861c7590d71421684286b0a183037405250bf80ae029285ec09507ad42ee33887570ccd42e60358621216e020c0b28161032942de310804d009e066285ac09507fa0f5a851c3fd214542ce1fa83f91c6942c633a80b4a15f1d2c381425d84ba090a856c651052542ae03280671bc142a61ff80c0a14f074412350a584920292851c08f0c3618641eb50a18c42187c84fc22b04ce029284ec033048d426e0c38da6a1330fe4706503f812240fa84bc075000a04b284ac0990522424e33490918eb21b12847c3fd01813fee7fd80b4a11b1d2c344508b8c322f9c2c68bdea113187c30e85bca10f1a24842c74b0ce93fee33b8ffb0259194632886caa10706940d48d80a10302240458d8aa0ff023c052507d85aa0cd283dc7570d0941e603180410196052c83bc075016a40e681c865aa0eb1cec34d50738c3207741235071868a0b54197506f87d20302325c27300ca02d481e8675066e192c19786b1058e085a836c2c7065d41ae3ab86aca0d31d6434b50678eae1bfa832c17b016a1a5c831c7590ce50d261a48330a0c31a7c0dd46458c8a196c03a505f868e0cc282ec21720b71a2c39d86b2a0b304b403a90578d0a1d5c32d46a18d4241563ac867ea0a7118c09f50518126090a827c08f0122065a826c04d01493fde04a8ff6a0970cc41738334a093061c69c50478d1a075c10b86510d6941163b087378eb61cda81fc61b207d410e048903ea083075c10b503f81fe060a81ec291207702d436190398eae19c281bc0d505221b0c3228671016a0fb4722503589da06f239fc3f71c89195632a873ea067186c818c091030540be29e8e44a02716f42e286e18802169232bc6570dc1078680986e283bf077c0f085ee8cb319643ae502d8bf218da805d00b0dc540ae15590298c2a0af4813c74f0da31d6c36850258dee0cea32cc6590e9a1852811c5f10c72185a810c5f90c29407e32c86f2a03b181431b501b836e0cf280cc6590de60cf280bc33d059e1b6e37986d38ebe1b6a329c6d3067a194c37b50158eba404e3af86cea0230aa415e500f81020ed2806c129059d1d1e3a385d0a0171d7c3a650098be2185a803c1cb0a19401632986df059d1c6e3af871aa0071d4c36950018c0a0c941664fff803e00d41ba4ffd9ffa15142a38c549ffb313c2a58c4c874f0e9c75083931d350e9e1d383971d3105ae03480df02d6020a382c7051ff71cec3454ff9817a02fc01c4ff788060f6a7fac5bb1fe7101c0604ff1892a3fa47f64fef8c322e4a235c0e5054d119623585e108c9140e281862e9fdb33fc2528d089fd717d410285329fcb02541ad8fe49fd313fc1ff84e69fcf01a407183af01053f961fe83d29fc717fc7f0c4910c293f7e189862e9fbb07741204fdb882a10740604fd98c6a3f5e3a68fd58ebe1d727e9c5ff0c293f46156831d060d3efe7df8fb70a863e0a7e7c1dd0431) (q (ReplayFast.packedGroup 6 0x9c411c81d703aa377410e8dc88593381c310861b0c3a186419b83510306061c01980fb1a4a354c04380c7008a026433487590d8a0a4413882471bed043e81f831f0c42186c30e861f0c320b24269810f077a0d440c181870066091c13544d3863e18842f385dd0c3e0b8c839821d05ce099c26942c9863e18842f385dd0c3e0cdc26982c905c641cc4a842c9866e186451782c91fdd0ef630c83bc8d6716b45c744d38c32279451c832113dd042e8258233022a134c0858d8889a7363c18f861920e6134c35989e514720c8417389ee8d67188430f895089a7363c310861f12a2043a1deca2f1685043e30c8a3513c9042e08a8233063e412c310861d0422042c19b835105ce0bec17c810e863f188430f86190126023c13587b6821f01941198d8d2096363c13a81150c361864087831f10022cb44018b13146e1ab43ab86c30522030c06a80c11b2e134c7f48d9b0c62366218fc10f0466412c6c781150c42187c30c8327059628e448e8cd31ac604ec019824704ce080c359410f8466412c6c781150c42187c30c89e510722b245c882cb1ac604ec019824704ce080c2a38b868217362403282331b1a412c6c78275022a188430d861f0c32218c6c2831f1fde2de44f2883d10762d0c1928ac9146e1ad435882e505da1cac3a58a5d12ba193c35d823b1b16091c01b81d103b609bc0c78d3f07b22d7c087810b1b2a0ef400c431f90c6361482589db00d636241198d8d1b1e045451782ed063e030c06680d5018e073c6708d971a2642e40478fda863f28bc163806504ea18645588321063e248451b86b50d5a1cac3ab86790d860a4c2d38b1b123e02d258dc61907d203042d080e71b360fbc6cb4a3780ca186451b4ab180ca186443282910d8e1d2c3588a37a082085c8538d8a90c7412c6c48065046636346c78275022a18640d0833901a2218c5f1903d07d244142c98d9a93b736246c785e70bba18646b182e3059628bc5644951843a099a181c345065d08ce08a8233068a04541988233846618644a88d8f13b60a6c14b8a2f06060c8466885d50bc6187c30c822705de14b46698551198d276e4a88d8f0466186451c8321064e27bc17389da92a308cc2f385dd0c3240fc11082e312a228bc14b8a3594720c9c4ed4a2f8c3228bc18e832717c528be30c8b2d06422b724a8c5e30baa089c30f852d207e179c2ee822105c6187430c830312a2276c590829b165215448048b2a92a308cc14282ad0cfe0c22181c6190bc61754113861f0a5a0c0c4f78bd7053615145ef467f8676407c3714303852e0bec1518a35145e154451b42338c32279414d8619171e17542f1861f044e14b42a28b86822b412c18182331fde17542f1861f0c3204546c782271b0e14b45c381f114ba0bcc1728b4305930c945644115a07e0a147f785d50bce178c2ee861f0c32088411382e30a5a2b245c3811516860bec1518b910aa22e3a08ac249137240fc192833b1ae637dc6ee86f504f20b243688114860708cc7f785d50bce178c2ee861f0c32412c181903f0cfe381c4a88b43064a2b2417182e5043a29746e3852d03e22e1a4a8c249137237d481f8d711c0e188430e861905ce0d445648b1b059608746ed467f849226e430c86210c3a19fc5a182e705f60bcc17c835115922e4452e895d0552061c0e590d7170207a47f18837a04e0aea33fc61d0c3e18641469013171d0c0e6c6904b1b1e09d430c8233107620f441b8fef0492090c6c5824b222e361c670821d019a36240eb823d0d761ae43a587590d621b1482083250a760a546cd85a70b390abe30184cb0c6d08ce825895106060abc371875f0de608cc70382271b920cec85f423392a20c0c6c7903f1ae609244dc8df704660abc371875f0d9e092c1268d250316354c076867f149b0aac15d495186060abc371875f0d9e092416382ad12a20cd44dc8df7046604546ee821d044237241258e06822b0b1c19a8249137237dc04581150496093c7038d25045a33d406d903f1ae6024430d8183030e009c6d4819f20de41e24dcc0910c3232fa08ac091049218646e482bb0456089c67a8e07022a34941268df703b6091208ac0cd223240fc6b9818b1aa603b40a390d5221e04524a8c2c706060cd46c743038492186418189b9055a0c9c18e892117c625441218d8a92a31864490831b049229341798ab112a232fe1228a6d806640ca4a8c5d50bc6187c30c89511b8526e615786e30ebe1b3c65f89b9064229b24dcc3030636446c81f89b894db17542f1861f0c32414417382e514da0aec0f4852d1fc141462ea85e30c3e186456e9115057607a48904cbf86060c6c65f42af855e0c6c181830d055a32fe15589b9207e446c1908619222a186453682e515b926e6124861920a2362a181c24904660c0c65f89b90642447488b821d044e33846c48d8d00c20334820824d0d5a344c3ab808f00ae1b0c14a85af2182365a88ecd87217f17542f1861f0c3214b47f08add164207c488a4fe185ce0b9453681f117ad26e62ea85e30c3e18645968fe11b0e0b944dc4fe18c322484124822705ce36345f1824d0672344c7f08d84997f0c0c18d82490c42187430c8327063a24845f18cbf044e36341a8824d1a263f8606c90be997f17542f1861f0c32361c17989b9956225460f8852d198d0c0e181831b0c322544193831d17c6) (ReplayFast.packedGroup 6 0x38c686084031c61345630d8d311fd234528aec61b220a456c7f48dbb0a8636828adcb5f1ca5456630d8da71fd2384a8abc61b22763fa46d182591a2944ee69882591bf934e670282591a7138c601d80cf21820ffc2508e4696bf150c6f3403ba182186c30c914f00750eee30e861f0c32102c1f791091c890c6e1cc838f1c6100ee01d913b1c6a0c6c01d83050c320eec1e08b5ea29b0ce45a1513b87e20fb489d9026807700ec8a65133834e02248995155880e391201dc5390075454e030800900f1404e276841284770e6c1c2403b863609ec04481a700c202d433887570e1e430430d86190076393c20385a121a6139c2d38e4709da404a01dc31b04f602240d38061016a19d43a587030ce61d6435c86970ce21d5c387865b060a430430d8619002e454c1ca8cd1070a0efc1f0844b007620f411d84eb049202ec20380a51a71454e030861b0c324544275844b070a0e642d28e56a2a30ffc2038e5299a3018430d8395070a3344207431ba182186c30c831b229f0254862514b812a186c30c90c588060f5a18dd0c1226a409c18d90c5123e14e46fc50c5863643148a5914d894238d28a5c283034e45260448061016a150c6dfc0930ce21d5c32d80610c32091c0ed8dbf008201e41cc8deaa28f039428650c5a18a37628a2c3ff09d50c6e8609135204e38140499073063637240d3808900c202d433887570cb6097472251438896439a12ec25d22830e6472b425d8126018430c8079007a010469c825d1bad2e4633a874b0d6219c43ab865b1c0a024c8398df10636372403086191722074c65f8247042e050c0148033058e0b2c09d8d82a27f0b2c589513da27a38d41f590d31c7144f61f883ed2277434c723513984ea09fc6ed51378c3a187c30c85a1222a171285fd0d3217d44d62039104a26703cc16590e6a183430424d912a971f187430f8619081616b42e08b970b1a2e3a895ce590a7239022cbd12b0b5a165c263c09500c2186c30c83950b02131a838d0711c45131e20984c7225144c66ee8345868a0cc2897c2c7066944b604a861b0c320ff40749117a22e0f6a895c061072a025430d8619099e44a61c2835307b138a68258e28a24f00f404e5123889604fa860c61b0c3243048915125880a4372891c49b0942392a837c0610c3241cc1238ded03b609fc8378dd4a24303340628d22a23f1c3c20851158c32024c12380292229277e697826b049a277a88ac6210c3e18640498243048e03040ed9114a23b0e1403b911b8896050c09e51178056030287fc0890c42187c30c83051c06024c8398243221e091c6f68e4b03a2076c13f8dd5008243fc7288401222d43fe03080cf07d602d433987590c8e43fc72051178b4203042da911581ba09ba887c0930c32091c01b861b080a0f6a85fc0610c3237ec723809320e6033c85f50d388024412860c095080a0f5a85fc247072a378c0ed827f1b9e41be05a804120dd42ee30c85a11c1a16d471c50b39cb211646c150a78bca1774236861b1bee35b47018e0508b218c464950a38cf602d284bcb2b1bee09f47144751a102186c84b8b7d02fe03cc3a8509793de0c146b68e030c62116426e5079816a41be33887570cb601e2831c395028e01da82cc147025d00ee030803b00f14146085910d1b3540e62ad83c8965709ec595401784f60c1400a801702fe0f0c11e4be389422de22c4c45921cd161630c85850b122f8a401c14b1005409e8598e4507e2393a80fc6710169277e19c830513bd406659682751bed404e1ca84129fdf0c145ba4fe18536090a6e4cdc905020a0c6ee4dc99be209fc7144dc387f236c23a2c75b0e8a17426c3c1d7060a092411b4ac98c362b2418e832516f92b5e30d8ad717a20c9c59e4cbf80c232fa6b9c305065534fe32f86c69a27018403d4cd1889613b42724cbf808201d264ac14b019609cc5894b919c0a095c6eb48cd8bba18742f2808b010e02346d18d1f1bf637e4851845908da142c6fe84f911992e060309076965b09ec1388e068c8b01843224b2b8506381258dc33905292c5e27c841296270184589872b0d6a085c009800720b12c4e03086630d1a425a39fc3fb0e7d2b2630d8b1706422b0a322c6450ce12ac61f980b494bb381c1658d709473423434c4a35803202d483186468d7f19e411b872b0d7d27be4f78d9a84af076c12b4a2f8e060e124f7c3051c09276e378870684b3023c30c82590485257685d80b492a337d41828e06923f024c83942578c32024c12b8244923b197c335486381e604b241dc321067520e63b086e58eb61b92401c0610196067c0dc812d1003423435147b78e761af2337c6f10cdd1d9e26986f68c9f1cac32747519b0218c46c14721816a40e403b47178e7619da371c5b50b411ade80c86e289a71d4c3a843bd9b1e40fc6b9431f8e421cbc3b342338eb61c5a08ac1450579043e15582bc82170454119904b021640fc0878d73077a36a40cf80631c0e0c7c310861b0c32060c0198027006a03ec0cd84d31bee1adc71487b707d20fd41ed8e208f6f09c404590d28d6f36a46b985dd0c3a18642f286b70802101c7118e270a16387c23684f908b2325235bc61d0c3e186406085a101ba1712269c619048d0ef618f810f1c0e186c30c8183030e00cc07d8d251aa6021c06380450132199c3ab86b7048e34940438e071bee))) (q (q (ReplayFast.packedGroup 6 0x103c1e390bd1c690f1e01d808922a60f8481c8d2b04b237e21c0c061072a2d3a004c1a702be00ec0448061080e100c6e480b50ce219cc33a87570eb21d2c38787090e0600246f08de31be20d5c7f78cd0801302240d38061016a19cc3ac87090d7219c43ab8667080602f401d861917220e548aa8e3507020f1c1e2855b00120f725c8c089034e018405a86730eb21c2435c86710eae196c2038403017e00ec5c88e350702454c1e24b918112069c03080b50cea1d2c38186730eb21a5c33887570cb600ec5c8830502fe03ac00a800501e6150c1c280772236360a5c8c089034e018405a85431721057e0af8e1f173e057c01d9105053d41be07280c0853f186c30c8e411c8a18c45be8cb311de16041828cb71bf218640498243053e03025cfc15f1c3e057c01d8061173e361a809c6730eb21a5c0d3803b01123f865c88e2d860a05f226ec63109b9361e05e803b0c3618647208e450c622df465983050b0237e47f08cb6973f069c1f480bd011218642028e351bc209fc05a86710ce61d5c3ac86670d2e1ae43848381078a002400b83dd9bf209641218d2b049202721c0c27f017602f404483dd07c238b4695825900b237e46c380a482bf057c8828381162f19bc6ee438182be44146e4839507da0224030861b0c32069c05a86750e961c0c5a78b1701ca0e0404a9116870319cc3ac870907da00ec0448381173e43442a183c51fdf40e41f08deb9bb2096468d4b9f9cb2114472b4b17a20a19cc3ac87090d2e19c43ab870f034e186c30c8deb217a0e541f6803b01122e7c8688543079237b46d08581162d37ae205861d0a1600ec30d8e591b762e4427c8fee973f00ec044801502f52d3e1c2835306ae45a437fd0d11c9d057e0af853d1bb919be2a18e2885d3349412c8df682bf0e541f6840b011201840d382e91b92102405a86710ce61d5c3ac865b0d2e19bc2258b4f0dfe2e7c0a1815f00ee00fc6b085431a952e7e05f80bd0c36186409e8b93806a0f6237fc0bf007605d431086ff027a058c0ca4b4f8112069c03080b50cee1cec39386730eb21a5c05e803b02ea1d44859906f08b2150c6b5466f8cea1d2c38180bd072a0fb4030861b0c3244a2174c1a707da0224030866f05d202d413f8ded0e0f11446f542e98cde0ba40d380bf072a0fb4205803b00c201bc30d86190ce21d5c32d870f0b3a169c20984ed0e0e050c03b83b5000a2d3c60784cb21fd1c1e05d834f039d19be20281a7017a0e541f6808900c2186411d80b504f609fc85f8dd906ae096412183851a36092438383e10cde449a11dc0610ce619d43ac874b0d2e1c0c11d838485d310140d383ed081600ec04480610c36187428582e9016a09ec13f90bf1bda37646d0825909f2346c1f08c3485d3101405f839507da102c01d806100de186c33986750eb21d2c34b870304760e142258b8f0dfe050409e83b505d22d3c6078321173d2e3e29e8ded08b235aa37fc1a7011203ac0bd423b834e00ec044801506ae05fc18290be8077430401d823b0196033406783d1068a456211dd04b047600ec70f458b816a421c09743498c3a187c30c91088477430430d901309d6112c01d808900c208ec1a491051c52412c1fc8e071c4a0f4413b8399033a055c05a86710cea1d5c3a5865b0e0601dc004838487a3186c1e843d787ae38821e8ce231fd236a21a4c23b0c36430480984e709da00ec044806107da0e541a4891f220a38a48258df71c0e09f42d684130e2a1bc433d80b502ee2e3a1a4c39507da08ec30d90c1202613ac225803b011201848828e2922c2458c0bb80b509ca0f4211dc61b2182404c275803b011201842ee85e5172643741a4915d0b1638a4813907104fa436405a823b0dfe388286cc175033a43646d4910785ba0cd211dc3570896018433a874b0e0608ea838c91f0c3613ac2ee85e51bee1bfe19a82dd08d1162e30c85a10b6a41c21a4cb930c36430480990dd123e13ac225803b01120fb48828e290b1638846fd8349066a09f46d982c705ba06748838d7a8b1700ec03090132182186c275844b09ce13b45c98395220a38a41f6840b0112187430c8357070a1bfc38187570e961c3c33a8413081e0f841df858b016a05dc41e914722bd162e48f861904fa162c68f892101b6457a8aec61b1fd20d247114b938076404c8828e2907f202245c9916500c2430489887030e9619d405a819d22b944c6898835306ae43448b4c61b0c32459e04a83daa2cb0d146e4513187f2186c275844b00c20e141cc85431bd52e4e01d9013220a38a41fc861b218213ac225808900c20e545c983d10a8644c46ee827d069202d40ce8da0a263186c30c90d10a8602541ed8dd9006e091a1e8c3f90c36186433a874b0e060e141a983d121a12e4e1ca803b2026441471483f90c36430427384ed09d6112c044806106ae0e1437f87030eae1d2c38786750826103c1df8b9302ee02d41409130972718642c38b92a02700ec86084032096128471044e58cea1d2c38186710eae1c3c1ca80610c360d5c1c285430896376c27285ad2025458e2a18b8f1bb545268a4916184ee0a046ed4d158a863762388c03d06ae0f8404d866b0cd21d2c3ac87030e22334201dd0c10c3600ec06580cf1a2a38e47f48db09c630ffc71c4d15a18200ec06580c5019e345404780c31c6245748afc06d0181) (ReplayFast.packedGroup 6 0x2480c80b50cee1cec39386730eb21c2401d83ff07fa44ac6fd863106ae0f1425f84da847701ec272808900c20054004817d123e406405a86730eb21a5c30c823b0cde1b84711466f80760e060448e2c8477247c30c86e11bf907468768df082fb05f470f817d00f61394044806103a2372405a86710eae1b0c00a80090076186c30e861f0c32391411d8cb30b0216f465b423b8c3618642c6858704762de20bec07b09ca022403081d11b9202d433987590d2e0e040be8305162d05f601d808902f90e0603d81d109ca02240308dc9016a14f46df8dd883a301ec2728009070207445968e1f01120184325c0b50ce61d6434b803b1c5913960d3819d07a22d7a1c0c1d100122cb401d808900c202d433987590d2e14f47168ddc83a3434c00a807b0c32379c6fe8e2304fe024c1238243034e0744124864a802b412c0048e0d0012381c0d3838109ca247c00a43818012381c0d3807b1c2610041c0891f002a42ea1c0c07b0012384c2008e07034e00ec0448061227202d433987590d2e44dc4a8817c802b37d400a83991c2d01ee1e3807a84bb0c141658ac284770c8414a407b84ba102c004861d0c3e08ec2e0807b00760e02325c08900c202d433a874b0d6200ec81e8217058e2b221ebc61b0b5a18c465b438196f6391212ec00900f6383211dc07b081608ec19a82d5001238341a48335058e022403084071bc2390413981a90c9602d48428df8847701ec205800900760224030823b04ba247c1a49019080e10145af8e351c3e37e405a86730eb21a5c35c8709002e0f7c1e2425d8816002430e861f0b8a01ec11d825d0c32168212ec03b0112018430c80bd080e2d7c6f08e1f04fe02d433886750eae1d2c36186b10b3a169c81d829504922b2412182c7208237e211dc0091c1901ee825840b0012187430f825d0b8200ec03d891f0cde08ec0d38b7b1c5108ee12e807b123e425c01d80090816187430f85c10cde08ec04480610c36186405a86730eb21c241c08e291bee16b466888eb07ad0e0612e807b123e425c0448061016a19cc3ac86970ce21d5c387865b00760024205861d0c3e1704337823b072a0e0418289ee8703186c70285ad196e104c31884ed09ce380a03dc40b0012187430f825d0b8208ec01d808900c2372403d80b5034e38a45bd8e0680f73724205861d0c3e17041ca861b0ce219d43ab874b0cb61c0c3588381089613ac2728b7b216601ac03d4b7b8b5a434203dc44b00c237c4859807900f6001c0a18217058e04fa272cddb0a86387212ec009081608ec1a44015811201840048b2d016a19d43a587030ce61d6434b86710eae196c118803b0c362544412817f01d6005400280f3070a01dc88d8d708477102c004803b0c36187430f861904ba247c11d904b0b8219bc27281a716be38a46fb84030b5a38842ad8cb089cb00ec004825d123e08ec825840b0c3a187c2e0866f212e0e540448061016a19c433987570eb2196c387869709ca27bc1828e290b5a104c25f841093df00ec0448061172119be30d861912a238745bc8b7d0b062dea272c40b0c3a187c2e0861b0c3237d470285ad13dd08ee12e840704762d7c88390828477097483e8405080e0e54004803b0112018430c823b165a02d433886730eae1d6438786970b3a169c20984e51c5a389a272c39509ea19bc712423b880a101c12e891f072a002404480611bee380c11d8df484bb102c004803b0c3a187c88485c104ba069c71490d10b5a1392868c61b0c3227be65b858d196113962a18dda84bb412c0049109222e0974118808900c202d41ca912913de37b46f8840309ca4342894c231222e00ec4f78ddd21b237c24f7c08900c202d433987590d2e19c43ab865b007605d403c8543000a38a44f7817ea24f381c86c8e1ca22f412c6e4425d8012442468a808900c202d433887570cb6452412e4d159a2a3812884c40b001243fe30e861f0c3217142ce423b84ea02d411d90dd88a23802478c61b1c0a37dc6fe863101d223c2718ce311bf2430470f8e4121b3186c182863116f9430672290bf880238e2838c0b507ba19ca81cc40708023942809c50d09cd3fbe23484ea9fc3156c71a4e3d900206fa668c35720712e7e30d8b7d16ea132c5b74b9182fe001403c44f189e2136a5afc1a70352389a337c03b0c3608ec18284cb16f9002611083450011057e13c9040801300240af8e230cde1b8c477cb171c3d1b8e30c86e28cdf00240af8e231bba1004337415f82be0fa488287078c360fa430c90bd204d057e0af80090e0e069c0448061220a372405a86750e961c0c47791310ce21d5c34f861b09ce13b471c8fe91b6238f45a7c157037523be30d84eb089601847229141169d1c1e1ff915116be38c20afc0090076186c0af91050e0e37b46f38df10c6203a447788f191e20302383c1a7011201840af91051b9202d401d829f0a86404a0afc15f1b92361c0d3808900c202d433b873b0e4e00ec5c88ded1be21c1c26e4b918a86069c0448061016a19cc3ac869700763f820afc0090802379c29e8e38801300246ee815f172244143374b91880e19be3378e1e87bb1d64384400980120f1e1f483ed07de4414722400982be00248828dc90c3613ac22591050112069c03080b50cea1d2c38183810ce61d6438486710eae1c3c32d84e709da18647228e3d0752)) (q (ReplayFast.packedGroup 6 0x186400a82831b1e0ef471480910306446401a80fb1aa6051c412808b04fa156c71083db1c3e0fa41fe8403078e388c7138395035a1c82412c8250507005430d861905062dec48f8b17217a1c1a5bdcb7b05062c5c2044cb780c2360c7028df103560b2c82387508d17186c048818301f603ac81f80090216018404683f50ab637646a68d6d028e0b2c096868b0e7619dc05a80cb018a368c0c38d1e9927432c6cd4b918c3602440c180eb207e002401d8d83216637c416590e7019603142634b7b802a0a0c1948b178c42186c5bd470780124142141c22100120a0c56480bd0216186c30c87072182364c0c18033048e37e42ad8e35225a38e2564c0bd0012042c30d861907fe45442018d971c8e060c2ad8033048e37f2383c01505061c1c896915a8e0f002401d80151b9202f4085861b0c320ca481f8183006603ac07d824705d2032c0628d15098e156c6d981871a5d0a0e110800905061c1c01d80151b922b22383c0bd0012042c8aa84031fc21c1a564c0cf07d202f4030861b0c32102481f8183006603ac07d82471bf237846bc8d5901160b2c0a38ffa85d30fa4004810b00c20ba404580b50cea1d2c34487510ab6378c6bd840b1ab51d460308d831ac2102c6f842e987d202f4030806f05d237646b6808d059602d484390f4881300246c94283802a0a0c11081d18c3202f430d81830066091c07d80eb207e00240858409080607442c4c1ab1b0635ec278c55b1ad9074659580cf07d2002408580611a2a022c05a86750e961a240e880610a86360c6b0840b859643ca204c619017a186c0c1803508160f6420444c7a09236ea141c0cf07d2002408580611b360a0c194891f21024434201803b1b3202d431886710cea19dc3ab874b0e761c3c3818727098e13c2194c0091b36150c6c440158012188430d86e3078e00546c78e230122060c01380fb162e00241de8d8f0c3602440c180fb1aa6051c88c806107d210142038e211c4e387c1ab8ac8802b441400a86e3078e002430d85dd0bca02f41f48405080e00ec3a885891b2e40e4723903f030602346be846d01d611646498b6f06522e423a8c009080e00ec1f480bd0dc60f1c0308707011609ec05a86710eae196c3a84b91864e439a2c4c2210b112e3e22c90588b130024203803b080a0fa405e86e3078e186c5c78de305d23654725827f011616225c7c009080e00ec1f480bd0c3618645c8903f030600cc1238b8f04f632c613f8dd8971f0d5c04683950dc60f1c03080b50cea1d2c3818b8f07092e460048ad78a7a362200ac6e3078e0024310861b002a363c71180910306009c07d8b1700120ef46c7861b0122060c07d8d53028e4464085806107d210142038e211c4e2b5c70f4b7b8122060c01380fb162f2dec06040158c321b8c1e380150b490f1e00480cb018a033c6da8d31030e365a00ac009080e00ec20283e9017a0f1c13d808b0dc6018430d80b50ce219d43ab874b0cb61a243a880151b2e40e481f81831afa03ac07d845920b235723a8c00900c2186c6c9903f030635e407d8d590dc300fc0a38074802b0024030861b002a3654725903f030635ec07580fb08b241646ad4589a07e060c6bd80eb059616221e3c6e30012188430d87510dc2247c6fe8d8b078e02440c180fb162e457c5bdc0db01ca066a58bc0091b1640fc6b6861b0122060c07d8d4d028e00fc0858061080a101c1748e030e0e2b5e1e18ac9872a116403b89ef870a23c6833865a8dc7100437148258012186c30c8d8f1bee0a7e048829e8dc3441405e86e10a7a1c1a3a8c0c5019e44ea383c0090c3618646c9829f1bf11b86004861b0c32362414f8dd885d3002430d86191b2a37ec14fd09d03050056004810b077e005201dc1ab035e360481f8d98802b02341ca80610c3202d4338859d0eae169c88f4009a096002406780cd019600ec00a829f05d245648938e1a85d3088400a88ef0c3600ec14f8305002a2df430c8b790b1a40bc6f8429f8012033400a829f224238746fa808f20e614ec6ed429f8076002406280cf002a032c69c915705d20a7c036891f1c0623c429c8e30853f00240628deb0196033c8ab80151a7200ec3708543053d1b8600a85431b0d005600480cf019a030c01d861b0dc2100437180152242381c0478305104a0302370c009019e031406680c30076186c7098e231a6244ec182808f104a030411090bf0a7a379a03dc33916790026004870721a601ea325c24d13c501ee03d8e39001201ec1f883f71c8e452c72844e595922b5a26ec33915ad0e06310861b0c3a38a472c8fe906a236ec72b833902ae2b5c17689688477426470e417d87d244da00ace13222a37d2004d04b002a01ec004803b01120184272817d123e406405a86730eb21a5c26e823b1c3e13941c0423b89ba08ec03d84e50112018400a800902fa247c80c80b50ce61d64384803b0c3618643258e231c52334485a8e208c97137403d84e50112018400a800902fa247c80c864a89bb05f448f84dd1bf119be2d58cb689bb19bc0be891f00f637f46fb823b1c0a13940448061002a002480c80b50cee1cec39386730eb21a5c036803b02ea188430d861d0dc22b2456b83511fd21d44895816722461372370c91f0112186c16382d7214e35b427580f3228519be0be891f00f637f46fb823b1c0a13940448061002a) (ReplayFast.packedGroup 6 0x17742f291351b2611b46cc845909322c2a1edc0ab07b644d4116825d8bce177417180090c3633b466f8cf51fda09721edc5e70bba0b8c6fb8dfb1bb235b41658d6d0c3617742f291351bf211b47018459094a2c2a1c0ce590c3a0e021ecc03506f50e0628583811ca502ae05582e9845a0ba21ebc38721710f468ad8e388703186c18290d916ea13e46dd42e9801233b4685854319f502ae8828009077a101c00482e9015608b468442e9801208b467f40aba1560fa405582e9047642041c087590ce61c0405a822d094a42ac20383e90dc6002430d861d19ea340c67d830506ae2df41e8850516e90f4626583d08703129420383e9017a0394371861d0e120f1c0b283811c46387c1ab83c507c2349402680a5052e14140e743c78d2e12940048e2d19e902ae371823b078e365c6c280d3015644121e3d1050dc60ba411d840701560f1c1ec83d71b72034c81c43d99c8e034c6d943d7860a187428585dd0bca12942318b9e87a310341c243c79c46034c6d443818d2e129471642e9801208b4677423b847609ec13c8ddc847732c46fb40aba156101c1f486e3210202d405582e9070208ea1dec22d19c10e0620383810777377429e8e1e87030b1c00484e5045a3fb211dc3e9215602d433a874b0d6202f411d8a371b110d4e1a9823684770fa485580b50cea1d2c35886730eb21a5c203800904760c141a9822d042e33b21a9c01303ae05fc6f184a51bd90ba630c82a30b3908ee00481d1845a33d2055c6770e761c9c1f48dfb1b1637e46fe8e031b46129427c90dd09b1026e2038348802b1cec3414009a096002430d86190156363c0488183006a00541ec8e20802b002405583bd1b1e186c048818301f6354c0a38015165a4464085808d0136377448f8df7078e156c71481d1170206b40cf8e27221636a20e8c3f11c3d026e046800901560ef46c7861b0122060c07d8d53028e0054596911921aa19743ac866903a206b40cf8e271b520f440c38d2507c2026a0e8c0150156381c00483bd1b1e186c048818301f6354c0a38b2d21aa196c3ab86850ce209cc04680eb00c202d409783e907e6112c2758e2681570054004861b0c3208ec04a80ab00da247c1e3912503a2431401d41d18c32186c04a800903a20d4c6c941d18c32186c04a82e903a20d4e5c98182863716b420841d18012018430d8d8d1ac642046cd80cd07f202d433886750cf21d5c3a5872b0e1e1c0c39e81d122d20d4c1ad8d91071e0e14225845909d63662174c00900c240fc6c690811b3603341fc80b50ce219d433c87570e961cac32d870f0e061cf40e89169006a0d4c1ad8d9100860e3c88e41d18012366c1fc8d8d019a187430f83fd0806365c2e08d990b2e0f5a055c61b0476002403081d1015602c401d840309d645a45bd844b06a60d6c81f8d911b260c6c02189ef00f1074600a91390c3608ec04a800903a238346c98de1019a40fc0c180fb19a1074611d82e90c32186c04a85e70bba17941c0903f03060b8c01a83db03a20ff42018d7d1bce394c728846d059618c422c8b0e87030ba40048c9285d300242029169006a40cc141cad71b2508ee004810b104a08ec48f8707207e1624412823b123e1c1c30d8091030603ec00a8b2d207e0024085832916560a0c030806f0c4218741748e451af6356c6fd803f028e022c32280b507d20eec39f858f1c8e392c7f483511b860ce40b9897085d3209411d891f0e0e186c048818301f60054596903f0012042c1948b2b00c201bc310861d011a13c417480b507e60fd41e083eb1ac2396472981471fd20d446dd8173067225a2174c0090216247c27880610ce21d5c32d82e90ab61b846a642e98ce21d5c32d80610dc2358211dc283081240fc11d81ab1af108ee00a882505063724204861b0122060c07d8b2d207e34e44128dc9002a0a0c204800902160ba4205823b07e60fd41e083eb0702394a205c9b9011a186c048818301f603ac596903f00c202d433a874b0d121d44205808d00c202d433887570d860924004810b0b020a4a205c0611ae235442058dda85d3186c048818301f603ac81f868b196d0a0e41280150012042c174891f0e0e40fc59683290b121c1c30d8091030603ec81f8b2b204e018458b82831bf635ec6ad808b007e051c05a86710eae196c86f80768507186c81f85dd0bca3fbc5958061011a02d433887570d3e196c004810b207e13c430d8091030603ec1ff8ac905061c442ad9111098e0ce40dc4b178e0e186c048818301f603ac81f90270012042c0308b17011a02d433a874b0d1213c45c7855b216641646b04b8f80c235345c78e0289e313c46c14b1780c237ec6bd8d5b1c96022c0a384590b150ca67088df50ab63872174c82500120ca481f82e900762dec0e88ac885d300544128dc90652186c048818301f603ac01985dd207e2cb42f282e91fde20946e480150652024481f8b2d0c36060c01980eb01f60ba481380611ab202d433a874b0d122c5c4128dc9065235648138b909ab3023437f4b918a862e42174c619048e0ba26a5c41b0b8933466bc8cd11ab134e66f18d7b1ab63346165814716252dee004861b0bba17947f7803a965b032c066909b22412c5e6b58d4b21ca4162412d105002a1c8620090fe878f2cb480c8df485070f1c0308d4d1ada37f401f9062802b002408580610c36)))) (q (q (q (ReplayFast.packedGroup 6 0x36ec19c85af168907467028da31bfa0ce40bcc5ad2115029600486191a1633bc672855b060a453203dc03b002e1874310835102fa029403d82e9060a074412c817883a30ba403d913907b607446f6417d8c361864194895117c5005e01d86210c3e186400b80930486091c01481db04de05f406c825c82fb005c30c80930486092401d9139034e02240f38de31c2236cc032833901a205f481e41e78076005c30f86210c32024c121824703b609bc01482492272069c044800902fa079c20380c101ae08dc67941e78c3a18841a89139034e02240f3823701ae097639080c0846f00246768ce521b6019419c903c83cf002430d861d19e6369c70d80d7094a0304200850b1c2613e45e38b75064232aa0bccded094a05e2052c61d0c4200ec1a88dd904b20e0200bc03b2272069c04480090c42187c00b8cff1bc637ec03281d7060a079c0528dfb1c22188430d861f04d634bc12680c713c608dc4f386b90eb219cc05a84d11c963fa472383ed1c69079e6fd8305001233fc0348e112272069c310861b0c3a0d446d9833901a2014406b804d0272101c27384ed0a1a079c59a8083028606fc352873b0d92153458d41e78c32106c2cd41398c362cf45a4861d1c9613242848b3e80a337ec70886210c3e277a00bc03b0c42186c30f8051002e3fa4073813903ce0d8c04783d701ce186c7f4803b2272069c044800919da09747f68d0900ca075c1e381670eb21abc3768409219a1392204c06b011e0c140d38089066e35cc163813b003e03ac0bf869b0e761af4852823686c70c1401d9139034e0224310861b0c3e186413583630816093406389e30f46279425283c11bda02d40eb86be86c7002430d8fed0c9633620f3c30501ce186c7f480090c42187c6798e1b094a20a411582671b8e278c127904d1a4504e6073861b1fd244e40d380090c42187c6778df51bb2380c03283f3094a04e404783d68273002467780891a3e031c05a86710ce61d5c3ac86670d2e031c044817b0456001486b8098802f00ec310861b0c3a18641a880171bb2376c6d080c9860a102200bc61d0c4200ec1a88051080244e4044861b0c3e019412c84eb08960ba406e81e7060a075c20684cb02721044278801706c60a2c11b86bb0e961ac410b83250192279a278c3f11b61005e03281a7011202d489986730cea359c3ac874b0d2e1ae438180171b61132e004861b0c323394204c3391686102459e440d8076014431082e901ba023c004861f19e60f5e026909e86c718642064017802e0f5c1c241e78c36100427384ed227237d46d1833901a2132a09cc04d00d2023c2f385e30bba179427282e3027204dc7f383630456079a265c1a7011206f4352873b0cee44f405a44118c320ce4206cb4308130efc59b43538cee02d212cc0650c3a188401d83512272069c044861900f60ba4880830504b205e42528db9067203445a183c1016a19cc3ac86970d720d4c125822b1ba905e6026861d0c420d442ea861b0bce178c2ee861f09ca2cf4171833902d23f9c11585311b5a05e46cf4259809a175430d85e70bc6177430f8e1b094a139417181691fce08ac70485311b8e05e62928b7680f7002430d8cef19e633947f6830500f5014601d86210c3e05e40288dd9060a096420480a581920292204cddb1bb2379c310861f04d6346c1f0824d13c109660288dd9060a00ec6ed86210c3618741a88da106722cf425282591bd9014601d8179081210342088050898f0fac87140a5809a023c06f80a4819308ac1334051880e186c275844b09ce13b403291390c42187c30c826b09960c140288e131a6209344f289e3077e2782028c065034e02241f580511a4634d406a80b50cea1d2c2638d2a80a30fac18280df00ca01a40d3808901920f8405a913313c219c4126824f0eae35c46e3870f02ca014420783870105132e203861b09d6112c89c81a7011237d468f8dfd1c02031c1f580b50cea37e43a584c786ae0e44517440d881a1046026808f01be4282206c6210c36187c135840d060a102c2088e131ca2093425289e28817188430f826b0c36348c69b84a50816278a208c61b07c227845ac824d094a386a206c6210c3e09ac30d8df51a3e380c6fe84a507c22814205c22b21ad102601d81792272188430d861d06a20ba412c83db80ca069c0448381060a075c1ed86730eb21ae411b824907790f6e1ed8e131b6a39440688ab087b70fac05a80d501a6369a1dec04d01ae41fa1c0c61d0a16186c6fa8da31c0637f419c84a509f22f1a174c621032d05e689c81a7011200246768d0319de33cc03280d507d60c140eb80b50ce61d6434b86b9046e093466c82e9031e336c077817885d30c1430d861d01560966203901283cf079c01c4257801218846858fed1a1243646778259032d074625290d9070102ae30e850b0012186c7f68d091a06339427c8b74813b03a4854403b85d200241de800903a2022401d86e30c3202ac04982430492096412b90ab227a08b40048cff001233b46818ce919b209fc02383e10192257404e40ab815600ec82881a711dd00ee1ed8d8f226a00ea1edd13516bd02ae00481d107b61bfc20483db20a2179c2ee80ab05c60c1430d861909422de4561855b1be20b2c6bc85431b0510261ed8d151bf10f6e2f385dd01560b8c1ed8d8f1b2a36246b182cb0c36) (ReplayFast.packedGroup 6 0xb24046861b035605f481e83e907e60f042738ded0596275a0bec5e30baa187c29680d5018e346c6988d190596005c4ec85251a4d04e62ea85dd0c3a185c180409f8476187c310826f00a2179c2ee82e3011a186c6ed8d511a46371c6fa8a5d0092093c0e9821713ae1ad41df872b0cda027a064cd6b1ae235a46888d3d21ae074c0638045013219ac334874b0eb21aac36281f7016b151414940a5877618743108351207e179c2ee82e3011a05d408584e507820f0c81f805122720324048861b030603ac07d80a51b42367c6a182cb03a6012410b80190c9e1ad2052c61b0122060c07d81ab227240fc02880a501a20ce405a903d0ce209243ab89b90d3e06e40a28d4704963532052c0511bb635446e38a5d03a6417405240c9a07e359c6b88d690342034419c903d0492092c4dc8d6c8157002467a8cf3019209d405540c9811a06140c3903f0012186c6798cdf21e2336466d827500c606ac02280c9013219a43ac8673098e02d468183f31fd23422064c009049209344dc8cee815740fc0048cf321b6337c67281ab067243f466d80ed028a002481f8cdf00c6023430d81b90d461a943a5873b0d1219dc09780b508960fa41f984eb1a1102960768145025900ee110803a8137024404e403b845a00ea028c06300ca35aa01dc00919da002429e8cfa80270024009803b044a338201dc01300120144009822501920c14055803b0026247c09c809b043a002467986210c36187c6748267014905e603682d70275026e0048fed1fe2026a09cc00919e633fc30d861d0c3e342c0f38fe90b8205f2064c013123e00241128cee815708840094037806e0dea01dc03b00260024028c22519e900ee30e862100760d44009891f0012187c30c80ab19fe38446d98dfb00a20ce41828b49168604e40648e4f0b0616f45a240c9809a247c310861f080e0d24064821f04cd0326071907e8157004c01d861d0c420d44112891f0012186c30c8cef19e60324672403b802600240bc8013001202ac01d80130446247c004861b0c32342c677855b060a2f8a01dc6190076101c2d2403b8026002401d8179844633d2055c22319fd00ee009803b0446095a03dd0fb047900ee009891f0dc6088c0048cef060a02aa009c2830076004c6ee807b0a7638a203dd0d321fd005e0298fe68027022401d80090c36069c89c8017002605e47f4807b19fe378c7088e4f1c8e01941f780d50b5a02d433887570d861c3c0da817101be01a40e790b709da08da0dad0f91c2101ee01d8017002605e430d8fe900f6090c0da83f50c3a187c2e09139034e0224004825904ba33b48638de700d2037c0b885ad039e42dc2768083070e104c38a86f10cf6131c41f8321124d097601d80170026186c0bc8fe900f614ec12142598b56422a121d139034e022470e8df11ca601941f580d5016a19c43ab870f01aa002468580df00d205c40e790b709da16bc11bc08303a30e1c209407b8c363fa489c81a701120cdc03d81b50b5614ec8638de7052a1b2c39586792156131a0dac61d0c3e186c7f485c1036245642d484a121a105f6004861919de340c182855b0d6501ee19b861b1fd200246858e1d1be2394c11583eb01aa375c03d824b1c0a072c0da84e682f3005c37f81790026005c01d81d102fa14ec6f6417d8c3a187c0be41e7801233bc7f690d91a11074689c81a7011200242f385dd1a1637c472c806901be019439f84a509ca05c411582c705c6375c0e981cf042e13b435a872b0d3a1ca40bd84d901d6112c09e4179802e1bfc30e803b0026005c30f817903a237b40bec5bd02f9074629d817882fb186c30c84a50c6243442c08cb282f300242ea861b0bc6187430f8d0b1be239640b8822b094a0b9c2de852d02fa0b2c0bc8d8282fb2c542a28b1082f3002468580690bba179482940a58496278a03dcdf100ca40f2009c61d0c4200ec1a880172272069c044861b0026378c7088e4f1b66019419c80d100f60294725817909ce40d4352873b0cee1b2405a8585163505e61f481e6814b36cc0d380890e7e02d433887570d3e06f427b8e4880f738446d98339001233fc0348e4f0c3a18841a8861f0c3237ec0288305011e035c5a18b49027203042c183ff0b822d12009c61d0c4200ec1a880170026029403d81791b7605f46d04179a272069c044861b067203440e88df121d205e427390350d4a1cec33b90ab016905e66f8861d0c3e0ffc2e081791bcd07460688339034e02240e883f503cf019404986190486092481e41d180ca034419c81a70112186c0da84e7206a1a9439d8677016a0fc472241b580ca024c30c91510486092481b417d8a8636c203dc61d0c4200ec1a880170c3605f40e88339036a37c48748ded094a217403d41d18c3a186c30f8dbb1b72129431885bd0cdd06d630e862106a2186c30c8339036a12845e58bd10b0642245e641b581a2019489c81a70112396439f84a5016a137433a82c70e961ac4115821703a6375a0bec0090c36342c6728fed1a120ce43188bd0814b376c70e85431c1901ee89c81a70112186c2f385dd094a18c42728bd105c605a44d281b7036a136c05a87170e4d004e30e862100760d4400b9139034e022430f817d00f6029403482e9011e035c06083ff0b8242ac0e8830507a2131c33987590d2e1ae40f38013094205fa0f3c23d0ab6)) (q (ReplayFast.packedGroup 6 0x24c2be820904d90ca605e80950126177c1944a2f920612f446149ef812a02441e848978982225a0e1c08f0122070a194c3d7065215cc2d149e78afe18d24f2c6d1021d278e24681112051278626886d493bf080c13243118622023c049829d10c526e60478091033123c6189808f012223c24d2c4bf0f9925a6127824b1de925763a786d11499254676f824d1ed9249e04a8335002523c60e58196912f225c25e888a91df182480648cd8626023c016801d01220be41798121033115862898235077e1582431c57b04d5217626e86e8907f0c9c43648298dca1b72412d0050ec5200604a80910f6f10dc1e34759805a1d6409d41c38626070c0cb47a38bfe0ab415e85d5059d1d7e0478091038a065a3adc5ff055a0c7480b4759811e02440b3816303251d5e2b787628ea3204c3a887e88ea713244144751864a21223a5d0570259078e0f181e50bdd1d2618c90c88e8f03cc2c5474384fe06bc85847418c0218d239fc1db04811cf62a5854f0a8e304a39dc75d0e991ce62608c588e6b01ac23247318a26149a397c4c118791ae635c8fd28c9b1934397814702aa3d3c2ad8f348e5f1cbc0a78f0b0ab63c42397cf170ab63c72396cebf029e3a9a06cc0e701b23af2395cf470a763caa394c5431d99199e02586668817102c32e45c180ea170432e458b80c6162a393c05f00711c8e30587218c76402238fc0bb0b411c6613881d5049608e238bd09305251c5607f81408e23400c37b470f846a160c7cf470d886e0f6a385c5830c691c262b9862e8e0f18e4317437d8af217121b9c37300460df2381c35b06e91c0680485df08111bfe27c82ba8dfb06c428446fb84120b12378c63f054616f2377c48d0c291bb632085048dd7039434946e38c7a18ba370c63d0836143236fc2a9064a0b3a36cc5e908120f0402f835d06e9141e0e285068d971b9c801810e8d83146417446bf81020eda35ec74f0c291aee28e851b00711ae63b3833c8d6b07240604253851a094a359c51908110c36155830c8d630ffc21080c08d5b144c2b0430f855a0c9c18746ab91e201e2354c0e72151061607f81848d4b10dc26f83c28cf315d433c464984960754324469d80b241fa34dc04100f101ee045827b060a01ea09cc2cb0272416c10b469780b21a561af83748d273fd4282468b80aa41fa344c4af0cae0b3a342c6db06751a0e28c83c08b7301ac06045b78b7216dc31746818a22149a131c0e5084610942db850280af036c02b826320fd19f618c857b04d916a60ea82390b5207da33dc599018119e628c83d68cef0aac18346758a7a3bfa339c2bb0da21bd419d467189ee114c0dd8801025d19be097907b0cf919b622c81328cd314bc8304667888e045a00cc12f147205ea00ac117002a006228fc3d70a32147c107464f858e439a326c64d028e05547a4464d9e1a053c78d464b8bea17c41804269895a1b3a132c2690c5a0992324c271212208e2323c3370659191606e84248c3b14b419e435f86be0d742f74617835214ba2f3c2cd0bab1b4c36745a98a661aea023c0c7008e09442d445d181ce108a02dc05b0241170686780988b53021c84a459b809e04822cbc4c5119916260cf8c948b0b00247f6407980c201e203ac06100e901de0308076842f019410b4239811608e20bdc08902f505fe044817e8133021c04c438580ce0e12099c063026504be031812e8263018c098412d80c604b21e2c08d078908f6045823c879302341e441838be2060a2b8c16702f115be3a987468adb1d4c38f456b8ea61b7a2b4c75b0e1910363a5840c8a671d2c35545318e961a02297c757203d14b637e86fa8a571bf437544f98dfa1b62278c6fd0d251396397871889bb1d0439c44d18e821cc2256c75f0959132e3af8734898f1bc439644c38de21c5225ac73b0e4d12ce39d86a488171d6420544b18eb21aa2257c7490ba112b63a185d088231c8c26140198c9a0062206c6490031102e323801886570c140d3827b0655057e032815e87a702541e944098be614b2162c5f505890f5604a83d487eb18642b5421980da0862123c093048d0906049824087d7024c7ee4245812609121edc61b095d0f5e30c856e87a3186c25843c78c3612ca1e1c61b095904fe035813e828301ac0a0408380d2020a09ec06b02790f062f9852a877717cc29943818be614ba1b1c5f30a610d2630c856c865318642b842e98c3215a2164c61b096901461dc8050850701b47e7425d8012342212cc00919fd095e0048cfa84870024679423b801233b211bc00919bd087e0048ce083cf002467a413b80d604ea0dcc2550daa06d63a086c0830b01ac0b2813a8307182c30b417d84ea034419c82908273069c03282cb10c5042e27384e9086e12ca064c7b70d3502ae39586ee813f1bc43854051868a004a01dc7570d29004e01d8013207e00240288cff1c4238446bd8225045644e40318de31b9e0b2c0e982170d6a1cac336809f030e34bc052c087018e09440238098813f004c01d8051001233fc1128de30456373c0e98e21227240fc6bd80630596085c35687570d86179c2ee82e31c2205d408586210c3a0d446d980d106722ae41488235049226e46fd405182ea042c81f80910c4217542f385dd0c3e0234055822504560b8c02880a5030e05c4137818513720b1411d80c9013e435c09c83370396) (ReplayFast.packedGroup 6 0x224045830c84ab07c412a44a789821f2a23dc7cb09821f3a23bc5190aea1022236c24b02f911961b68730874f152c4be434d869a0e9a223c73d18290eb601e83ac820b041425343ad818a17021c9c4030952139a1c7c3190c7a32ca1c5c1d90431011623a847b090231d2004c009008a01ac1c58399071e304c7a0438b80d601a41c38e6f07162f44735438987b6459a1a0c6590c650bf60cf80d10b150026004839b0089002666f800902120e1c035806905fa0d040b98bd10f023a541b3877c868301a402283411d420e246098e9486830e1c05f80b9008a0bf4211806909fe1cd47518459038a1e1217ec069008a00241c380b90286051473c8c131d2a0e2475082fd039e13fc39a8ea308b20d0217ec1cb16f5011660983930089012e1138408808b01a400483ad1d360e1c022802b003601a42238cd0808b01a40358e6d0292042417e80451cba012c73a818708c9012e1c3806900d639b40a480ed034a04bc3439055022e012c236446582e61e02022c06900d639b40768b811cea0694337804485fb01ac4548465098a137c17e88b1091e22fa1d6c069070e0eb474c8e9b073a11b65e88e92808b011408b43ad801201a40358e6d075a11b473b8145021211b4034806b1d3605cc61e446d80d201ac73684ff1d3a114c74d43ad80d201ac7368e9b08a611dc23e82fd11fd0e8e26280bf00d601a401580270bca177430d823722d240cc23684590b0a23221a0c8a906ce2232131c2cb0b11074e0e98216832308d47e8416d8b0e014619287408013098c0b6839b02da01b400483ad1f1100260b6806b00120eb47a1400980a205b400483ad1f5500261a0816d1796002426283870746053c0a58f191c763d8c0c884b10a050e8e139816d019a0d040d68bcb098a2c4c89f82c7075a00241c38f191c763ed40c883a30c5e12c65c88392874719041994379819a09cc297858b0cb6001403a416d979601a40b68e9b00da14f4741416d868213140b681910e6a0e1c2588b91072e0e1c258837900d601a412b8e6d0c5e114c31d863d074512c6034839707423a4a0c8c627032214220b6c06909610146034805102da12c673183971cc905b6028839b075a3c62028c34100a2098c31384c5070e02fc05c81910a12108a028c263068205b43118051070e02fc05c85b708490e8e46b855711b50e4e1d283ad1f8105b61c3816d06f232ac1cd8e3b074638aa0b6c4c5070e05b42848b7b04c7098c1a6c39b1925098e03483a682db014405f80b902da0d3c0e782630a090d0665b839b196e324c1c98cb719b213f4004838700da01ac27f8cdf1e863e247b18e3b0196052c0cf83a51f822e44317834d1f5609cc2c4913f058e3ed41a08332869b0d341138f73008201b47c480b900ea19742588ce1054e16d429d8fc899c3074c124854903ed337e1d68cb6972302fc05c8b910849336e429828d117113f61cd8c9309fa33661d68fc6996f0e1c034802b003632dc1cb83a119a30dd47494cb780da01a4741853d1d3532ce2bd862e99630cb47474cab80d2341467c838b19ed090e034805104850de6015801b0be60de2028c0bf00d200ac8b4805104b10e4e655839305fa23fc03488b1091232c4609838d1d2932c61cd8cab87260bf447f8069182622c42448e9b074a3f0264ac74f0da24042649c3ab075a3f1261ec4710f01304e1c38bd18056006c1ba439389da0e4a241c63f1fbd0e4e5e882fd0726120c1c3806916f63a825f1c27f227d2f461c9838707360eb45bd8fc4979b1b441604bcb870e2dea1c9c3ab07252e7e0a58f0e972717e4319439385fa0e4c241c48f090622fa1c9c39300d23a6a5c8c02b003615e41bb43c5811a0d5c83883c4971f0c848164747834a1d1a5c0c02720612df62be862e96f301a41da4673855219ca465c0691d4a150c74d42fd96fa0bf242bc06d00d601a47418f2d02963d7a17ec2fb00da232c7c8806b1e9a0bf442b80b905fe073c7b2814b05de1dc416583331f75232e465806b1e8a01b429e8f2e91970bec17e845510ae053c17f82ef00da3e2c3b882cb06663eda42bc06b00d23a8c73884551d390bf6035846500d2232c5c08b8f1d460bf442b8b910f0a0bc41998b790fe92e4605c8069028606dc0e78e7a85fb01ac0348e7105fa0bac3c287f5029a2de41a38e7a971f0bec035846511ba232c42b8b8f17221e1417883330fea0c9479e4b91817201ac0a181b7039e3c8a5c7c06b08ca215c46580b905fe073c3c281b7029e3d925c0c06b08ca237403680691f223a14797814f0f0a0bf4178885706661fd41928f8296fb02fc03584e909ce182c21b846896f702fc05c842296f301ac0348e7105963a425b0cb6116eb3e2c29c8f9496c314f429d8fca96bf0c9480e8b5986762d26296876896871b4415e47898f1212f43c04b3d834a069c80b435586aa0e2c1c2404d809a035c0414b2d81761692595c35b07a5129e25390308b8712940bf45bf8b7e18942e14b1b89822d8258bc5050e6a3f6a585c4050ac60d841ea4ad795ae12ec25c8c2895af31a42608c3a9593130461744cb89961b3a55cc06b027a00b406043e1890204a47678f4b07c23d22558c60f0bdd1a2e31681970d160652381c4090782017c3814a5d8c1e118a51cc5810a2a157251bc36f06e200e21ecc01f07b11cce192833c8dff1bfc3994209811e))) (q (q (ReplayFast.packedGroup 6 0x194e32982ba9c27180431b4e118dca1d1425183089bfb37f451e4e0d8c0a1b7a3a3c4590e8d38265cc831d166537e6190833c83b714642bc83d703b637e2703c43f030238146bd83c69c0b0f0c1ed83d503023fe26f8cce50baa1b7a211c5c5084616f2566cacd1be12aee1908aba9c032f041908b6a9bfb334c11a8b989bf309041eb4df7881217ac28d851d058a046c01c4135826a05ca211c401084537d62d285be97ff37b4371497992f225d42488bfe92f3123424289789b0717e46c143418bf20d021bcc06506f137c65a3832715c137b6198801295bb163456e4deb8c1e10ec15a85ee9bcf0c842e1830a95830c841928ac09bc70c841834de196720c9c5694acd864a0c845664ddd8ad61d8a05dc0bb039d07060e080c09bb740c40c948d7949a0c8446b4dd9839e064a522c32514891a1e28c85770d0d01ee0eb807a9baf0c843a14dd5887e0f6a52aca41064e29526e7c1c50dc1372600d802b00d20dec1d94c0d836214324bec481132d11c64be8471091611d46064dc78912124c4c64a11805a36b249bca1108e6123449b4a119422120449a4dc38e2a05ca4becc61133211fc603447192fa11c44d14a259436289423a893e93f327d425d89f89b7f17e42fe8ca49b7717e42ff8b309b73037434e4db58a2615726d9c41b076936c61df8c3095db12e42608aec9b430c9419d4a9b86da368254ac4c115352a165428a949b5b007409089b89b531d8c0284da78c0a0c946d344af83e218146748d8f055213e424b84ae98db130462a4c3f987e31b26d3c583051a35426d1cb490c6931ae192861d00a1308e05d84ea8e5f1cbc25c8c228e5f1cbc6354da186d62fda577c49113252bae57f84c115dd1cee25e84bf15d50c7e18f845c8e6317e439d46ff8dfe1cc2134c1f1055209a2616c4bd097e30b26cfc2a90c0a15ba6cccd9918dd309625e8c248d7b17fc35e499d891a11cc4ce4d9b8baa0af26ccc4c11881342619285831a11365e1a984b509b109a6304826919c9365615481110579364e0ba81949b2306dc4d94d8f847640546724a498c0618145244d8d8b060a347d847658eca362e289855e9b13406c6c3c7110579058e0b181670329309625f8c249b0b06540cb80550241360e7ec8614841b08141c0411f823e0834162419980b206626c0ca37078135f62c1805098ef17841e34c49989231da63ac28b050e0d4a622c4c118892a5e25e84bf15012a1e54b84c1150d311e62384bd097e30aa623cc750982311a6bdc40307a9307e25f8c1e984f12fc6134d798c4a0eea6b9c2a9059d30d62bc83ba984330d46104beb97d612fc5ff4d71840e0eea6b5c2111ad30aa42ff82cc8ef700243bd43638a3a07ec1b1487b801221c425f887a9acf14542c0855e9ac713242c683bf1f99358683f819a9abb02dc0e7904e8d430a3419d4117822e1a840dd4d5b86b60f526acc583172534de69b83d49aa715e43834d5196b218d26a6c051064a2d626a5c28d03e219ca6a3c7551fa530de25f84b7186d0abe19282ae9a870aa48144d3d897e2be25e3cd3d175612ec5e34d3d896e12fc5d44d398a3a07ec20444ef864a34e427d84ef067a2d2480e4d39864a3f4c5a7874d09e63f5480e4d378af20d8269ac58d19b241143a04ce18af23382698caeb09762bf2697c4bb174931b663684bb185934ae63384bb184931961928672984712ec6154c21984212ec25b8c229843308425f8c64952b2a5425d8a80979f12e45e74d278972130461b4d25995642f261cc4b9098230e2542c4b9150930fe25c84c1187d18ce2c686010c651af615487450d792a162608a84986b12e426084bd186931262608c4893bb277451381291281348e20d85be9a3713045064d198982291268ac4c1151134462608a909a170aa430384ac93c327841604d0996b20142681c60b2045297621b8a5c99ff07c441bc8371fa533ee2448fd299eb0a940604cf386da07c428882a90dfe149a677c2a304ad33b614285be99d307c4672c2a90575338631c85ba99bf07c41604cd98a2a16342ae4cd1883616ea65bc405018132ce142826699270aa46494cab87fa141264ac29b1795324e29d82cc987b0ff41ea4c13883623fa5e6c29b0b89187630e87689797080c1334b91801221ea41bc2a9106d2e0608782bd05522b1a41cc8390c292dee0048882909700244254b4f864a1ae24a8c033048d008e01a802302410afe15482be923f17c431d862e887310e401c48ff8c7a141246dc29b04dd235e0f0867686c30d841ad83c083cb07940ed84089193405431a488d8b0e320243ac60b08c520e65e6874e8f0b13247df47078be21c1a186c30d03c2293239dc73b0c291df664a8fd28ecb13743b286348e87161c3a0473580121f1a360c20307751a1e10184088ce3002443a466f810205ca32cc1dd048d193e23c898c8bcb0c9c88985c3907218d22e0c1a30ce101ee0d3807a8b6f25a44a845b580ca1d0a2cbc0cb169d0e8e1ff84e8827309fc09c425d8352170a12cc1c50a11095e31e8d4a8487048c2cb423b864a407211bc089011a36546c9808b1b16247c6c4910f0a86366a10fc0290c32091c0139033210201ac0348237043e03cc12b802b0c3602fc8b3825907e2090c036823b04e60e8c12e84eb08960694009905f21b6193c19a45858aea1b02104c315041113f611685be8963) (ReplayFast.packedGroup 6 0x17cc2228e990aaa3a8e2ab8c7a9d43124c2aa89929d3317cc600855118092ace63e8c870aa6301a0e0c8a91ce217cc2f885f5038239bc5778e9915663a762f985f11d1d3a667388e6f15de17c43758c46962f138c58b4e919ce2188c7ed850c95df17cc577848d1d221bac2a38e958a9626ba748c48d090a3a162a389a695df17cc73d86eb0a8e2bbc6374ab39d0a2ab65568545156526a6242848d13513a3e63e8545190d3a162f985f1022226ec2a289b09cf7152c2f98e798a8e31ea0e0c1c1115139be0848e6e8383020473881090ba6176423183b507fe0702738c5d30bb201ac2344e6f8c5626e2732c62b0335307e00e837a838318ac4dc81c10c5626e40cd8e65018122a62f888a9088a3182454c4450be631742a8855518be2fec45688a90dd6307c62d46eb8c4618a43754e599cb216ea375c41b04ae1bac3704e6b891a267a732c0dd01ae0ed20e6c623083a07342864cb388aa114c71f499d863a3f4419d8231196526464ce89909cc7080c2be84089cb3101c8374e57845e0204180404784ea011a729c62d032d0a461488cbe9727186c317431f89922e4a08bc603063e18da076c0ed033e045a728c327055a0c1a727c09317211d260c987490329392e31581948cff3f4418e867e9c9315ac2b682cf0b9e117a723cb490e65039e28280e70a1139167228f870a723e3a722c53d0a763f0a71ec90f0f7e07c43f041bd837a12cc3644e1d81e605ea69fc313032d078e0f18240852334fc1484d5b87fa356a184c2ad061137b604580891da9366e0cf8e3d025932ae18c8577123d2d0e31d850c941f03fc09e4a0d81be073a505c5751bd92816031806505a1280e846840d08623872500c111168527a62708cab07850dc64f48371141a153c4fa49e986e228344f4854b141527a65008371141a151c5048579097a281c3d5c41b04ae08b41da441f883e1b7e03f83b486e31b7c5018723140e0dc44e382ff05de0bec49989d313d20aa450783251b12044450046df86e2271c50082ff05de24cc4e981110c12283c15482ff05f624cc4f481291b361b7a1b8c37105ee28323d4c4bd14010dc63d487ab0a8e153c2a58a0913ea282c102857908ee3fac69c837106de28dc50084b91c0e2812512c4c516bd0ede20d83b68eaf1d5c31b4939944a24e42428934945b286c5168487127d2896248848d142924de49b8a248e4b13640bd90690e490f3e1e783c29c8307bc5264e1b80be386a6f8c6051be138e65e984bd177520963028825203938c604880e7211d0c6e06a831a9c5b018483c435587da11541aa40e381c601a48544e0587e20d5c1c2434b89ee068c2cb434386960d0c317466d835a19b26fac5670b4137b628c83f49b0f361c37a4ddb819a01e26e1c5fd2055361e3728d5d85560c22697c06d00d63cfc79485431e71222644a84bd097e2222607c4bd11292fbe0a2833c8817102c03c48b1855a0c741664895912a13044584beb83c6091a08fc317023d096631d825883fb15f40fe4b3d80c63fea0cec19d16792ede1e08d39146d2bce58184c115e52ea618a862e86eb01741ba4b9181ce440a596cd871bf121ee2d285ba80b717cc2bc805b062e081420482f305ea178c2f586e3023e357443d8df691270c846a84787812202541e346b3843a0b8a34bc091012a042c4f74695893640b202dc5790be6016c18c820305360eec204826f0bc617ac2ef86968ba334bc5d484c1176d108e11a867686c712e4260889281770eec204851b06e9026e3bf84bb0f0d016e2bc86b30d2a2fac3598579013635c434a85d10be60eec1e085e31722108c31383630176016a2e8d07f21922cb21b1c57901361a5435985f30db20d8c6b883bb0782146c17685e3172207a42e88beb8c7a16f42e284190b492e46189863f0dc6108a34ac5790136089c1dd45d18ba230847038e051c623fe427446938626072c0cd4621898a142204dc579172218f404d85c5083216f435985a481372f445c88fff05460a945f5869d17de0bb43108e35054a18f42bc85f30136089c20485eb0bbe1a5400e869297df18f42bc85f30c5e178c3818dec97d70a9434e8b910c7a3ffc2bc8beb040e0dd4018802b17de38d404d86938d6a1064349409b8a1a142404d819297df18f40e2850d0d6214225f5c2a50d3a0a8c5c8863d1ffe15e42f984090bc617ac2ef86e30d2a014c02e8301038a064c6e181c51c5a376a5c8cc470a9e212e5f584bd09822fba2e8c73510962dec00488870fda2e441928d8f055220dc27b86528a3b302425c8c0e83fb14740fe840880b7066c0cb80fb00b502ee05d85d11be938d602e81209c63200470380389c1338245f44e21862e066c0cb811b1c41232619088c9149938b626f8e2703121422713c4df0e1934be25c8d2e8997132c2af4e2584960cea711c24b0ced38860488038989315e42044bcf979e2f02596cb2d0b7d16de2db8f971dd609447b44c2d985a312270dc0951c3537566ea8f991df2093c7b74dd59baa092c1288ef09bab3b841268f6a974b12f425f8ba494a70c74529418183023752558c4371561328638185848d673284359442388462cb42de4e1f80be0f026d8c0ff027532862bc85190e06076a648cc911b62328270dc35b00711ace2bc86b2973f386c7898b9f1cc93876076812e9c37385c73781511e41385e0a281471cf1)) (q (ReplayFast.packedGroup 6 0x1efc1d68efd06321d7c2134377811e024c7cb86731dea25a41d64349816e0a9c18c875f188d083e085809b0fc220340e18869003a00bc1a4829b108a0cb418e83770af215cc107867d12350dde406829b0f7e0a1404a809306ee23b41e882351236342c1eb890f0a1e12bc49643d1850a19fa1bbc095012602441e385e907ae246c11a867e8693042c04d8349038618b44068869108a0cb418c831d0fc2025400e80930f7e0f440f4851f19ca246c367823521c23f421a4c10b0136070c434880d0fc2007401783110f7e2114196831d07a207a41078ce51a161b3c48d90e108450c46047809310c5070e0e181398216026c4668300813700b417f808f003a024404d81210325026e46680bd016e00b401781cf0e4618ec09e82ef065a40242fb832906920864275809b0271086e1558b2c813700740168121013602f42d280950126193441e88051242219418e821a845314ec29e8ab302963ce2111c061012a023c042809301223dd47a88ee31efe3ca47be8f6703aa031401e80f307360d5c205421b8a7614f45598f39029a3ed209cc0bd065216945ba80bd0b4a025404780850126024410d8e4507e604e47748f8d1eaa3cc47c28f93018a09ec0a787468273024429c855b1ea61294474410b82160bbc09c421b844614ec29c8f76827304e410d82c91a1602f448d87bf04520bae42282350b4a21144348093125a0cc42c683211f3d08a6173810a844708a47d2421b821604e468580bd0126086c17582a3052e246c422859f124a1efc11a85811d1a3e9411182298a7a3dea10dc3770272042c177826d05361efc685891b0126086c11483e306210efe29e8e9e86ef04e408582ef04da0a6c3df8d0b123615e420485e90f0e23b445383bf06ee0f8e11a884486ef02540498e8b04461dfa136c0b7011e024c153857d04060c6413643119d1214f473e410b821608b4188410b866a04e408583118272342c05e85a5005e08643a88e6e82170c441f2875306ee0c84085822b07a3023c04985b682170f943a9810b05921e82085c10b06ee0c843ac82c907a20d2480443d1816e00741f187b107a20bfc04143d18102060c3b687af0252133c79e437790220ddc16487c086ef0c746858921011e024c11a8fd11dd63e5c373825120063da467282050fc9042e4938d0b017a02540478093005e024431286270c7618e4135810b0b420f4410c8377102224ac3e08921063a0a3425b437786420ddc38787b30f0a1ec21bbc09306ee307c48c470f8642024c146870f1f5223e426488e88ea70f944938d0b017a02540478093012220f43ba86250c4e18ec31c826b021620bc42485a110861e941e887531b191dd616483e50f4a1ffc2bc8843051a1fa43ac808f01260bfc11581830eea208c0948f271e66093c76543e5919a204c4668d0b10ca1fac16487a7046a214441f8095011e024c77583e51f391ffe1158700896f08d47cb4311919a12dc40642c9811e024c4ef413982720c44164880d045a0cd446684b790d21ffc0478093045612da3ffc31d108912de13285b70f7d0b2617f82f7059200b411682fb0b36007405b8083011e02440c98a0d04ae18b44dc4349812a024463b42c9812a02441a485e105920f1c1f142c9869200bc10c83290b3a02442f08095059239143ff84b7077e239c2a288ea896f24142a289188693249c05e80950126024480486250c76168c085834907a212da188c2ef062112de25b87ff9136151445044b7812a12dc49588fb1232358c47544b78a8a23dc25b88e68623243c188854512490c4609c890f125a025404987ff0ae60d242bf85490c022214040879b05ca0c44434880b120606dc5598844901708b412b431181021e6c047801d012600bc151831104ae1efc10789031baa121c46147ff827224b448d87bd0ffe211419082e51015307e2c68f9e9017024c422808f003a00bc33e820f045215ec18c826a8cfb023c049867d01261efc71e82351ed11ffe19b83308f7b0b9c434477f812a024c7d1853d1ef104e609c877f0a9215141778885124a36cc517477f85de243a09cc1390ea314f401782190126024473e8e73066a39fc46683050ea10f8e05e84e70e4613aa1bbc7bd123208d44214139816e00c4016801d005e307c1f1877f05f60bfc177813b043239b474081390ffe39dc0e78db306ed1ffe0a68e9a8273024c74481d7005a04ec73680911cea04e4658477f805a00bc40582fb05fe0bbc09d82190efe1ffa405c02d005e151417d82ff05de04ec10c880b0eff39b474082cb19610f8e0478e5d012a3a5c74983e3005a226c2a288a105fe0bbc681813b0efe1fbc44881291cd9307e0478e5d012a3a5c60f8e9307c6229a60fc031183d39be74f853b1d01368e05e85a48e0f15ec3834d0b8126025433c4b17862a07fc1334ab38642368c6fc49798a8e152c55548a99d2207243118b170181123e1ad837a88d3144468541c18be60dca09bc1c11d3204dc42585f3091215542478c6e826f25e445481c1156639c42e985d908d2118c09b87590d623a924bcc8a903823a6455981090ba618ac2ec8e6f1d4225e4752846908c6137c27f904303293a9673886230c52141428685c509c641ba750c5f309123a8274cc5f31d320e5c1d08ea49d9b0dcc67b4ea586e638aa74cc5f1088a301a559ce99088a17cc2f88ab29d33) (ReplayFast.packedGroup 6 0x3fc7548089068a069c2fe8eaf00ca0404081802d004e030436490a3013e0a5483a80eb00660d5c03d82471d620c14250817e80f701946878d0d0ab20f2424a84610bde159403d446188c213aa1c4c7130e7a03fc7548089068a069c2fe8eaf00ca00d40808103005a009c06086c92146027c14a907501d600cc76083891d76129412e83051d62091c3a3c55907920d5c75c43899d520e242b3c0650ab2159c03dc07b1d611b2636487471d811b266878d0d1d720fb475e86c907e23aea364c5a308422c2c2f7846109d10a56389873d01fe3aa40d385fd1d5e0194044834506a60d7c38980ff1d52069c04483450bfa3abc032873d06a600b401383e901821d1c76086c91d7a036404e8eab1d660ce414a85a70b451d462b382468e8f0fdc75c473d804e00b406180d30182100475e47278ab2091c75847139d863ae4387c5fd0e0b150c75745fd85ae00cc10c434580660d1410c834504423acc13a85fc826704cc3828e04868b3abc1398eb304fe0d1475a46b38196055c03b46478116092c81d416582ca191c75546b187523afa323c14d1d7d034e06780d30c8d1a5e3968e5a8cfb034406686479d56059472d45fd85aa3ad2148ce5b1d6a0ce413a80cb043a3ab4148824b0bdb0a0c7584165844a3afc2f681651d7a00940348b9082cb059475c45ed9d5e16ee29d8ec28b430c140bf42dd9d4e0b7475a413b8286052c09d8ea6830b09c41258647052103560d681a903463a9c7548eab030a035472d459f80660b5410c455b85aa0a0a28fc1571a25038603480e101810d7e1f68eb886370d7c39340e385ae3a9a06ac3911d66035402080790cb6419c18d8ec3080e10147608ebb01c63812280c041096d02561fb80951d8113d622a8ebe896f033c03c4165804a037c034816506ae3aec65b84ae82cb0594257c5391d85059606f839107da12bc1c2844b08aa11447538ec102ca101c55c44af804a037c03480c1215e1c4c1c883ed080e3b0427a84af045a3aca257c0d50b5e104a1c8c3911d7d123e125829281c7114475f409587e20fb475d8ebd012a038a1cccea70e5a44fa18dc5431d5e087475983950b5a0fb406a8ead008201e433284c3063612fc20941bd9cb60e6475f417d82fa0ce40d081bc88f30c6412040a1863202840cd4423891a1244637440b8af60a6c58b43f397760c845b343e5964e2f7418e8b8c87c70f8c56d832716810f8e1928321158d0f865668e0887a33f4c59343b7864e2cfa0aac14f02aa055c78443ad819643aa1d1c3a3049e092c76543a39d8a09347934377927228b21bac14b0261016602c83638be6123a01bc5f3004200da194cd771c76355c659813684db09b429d853d1c8509b66f785391bbd00c631c80312011026e08a833c8063026c01883290d6209b21a6c32515750d265848b6d063a2f0a161cb73161e0c745e2426d8c160e8a04dc0310ae618e42dd85990b8a4024194906f01362d0c425422997f613045f6422389822b8a09ccc0909822fe208ecc11097e2fe204dc5730c721714116834c80630024017c671098221c2012c02f004a0c5c08e89b8805f02540478091069204241e88e53045227bc26287b7078e17a4017809501260f5c04d80310272088c40f84731045088e08786cf1faa088c1d688bc844711cc260889082730ddc3e84031806204e404d8dc3058613044564031903e130440d402f812202543db808f1ca60f1c2f4809b006204244f784c51a7e00ba018c01d011e024404a83c70bd210a43db8e53021200c41b2837b06ea10240f482230dc20f82111c13905821b5c2728449115a17f441c41398fa213043e6402f804a026c1e0802f09f2088c04083b707c204e408782c3097e20ba111c09b0446153c43f402f81360d8c2fe876904da00bc31b434986920f461e88897116612fc44543e187c211cc24288ce87c322b423c88b287a3071401243ad916e3564463437788e61f521b1c09b0a8e234a1a4c08f0122064a175c28d0cfd0b267e9900b1fa100be04d8547106a0c844304025805e023c048802503250b0e40d8dc3112109b604d8547122900be017822986c622bc25d888a8447151c04d402f8362026c05e8095006200b400e8093012227bc40083c7098a04f42f085e90bda070c0e584ff0a020cc41118dad0c5a0f5c01782e30d660894204887b06f60ecc39e42238136070c0e589ef09fe131440081b105ca00be017886d109220443cf88e102521d6a017c02d027a0254047802f041e216c3bc83e110a1083e723823a805f1fbc26087f2804b00940478031005a00740178e210241070e30d80bd0d2d04e64d287d882170a6c2de409b81360b9404d810b05ee2112085c09b119a042c17b8868821700bc10c809b0eb2042c19b832d05ee203418e860705ea1e6c09c8223045224b209cc09b05ea042c03780b7011e024410282c3121e15142a48925110a36cc6ec409b8272042c04d87bd0386083c14d83190621083e085809b0f7e083c085809b038601bc4878549110a36cc085809b145d083e085809b1a16246c19b80bd05d5070e19b810b013602f405b8093124a070c3df82a7051a15144878d0b1236167c2c083e31f35070e085809b124a0cdc0e18545121d070e13682c88273042c04d81c310d22034422831d065a083c492813902861f8405e80b7011e0d241bb828d0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2740698e5b0e5a01c404e8ea701a6396c0568337012a19841a384b31d56067c1d6409580ce030c0698e5b00ea02ac0018094815b0cc403840ab80ce0274753819f1d56036406180d31cb61ac46894095812a3acc04e8ea700ce030c0698e5b00c214bc1bc865b1a260dfc75c409580e2027475380670186034c72d80e51d56067c0554077813a3a9c03380e51d56067c0748ebd0186034c72d80610a5e196c0584071813a3a9c03380c301a6396c75a81ab00e23acc0728eab029601dc04a407180ce030c0698e5b00c202747538eb5035602b485890f70a5e1a7c32d80771d5e0b2c5f1810102be01c40b2407780ee034c72d80e100820e2c75640e180ee02747538eb50356034c72d806100ce030c056852f0cb6004483b813b1d5605dc06c40ad813a3ad403380c301a6396c07080ad1d5d038603b808b0bd901de75a80ff1d5e04cc03b8eb70022022c75881dd011a3aec03380b91c363ab400782c7013a3a9c0d580c301a6396c39680e082ef034c72d816580ce030c358807881c304b482b8cbe80ef04cc0078003058e027475381ab00ce030c0698e5b01c23acc07480e51d7a3aac1cf814b0e9601da070c13301163ac400782c7013a3a9c03380d31cb6038406c8eab0672200a070c0670186038433186510b5e0a4c12483ea81c3034c0708e5a8267027475381ab00ce030c0698e5b00c214bc32d869f02be04cc0708eb682bf027475381ab00ce034c72d8ebd01b203a47558eb306720eb2099c09d1d4e06ac0698e5b00ce030c05c80b70022343c68682d305b204c475680410d6238b2098c1d9063503fe04e8ea71d6a06ac03380c301a6396c5f180e381fe027604f809c81633afc1d4851e813b3ae4058801102f2050c75980670186034c72d821d1d7e3ab404e8cbe80cf019c75c40e180860e7c25b40d5833e3aaa033c067016314f475740679d72019c75e806d004a0592033c06d01c2034c72d80250756030475c85391d86019c203840504323b0475d82c70162038c22c81331c0a00144ed866501a9040e138848e81c3027c75940d5872a12da04fc107013d034e083815e80cf0a1476184071d82019c06983e903b207747568eb104e203542d7864681ab0354058c1ad035e0b7204ec21d1d5a198c328801101623ad40708ea705ae15c404e81a11d55038632d80b11d6a087475686630ca241ec0d5809d058e04c422a8eb8813b030c04e828306be3ac406c846d1d5502c610e8ead01860b5414181851d6102b675381ab07310276030828307163ac4756808b04f6010483b407b8aee09ba016ceab1cb6052c05680b1016601ec036802d1d5e3acc04e8eb501570c0c1638b12813b02b4058806d012b2f8c757407b804a027403d402d80da00b4757407b9d56396c759814b015a02c40168eaf00f63ad419c80e1058e02542768d9b037e3afc00286a30cbe3ae41cd86b2812b0b1c75583391cb602c41f48d0f1a1a13a427380950896183c21b8ea906ea077c34680ab06563ac4123856505a62ac2070ce5b02960a4204ac3931d760fc475c407b9d56396c016907d1d5d00b62c4826302ed004601a8eb9012a3aa400883e907ee0fc40168ec0802300440838eae805b040c75d401180223b0403d8ea7068a03ac019802d034e05fc76180e104320b1c87381ab0b3e3ad20d3ceb900f613d4753417f8a723ae2081c4a907a500b6013802d0186034c06083ff1d7900460818eb901d601ec753866d0d1e276c0838eaf035a11641a2822102fe3acc1c2867d0022439a081c1071d5e01ec75381ad1d720b1c1108eb30cfa089410e817f1cb63ab4020810282ff08940de40e180660382083c53d1d710386045808d1d621d4475d4095812a069c76181071d5e01ec75381a501123ae41a280eb004e00b439e81d70182038407280e91cb63aac75e814b07da2cf4163817e83af069c761807b1d4e06940448eb900c60d141f48405080e10048518ebb1d823af44ed835708b20e441c2409580f63a9c0838eaf012a0b2c0bbd12f1d69025675981071d5e3ae403d8ea7004e00b40bb83e907da025406080d91cb6162475541779d6619f40bb41a79d72041c382417f85960c0c75a41079d72009c01681070186034c75e8165a20612ba083c08900f63a9c0d2834502ea041c75c80eb006608641638164820f3ae403d8027005a00cc1f483f71d82086406082b5020e10fc21d8c2282ef3ae403d8ea701120694075834502cb13d4873415f844a3aba081c34505063ac40458e2c81ff03fc75341019bb6001c10b40ff82ca1a5a04fc2211d5d01ee75c807b0e1e3b0a03dc02d004e027c06080c300f63ad42fe8eaf00ca03fc7548089020604041a28d0f1a1a069c2ac825d1d7605fc36485ef0aca0cd475882c703ae057c35790f721860f74858823d02ee1d1a0bfc07b02fe3ad212ec56302fe17ba0d3c09f0b4905fe1708334813f3ae42fe8eaf013e0fa403280ff1d5202241a280eb0a863b0c20384051d823aec0d484a520c9027e2fe8eaf0e7a16ea03dc5fd1d5e019407f8ea901120d140758033034e1c4c39e829520ea01ec1f48407080a428c75c8ec11d76027c252825d06ae0c1439383c880f700b401380c1052a41d4389873d01fe3aa40d385fd1d5e040c08080eb006a00cc364838900f63aec2b382471fee3ac424a85a080f71c4c1c48eb90e7a) (q (ReplayFast.packedGroup 6 0x14ec1e0402b817e168c036806b00d2087c0e7802b0e56055c29e8e68843f00bc2a28790839f05340a58424831300a4160890d0012220c2a2892307a6073a014c2c100520f92015c06d00d63cb429e8f4280530e8c21c840300d20ed405c80bf084e1c8430685df0e460eb4017806d05ee398c153822f03d200ac0c480290f3a1dc41f6876e831302e415388c5080a087a014c475005100ae3e988dd07da1fd2014c06900da02e41da83b3017e109c39085df1cc60a9c117802f004e0bdc71a85e10b4617cc0358029084a2e7c015818909fe0f6c1208b2b1416193461c443987460f8e1e98888839f00bc05c81cf112a0eb40368797117e06dc243846c87470b040178009075a2dec3bd82f705de221c39a87ed06660c941f188810c72340c2bc870110f207a41d143e3910e02fc03685a70b0e168c7c283c18a7a3ee2160c2c10a96100a160c5fb005e0b043a7861507c60f041e9889509221e021f1c5fb05821d3c30a802f07c61dea160c547005e0024368844708721dec43e857907763fac0f48735058204443384447805e111c3bd83d30f11111e01783ad0172111c33883d3112a073c24881b708c2215a236cf5f08c314f47b14447981e0f4c5e84403880622e221dc31d1c4a3f4221cc06907651096036806911963a0a1f1c48d0ce100be004802f07c6373c44443e385fe0f8c45f83e30a9622e2202ccdb0f59100e260889c87f315f44ce43f1863215f448f43e387c60fc43708c0e87e30bfc260889d0a96228a1f6c58701550fae0368069045e080c6e443d388362de210fc0bf00d6161c2d183d28057087c034802b00360ed41d985030a520dea1f2c8bf0982228a03bc63d00ed0f8e0e28c0e87a73cdc7d684551f5d01de2bd8076878301a424283b5083622521d6c853098221320ccc05d0331078e0f183d6875312fc5a543a3825237c21cfcd792012177c1c043998af218e4380410382062a641b38a88872b188c2824393810e023476c43918116021c0468eee871315ec12b409d864e2d12022c04501390e16312850c86f310fc1bc409f838a027a1bcc43d00710dd6239897c86bf024c7f943578112185a1aacfd31fae01421a3c34706aa2554239894a86ab11d42468b0c868f252457d8481160d0d1666a8545199906ae51d85451461069e0d581a68417022c0438eec83fb15f410581fd146d0d0e30e87428673100c819803522d105960b2833c86630c7435b82d486570d345aa431b9b0e0cf2182c6270a0a14342628304833b189c37a8761067a0b845c7412f8bfe0c7415687a3057a1b3c36886d321c21bd46b48309067a0cec139819d01e60534068812f0d1a152c85643058362083a181c14d1cbd082e10583c085e3279437a420b8d76082c1dd42e383fa360203cc38700f10b860d8862085bf0c941908a3e85bb294c53042db8eba1b3a16cc54b16d10b5618e830885a733042438c8685a30a142de42cb844a0b8a073c4df13d2039a15ac3e307c90a761908d5c852b0c9c80e4133836e04ca148c0cd1a250806019820084f70eac28042758c3232aa131ce7b1d3909762028df4847b15d43414239810e37b210bc3171bed080600f8e0683bf052470b4185830a11c20eec57d1929031e0a685c08133031c38b8098826737e43b3813283b30c740df41d78ad60b320e3c3190e0d06fe15688ee8283180c190883b169218da09ec13d05e205020dec1091b2506be2f98b7c835b2a5454540e781ce109428241ab8b0e163466741a799aa160466941a18b460ba20c2c18508fa371a0c2c185090212345fd418592ea11cc4bb417f9cb2171204bc09707463b22072c0e5039d05e609482d082ef27dc26089f482cb1b6c166415f855a1d1209dc50f0b8e279c1fa413389224082098c95d204104b60cf81ba8217054c33341078c72042a04bc09707463c941288f32820729ec080ca7506da29da07fcb51036e2cd207ec31d064e2e8a02ac19700aa0652074c6ab1c09038e07e843881c3157c42e830681b318f405840d595822b52069c40516550016002854f0a9a152466440c98d760e02061c57b0402236a058c6190e1102b65db8d390d7628dc6b840ab99ca405402840a18c7e15ec14e85c4813f0c640ca4045808a027c246849118b5027e0228c97008a121c630409d813a26ac4cc846f134502764c884850c9d02560ba8305078e0ee469a407b862a0acc08d86fa80ef17d45d4407581a240ea038c2cf08a64072033ce51222608e4064817a803303cc00c4061846a3942016cced067500461898350800b111c2a385451835000e0838eaf000a000c033809f1d6609c475881dd01420902002c00300ce039475982751d6a09c475882730ab63aba001c0031d720274753806701a60fb41fc83f71d7a0364761802d1d81000e071809d1d4e001406a80050156198c328865b20ce43bc03880951d5e000c03b8eb300ce036403082db05be3ae40088ead00ea3ac40ee82410cb211e403d407580ce030c38c81030ab2169c2d6871f1d85004603380d9013a3a9c05c80b70022343c68681311d6e0d5475f406180ce01c40e3832c800b01c404a8eaf0006027475380670186034c72d806120ee00140208b3d1d5a0b1c1c54003813a3a9c03380c301a6396c6878d0d011602bc001800f1d6201d40ee865b0482196483d8577025a02841a1906c812b) (ReplayFast.packedGroup 6 0xb3c19e844509f603b233dc54b180919c64f68bd700c22d02099cadb16322c9c4a78133158d0dee1bd8b7e8cdb17e431a466789822bd2331c6cf0da64002326cbdd198e28cc5c68647846a0b22319c5631601168631e85bc8b333f4c3aa852d06aa0fec5a78da1034601d22b3c5ff0552278a2b2d0111c1a05145a744e189c22eea2b1c4c115e1124e2498489132512660888b8087e70fcc4ec448194d212fc53243e38a9e2d4a1d3c54f0a9627ea1c0c319035d078e1d3897a83b7152c21c41318a96153c53e41198a9604640ed838105ca04640ed85668233152c0f181db07c636fc24c847703d204642b18c8918be12040988b688ac7044424688388233076c2b183e3093215d40f181db004a15942cc84730912302c4d08119015916662b2849903b6153c2d083e30aea076c0128599015a13044c381198102071408c459987c611dc0f481db02622d4a24cc59903b612640f18c891902163462f84811b060b9c5df832116d1166624c81e303b636fc2cc45a18982315a2ccc0bf163512660ed84990ac70bb44cb451b88e62b2224cc1db09820bb44c342d98c823f7a0f1c54b03b6078c16c838185ca2a7216cc1db0b32130425c85631875078e2a5859905da076c0f184990c5d078e0ed83e305da17ec0f1820303d20e0430a88390e9e04443688a4d05b10e064de85a1127a0fcc4af41e38b320f8c0f182ed03b618bc1c08499891a30a425d856318d10e062fd86150e9e1d3439b8fd5070232246408cd90c660ee424c860e870318543a782330222130425c90290b9e11241b283bb070218942f4851b07ab0f5461d462f932e13044c3460f8d4a31a22d0c2e712dd16662a5856583b610e62d084bd18890d764d48c730922265a0f1c60f0be6009430c85190aea11dc11e862f1cc634e42b2843906ba078a2b2c20703f600e21eac6a513d20f52171c57d05c5076e1f1857903b61eac2b244078c7a101c43d44e9862e1b8a203c4070a09076e2b283e30af20094056803503b61a1c32341db8c9a00941f185790aca02b42cc866308ee076c274822b076913a620b8fe509d20602120c2411415198e1f18565004a15e4327c0ad006a191a326c3e30aca15e401280ad006a18bc323c201184118be2f986190a3237aa2cccc3504560eca09ac5991655046608c81348acb0f8c308805a839f0a8c0e7452f8c7a0a6c1c7857b0632186430d85c5216a2ffa1f9d0210eaa14b43a786e5064204c4711883a87c7159430e86210a8e373c1f185fb09c60f342b2861d1b9e0e2417380250a5e0fcc63c857304ae157e00d82a5854a111a1f9c58d07e6360a297c61d0aca18f429780b120421d3c39b84c11412312c2c685150abe08d45ae452f8a1e130454480bf16b9138e2978e6b18b90f8e20d863d004a141427183e28c43151c160c54f1802153c160461d8c3a151c6cc461d8a8e309230bc9a7090a264a1bdc4bd16cd017602e837a80ab015483f8d3e8bfb009406045ef8c7a303419e45ed8dfa0cf22f0d0210eaa14b419e84f30e6117066888aa0805b14b401643cd879a31fa1c4c29b071116ee63184c118650f8e1f186e08b5f12fc5d945ad8d8e0a4a2b2c5470ac9168663984bf1851167e2608ffc8b13187431a4571953a159e2608a8c8acb152c17689af18f617ec2b282e51555159605f8b888ac7137c52e455b875a1432297c48108e6264a294c6270a19147e52687111075143e260898289c313045d643cd898231421e5c4e107861bb41e583cd1879140e6128d988a0316ac19d44f5896e0de2273c63d0a11133e2608a74896f151c19943a387462e72257c4df0ba112962608972817f123405f422384462b92250c2350ec9123e09484cf1049004632081cb00210de61bc8c0688fb1d8438540fd86562b3c19580fd16690d367de8f810a863ed2195c32b063a0d345744479846a362a238c68503b10a6614c80c088db041437643a987522d421afca79097e29d2004c00906bd07f600481fc85c70024171417f801205fa230c00919e9032600480c881c700240714447801219ea21cc0091c35109e00488a8884b0024727440580121baa201c00915dd0fae0048e30815b002405642178012085a1f2c009146d0f8e00486b487a7002435443cf80123fca1e0c0091fe9030600480c0875b00247ed4039801200e20f0c1e119d10e8e2608b9a816317d418b80b086fb02e4602437989822fda199cc01058313045f8421f85de2b8a083c57b020d02e62608bf4805f301c54d8c14805300241bc83cf0071009e2bb862e803718f4668400980120bec01440098052006c017802700120bcc090400980520c4c00482970172006c6b08029039622220c4c7291d8d002601780090312222401480b9004e006c09083eb20fe1a4a0e7c63f06f90626179802880132dec01480090ce20be417382f30ef61fb43e3848d0bfe04448158814817f0444815406d8aee0fd2035c17505a901a61548605064a01443b0876318d61b442b58115059d00ae102847680530024014802b07c6221a015c189005218e4804860d0666182c0178009075a01b4035888907a61dec3f68879064a04a4794853d1e7100a60c48029005e0eb405f85a300561e34488890905de1fec19983250686073c697402b83120bbc015818905ee0ccc05f85a3075a151449487dd100e1804154832502ca))) (q (q (ReplayFast.packedGroup 6 0x2e645f4819116651aa63548327064a2cda354cabd06422b4234fc933098224d234bc19f0cd112864db8961136226fc250893e8c8f007c39743b79906191c5b5436786ce163444641f98a8a10e20fac53b0a723df2003c1f5000e07e2161c349185a0e9c25e8325076d035606a82c28b03007c62341d78c0a18d40eb876281ab03541938ac116750d9e644858119090d161a2836718f91a3e5c58cc917b6375c666468d9cf2321a1a4c3491bc20c841928abe86cf0d9c1b58c4e868b0da41b58c2a841b08341a246898a8a26ea106c54b04190b4e16989ba8d071ce4645467d86da321a33dcc6d190d19c64c484c113310996132826f0aee2faa008c3350021193e2b985c4894b12944ba43bf877e3a0429c8e86877f14ec1df464d87fe1422323c235143513a62748491091a2ee2309caed1a61183e20d86be8bfb0c9c3a145bf8982281a291c4bf16ad146e68a8a98864713044e4412b864604ac16744fb974a2ee42608baa89f3105c4a444e992ce12144b544af891a2d9203bc61b00ed00b601684c1097a310a226c1151c19085e2608984841308242be82170811105e260894688072634260897e87ab13044a142178bd6047c10b4393977e13045d7436f8bea13a2100cbb509822e9a03dc20900f607f201ac03504010d36044839280e3180c038434781ea280a162c6091c9106a60d4872482fb03440be42b3804a100a158c0dd01810a0e20080c084670a3441d4163864e06fa08dc1cb0d2603ec69f40c9934e2f4c0ec8b7e803f152c00f402d984e31c200fc11b005a046400f8b05023200b400f86668177199c582401f8192007c05d802d0102403c33e86a515ad007e08c802d0466007c1588dbb017603242b882a902c632045df8c5f18f6144c141834719110a0e0e28dbb1a8633fc0848a190cde1c5404f4163805a04646dd801f046615c428d82a90c2a350c41b874f088613043a285231899007e06480bb023200b41198dbb004a15c4154801f02121df415e86cf1faa1b4c28d8282803f0714337871502c618b431380ad0a1a007c3a442b185f20322141cc5f191201c41938b6884670bd4064420d8a8e332a064c0c9005a39e4064802d0c22167a098c3fb1b2d032601680c90871046e01684388193032408c8025017604c432083ad200d032601280bb041a047c19f8625040a0c5c162811b01920dbc1b2810905e600b408c828304660d34158848d190230a45df8c89064a34d425d83b90c1d0ac6016862e846700b408c8dbb0c2a1d3c3a682331faa0ac45828c81177e3224192858d0e810ac625c8449098210a41ea4283823200b46dd82830c2a1d3c3a682330da6105c5828997177e317c0ec8b68841b17ac15882b307ca083220bc449098210ac61743758a8e26ba1a6cb05091a254a1a3c325068e114c2268688868f1d5c227882485070dd462f848d134107761a3848509222522061c2a9159502864d9894f064a25b2016c02d03ba028406183190af602ec14d838903fe028c2df833f0bfa15fc2fd86150e9e1d54372852d095e184c2a38b8d133a2f720eec0bb082e106c061802d0af60bd4051840b067e133c17981190506169419786470699030e01683190176046430881dd083e030a0eec29b0af6080c36081dd09f60a0c05083af045d030e01680bb07120a6c18c857b0232184406180a10b7e15fc27d81e90bfa12bc27c8547155d17f680784ce89f304642a385ef09f21d542fd86148bdf29346728ac689f7395c1418266818702ec20b85fc81470c6405180c2895f19346c144079a4e34aa1bdcb6709822d7219fc02506f500b6016857901760cfc20d840700350dee1028216868f25342468afe867f00b42bc80bb004a193a016c0bb005a0cfc2f78dcf0c2d0cfe01680bb0c3a0cfc08c854709f50cfe20d867a805b02ec341837b083618f433d802d0a0a1b840d884c5023218443268e130ec21da4372852d067e151c3998670867f0d1c19e84ae805b0dec05d841b0cf618f4326802d2042360c398874f0eaa15fc26286e50a5a16fc285828503620cfc2a38670805b04648108d830eaa15fc0168adc8cf718f4803437b8d0617ec267837b0c9a19ec8108d830e9e1d3437286d30a8e19c429d858d11622e1a33dc1190a8e04ca1bdc683099e0bcc1bd44cf8a8e133a1bdc68d0cf60c9c1bd468d82320e9a1bdc54706f51a0e05d8dcf0c3919f66ad83b28cf704642fd90211b061d341d384b70da6324a326c1190c8f151c15a46178a8e31fc24689b28c2704642a38b268bdf151c63f8485197913ee3268b26899f108c30b44838af217cc24144b7952e2a1a1f1caf909822c221d3c73b15d504c6308830081db106c2f740bb817602e62a7867b0a9602e205dc54f0176009425b8579040a085c62485eb023d02ee30880ed0a9e1a0c27a84fb040602ec14282970a96305c5d08c1d0b1a353205dc3190afa09bc05180ba81db153c09880ed03c7133c53b40ed8c26184432384fb07c619ec24681e305f2152c1d38c1701da2e82323c6110cf904c62a78119096e1a340d68131138a290c52b82350a2a191c2bc82ad14c61bc42bf80e1064e29fa346c54f0d0619ec27d85ff1a86110c2a586bd0a2a305a341c6110a9e19f602d84b687c7152c1f144fb8232152c57340ed846a0aa47e8831d0cfe1b9c372828b200615ac37a810f1c82) (ReplayFast.packedGroup 6 0xe9c015802d051a10e42bc82850c7216f42bf8007096e07a40558c2c8057070c27d831d005500b600384b7038613ec0de83a7016e19cc19d81e90dea11dc372802d032200aa0edc607064a161c6a841bd823206f20e1c23503b6070a11ac1c31842186c241861c83f308d4070c583060e038429585c70ed21c2a0e1c2fb188d02de0e181f9016d07f60038a9883f3311c2a381250a05070e0e180b683cf1d840d881808387308418881c28057079c0158b5a838710e418b80350386153442581fd03f10c5e34381f983f2140a18ac5130eca172c0704311816e071c30d8c2086170a346324131826208f213cc5f304f10186302806081830ffc06043058e7e3122181c12911de20942b584c50dee17b217bc605059a377480e42f5846a132c08742eb8b620f7c2ae406180c20c9c2e1409583d200ea00ec01d012903ee0cd819701f6166a0f3c4bd0a4504ee2e681e702750b9639f867880270cbc00942c383e21a020efc1f105561bfa0aacb9f02aa0b0c0ef81531ccd0b0e0aa83031cc10a6e20085a284f318642ba82d884d70dac540423f93fe07c453f420d89ca1122104cc5906da322a0dec2ef188d024e25b81f1016d023e049808f04d5009e30c802683031b4437281bc80530604014420581f236120dec10f037a357205bc0b70b7e28520bdc8f102f60eb423640c38556030a0ffc57319dd01c67ea86d300e1079e1188de283bb193c210841901810676190819c8367001c72b40eb80c60d1a014c9ef0051031e07580c683530c8c4e3417b91e20f2c060407b87f601ea09ac313172504ce326850c826314642ba83d7026a282a02ac1cb06260152092c687003d047e13c85a881e718f45c940e38c822e4a064c41b060902de25f87a8816308f400f40a38e3a117a04ac0b7010500be1a2802e80ef19f462a407598fa121c65d40398072038c07c8466807711dc00f400785ca001a015c4c116c9001e003802b040a31242f58579023e0cfa015c2f30076001c01582f7012a0f8201dc02b05e60cbc003803b0af6032201dc0a3000e00ac31e82f305ea0bdc01d8b99137e33345998a3d016237f43558cd318b21b9c374856b09ba06fc3568561194e0ee43528cb880770bdc051807515ee0bdc01d4075800e00ac17b80a300ee01d427680f3055a04940d886bd09ce131426f882502521ac2092c2ad0c0a0cf4198820f15661bdc24d83fb0ad606fc1678125035103ce17b80a316c613045b540c98bea0c5c06c863d06de2e4c00981e7216a08b42e2407780ea028c01584ed000e0bd417b85f512c224fc3cc89550f2a0ab4302831701b226dc2508061046a16442c786e70dca19fc2b586f505160b3c34b833c80eb00ac00382f705e6028c03a8077179d01d6015800700ea0bcc17b80a317b627cc5708b47055a2fa45f08513046a163407040a38056001c04ac01f00eb18642b9836e80570bdc2c082f30586001c015840b0462092417b82f30b4e0bd404a80a319862e0c58e88fd17aa26ac48086051fa20ab433f86e70a561b942b587690dea22c4167901d00a20cf4140812707f601d2051c095000e00ac205823105e60bd405180c9170a26b458f85ff02620b22064c2f305ea001c015840b0462025405182490b4e17e406480f31d0a0774098cfd1055a1b9c372856b0dea0b3c07bc14d067903ce17a84af12b503263988d8320420fec3a787550dca14b419e833b01a209dc14986c301920b2418587f706ad0326562882b105a1662051c54717a5025617b8c470056001c205823f04620c5417982f5012a124424280a3133613bc0ee40a385ea0bcc274409585360c4404a85e11a7a1ae416481b712c502562d78731098a2f1c0518181005100ae17982c305ee311c17a84cf05e60bd42a3802a80f703cc0d4402b8bf618543aa852d0e9a1b4c0998e39067a0cec068802b019228ac4d388f311ea32f4620828703661cc46c184bb026100ae2778d90800f0bdc1798007040a00ac00f807b199e2f945978cd5172a069c02887610ed21b942968061062e0fe451d407b85e600ac00382f702f601ec175801f07c2025407b828d16b21d0a0bdc2f305ee00ac003820502f60824175417b85e6001c10282f70056082400f83e1012a1d0c3b4852d06760a342a689fc81ef346c50d4095803e2f8457086b50b0618142e1403b89822c1a015c02b000f0bcc17b8375003e069c1f08007199e33245f28b2f19aa2e5428a8d350c021d043b287610dca057c16a8429093a025465a400785ee08341798375003e0bdc0d3832f07c2167417a839303fe3dc412482b70b3e151400f83e1034e1a3c6628601171626c459280070ec2145469a8ab30d4e1b940af81b3061200ec24e80f702f5167e17b82f30d810e4e00f83e10d7e0baa1bac2f305ee167c0ff83750d060f842bb83150cf61d0c3b087690dca14b43608393133a2c1c2608af68d8315145ed43938a8a2e2a1bac5fb0b3e152c2bb831503fe0bdc17a82f30726151c1ba868d0dde1d54296874f0dca2e244ce8b228b3f0bdc179859f0d060f8433d86bf8e861da42968545171628c41198bda8b3f0bdc2a3854b0b3e31ea35ec2f70e5d1aee4c584c113351ade63e84c1189d1ad600f8be115c227cc0308b4685d7007c51e8b9919aa2fa45998dfd05d51ac661884c118c11abe2a783448d57007c51e801f19a6)) (q (ReplayFast.packedGroup 6 0x24c12782511be5024e6e0824d1b890236311862b06a2192a045c121018e151403a40898b9e045a043c6050bc902160f38ab2801f003c08c8087108e023400785470116003c042880f1fa21b9c04a8912810f024c05380890116021400785f91bce15fc0be8761171e1d3c37a8087204220ec6fc82850b5613dc40487f90ae61682053c0890116021400785f91bce05f436e853b1161024e043800f012615d42b988330aa22102049c02b02fa1d8404287e704761314028857f001e024c41985510aaa210400d88168127021c00785190b0a282c058831d03ca05f43a7800f1fa6021c014881d1fca123401585070725021e00f800e810b021c00785471226029c0498087010a001c0858761001e151c472801f0ae6153c19986f103fe15fc18f88f4812702bc00780870a8e242a043c0af0126001c3ef800f023200ec40481e90406021c3dd4093810a029c00781cf024a04cc08c80b11fca36e41c583d6810f021c0458092815f152c0074085815e04d400380850f861f143f18571027a14ac3b485fc810b003c2a38135001e0224045854b121602144204135814e04d400785470582029c1738187014e003c2a381350ffa007c0ff88f505f23f8c3c741358c7e17cc2bc8134830f1d3c0bec0070dca05f440e84b10f9d05f637284c10f9612c440c410b8dca042c0c384b102f9061e372881d0962042a0bec4b9104d04f6044808b061d04ce01d800e82171f3c25c87d6815f0b9c0534085810a00ea053c84f09822152049c1b919c9023600387e2810b07a4186400f87c2003c0154035851a076a007c409014e003c0578089011a022c276863b036a09d418c8237038e247c0428261006a3d640c581871e2a3d840998fa70a1a0e1c0a9809303763a2c35183af0a62042c7d0403584ea18ec1218275046e0c6448f8261038e0224045803502fa12a426f813d1e3e3d5c04580890b3a3d6c7ae845506ce1304447417d8c7609d40be8187048d05f631d8508810b09d411b81c707e2021c045808504720e44105817d095612a443a82591de6283c764845910b2234441088df11b223541908583062905f61c881058c76090a042c275046e18ec04281050a0a0eb41f24105810e02340c4834d063209d411b891f04be096c77b8249020a3bec77f8087011a05f432c8ee482fb13b40468087032e05f476e41058be20414196860d04c9065e0468087039200242a18f0483130c6413a8089010e06240cb8ed70392196476982530012150c76d425384ea18ec123c505216a30f421e83da8487453c692418984ea0a7c25584a910ea09645078275046e21d40e3825d0cb2021c121824704a606247684253810e114c22c8f00848f223c26088aa84873b9c78385431e0508de043808b046e090c1fc8d1e848708dc5368187048e08dc81f808d011635b46fd82430672380a0dac409000e06d2099c63b030e2d0c0998644836b11ec17f81b50e46102a0dac4a7036a04441ef84c1103106d6043808b0eee1dac3b984b10dd206d412a82530f1e012c3c9440b90aa1e0c455881d09621b9c2b581d905de1fc2204c2fb07c10fe64a8903287cb0fc40e383e510ee22d42a988ba87cb130443988990aa6227a1f0c8c1098222921efc6cb09610f5e04680870cea3b920b0c1610b450f562a2854906f90f2e0038570878306543a485288773048400382d302221a342a58e8e876318e42bd8bcc874f0aa42f39010804f0c640134399871200aa180c00706010b96172803a87270e4c4ab4095a00602546724393898225621bac4ed005500562c18d7d055218143b086d10e6e1d14808855d06b203c4221801486df2784161435d8bfe35ca1abc1a51c3901d621180748257182409543479bf21b6c0ec40e7886e18ec073413b864204ea1a2c223067f0bbc08c837883bb1304572418d837e08a20bfc93f139e044450d41738e4600aa079c721005502f6015804b809605fc177805a8097012c31e850d0be615e405e80f30626186c1b781dd006a18f4025841b0832016c69b87230db20f1c09e818d0e0207a4115817302aa089c2de857f068a130419f4345928a259c4cd80ab12910cfe4b2898b128602ac4a343318982263a18ece1f081102f605e804b09cd02f605e817f80961b8205ec31d0af218f40bf80bd09d50c76391805a82ff308c8a283c0809715e431e804b09fe00940bf404b8c7a141420d805b0af20cc40ee863d08320c7402585a50b790cc62bc81dd0c7a33846d1817f11fd0c7631e85df20110a963008d5083bb0a9431e8d0b03b90a9668585790abe0a9428c831c854b342c15285848647001c527431d8af21c0a18bc04d01f50c46345819701ba142a183c3d512890b4e4bc8aac84831754526423583b220a40c841c3864a35420b0c4010761024e01f809281f30e3c1de40d381a6090200cc1a5003102de07c804f02c202da0dec2a90cc64042090c1211d2a26c2090c5470d11031e1ae82d2816f001c09040938d6619842598596805b07a423b402b837a0e9c00384b7016e070c27d802b0a0633a436786d30492024c1548c2d015614ec800402b804a001c25b81c309f606f41d382a9016e00ac016828d051610e42bc8d39046a311c00f803b047a07a4616805b07ca20dc6f88d8f018e194a11ac0b7038613ec0de83a7005600b41468439073202dc0e184fb037a) (ReplayFast.packedGroup 6 0x167413640ff879e142401540e79aae14f46a440e58766039c00783a507423412067c39b1c6d02ce07280b3001e17cc2f880cf0d5e38aa072c0b3001e0e5c1c68e2f019f0704059c025027202cc11680cf023a03fc67180e5141e04d2072c22d01fe02cc6718139019e047472580e5026b33740a68d0481ff04e405980cf023a03fc09a80e51aca053c6db41358c5635040ca8147141e359207fc1390166033c08e862b0296054407f8195141e34ea07fc1390166033c0ab814b023a35fc072c62b0bea283c10240cf8be219c42f981190c960a8c09040b382720d3c07285f102720884276834f06020b1c1168227070e04d40af80ff016633ac29e8cf88167033c13d865b0cca41ac26180b282bf379429e8e36826b105420d8299026902ce0af83e901660fbc23085a303a637ba0afc413081e169c26082628273020409c802b082a0ed209cc02b080a073417c8299054d04d62f985f1000a188c235855a823b009408e85f30be20014213802a823b08b407e40ff9b7a14f46e540fd804a03bc202802a81df003c2f980ef06e6039a077c5f30be21aba073c00f19ee0e6c71540db8c060c9c80640b185c20cf2033c4570269003e0f280670162147400780db0c36047418c891e81630cfc0338ae913fe0474033800714fe2e8c06d80b1066602f417f837d0e461294146822901fa11c45aa40b181b633a436782ff0da61c8c25280fd031a2d52033c0b100ce001c0d740b180ce02c40038a568163019c073800f016202f41be85fd0ec21da400386e50a5a271409c820306322672058c327055a019c073860101b60ccc1ea80b10452001c17f89c5094a041c094857f059e37743a040b182e6036a033c0e701b60d1407f80b1017a18e419982ff094a019c0c1822880cf144419382a90c0206fc24781290dba195c41286d10dca057c3b484d719ca19dc219874103da09f42c6806681630d1407f832705520b1c073860106fa161c2fe80870ec21d8c36886e50e6e15ac672810f0cee281416682cf009203bc0ea8215034a00ac0bb849506ae019c34c8515147202c41ac815e82ef073c4fc40ff81ce05dc1a280ff06fa161c16383a9039f0c6400780db0be218ec013891f0b3a0bec07e8e2881ff036c2f882ff05f6041c2528b350afe31ac29780fe83870c640c040858b0e180404240e781ce0d120dac28d112506be19f8a4281cf06d40d783330a22001c16382490c02036c17f84a505f6298c67482a90daa1b3c25684d10586110407341b5835e0ccc00380db064a0bfc25281b500a21d843b186d10ad633a40158723031a295a0dac00701b606bc199854506fa18e41928601001e15fc29d85bd050a0cec37a86f70da215ac67488b114ad06be30080bd06fa161c0d7828d038506be05e837d035e195c3b485fd03ca2cd20d7c0db027207940d784a5036a05cc11441b585520b1c07e88ee835f0bfc06d413981b6001c17d8a62801f003c2be862d01b6187c38383330a8a0df2007c13903ca003c06d800714c6295c4e28a7f035e15cc17781ad14861c8c17f8229046a12920d7c1e5001e001c531832106fa0a3419d86f31faa375a09cc00706be003e0f283a30c5a187c00783330c4a06bc0da84c113ee04e4316861f001e0ccc06d8d5306fa0a340ed8344836b04e431686250c3e003c19981af01b6354c1be857517e627d41468d090689003e00781b513fe07945d1833f15d2073c1be80fd1a95073e00781b513fe0cfc5748ce90daa134415b823f0ae62fe460c8465181106d60f281b5173606d40e7837d0ae62fcc2c681b501b6003c4fa81f10156087a0e7c1b5001e073c4fa4085864202146eb41cf83e20c2c0da821f01b506d600781e501b60bbc26082ff094a039e06d89f7005606d457281f10e4637c40948228801f003c015409b8252073a007c33f0c5a036c30f870706fa15dc0f280e715c62fe45f9886f17360aa42c185131afa0c9405581cf0ec21da40f981ed0da214b404d800e839f35f46ee8e0c81cf079c07381e30c5a036c30f870706fa130457281c5039e2d32073c1e3094a18b406d861f0e0e07740f280db01ce13040da40e78552036c10384c1097608a40738bfc840f18940ffc3250605079e2bb84c11805079617d80db86f2007c06d84f483c7130460440db867e016c06d837d03ca0a341bc8007044600ec0f4832b0ce6078a0f2c379000e036c111837d007607a410189c507da27fa06dc02b04f22e6c26080da839f1814193818108f90726103803a823f0b2421d811f116106e66728a4d157904c61828130836b0bbc06d40f381b606d4079419784622f2a079c2ef1781036e5e18197036a2f0406d8e630bbe03ca06dc00713d606e45de80db177e2b4c53382a916720d240fc41b981b62efc0038a67032e2b4c23b81e919ca1b3c7ea83490e8506d606d854b177d065e06d8bbf0a8a2eea06dc02b032e2f0402580da832f17c4297804b177627ac0038a6701b62f041778ad30e460bfc1548ce90c0e2ed44b386cf02521b4c1a482ce81b7151c5dd40578876339200ac05701b61a741dd400f801e00520c5c00f0b3106260078668830f003c6cb40eb801e03aa0bec00f146904f60078c74826b003c17e4133801e16d2085c00f0b15040600790a2818f003c1a940b1801e1032057c00f2075027604e8be6814f04041b4826a8127)))) (q (q (q (ReplayFast.packedGroup 6 0x4c002863b01160bbc309407585520c943294013805630fc009802313ae0c9415480050c76017c0c18303143d004e03a8023002600141c4863b0306020c002863b187e017c58a807f191d020e18c8083010a30fa041c0050c7630fc02f8ac316de01fe15481fe8027000c03f80050c76009c18c833701061c1c00990b50761020e0078c3f01060c940474083801e020c046808f8aa62c52046c0050c7630fc02f82a90aa60c0c64740838e46001203fc003000a18ec0138c3f00be32b4588807f0af632bc04d8723191901fe00180050c76009c18c8337123e04140094075800a00ac31d80750702178c7314075800a00ac31d805f004630fc4eb8a1300df013c6ca405f86622602029c0d1030d008e1778005987e01d402f872f0106007c03780230492014c5e48b11064a153c0078007155201fc0028ca901030a1401c407f80ea1cbc02f8083003e008c124805300de2f242778b10804701bc0118b7701020232011c08d00de023c011808100fd023e037872f00be04945e4408d80de1cbc00f807500a628a2011c08300de1cbc01181251621008e02f80830e5e153c0078321055601bc00f80750b4e1a1c47180228117013c674408382321cba040c1250e5d01fe0038aa880f70f241f3407580f62b5a02fc05f00de1cbc03a8ca9003e000c037805f06260364657807b8a961cba03ac05f186e01be2a3872e80bf191c13c802a80bb00ec172823d03f6034a02cc605064e0a5406d91130c6a01ec16740538a3204c2027c3250d9e1b447ea86f5016208ea023c36b001d011658880bd162900fe06880ae807b18f401540398ae6095a01bc6cf0da23f5437a85010c6900ce28f85ab119100762b585ab2049005e15a85711712030c01982b517b215c45c48b230bf2007c2ac861101720014142828b002e007432482411ad100ce591890717b202e4011c023000b0a9419d853b0009008e2fc8611050a005c138801d03ae059417b83fb004303440d180ae803b084429d81b303d2232200bc6110cee235c37381e90ad635ac0d940058dee15ac6b44003806e000c112826c800700dc1158037002e00740018005006e020409b844b0be617c401e83b8803b000c0028037016617cc31185f10c52171404083b8800700dc0018017844a37a429e8e3a8007001401b80b30c5617c431485f5003a005c137800301f601fc0108045126e024c21280090729008600280370c5617d403f859b00662844011804f0ba60f3c01c40038c5202cc315801704de007400280470be617c4001837704ae06aa00bc5f1008e00743388005016617cc3148017004200fc6a2852500ea095c0b0403f806e063c05b8058804300dc6aa818f016e36ac0a68d74802f00dc11280b30be6188c2f88629002e1714045850d031e039a00ec03f000b00dc0108629016618ac00e826f01ae023c002862301fd00861158036803b00dc1de8037003a05bc0028e64800702cc6a28d4f04a2000a00ec05f000b011c01b80b30be618ac2f886290bea037c0b8822b02d6020c00e804d0042014c137805d02fe024c12284470009017631480b30c5609bc2f985f11a8a353c6aa80030a4a09445184047806e01740d88171011a011c01b806f0be617d408c8547014a31fc4d98aaf164e04440ae84f11a8d011e062857f1b0600dc02e817101be17cc2f88025003e046432580cd008e063c6af84470771011e19b80b31c2a011c69940cd806e08ac6e840c5811a00dc02e8171014b17cc2e985d90a8e118c271408d806e01740b8857f016617cc31185f10c5213140468341005613fc2e282b30009023601b805d02e217cc30b80b30c5618a401b805d0456037c00482670be638546e88dff0496151c519405d80ba153c007405f806e18ac2fa831680bb00dc02e816902de19ba02ed04b016604640464059806e02cc2e985db20960b2c046403f810200de07e8036807b17c4022841b030900de01b803d076a003a01ec5f3070e00f47668037007a34041ce8d04807b00dc1d580ce806f03bc1d980371c7614e414d8e54806f0094059813500b200dc01e805d019636941e9811d1c3100f602f803d01de03742f983d9006e016409a80e5070e00942f880cd007e01046ed80e90cc212cc05280c11c7e0ca41a58daf0b72059c20a808a814b03740c78daf0696030471f403f819a03741c380250bea372c074803f1a8a38d40c781431b3a0a4433084b301820d2c6e9403d806e016409a805f01de0394062805d014a372c68b803d01d102960628037070e01046ed865d219e03a40528d2881d30e1c2f985f101d2098c10c847505da048202ec05f01ca03bc1c380b31c16371402080e908aa35bc16b821880b3009402e80dd00b238cc29c82831c99017609a805f01de0e1c06280b300ba37347078d2d0d362474052405d8be618ac1ad805c826b17cc315813519fa0d6c02c805d86c601740cc83eb033504d609a8025056200dc0778cf900be339c0598cf101ca0e1c31585f10c5209bc66b8251014a19ac8578e05089608641768936812702cc0498d211a2e092c68e40e580be039209accf91a0a175c2e985f10c5217641fe840107fe33f41748d0708c60f0c00f84511921047605980cd018a382c0c78451026e353a062c0b3019a031469040e5816608ba02fc5d70c52039402f8363043a09b420081a1043a) (ReplayFast.packedGroup 6 0xac04184b900d5006604780d3017a035c066802b06da011c00c80cf0222337c36a84dd00720a1428f803a807300e4691805d0afe11e401d408f86ca07a461a80d706da023a00cc3650096183c00c408d811a14ac3b48dd680db15f42f4806d05c61b62045c0051af6005a03bc00701bd01ce154860502c9009e08880268067130402c40158b061c2c8228db4802300541738010804b015426080448033011c06b4015803201dc0458297002a009415182fb0066008c08d80ac80330bec0038077052e0a8c039857500ba031428a80e300320bd4073c03701cb130401d40e380b2034e26083708167001c06e407785f60a5c151800701ae01cc06982d30a8a01dc013408981122092039c2e705f204240e58313032a02cc3498db105f6033c1de8154806b007c06b4019803200d2007c073001d0306245800e812311fc007407f86fe003a002c3c7000901b621f800480d7186c00240618122030201ac05d0ae201b401a806100fe01aa045c02b09720c4c04540df80be0376260809480ff036c173807e81b706d419085cb03f1022e04580048173023426080b881b307840c8408f83e20dc202ec05d0982023a009c0130cf5035e00986b681a7004c0d540cf802619c2066c013041101de0098076805f004c01740c980260eda062c013034d030e0098e00817f004c45340b980262f0205bc013185502560098a8e811f004c629408d80262ec203fc01314e101b60098a5e80d7004c528405f80262a7a02ec013190501660098a1a80ab004c62c40458026322a01dc01316c500de0098b6a806b004c55b40338026321a00fc549001d00660098ab7006a15c200bc3db0009004e00b81250025005e00c854700de151c1e6805f0bf2005c05f854706f5006600981250232006402f82f9003e00cc2a388370ac5007e00983190056071417c801f0ab200640a1805f0a8e00dc022874f0e9a1d5436886e50da614b415a8b810302044c15c8ac7011e2d0201bc2f9003200ce23984c1088a004c124805f0a8e0dec578812f175900a60688277011900660098125002f18842a38013024a00ac1c48058802700ac009801f04f2004c00f803b03d2046400c801700be01b401484c5098206e435482da8033152c00f801304f2004c08c803b03d2017c0258b3119ca1b3c8708b97002e2f9c41b82d508e605d46528e2700b9005e00b80130096152c64440178026005c0798279003d005e00f80130bf2012c02f8017007607a408c8b0500662afa00bc05f0096025419286e70ec601442bf8a0b04623f4401d81e9006e2da2009c547002e31fc02a8bbb0232004c580801f0056006402cc54b18f50066064806a802f046402f854700aa01fc00b8059091a0e4c4a7801912d9005e01581190026373c03f81190a8e0154003854b002d01fe08c8547002600ac02f807f1b9e152c6654055823200ac008802b0232004c2a382a100aa05ec203405f800e017c2a5857080db049402e4029839200a40fd803a80bf151c015804b00bd00de2fc803719c900661928019000a01b437387630d2a0c22036c019000a0ab42ff856b116214dc29d856f093e021a00cc2ad064a17fc24a806d09a615ac81088b1059e14dc29d856f1566021c227814d003101b600f83250dce1bdc3b183091ca20cf4816866d02ea08c40d884c50afe0f6c01585e900da0fd4312862d062102ce1738297002102c634288ee814b160c19d8d510dea1be42e387370caa0baa04dc20d0dad009e0f8836e8007000c0134093800603e2045c00301c5020e001838e80d7000c06c40498c1205e2009c00f0aaa004c0078083000e13840a180490fb6292c5578a99064a122467d86b90e62360c3a7874d0eaa13140d183fb0dca3f542968da101a209dc0c482af09922a8c002870d00d6296a024c0030116050c00f82b5009212240158b0118fe285c5b381c501261bd40ce86a101b231ea049c6d10dca06042f78fd10c4e092c512850880930ad400f8559008a1d3c3a687550da21b94369852d0bde2e0402482b9011e2c9c1f98ac6811f0cf419d80d10bfe0d746b48a05033e09cc08f8b8d09de0d54398808d87f60622045c01f0c3209242bb8319056a022c022874f0e9a1d5436886e51faa1b4c29685ef067607a41428267046219dc5638831171a05b46b48731042a062a045c003091200ac1c78ea28107004c007849300b2017e003851a80b301143a686d30e9e1b4403f80590492020c02f8b010aca03ca041c0450eaa14b43a686d31faa253c3c580a112da08ec0b68d691b4209cc0c5405980fe01143aa852d0e9a3f5402c894f0f1602844c9893b12da08ec19d8d830d72068c145828707f612f40c44059808a1d54296874d0da61d3c368805f01e62c047068733028a4042009c00f00260be42a3805900ff2c9c4d9856718fd01662a3805900df143c4c940598a8e124c02c8547080d01662a380450e9e1d343698fd50dca125401584ed00de2c04154805916cd01be2a3805f808a1d3c3688498808b40841e8401385e6004c2a3800f0aae2aaa009c0030056007c30c857305b1001600282fb0026174201ac5830359004e0038a8500260bfc00240238a9a003a009c07f004600ac00985a7017a011402f8c66802700ac0118013187e01bc634803515f901be011861300bf001431d805f00de30fa03fc02b187e)) (q (ReplayFast.packedGroup 6 0x6c4040400b8002001c2c681ad064a0b1c2bf803d0ae616f4110800a802f00042c68007035a161c2bf8039007e005c010c573003600aa00bca9d00230b1c1838aa502520c9423a813f001b00cc79d40018a760004154859500220c9480080730dba15ac36886f719ca003419d401180021444154860100220b3436e8745016e10ac02a40118002005c28882a90b0e18042bf8011016e035c05c842b0e8a1b7402480e50072016200bc001055233a436a86cf09a21b4c23482c30a76400422080b6800314ec000400f8c62002e01981f48003008400b857f0002161c052858d018600e4047803d0ae616f4110822d0016164c2ca8535005a07bc0f5803b0062003c02ac0b9007f00d4015400f8552180402486dd077e2d843a2800f09ae10c4219817c807702942b9801b06ea027a016c2a905761b3c369804901ae02e2010c0170b0e163405e80770afe282c11880210d9e4384728803a804300b467240178b1a161c00b8039007e0aa436790030da60084800403f817a33940f48477136a36541b340218c0216542c9800100ca14fc10980211c1a0c9437b8763067a0cec11d828b03460aa4279803f20221b3c2568457092e061a01fc1450311008619282a90dba195c2b586d10e8a1da437b8ce5202203c411d833d067607bc0d1828b027a05f425a8431086a13cc26c4017864a0004154858d0b0e15fc00b90010ad6008437b8b89170e0cec01e857305a1005e19282a90b261654300853f002e1b9c37290030ad61bd4706833d022a00fa00bc6010b2a164c00080650a7e015401c80570726394400b824b16bd015e30085950b260004032853f00aa0c94154858d0b0e15fc04c823b002e2e245c38057007a15cc16880b0802f131419282a9222610ec0ba86f50e8a3844214801680af2e2406b8b7080ab0aa415d80751be2363c63286cf03460a2c87084ad01ea115c08581b7030e128c216911316cd00fe19282a90dce14ac37290030ade1da437a901101e208ec19e80670675008636e856b0da21b9437b8056800316342c3857f0002008405280e500b5008605e80770d0e0152005c0ad017a02ca000c2a90b0e165430083250042018c000800b015228146f8856b03ee1bdc29985ad067500862bf85870b1a02d405780c5064a0aa42c985950c0200848008e0d0a7e048c07584c5007e1bd43a2842908cd00fe19e803f067502d6154858d0b26161c2ca86010afe02d406340eb841e00fc5af40b5817a0c9401c80e512761ed405a40c7864a00e406380eb0d0e24f43dc80b481d700e41928907016a26ba063c039064a26d448b80b5804223ba057c0af193e288c3438c9a815f02f40728a20807f067c01f40218cae15ac3b486f70c6e0cf4010833a81330aa43b087630ed21b442b5852d057a2fbc706407b842a09dc0eb400d8a2202d40f681f301a203ac0f88325055218140578065001a28141d381d70dba161c2c685690e8a0a4c04c86c50d9a1944292801f07ba130c2798443092e10440e8807a815f034405a81a3055202bc063816d096613cc3b0876303761b442b5844c81d7068c154860507f6133402887610ec61b443a2856b202238340a280eb0d4604b205ac511064a0aa43028d8f04760bdc4128757041e07b40f881f30ec208540cf80d10da2404408a80eb0d8e02d2014c0751b1e37c40558c650346018c014409d9912151463f4081819a142201bc03705ba0202008c0110139000e38080028143004405040d58022035207cc011090103ce0e3800281df0fc400140e9873e000a073c183000503960838002806300c400140e380220d22070c2750005037e390800281bb004456e40d79a06000a069d0230005033e8048002819b18ec00140c98c1a000a062c60b0005030e0088bd6817f004456840b98022080205bc01101e502ce008885e815b004443340a780222992052c01117b1027e0088bd2812b00444b2408f802225b2046c01112d5022e0088970810b00445374083802229aa040c01114e501de0088bde80db0044520405f80222b6a02ec01115bd016e00889ec80b300444984055802227c2025c01115b10116008886a807700445a2403985fe000a01bc01105be295201ac723000500ce008832e805f107436f402585de000a00cc1fd017a001c54e4013814e040a001c0030023004401540058856180c2564003804a001c01780030066039c06f8319017202140094003800a017405c802f0032004c05b809500760dc419083190006190c01a831b043605d40848111013e033a01ac321036206043b08dd6800b001406b85450025001605c802f0026001402f8037016e016406182ab063215f40528285032e0382002c0130ab202e401784c1012a00ec05f8371011a12e414e81750afa01b40458361000900be05c8013051a01dc07383210556147c0fc81e903e2017423b80d68027004c00cc02b005e00640408058803300bc022800700be012c06b80b9003207c401b81df0a3e0174142857304ae00d2017c00701ba02e400c802f0daa1b3c2688fd521c2039402580d7098212e4035808300aa0dc40f881df0a4e01742b9813a805f039402580d7149a07c425c806b0106034a00cc0b9000e006402f808100b200e402d802e810302dc01584bb00d6020a01cc045006e092405e80d703e2235c28f802b0102032200cc0b30032) (ReplayFast.packedGroup 6 0x197c03c80410086026c15f401d8c0e0aa44c989b3011e1e2c050899f0002353402881d700f610ac3b087630ed2084c6cf86d10ad615b429685170a824044095833d08b6044c08680d109aa05f200dc2a90006006c4c989b3011e02844cf846f00e2269c37980ec803700c40098c7f08ea327200bc00f0036005c060802b012200d462e401b80220054154800f004a00e44d9808f014200040558d4d00a2075c0f482850ec21da410886d10a5a08bc808833d009a04240d8819302ea021c1c94017802a003c0088017003302dc0098c7e802f004400a800f002e006401f8c9c8033004400a80170026015200bc607055210ac094807f1402028a00ac025001e18cc0018025002a2c243008001003e009458480b700561b840d88ab3157d005601280390022005c0f8801506da2be405f86010002232455e40178006005c012802b09820e244e940178006009401c8011008e005426084b9001a274a00ac027082d004e0008068802300ac00180bd0022004c1b98039060e00d400a8025006e00cc7d940118056000c06b8039060e009400b802f08360e2400587ab11fe0cd42d98385076a00240d8822b077a00dc2db89c113a2270c1a389ca801f02f4001400d80d603ca001c03900061aec006802b09da003c0018007060e0064012801103d200a4497828d0a3e0e4a008c02500060044007800d003211dc00d869f1b4e13e200dc21713290066008802b1cc6178c077400f8006003a008c00d00061514037400f816e130404a400d8c5e000e0038025001a004401f801900560334007811116120aa436e86d1057607a439b8c63025232240a18023013a00bc23b800301d204fc642859d06ce15f434e8d671da2093c50e4019801e00340888011161200fc6318021016d0046006800f0222004400c8b05001e003408880b7013200040284019802200340078111016e006c015802d0362051400c809900a200747064019806a02dc57d8603157e0064385858301b61d840e189d4803300d457d80cd016e2c0c07089d5051a050428f84c503e20064285402d801e003408880b700220d0a00ccb0300322c0200dc02b002200340078111016e00d4017801b013205b200dc0b702861fcc0008343027e06c40a2815301020f3c7a74011801a003c08880e2801b0034008802500da00ec5234011801a0b1c01b400d801e004400681b1007e00ac06f85f7003600b401880450afe1622022c02d0292050c163813f000200cc79f4031816e11d405c402d954211d4553401b80220b1c0198143001a0044163803f027e06c479d8129005a2a9c1a18aa4801b00fc0158011058e003c0848143001a04fc0aa400d801a01f401780cd001e0424284850d00c20f02006c01b005600d40a18011058e04fc0948015058e003200dc02b006a008c5524015818202445494011802200945234011804a3462007c00f004a001c00d802b006a001c012800f006206b401b85c11492004454e8a930e161d8c2b5816314b100460158035000e00940078011006206b401b85c1000e009452484c1150612e403584c108ea10ac094811709aa135c54680a70f9203bc3858d0915121d8c1478289002a0f14162403b89822914548403180560384008c00f0796001c008800f0a8a020c4e68aaf051a00ac06f80c903b6292a016c007004a01b409480b88023001c0078017001e0094008801b9a32291a008c01b001e00440ed828d0351006e00785c0803315d428c829b1941005e05b84c1014d00460158025001e148401a8143000e00641918ab500220212007c025002e003c05b84c1017d005e0158025007600c400d8017001e011401684c113a501162608abc807700c400d800f098212e403580ef004a151457840318036003c01286668037005c0078025003500b6178823280372c140718abf021e1b3c7ea8742802f003c01283e2801f0aa400780b7002e011401f80b902521824215847514021a4436e871d02b2056c477804908ba117c0d180cb04fe0fdc08084c7097212f426d4017801e02dc00b86cf1b29005e302800f016e0aa4369871b002e00ac01a80b9000a04a4024842b0a82117a00bc00f016e11d402a400fa0221b3c36886d30dea003c00d800f002e11d401584c1006a30ca010c1d916d9006e706832501ed003e0078017a0221b3c369802b006a005c09481d91c1a2db200bd0110d9e3f54631816d18bd003e80886d709ca1b3c36982a9097200ac25e8035001e11242e4842b140a16ec80886d10dea1b3c3698fd51c1a06f411d8051064a049c1fd82810676014c19e400f888200ac06690110d9e1c6c36982a9009e033c2fb800f0252012429e845e801f00ac01a85ba8017106c27e83b4800300042c6802515e615fc0058021004a00042c380ba801700940008587001e002c00f8b228017002c00080250b0e003c191858d165215fc5058477046207a446b8aca801f02f401280010b1a003c00f8b20801f00942bf803d0ae6003a005c0010b0e0094005805d017a007c02f400b8002161c2bf802501ba01742b9801b017e12fc0254001800e002c000858d0b0e15fc0d680850ae6005c00d80f8802f002c0008587010a16340d68573007a0b1c2bf800f806216f4110800f16c1002e01f8001000e00e41838017064a161c0058aa5005604a4048807f01120b1426286f7067a))) (q (q (ReplayFast.packedGroup 3 0x7c4217800d1269007600180190a220aa401c801d011600ac00283890d9e33a402c401d803210ac288801b085600e413483991281006e0008d9f1b51006601e80e70072100a00bc003007a039c00780150c0e009400880170222008405c80131b2a1b3c36980d5007a039c05c82a9004a00e41678d8919320e243d589dd0ae62dcc06c8ca2802f000c01e80e7001e004400a82a9004a02dc0098c6301c623bc36e86d119d20e6450e400f802a000c01e800f004a00e4008801701ce006c00e802300420062011cc9d002602e2010c1110c0e0aa4215812914021a4436e871d02b60564477804908ba117c06583830266) (ReplayFast.packedGroup 2 0x1b3c0468ce907120162004c003007200444d6838904d22502000c00301a6177401e80e7083e003c00a802500720044000899b005604a420d838900161eac6098a1d0b6604fc1da80090456024c04b4001816e144400080130019005e0078511002a000c01c8011002e006400e80b713360004006c0ab0036)) (q (ReplayFast.packedGroup 1 0xc01e801101ce005c00080b90032004c631848719320e245138cf31865000600b800f0a22004400a82a9000600e40008475085611bc00480050036) (ReplayFast.packedGroup 0 0xe003c00f800f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27056 : (runProg 6 (evenMask 217) (s27056,get4 s27056 0) p27056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h52 h64 h78 h79 h84 h87 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4354,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),(R (R Z5258 u102 102) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2013 71),(R Z5666 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 (R u51 Z3029 51) 57),(R Z6480 u108 108),(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u84 Z187 84),Z4502,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1148 7),(R (R Z5363 u102 102) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,(R Z5783 u106 106),Z2252,Z2252⟩,⟨Z3415,(R Z6811 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),Z4667,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1443 92),(R Z5467 u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2490,Z6010,Z2490,Z2490⟩,⟨Z3644,(R (R Z7018 u99 99) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z632 78),(R Z4851 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u51 Z1779 51),(R Z5568 u93 93),(R u51 Z1779 51),(R u51 Z1779 51)⟩,⟨(R u51 Z2826 51),Z6224,(R u51 Z2826 51),(R u51 Z2826 51)⟩,⟨(R Z4010 u106 106),(R Z7601 u108 108),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4387 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5279,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2076,(R (R Z5709 u102 102) u106 106),Z2076,Z2076⟩,⟨(R u126 Z3199 126),Z6580,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4544 u102 102),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1225 84),(R (R Z5381 u106 106) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2304 46),Z5812,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3470,(R Z6874 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z490 u106 106),(R Z4720 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1557,Z5495,Z1557,Z1557⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3722,(R Z7198 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z713 7),Z4873,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1832 52),Z5595,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6300,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,⟨Z4196,Z7661,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4411 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5314,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u46 Z2141 46),(R Z5732 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3306 126),(R Z6644 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4583 u106 106),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5422 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5850,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3531,Z6898,Z3531,Z3531⟩⟩,⟨⟨(R Z545 u79 79),(R Z4783 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u92 Z1633 92),(R Z5515 u93 93),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u51 Z2629 51),Z6110,(R u51 Z2629 51),(R u51 Z2629 51)⟩,⟨Z3830,(R Z7268 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u78 Z795 78),Z5193,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1885,(R Z5615 u106 106),Z1885,Z1885⟩,⟨Z2928,Z6354,Z2928,Z2928⟩,⟨(R Z4252 u127 127),(R (R Z7799 u99 99) u108 108),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4448,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z5339 u93 93) u127 127),Z1112,Z1112⟩,⟨Z2234,(R Z5759 u106 106),Z2234,Z2234⟩,⟨Z3355,Z6733,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R Z4620 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,Z5441,Z1386,Z1386⟩,⟨Z2429,Z5968,Z2429,Z2429⟩,⟨Z3579,(R Z6955 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z574,(R Z4824 u93 93),Z574,Z574⟩,⟨(R u65 Z1704 65),(R (R Z5539 u93 93) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6168,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,Z7428,Z3882,Z3882⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5224 u93 93) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5648,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6424 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4359,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R Z5262 u102 102),Z908,Z908⟩,⟨(R Z2024 u99 99),(R (R Z5671 u106 106) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3034 57),Z6504,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4514 u102 102) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1191,(R Z5367 u102 102),Z1191,Z1191⟩,⟨Z2256,(R (R Z5787 u106 106) u127 127),Z2256,Z2256⟩,⟨Z3425,(R Z6822 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z440,Z4682,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5472 u106 106) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6020,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3663,Z7038,Z3663,Z3663⟩⟩,⟨⟨(R u78 Z681 78),(R Z4857 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1819,(R Z5574 u93 93),Z1819,Z1819⟩,⟨Z2833,Z6244,Z2833,Z2833⟩,⟨Z4022,(R (R Z7614 u99 99) u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4392 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),Z5286,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R (R Z5714 u102 102) u106 106),Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6600,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4554 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1239 57),Z5391,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3489,Z6885,Z3489,Z3489⟩⟩,⟨⟨Z503,(R Z4726 u127 127),Z503,Z503⟩,⟨Z1568,Z5503,Z1568,Z1568⟩,⟨Z2605,(R Z6074 u99 99),Z2605,Z2605⟩,⟨Z3755,Z7218,Z3755,Z3755⟩⟩,⟨⟨(R u7 Z720 7),Z4886,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R Z5600 u102 102),Z1836,Z1836⟩,⟨(R u52 Z2884 52),Z6316,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4210 u102 102),Z7702,(R Z4210 u102 102),(R Z4210 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4420 u93 93) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5318,Z1076,Z1076⟩,⟨(R Z2160 u58 58),(R (R Z5737 u102 102) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,(R Z6660 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),Z4590,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1355,(R Z5427 u93 93),Z1355,Z1355⟩,⟨Z2404,Z5860,Z2404,Z2404⟩,⟨Z3548,Z6905,Z3548,Z3548⟩⟩,⟨⟨Z550,(R Z4803 u106 106),Z550,Z550⟩,⟨Z1640,(R (R Z5520 u93 93) u127 127),Z1640,Z1640⟩,⟨(R u52 (R u51 Z2669 51) 52),Z6118,(R u52 (R u51 Z2669 51) 52),(R u52 (R u51 Z2669 51) 52)⟩,⟨Z3841,(R Z7279 u108 108),Z3841,Z3841⟩⟩,⟨⟨(R u78 Z799 78),(R Z5198 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6368,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4269 u102 102),(R (R Z7829 u99 99) u108 108),(R Z4269 u102 102),(R Z4269 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4464,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,Z5345,Z1125,Z1125⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5765 u106 106),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3373,Z6751,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1426 92),(R Z5453 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5976,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3594,Z6970,Z3594,Z3594⟩⟩,⟨⟨(R u92 Z580 92),Z4830,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1724,(R (R Z5548 u93 93) u106 106),Z1724,Z1724⟩,⟨Z2766,Z6180,Z2766,Z2766⟩,⟨Z3886,Z7503,Z3886,Z3886⟩⟩,⟨⟨Z864,(R Z5236 u102 102),Z864,Z864⟩,⟨Z1977,(R Z5652 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6434 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4368 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5268 u106 106),Z917,Z917⟩,⟨Z2053,(R Z5692 u127 127),Z2053,Z2053⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4520 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5372 u102 102) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2261,Z5794,Z2261,Z2261⟩,⟨Z3433,Z6853,Z3433,Z3433⟩⟩,⟨⟨Z456,(R Z4690 u127 127),Z456,Z456⟩,⟨(R u126 Z1541 126),Z5482,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 (R u51 Z2509 51) 57),Z6036,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3690,Z7052,Z3690,Z3690⟩⟩,⟨⟨(R u78 Z690 78),(R Z4861 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1823,(R Z5582 u93 93),Z1823,Z1823⟩,⟨Z2840,Z6264,Z2840,Z2840⟩,⟨Z4038,(R Z7627 u108 108),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4397 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R Z5723 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,(R Z6616 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z315 7),(R Z4562 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z5414 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u110 110),Z5832,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3501,Z6889,Z3501,Z3501⟩⟩,⟨⟨Z518,Z4771,Z518,Z518⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5507 u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2611,Z6084,Z2611,Z2611⟩,⟨Z3780,Z7226,Z3780,Z3780⟩⟩,⟨⟨Z758,Z4892,Z758,Z758⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5606 u102 102),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6324 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4224,Z7731,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4428 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5325,Z1088,Z1088⟩,⟨Z2194,(R (R Z5742 u102 102) u127 127),Z2194,Z2194⟩,⟨Z3326,Z6680,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4599,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R Z5432 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,(R Z5870 u127 127),Z2415,Z2415⟩,⟨Z3564,Z6916,Z3564,Z3564⟩⟩,⟨⟨Z557,Z4809,Z557,Z557⟩,⟨Z1656,(R Z5525 u93 93),Z1656,Z1656⟩,⟨(R u52 Z2677 52),Z6128,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3860,Z7323,Z3860,Z3860⟩⟩,⟨⟨Z811,(R Z5207 u127 127),Z811,Z811⟩,⟨(R Z1918 u102 102),(R Z5631 u127 127),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6386 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨Z156,(R Z4470 u102 102),Z156,Z156⟩,⟨(R u7 Z1132 7),Z5350,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,(R Z5770 u106 106),Z2244,Z2244⟩,⟨Z3382,Z6761,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z396 1),(R Z4648 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u92 Z1430 92),(R Z5458 u102 102),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u46 Z2456 46),Z5986,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3613,(R Z6978 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u92 Z589 92),(R Z4837 u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1754,(R Z5553 u93 93),Z1754,Z1754⟩,⟨Z2771,Z6192,Z2771,Z2771⟩,⟨Z3990,Z7538,Z3990,Z3990⟩⟩,⟨⟨Z882,Z5244,Z882,Z882⟩,⟨(R u7 Z1990 7),(R Z5657 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6448,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4379 u93 93) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5274 u106 106),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z2064,(R Z5704 u127 127),Z2064,Z2064⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6522,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4531 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1220 84),(R Z5376 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2297 46),(R Z5801 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3445,(R Z6864 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z467 78),Z4712,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5488,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2538 121),Z6048,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3713,(R (R Z7154 u99 99) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4866 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1827,(R (R Z5586 u93 93) u127 127),Z1827,Z1827⟩,⟨Z2854,Z6284,Z2854,Z2854⟩,⟨Z4043,(R Z7639 u108 108),Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4406 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R Z5309 u127 127),Z1046,Z1046⟩,⟨(R u121 Z2123 121),(R Z5728 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3301 126),(R Z6636 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4578 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1296,(R Z5418 u93 93),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5837 u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3519,(R Z6894 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z535,Z4777,Z535,Z535⟩,⟨Z1614,(R (R Z5511 u93 93) u106 106),Z1614,Z1614⟩,⟨(R u52 (R u51 Z2619 51) 52),Z6100,(R u52 (R u51 Z2619 51) 52),(R u52 (R u51 Z2619 51) 52)⟩,⟨Z3806,(R Z7258 u99 99),Z3806,Z3806⟩⟩,⟨⟨(R Z779 u14 14),(R Z4900 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1871,(R Z5610 u106 106),Z1871,Z1871⟩,⟨Z2924,Z6340,Z2924,Z2924⟩,⟨Z4241,(R Z7781 u99 99),Z4241,Z4241⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4435,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5330 u93 93) u106 106),Z1105,Z1105⟩,⟨Z2207,(R (R Z5752 u102 102) u127 127),Z2207,Z2207⟩,⟨Z3341,Z6708,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z362 71),Z4611,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1376 92),Z5436,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2423,Z5956,Z2423,Z2423⟩,⟨Z3570,Z6926,Z3570,Z3570⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4816 u93 93) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1677 1),(R (R Z5534 u93 93) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2719,(R Z6144 u99 99),Z2719,Z2719⟩,⟨Z3868,Z7337,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5216,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u102 102),Z5640,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2952 121),Z6404,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4288⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4478,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),Z5356,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z5775 u106 106),Z2248,Z2248⟩,⟨Z3388,(R Z6789 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),Z4660,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5463 u102 102) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2463,(R Z6002 u99 99),Z2463,Z2463⟩,⟨Z3617,(R Z6988 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z620 u14 14),Z4842,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1762 u106 106),(R Z5562 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2809 126),(R Z6208 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4000,Z7572,Z4000,Z4000⟩⟩,⟨⟨(R Z890 u20 20),Z5250,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u7 Z1996 7),(R (R Z5662 u102 102) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z6468 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4355,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z5259 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2018 71),(R Z5668 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),Z6484,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z189,Z4506,Z189,Z189⟩,⟨(R u7 Z1149 7),(R Z5364 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,(R Z5784 u106 106),Z2253,Z2253⟩,⟨Z3417,(R Z6814 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z428 65),Z4668,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,(R Z5469 u106 106),Z1458,Z1458⟩,⟨Z2500,Z6012,Z2500,Z2500⟩,⟨Z3645,(R Z7019 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4853 u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u51 Z1782 51),(R Z5570 u93 93),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2827,Z6232,Z2827,Z2827⟩,⟨(R Z4011 u106 106),Z7602,(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4388 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z5282,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2078 u102 102),(R (R Z5710 u102 102) u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3200 126),Z6584,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4546 u102 102),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1226 84),Z5384,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2308,(R Z5813 u127 127),Z2308,Z2308⟩,⟨Z3471,(R Z6878 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z493,Z4722,Z493,Z493⟩,⟨Z1559,Z5496,Z1559,Z1559⟩,⟨(R u52 Z2564 52),Z6060,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3747,Z7199,Z3747,Z3747⟩⟩,⟨⟨(R u7 Z714 7),Z4874,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R Z5597 u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2876 u87 87) u115 115) u127 127),Z6304,(R (R (R Z2876 u87 87) u115 115) u127 127),(R (R (R Z2876 u87 87) u115 115) u127 127)⟩,⟨(R Z4197 u93 93),(R Z7667 u99 99),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4412 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5315,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u46 Z2143 46),(R Z5734 u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z3315 u127 127),(R Z6650 u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z334,(R Z4584 u106 106),Z334,Z334⟩,⟨(R u92 Z1328 92),(R Z5423 u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z5852 u127 127),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3545,Z6900,Z3545,Z3545⟩⟩,⟨⟨Z546,(R Z4788 u102 102),Z546,Z546⟩,⟨Z1635,(R Z5517 u93 93),Z1635,Z1635⟩,⟨(R u51 Z2632 51),Z6112,(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3833,(R (R Z7274 u99 99) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u78 Z796 78),(R Z5194 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1888,(R (R Z5616 u106 106) u127 127),Z1888,Z1888⟩,⟨(R Z2929 u116 116),Z6356,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z4255,(R Z7822 u99 99),Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4455,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5340,Z1114,Z1114⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5760 u106 106) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3357,(R Z6741 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z367 71),Z4625,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R Z5443 u102 102),Z1393,Z1393⟩,⟨Z2432,Z5970,Z2432,Z2432⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4825 u93 93) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1706 u99 99),(R (R Z5540 u93 93) u102 102),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2757,Z6172,Z2757,Z2757⟩,⟨Z3883,(R (R Z7470 u99 99) u108 108),Z3883,Z3883⟩⟩,⟨⟨(R u65 Z854 65),(R Z5227 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5649 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4360,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R Z5265 u102 102),Z909,Z909⟩,⟨Z2030,Z5677,Z2030,Z2030⟩,⟨(R u121 Z3047 121),(R Z6506 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4516 u102 102) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1196,(R Z5369 u102 102),Z1196,Z1196⟩,⟨Z2257,(R (R Z5788 u106 106) u127 127),Z2257,Z2257⟩,⟨Z3427,Z6823,Z3427,Z3427⟩⟩,⟨⟨Z443,Z4683,Z443,Z443⟩,⟨(R (R Z1471 u30 30) u61 61),Z5473,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),Z6028,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3670,Z7041,Z3670,Z3670⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4858 u102 102) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1820,(R Z5575 u93 93),Z1820,Z1820⟩,⟨Z2834,Z6248,Z2834,Z2834⟩,⟨Z4025,(R Z7615 u99 99),Z4025,Z4025⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4393 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5292,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u57 Z2086 57),(R (R Z5715 u102 102) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z6602 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4555 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z5405,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,(R Z5822 u127 127),Z2339,Z2339⟩,⟨Z3491,Z6886,Z3491,Z3491⟩⟩,⟨⟨Z512,(R Z4728 u127 127),Z512,Z512⟩,⟨Z1574,Z5504,Z1574,Z1574⟩,⟨(R Z2607 u116 116),(R Z6076 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,(R Z7220 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),Z4887,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1837 52),(R Z5601 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2885 52),Z6318,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4212 u102 102),(R (R Z7714 u99 99) u108 108),(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨Z2189,(R Z5739 u102 102),Z2189,Z2189⟩,⟨Z3322,Z6664,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),Z4594,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R Z5428 u93 93),Z1358,Z1358⟩,⟨Z2407,(R Z5861 u127 127),Z2407,Z2407⟩,⟨Z3550,Z6906,Z3550,Z3550⟩⟩,⟨⟨Z551,Z4804,Z551,Z551⟩,⟨Z1642,(R (R Z5521 u93 93) u102 102),Z1642,Z1642⟩,⟨(R u52 (R u51 Z2671 51) 52),Z6120,(R u52 (R u51 Z2671 51) 52),(R u52 (R u51 Z2671 51) 52)⟩,⟨Z3854,(R Z7283 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u78 Z800 78),Z5199,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1908,Z5628,Z1908,Z1908⟩,⟨(R u57 Z2941 57),(R Z6374 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4271 u102 102),(R Z7831 u99 99),(R Z4271 u102 102),(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4465 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,Z5346,Z1126,Z1126⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5766 u106 106),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3375,Z6756,Z3375,Z3375⟩⟩,⟨⟨Z387,Z4640,Z387,Z387⟩,⟨(R u92 Z1427 92),(R (R Z5454 u102 102) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5978,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3596,Z6973,Z3596,Z3596⟩⟩,⟨⟨Z583,Z4831,Z583,Z583⟩,⟨Z1726,(R (R Z5549 u93 93) u106 106),Z1726,Z1726⟩,⟨Z2767,Z6184,Z2767,Z2767⟩,⟨Z3983,(R Z7508 u108 108),Z3983,Z3983⟩⟩,⟨⟨Z869,(R Z5237 u106 106),Z869,Z869⟩,⟨(R u7 Z1981 7),(R (R Z5653 u102 102) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6436 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4372 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z932 51),(R Z5269 u106 106),(R u51 Z932 51),(R u51 Z932 51)⟩,⟨Z2055,Z5695,Z2055,Z2055⟩,⟨(R u52 Z3079 52),Z6516,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4524 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5373 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2262,(R Z5795 u127 127),Z2262,Z2262⟩,⟨Z3439,(R Z6856 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z460,(R Z4691 u127 127),Z460,Z460⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5484,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,(R Z7078 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4862 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u52 Z1824 52),(R (R Z5583 u93 93) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u51 Z2842 51),(R Z6268 u99 99),(R u51 Z2842 51),(R u51 Z2842 51)⟩,⟨Z4039,(R Z7629 u108 108),Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4399 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R Z5302 u127 127),Z1025,Z1025⟩,⟨(R u57 Z2099 57),(R (R Z5724 u102 102) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6630 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4564 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),Z5415,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),(R Z5834 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3503,Z6890,Z3503,Z3503⟩⟩,⟨⟨Z519,(R Z4773 u102 102),Z519,Z519⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5508 u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R Z2612 u116 116),(R Z6086 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3783,Z7227,Z3783,Z3783⟩⟩,⟨⟨Z764,(R Z4893 u127 127),Z764,Z764⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R Z5607 u102 102) u127 127),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2908,Z6328,Z2908,Z2908⟩,⟨Z4228,(R Z7772 u108 108),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,(R Z5748 u102 102),Z2196,Z2196⟩,⟨Z3333,Z6688,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z343 7),Z4600,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1369 92),(R Z5433 u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2417,(R Z5871 u127 127),Z2417,Z2417⟩,⟨Z3566,Z6919,Z3566,Z3566⟩⟩,⟨⟨Z559,Z4810,Z559,Z559⟩,⟨Z1659,(R Z5529 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2678 52),Z6136,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3861,(R Z7325 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),(R Z5211 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u102 102),Z5632,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2949 121),Z6390,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4278⟩⟩,⟨⟨⟨Z159,(R Z4471 u102 102),Z159,Z159⟩,⟨(R u7 Z1135 7),(R Z5351 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R Z5771 u106 106),Z2245,Z2245⟩,⟨Z3384,Z6766,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),Z4649,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5460 u102 102),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2458 46),Z5988,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3614,Z6979,Z3614,Z3614⟩⟩,⟨⟨(R Z594 u108 108),(R Z4838 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5558 u93 93) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),Z6200,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z3995 u93 93),(R (R Z7548 u99 99) u108 108),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩,⟨⟨Z884,Z5245,Z884,Z884⟩,⟨(R u7 Z1992 7),(R Z5659 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6450,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4380 u93 93) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R Z5275 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2073,Z5705,Z2073,Z2073⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6524,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4532 u102 102),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1221 84),(R Z5378 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2299 46),Z5804,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3446,(R (R Z6865 u99 99) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z472 78),Z4716,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6052,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z7159 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4867 u106 106) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u52 Z1828 52),(R Z5587 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2872 u115 115) u127 127),Z6292,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,⟨Z4044,Z7642,Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z35,(R Z4407 u93 93),Z35,Z35⟩,⟨Z1047,Z5310,Z1047,Z1047⟩,⟨(R u121 Z2125 121),(R Z5729 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3302 126),(R (R Z6638 u99 99) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4579 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5419 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5841,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩,⟨⟨(R Z540 u79 79),Z4778,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5512 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R u51 Z2620 51) 52),Z6102,(R u52 (R u51 Z2620 51) 52),(R u52 (R u51 Z2620 51) 52)⟩,⟨Z3823,(R Z7261 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R Z780 u14 14),Z4901,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1873,(R Z5611 u106 106),Z1873,Z1873⟩,⟨(R Z2925 u116 116),Z6348,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z4243,(R Z7791 u108 108),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4436,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R Z5334 u93 93),Z1106,Z1106⟩,⟨Z2210,(R Z5754 u106 106),Z2210,Z2210⟩,⟨Z3351,Z6713,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),Z4614,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5437,Z1378,Z1378⟩,⟨Z2425,Z5960,Z2425,Z2425⟩,⟨Z3572,Z6931,Z3572,Z3572⟩⟩,⟨⟨(R Z570 u28 28),(R Z4819 u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5535 u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6148,Z2735,Z2735⟩,⟨Z3875,(R Z7339 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z843 65),Z5218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,Z5641,Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z6408,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4289⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4486,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),Z5357,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,(R Z5776 u106 106),Z2249,Z2249⟩,⟨Z3390,Z6790,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),Z4664,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5464 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2467 46),(R Z6004 u99 99),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3619,Z7003,Z3619,Z3619⟩⟩,⟨⟨(R Z621 u14 14),Z4846,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5563 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),Z6212,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4002,Z7577,Z4002,Z4002⟩⟩,⟨⟨(R u84 Z894 84),Z5255,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),(R Z5663 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u51 Z3020 51) 57),Z6472,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4356,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5260 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2019 71),(R Z5669 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),Z6492,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z194,Z4508,Z194,Z194⟩,⟨Z1182,(R Z5365 u102 102),Z1182,Z1182⟩,⟨Z2254,(R (R Z5785 u106 106) u127 127),Z2254,Z2254⟩,⟨Z3422,Z6815,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),Z4680,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5470 u106 106),Z1461,Z1461⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6014 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3647,Z7026,Z3647,Z3647⟩⟩,⟨⟨(R u78 Z679 78),(R Z4855 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1787,(R (R Z5571 u93 93) u127 127),Z1787,Z1787⟩,⟨Z2828,Z6236,Z2828,Z2828⟩,⟨Z4014,Z7604,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4390 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5283,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z2079 u102 102),(R (R Z5711 u102 102) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3201 126),(R Z6588 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4547 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1227 84),Z5387,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R Z5815 u127 127),Z2310,Z2310⟩,⟨Z3472,(R Z6880 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z496,Z4724,Z496,Z496⟩,⟨Z1560,Z5497,Z1560,Z1560⟩,⟨(R u52 Z2576 52),Z6068,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3752,Z7203,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z716 7),(R Z4882 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1834 52),(R (R Z5598 u102 102) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R Z2877 u87 87) u115 115) u127 127),Z6306,(R (R (R Z2877 u87 87) u115 115) u127 127),(R (R (R Z2877 u87 87) u115 115) u127 127)⟩,⟨(R Z4200 u93 93),(R Z7672 u99 99),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u93 93),(R Z5316 u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 Z2149 46),(R Z5735 u102 102),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3318,(R Z6652 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4586 u106 106) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1339,(R Z5424 u93 93),Z1339,Z1339⟩,⟨Z2401,Z5858,Z2401,Z2401⟩,⟨Z3546,Z6903,Z3546,Z3546⟩⟩,⟨⟨Z547,(R Z4789 u106 106),Z547,Z547⟩,⟨(R u92 Z1637 92),(R Z5518 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u52 (R u51 Z2667 51) 52),Z6114,(R u52 (R u51 Z2667 51) 52),(R u52 (R u51 Z2667 51) 52)⟩,⟨Z3835,(R Z7275 u99 99),Z3835,Z3835⟩⟩,⟨⟨(R u78 Z797 78),Z5196,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1893,(R Z5624 u127 127),Z1893,Z1893⟩,⟨(R Z2930 u116 116),Z6358,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R Z4259 u93 93),(R (R Z7823 u99 99) u108 108),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4456,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z5341 u102 102),Z1123,Z1123⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5761 u106 106),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3359,(R Z6744 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z368 71),Z4627,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5444 u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5972,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩,⟨⟨Z577,(R Z4827 u102 102),Z577,Z577⟩,⟨Z1712,(R (R Z5544 u93 93) u106 106),Z1712,Z1712⟩,⟨Z2758,Z6174,Z2758,Z2758⟩,⟨Z3884,(R Z7483 u108 108),Z3884,Z3884⟩⟩,⟨⟨(R u65 Z856 65),(R Z5231 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 Z1933 46),Z5650,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2959 121),Z6430,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4364,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,(R Z5266 u102 102),Z910,Z910⟩,⟨Z2048,Z5678,Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z6508 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4518 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5370 u102 102),Z1197,Z1197⟩,⟨Z2258,Z5790,Z2258,Z2258⟩,⟨Z3428,Z6828,Z3428,Z3428⟩⟩,⟨⟨Z450,Z4686,Z450,Z450⟩,⟨(R (R Z1472 u30 30) u61 61),Z5479,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6030,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3672,Z7047,Z3672,Z3672⟩⟩,⟨⟨(R u78 Z684 78),(R Z4859 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u52 Z1821 52),(R (R Z5576 u93 93) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u51 Z2836 51),Z6252,(R u51 Z2836 51),(R u51 Z2836 51)⟩,⟨Z4026,(R Z7617 u99 99),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4395 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5296,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u57 Z2089 57),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z6604 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4556 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),Z5824,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩,⟨⟨Z514,(R Z4732 u127 127),Z514,Z514⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5505 u127 127),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R Z2608 u116 116),Z6078,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3757,(R Z7223 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z723 7),(R Z4888 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1838 52),(R Z5602 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2888,Z6320,Z2888,Z2888⟩,⟨(R Z4214 u106 106),(R Z7717 u99 99),(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4426 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z5323,Z1079,Z1079⟩,⟨Z2190,(R Z5740 u102 102),Z2190,Z2190⟩,⟨Z3323,Z6670,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z340 7),Z4595,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5429 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R Z5862 u127 127),Z2409,Z2409⟩,⟨Z3551,(R Z6910 u99 99),Z3551,Z3551⟩⟩,⟨⟨Z553,Z4806,Z553,Z553⟩,⟨(R u92 Z1643 92),(R (R Z5522 u93 93) u106 106),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u52 (R u51 Z2672 51) 52),Z6124,(R u52 (R u51 Z2672 51) 52),(R u52 (R u51 Z2672 51) 52)⟩,⟨Z3858,(R Z7287 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z802,Z5202,Z802,Z802⟩,⟨Z1911,Z5629,Z1911,Z1911⟩,⟨(R u57 Z2946 57),Z6378,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4272 u102 102),Z7841,(R Z4272 u102 102),(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4468 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,Z5348,Z1127,Z1127⟩,⟨(R Z2241 u99 99),(R (R Z5767 u106 106) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3378,(R Z6757 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5456 u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2454,Z5980,Z2454,Z2454⟩,⟨Z3608,(R Z6975 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u92 Z584 92),Z4832,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1729,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1729,Z1729⟩,⟨Z2769,Z6188,Z2769,Z2769⟩,⟨Z3984,Z7513,Z3984,Z3984⟩⟩,⟨⟨Z873,Z5241,Z873,Z873⟩,⟨(R u7 Z1984 7),(R Z5654 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6440,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4374 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z935 51),(R Z5270 u106 106),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z2061,Z5696,Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6518 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4526 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5374 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,Z5798,Z2295,Z2295⟩,⟨Z3441,(R Z6859 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z461 u14 14),(R Z4692 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 Z1544 126),Z5485,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 (R u51 Z2518 51) 57),Z6044,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3696,Z7112,Z3696,Z3696⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4864 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1825,(R Z5584 u93 93),Z1825,Z1825⟩,⟨(R u51 Z2843 51),Z6272,(R u51 Z2843 51),(R u51 Z2843 51)⟩,⟨Z4041,Z7631,Z4041,Z4041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4400 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5307,Z1032,Z1032⟩,⟨(R u57 Z2100 57),(R Z5725 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6632 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4567 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5416 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2347,Z5835,Z2347,Z2347⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨Z522,(R Z4774 u106 106),Z522,Z522⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5509 u93 93),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u52 (R u51 Z2614 51) 52),(R Z6088 u108 108),(R u52 (R u51 Z2614 51) 52),(R u52 (R u51 Z2614 51) 52)⟩,⟨Z3801,(R Z7234 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z775,Z4898,Z775,Z775⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5608 u106 106),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2914,Z6332,Z2914,Z2914⟩,⟨Z4229,(R (R Z7778 u99 99) u108 108),Z4229,Z4229⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4431 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5327 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,(R Z5750 u102 102),Z2198,Z2198⟩,⟨Z3335,(R Z6698 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z344 7),Z4607,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 Z1372 92),Z5434,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2418,(R Z5872 u127 127),Z2418,Z2418⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩,⟨⟨Z561,Z4811,Z561,Z561⟩,⟨(R u1 Z1663 1),(R (R Z5531 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2680 52),Z6138,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3864,Z7331,Z3864,Z3864⟩⟩,⟨⟨(R u1 Z817 1),(R Z5212 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u102 102),Z5636,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2950 121),Z6392,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4280⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4474 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5352 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2246,(R Z5772 u106 106),Z2246,Z2246⟩,⟨Z3385,(R Z6772 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z402 1),Z4651,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5461 u102 102),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2459,Z5996,Z2459,Z2459⟩,⟨Z3615,Z6983,Z3615,Z3615⟩⟩,⟨⟨Z599,(R Z4839 u106 106),Z599,Z599⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5559 u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u126 Z2803 126),Z6202,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z3996 u93 93),Z7569,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R Z886 u20 20),(R Z5247 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5660 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6452,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4383 u93 93) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5276 u106 106) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2074,(R Z5706 u127 127),Z2074,Z2074⟩,⟨(R u126 Z3195 126),Z6532,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z270,(R Z4542 u102 102),Z270,Z270⟩,⟨Z1223,(R Z5379 u106 106),Z1223,Z1223⟩,⟨(R u46 Z2300 46),(R Z5806 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3447,(R Z6866 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z478 78),(R Z4718 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1554,Z5492,Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6054,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R Z7169 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z707 7),Z4869,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,(R Z5588 u106 106),Z1829,Z1829⟩,⟨(R (R (R Z2873 u87 87) u115 115) u127 127),Z6294,(R (R (R Z2873 u87 87) u115 115) u127 127),(R (R (R Z2873 u87 87) u115 115) u127 127)⟩,⟨(R Z4046 u127 127),Z7654,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4408 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5312 u127 127),Z1049,Z1049⟩,⟨(R u121 Z2126 121),(R Z5730 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3304 126),(R (R Z6640 u99 99) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4580 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5420 u93 93) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5842 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3522,Z6896,Z3522,Z3522⟩⟩,⟨⟨(R Z541 u79 79),Z4781,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5513 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R u51 Z2623 51) 52),Z6104,(R u52 (R u51 Z2623 51) 52),(R u52 (R u51 Z2623 51) 52)⟩,⟨Z3824,Z7262,Z3824,Z3824⟩⟩,⟨⟨(R Z782 u14 14),(R Z4902 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1876,(R Z5613 u106 106),Z1876,Z1876⟩,⟨(R Z2926 u116 116),Z6350,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z4244,(R Z7793 u108 108),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5336 u93 93),Z1108,Z1108⟩,⟨Z2212,(R Z5755 u106 106),Z2212,Z2212⟩,⟨Z3352,(R Z6724 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R Z4618 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z5439,Z1384,Z1384⟩,⟨Z2427,Z5962,Z2427,Z2427⟩,⟨Z3574,Z6940,Z3574,Z3574⟩⟩,⟨⟨(R Z572 u28 28),(R Z4822 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),(R (R Z5536 u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6152,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,Z7342,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z849 65),(R Z5221 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z5642 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z6416,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4302⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4490,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1145 7),Z5360,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,(R Z5777 u106 106),Z2250,Z2250⟩,⟨Z3412,Z6806,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z422 65),Z4665,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1439 92),(R Z5465 u106 106),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2488,Z6006,Z2488,Z2488⟩,⟨Z3620,Z7004,Z3620,Z3620⟩⟩,⟨⟨(R Z623 u14 14),Z4847,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5565 u93 93) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2816 126),Z6216,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4006 u102 102),(R Z7598 u99 99),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩,⟨⟨Z897,Z5256,Z897,Z897⟩,⟨(R u71 Z2007 71),(R Z5664 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6476,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4358,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5261 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2023 71),(R Z5670 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u51 Z3033 51) 57),Z6500,(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1184,(R Z5366 u102 102),Z1184,Z1184⟩,⟨Z2255,(R Z5786 u106 106),Z2255,Z2255⟩,⟨Z3424,Z6817,Z3424,Z3424⟩⟩,⟨⟨Z436,Z4681,Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5471 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6018,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3651,Z7035,Z3651,Z3651⟩⟩,⟨⟨(R u78 Z680 78),(R Z4856 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1818,(R Z5573 u93 93),Z1818,Z1818⟩,⟨(R u51 Z2830 51),Z6240,(R u51 Z2830 51),(R u51 Z2830 51)⟩,⟨Z4020,(R Z7612 u99 99),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4391 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5284 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z2080 u102 102),(R (R Z5713 u102 102) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4548 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u87 87),(R Z5389 u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2334,(R Z5816 u127 127),Z2334,Z2334⟩,⟨Z3488,Z6884,Z3488,Z3488⟩⟩,⟨⟨Z499,(R Z4725 u127 127),Z499,Z499⟩,⟨Z1566,(R Z5498 u127 127),Z1566,Z1566⟩,⟨(R (R Z2585 u54 54) u58 58),Z6072,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z719 7),Z4883,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1835 52),(R Z5599 u102 102),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2878,Z6308,Z2878,Z2878⟩,⟨Z4204,(R Z7674 u108 108),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4419 u93 93) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z5317 u106 106),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2151,(R Z5736 u102 102),Z2151,Z2151⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4588 u106 106) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5425 u93 93),Z1341,Z1341⟩,⟨Z2402,(R Z5859 u127 127),Z2402,Z2402⟩,⟨Z3547,Z6904,Z3547,Z3547⟩⟩,⟨⟨Z548,(R Z4802 u102 102),Z548,Z548⟩,⟨(R u92 Z1638 92),(R Z5519 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u52 (R u51 Z2668 51) 52),Z6116,(R u52 (R u51 Z2668 51) 52),(R u52 (R u51 Z2668 51) 52)⟩,⟨Z3837,(R Z7277 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R u78 Z798 78),(R Z5197 u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1895,Z5625,Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6360,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4266,(R (R Z7827 u99 99) u108 108),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4457,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5342 u106 106),Z1124,Z1124⟩,⟨(R Z2238 u108 108),(R Z5762 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3372,Z6749,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z369 71),Z4628,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5451,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5974,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3593,Z6968,Z3593,Z3593⟩⟩,⟨⟨(R u92 Z578 92),(R Z4828 u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1723,(R (R Z5545 u93 93) u106 106),Z1723,Z1723⟩,⟨Z2761,Z6176,Z2761,Z2761⟩,⟨Z3885,Z7492,Z3885,Z3885⟩⟩,⟨⟨Z859,(R (R Z5234 u93 93) u127 127),Z859,Z859⟩,⟨(R Z1947 u54 54),(R Z5651 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2960 121),Z6432,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4367 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R (R Z5267 u102 102) u127 127),Z915,Z915⟩,⟨Z2052,(R Z5686 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3060 121),Z6510,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4519 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1202,(R Z5371 u102 102),Z1202,Z1202⟩,⟨Z2259,Z5793,Z2259,Z2259⟩,⟨Z3430,(R Z6849 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z454,Z4688,Z454,Z454⟩,⟨(R Z1473 u61 61),(R Z5480 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3689,(R Z7049 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u78 Z689 78),(R Z4860 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1822,(R Z5581 u93 93),Z1822,Z1822⟩,⟨Z2839,Z6260,Z2839,Z2839⟩,⟨Z4027,Z7622,Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4396 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5299,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5722 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6614 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4560 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1254 57),(R Z5407 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2344 u110 110),Z5825,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩,⟨⟨Z515,Z4769,Z515,Z515⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5506,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2610 u116 116),Z6080,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3763,Z7224,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z725 7),Z4891,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1857,(R Z5605 u102 102),Z1857,Z1857⟩,⟨(R u52 Z2897 52),(R Z6322 u99 99),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z4220,(R Z7729 u108 108),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4427 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨Z2193,(R Z5741 u102 102),Z2193,Z2193⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z341 7),Z4596,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5431,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,Z5869,Z2413,Z2413⟩,⟨Z3563,(R Z6913 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z555,Z4807,Z555,Z555⟩,⟨(R u92 Z1649 92),(R Z5524 u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u52 (R u51 Z2674 51) 52),Z6126,(R u52 (R u51 Z2674 51) 52),(R u52 (R u51 Z2674 51) 52)⟩,⟨Z3859,(R Z7289 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R Z809 u79 79),Z5206,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1914,Z5630,Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z6380,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4469 u102 102),Z141,Z141⟩,⟨Z1128,Z5349,Z1128,Z1128⟩,⟨Z2243,(R Z5768 u106 106),Z2243,Z2243⟩,⟨Z3380,(R Z6760 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R Z4646 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5457 u102 102),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2455 46),Z5984,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3611,Z6976,Z3611,Z3611⟩⟩,⟨⟨(R u92 Z586 92),Z4835,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1741,(R Z5551 u93 93),Z1741,Z1741⟩,⟨Z2770,Z6190,Z2770,Z2770⟩,⟨Z3986,(R Z7518 u108 108),Z3986,Z3986⟩⟩,⟨⟨Z881,Z5243,Z881,Z881⟩,⟨(R u7 Z1987 7),(R Z5656 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6446,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4328 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4375 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z5271 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2062,Z5702,Z2062,Z2062⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6520 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z247,(R Z4528 u102 102),Z247,Z247⟩,⟨(R u84 Z1219 84),(R Z5375 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2296 46),Z5800,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3443,(R Z6863 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R Z462 u14 14),Z4709,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5487 u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u57 (R u51 Z2521 51) 57),Z6046,(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩,⟨Z3708,(R Z7114 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4865 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u52 Z1826 52),(R (R Z5585 u93 93) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2849,Z6276,Z2849,Z2849⟩,⟨Z4042,Z7634,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4405 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5308,Z1044,Z1044⟩,⟨(R u121 Z2121 121),(R Z5726 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6634 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4576 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,(R Z5417 u127 127),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5836 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩,⟨⟨Z529,Z4775,Z529,Z529⟩,⟨Z1606,(R (R Z5510 u93 93) u102 102),Z1606,Z1606⟩,⟨(R u52 (R u51 Z2617 51) 52),Z6092,(R u52 (R u51 Z2617 51) 52),(R u52 (R u51 Z2617 51) 52)⟩,⟨Z3803,Z7247,Z3803,Z3803⟩⟩,⟨⟨Z777,Z4899,Z777,Z777⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5609 u106 106),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2920,(R Z6334 u108 108),Z2920,Z2920⟩,⟨Z4240,(R Z7779 u99 99),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4434,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5328 u93 93),Z1103,Z1103⟩,⟨Z2202,(R (R Z5751 u102 102) u127 127),Z2202,Z2202⟩,⟨Z3339,(R Z6700 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z361 71),Z4610,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1375 92),Z5435,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2420,Z5954,Z2420,Z2420⟩,⟨Z3569,(R Z6925 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z564,(R (R Z4815 u93 93) u102 102),Z564,Z564⟩,⟨(R u1 Z1672 1),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2683 52),(R Z6142 u99 99),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3866,(R Z7336 u99 99),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),Z5214,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u102 102),Z5639,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2951 121),Z6400,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4283⟩⟩,⟨⟨⟨Z163,(R Z4475 u106 106),Z163,Z163⟩,⟨(R u7 Z1139 7),(R Z5353 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,(R (R Z5773 u106 106) u127 127),Z2247,Z2247⟩,⟨Z3386,(R Z6786 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),Z4652,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5462 u102 102),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2461,Z5998,Z2461,Z2461⟩,⟨Z3616,Z6986,Z3616,Z3616⟩⟩,⟨⟨Z615,Z4840,Z615,Z615⟩,⟨(R Z1761 u102 102),(R Z5560 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2807 126),(R Z6206 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3999,(R Z7571 u99 99),Z3999,Z3999⟩⟩,⟨⟨(R Z887 u20 20),(R Z5248 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5661 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6460,Z3018,Z3018⟩,Z4341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4384 u93 93) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),Z5277,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2075,(R (R Z5708 u102 102) u106 106),Z2075,Z2075⟩,⟨(R u126 Z3197 126),(R Z6576 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4543 u102 102),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1224,(R Z5380 u106 106),Z1224,Z1224⟩,⟨(R u46 Z2302 46),Z5811,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3469,(R Z6868 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z483 78),(R Z4719 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1556,(R Z5493 u127 127),Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z6056,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,Z7176,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z710 7),Z4870,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,Z5590,Z1831,Z1831⟩,⟨(R (R Z2874 u87 87) u115 115),Z6296,(R (R Z2874 u87 87) u115 115),(R (R Z2874 u87 87) u115 115)⟩,⟨(R Z4048 u127 127),Z7659,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4409 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R Z5313 u93 93),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R (R Z5731 u102 102) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3305 126),(R Z6642 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4582 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5421 u93 93) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5849 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3524,(R Z6897 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z544 u79 79),Z4782,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5514 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u51 Z2626 51),Z6108,(R u51 Z2626 51),(R u51 Z2626 51)⟩,⟨Z3829,Z7264,Z3829,Z3829⟩⟩,⟨⟨Z783,(R Z4903 u127 127),Z783,Z783⟩,⟨Z1879,(R Z5614 u106 106),Z1879,Z1879⟩,⟨(R Z2927 u116 116),Z6352,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z4248,Z7795,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4445,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R Z5338 u93 93),Z1109,Z1109⟩,⟨Z2213,(R Z5758 u106 106),Z2213,Z2213⟩,⟨Z3353,Z6731,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),(R Z4619 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1385,Z5440,Z1385,Z1385⟩,⟨Z2428,Z5964,Z2428,Z2428⟩,⟨Z3575,Z6950,Z3575,Z3575⟩⟩,⟨⟨Z573,(R Z4823 u93 93),Z573,Z573⟩,⟨(R u65 Z1695 65),(R (R Z5538 u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6154 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R Z7419 u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z851 65),(R Z5222 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u46 Z1926 46),Z5647,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2955 121),(R Z6422 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4303⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4492,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1146 7),(R Z5362 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R (R Z5778 u106 106) u127 127),Z2251,Z2251⟩,⟨Z3413,Z6809,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5466 u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2489,Z6008,Z2489,Z2489⟩,⟨Z3642,(R Z7016 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z625,(R Z4850 u102 102),Z625,Z625⟩,⟨(R u51 Z1773 51),(R Z5566 u93 93),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2825,(R Z6218 u108 108),Z2825,Z2825⟩,⟨(R Z4008 u102 102),Z7599,(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5257 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2012 71),(R Z5665 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6478 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4348⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27056 ok27056)
