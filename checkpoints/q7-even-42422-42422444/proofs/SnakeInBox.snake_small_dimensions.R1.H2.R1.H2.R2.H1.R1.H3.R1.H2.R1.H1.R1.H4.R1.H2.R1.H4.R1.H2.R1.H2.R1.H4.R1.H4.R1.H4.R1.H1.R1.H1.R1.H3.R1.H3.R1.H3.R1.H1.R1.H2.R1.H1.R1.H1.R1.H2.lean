import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116991672963498036) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 1116987274044571692) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14698504387) (lf 1080989263351119972) (lf 14698504387) (lf 14698504387)) (node (lf 8523800663) (lf 675621312663830548) (lf 8523800663) (lf 8523800663))) (node (node (lf 13490069641) (lf 123154362794068) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 123157516910650) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16577716439) (lf 1103512761327796256) (lf 16577716439) (lf 16577716439)) (node (lf 3162391) (lf 882787995034877974) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 864774699795087384) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 136347495530554) (lf 169328347856932) (lf 169328347856932)) (node (lf 1153045214564843680) (lf 7674512142180183867400) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342663) (lf 96764003139632) (lf 3342663) (lf 3342663))) (node (node (lf 10268876937) (lf 1116978477548535836) (lf 10268876937) (lf 10268876937)) (node (lf 12953575613) (lf 9150666034429723279432) (lf 12953575613) (lf 12953575613)) (node (lf 130857723248842) (lf 855758702970912776) (lf 130857723248842) (lf 130857723248842)) (lf 3539327))) (node (node (node (lf 1138823) (lf 131953610063879) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 1026919677798334516) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1103492968507588616) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 720657311219318804) (lf 2105533) (lf 2105533))) (node (node (lf 81000833945388945089052676) (lf 117656804900950) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1035937877672640584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136354475868312) (lf 1103512761730449446) (lf 136354475868312) (lf 136354475868312)) (node (lf 3277089) (lf 8191210137324945391642) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122323) (lf 8855401009271242670104) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577388711) (lf 131949851967546) (lf 16577388711) (lf 16577388711)) (node (lf 57731139018789) (lf 5903651732698609958920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 122052770775110) (lf 3490135) (lf 3490135))) (node (node (lf 1286173) (lf 810742499382820908) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1026943867054456908) (lf 1613893) (lf 1613893)) (node (lf 1648386740300070990) (lf 1071931485487693832) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 83571944095768))) (node (node (node (lf 1409392645) (lf 105562176651328) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 98961684267060) (lf 15369347237) (lf 15369347237)) (node (lf 101553310987325458780586000) (lf 1103464382010146836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 882786897804951572) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 8412417942723020161048) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 12214845524) (lf 62126769446957) (lf 62126769446957)) (node (lf 794709) (lf 1103496271069052996) (lf 794709) (lf 794709)) (node (lf 3440941) (lf 882793492593016864) (lf 3440941) (lf 3440941))) (node (node (lf 810733705035423876) (lf 7379508363183486566428) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1581209) (lf 1080969471202066496) (lf 1581209) (lf 1581209)) (node (lf 56631493189671) (lf 8191075019440519381000) (lf 56631493189671) (lf 56631493189671)) (lf 3228009)) (node (node (lf 846764701413228692) (lf 1080958476085575724) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125357748953220) (lf 1026940568519524436) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507057660081) (lf 5682272791614206427148) (lf 132507057660081) (lf 132507057660081)) (lf 100066028249116))) (node (node (node (lf 7231862348606289805445) (lf 9060384844) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368229) (lf 8412697181293080428596) (lf 1368229) (lf 1368229)) (node (lf 5839151171) (lf 1103478675795738646) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 6125057705276382412822) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 810731504266543128) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 105558753935418) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245099727) (lf 6051162634893771505672) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277119) (lf 765703203097755686) (lf 3277119) (lf 3277119))) (node (node (lf 18143619768329) (lf 85767544586268) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 1117002666804346952) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 747672311913824264) (lf 66528037642343) (lf 66528037642343)) (lf 3375481)) (node (node (lf 53330676293663) (lf 1080958476085723180) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259986953) (lf 1117024657037197396) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 7010483400919983849484) (lf 2007251) (lf 2007251)) (lf 981879282806915079)))) (node (node (node (node (lf 155659) (lf 109963377696840) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 100067638411316) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1103458883646619656) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 6051225691885624573972) (lf 16577781975) (lf 16577781975))) (node (node (lf 106507) (lf 126450682986507) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 136351656640570) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951382) (lf 1103486373316771876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293463) (lf 936831191234428950) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 8855337958876459368472) (lf 10403094675) (lf 10403094675)) (node (lf 12148170917) (lf 125351037141050) (lf 12148170917) (lf 12148170917)) (node (lf 6913024067) (lf 5903633718300100444168) (lf 6913024067) (lf 6913024067)) (node (lf 3260747) (lf 936853181466984510) (lf 3260747) (lf 3260747))) (node (node (lf 1319065) (lf 1026906483659014172) (lf 1319065) (lf 1319065)) (node (lf 12953460897) (lf 123151745450060) (lf 12953460897) (lf 12953460897)) (node (lf 130857051963562) (lf 8191237149027105013768) (lf 130857051963562) (lf 130857051963562)) (lf 9060384779))) (node (node (node (lf 1204363) (lf 12214919294) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 864790090139303988) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448523) (lf 1103512759717183496) (lf 14027448523) (lf 14027448523)) (node (lf 140753864851644) (lf 747678906701889556) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 125356540198988) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 1103486374122078256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 6494001599448057430048) (lf 3162407) (lf 3162407))) (node (node (lf 46730922074117) (lf 8486529178191163850776) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802505322647) (lf 900825487046672448) (lf 135802505322647) (lf 135802505322647)) (node (lf 1603338648727093284) (lf 7010456377123196321800) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342687)) (node (node (lf 15944730714125) (lf 100067101540396) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 123153758814284) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055)) (lf 1008889888475185176))) (node (node (node (lf 4630683653) (lf 1035933474257108999) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 1035926877187440692) (lf 99517413499013) (lf 99517413499013)) (node (lf 132505178595529) (lf 1103475377126588436) (lf 132505178595529) (lf 132505178595529)) (node (lf 3252619) (lf 936830093333495828) (lf 3252619) (lf 3252619))) (node (node (lf 1695879) (lf 702645113209454616) (lf 1695879) (lf 1695879)) (node (lf 1369155862660481040) (lf 1080983769551077466) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 696349) (lf 16442523718) (lf 696349) (lf 696349)) (node (lf 3309873) (lf 936836688792567840) (lf 3309873) (lf 3309873))) (node (node (lf 10256524826167014998022) (lf 8486313007608072929308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576115755) (lf 8412697187890150195264) (lf 34638576115755) (lf 34638576115755)) (node (lf 108203214755541699262988326) (lf 7231862342004387381256) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244399)) (node (node (lf 2214846491) (lf 864785692092792876) (lf 2214846491) (lf 2214846491)) (node (lf 56630687948871) (lf 1026943867054456916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1085498367919390896) (lf 6493929530858903093260) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 85767544340487))) (node (node (node (lf 319495) (lf 119856096297036) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 1008905281033994292) (lf 1368201) (lf 1368201)) (node (lf 14698569923) (lf 134700241584150) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 747680006213517334) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 100065759363096) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 109956800512058) (lf 3557187603) (lf 3557187603)) (node (lf 122610177982670) (lf 7010393326728413020168) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408193) (lf 936839987327451174) (lf 3408193) (lf 3408193))) (node (node (lf 1261025489527685128) (lf 864776895999770652) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1432179870104240158) (lf 1080973869248577608) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 62129454227529) (lf 765686708141637640) (lf 62129454227529) (lf 62129454227529)) (lf 3473785)) (node (node (lf 35736342700049) (lf 1035922479140995116) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729796874249) (lf 1035945570495938646) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 747674508655378444) (lf 2023603) (lf 2023603)) (lf 94566456066055)))) (node (node (node (node (lf 548883) (lf 12214919252) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 1035927981933772852) (lf 3422904355) (lf 3422904355)) (node (lf 5436448781) (lf 1103469878763061256) (lf 5436448781) (lf 5436448781)) (node (lf 2039929) (lf 693635711173345300) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 136348502523988) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1008911881861857344) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711950537) (lf 134701181108260) (lf 16711950537) (lf 16711950537)) (node (lf 3162395) (lf 999881587628425238) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 1080947480969445400) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8456405050) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 999906875724578884) (lf 3211601) (lf 3211601))) (node (node (lf 50031738740763) (lf 85770363371548) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 136347495596108) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 936823494653034504) (lf 16175177957) (lf 16175177957)) (lf 702645114081869848))) (node (node (node (lf 1597587) (lf 9060384826) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 900818887158333492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 7010555462912068419604) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 1117018061242564708) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 12214845516) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 1103496269726875696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 7674593220167616217120) (lf 3309863) (lf 3309863))) (node (node (lf 86321931657363) (lf 8855473066865280729112) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405017) (lf 1026926274868248640) (lf 12282405017) (lf 12282405017)) (node (lf 9003074083391570215076) (lf 7674539163777948139528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461)) (node (node (lf 88521223397525) (lf 1080963977670688812) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681079912863791333380) (lf 125352782102604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856913489) (lf 7010429357724455305228) (lf 62129856913489) (lf 62129856913489)) (lf 1035911486239457304))) (node (node (node (lf 11074084997) (lf 109960223162440) (lf 11074084997) (lf 11074084997)) (node (lf 161635054706694) (lf 981883680853753908) (lf 161635054706694) (lf 161635054706694)) (node (lf 132505178546321) (lf 1103496267847827476) (lf 132505178546321) (lf 132505178546321)) (node (lf 3350935) (lf 693636810684973078) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 774702707247513624) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1117018064128245860) (lf 12953460909) (lf 12953460909)) (node (lf 53332690001951) (lf 134704133898320) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391797) (lf 855774093852000292) (lf 3391797) (lf 3391797))) (node (node (lf 819738705199775878) (lf 100066027585564) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814563866) (lf 9150611986836148224064) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108016365720846502) (lf 738665112659066888) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703)) (node (node (lf 2080595991) (lf 900814489111822380) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 123153758814292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 675616916899020812) (lf 974947) (lf 974947)) (lf 1026906486276390940))) (node (node (node (lf 1368199) (lf 126450682920971) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 8855473082258443518004) (lf 1450121) (lf 1450121)) (node (lf 1531270608053633044) (lf 1103472079396962336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 6494019608349008805910) (lf 3326221) (lf 3326221))) (node (node (lf 14026940553) (lf 83567984459800) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 1117002666804314170) (lf 12282405043) (lf 12282405043)) (node (lf 1585320401457250336) (lf 8190984947447971807240) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 8191291208715307974694) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929289) (lf 8486403079600620503068) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886466734) (lf 1008916276150272072) (lf 12886466734) (lf 12886466734)) (node (lf 13282160193960349040712) (lf 792708305905909768) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 8486484153190006341676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495625) (lf 1026943868799320160) (lf 13490495625) (lf 13490495625)) (node (lf 1108019663920054450) (lf 882782499758440460) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 98965375254580)))) (node (node (node (node (lf 1138821) (lf 125356540518500) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 98961147248692) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 25233924200) (lf 7010483405318030360596) (lf 25233924200) (lf 25233924200))) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1116998272918945856) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159665246360) (lf 134701315047462) (lf 123159665246360) (lf 123159665246360)) (node (lf 3293467) (lf 7010483408616565243930) (lf 3293467) (lf 3293467))) (node (node (lf 7748434236364146507923) (lf 1035911484024717336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292327) (lf 1080987063388209210) (lf 12819292327) (lf 12819292327)) (node (lf 1859779) (lf 7453160220494521352200) (lf 1859779) (lf 1859779)) (node (lf 3473749) (lf 999906876395864132) (lf 3473749) (lf 3473749))) (node (node (lf 85232590957989897410068490) (lf 810742496027377708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1026940568519524428) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 8191264170624869285896) (lf 69826572574823) (lf 69826572574823)) (lf 100065759813656))) (node (node (node (lf 872488965) (lf 125351036928011) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 8486403092794760036404) (lf 15369281699) (lf 15369281699)) (node (lf 53331750395977) (lf 1103489670241091596) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248952545) (lf 855765300040679444) (lf 17248952545) (lf 17248952545))) (node (node (lf 9961593097067841011718) (lf 1117024658312331376) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 16040452263) (lf 125356540198996) (lf 16040452263) (lf 16040452263)) (node (lf 120410617757850) (lf 134702925660222) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 7010555469509138186272) (lf 3244331) (lf 3244331))) (node (node (lf 6641530511650192507012) (lf 7379472334386467536924) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2039991) (lf 981890277923520576) (lf 2039991) (lf 2039991)) (node (lf 61029942616135) (lf 6125039683181291503624) (lf 61029942616135) (lf 61029942616135)) (lf 3539301)) (node (node (lf 88521223348365) (lf 94563100737580) (lf 88521223348365) (lf 88521223348365)) (node (lf 109964384813188) (lf 136347898544204) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657386792662138960) (lf 7674512144379207122956) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 83571944439832))) (node (node (node (lf 13221601413) (lf 1117002667811340360) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1080962874132299828) (lf 15503581351) (lf 15503581351)) (node (lf 1080987069898670224) (lf 1103469879702585366) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 8412526029114077249560) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 1117024661198012528) (lf 132504104607917) (lf 132504104607917)) (node (lf 105785658228184424664121374) (lf 5460866824533992112136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 7674728330355460833316) (lf 3359035) (lf 3359035))) (node (node (lf 963870385950048390) (lf 1008906382558887964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 1008916274136842312) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365720846502) (lf 747672309632122888) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 6375596055) (lf 963864884029259820) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 125352782102612) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987)) (lf 94561892663303))) (node (node (node (lf 79791760533807327459983364) (lf 136348770959436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342096881098178570) (lf 1116991672091082804) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 12618104422856248672278) (lf 1103489671583268896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 7453340372176197894166) (lf 3260687) (lf 3260687))) (node (node (lf 7674638256168252833928) (lf 1080947480969297944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 123151745384506) (lf 12282388627) (lf 12282388627)) (node (lf 123710025113761) (lf 6493920521460625080328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211591) (lf 93465468256298) (lf 3211591) (lf 3211591))) (node (node (lf 1253527) (lf 1008892084881031196) (lf 1253527) (lf 1253527)) (node (lf 35738356162593) (lf 1026930674659786824) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040878283) (lf 855758700689211400) (lf 16040878283) (lf 16040878283)) (lf 3408255)) (node (node (lf 123705863938193) (lf 9150620983040286703660) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175202411205714526218) (lf 8855473108646722584676) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523817079) (lf 6124994653782087483412) (lf 8523817079) (lf 8523817079)) (lf 98965375320116))))) (node (node (node (node (node (lf 155653) (lf 98965107228724) (lf 155653) (lf 155653)) (node (lf 1008911880453062808) (lf 100067638198324) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 981897982089117834) (lf 9150666050922397696102) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 13490135177) (lf 123154631229524) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 125356540198970) (lf 1417261) (lf 1417261)) (node (lf 14967038103) (lf 1103473179177041956) (lf 14967038103) (lf 14967038103)) (node (lf 3211543) (lf 7674728322658879438870) (lf 3211543) (lf 3211543))) (node (node (lf 3422740499) (lf 900803493458673688) (lf 3422740499) (lf 3422740499)) (node (lf 169328347856916) (lf 8456339514) (lf 169328347856916) (lf 169328347856916)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 882809985267433534) (lf 3457353) (lf 3457353))) (node (node (lf 1253525) (lf 85770363306012) (lf 1253525) (lf 1253525)) (node (lf 12953575601) (lf 1080973870188331080) (lf 12953575601) (lf 12953575601)) (node (lf 130857723248810) (lf 882780298453483528) (lf 130857723248810) (lf 130857723248810)) (lf 83571943604235))) (node (node (node (lf 1204359) (lf 131953610063883) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1035926877187293236) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 1103496267042521096) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 6493992585651732906004) (lf 2007277) (lf 2007277))) (node (node (lf 81000834017446539126980612) (lf 1117012563684425818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 12214501452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794139) (lf 1103478677137915946) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 936833390257684506) (lf 3195173) (lf 3195173))) (node (node (lf 29139004497941) (lf 8486484142194890063896) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 900825483691229248) (lf 105015642841255) (lf 105015642841255)) (node (lf 1603338648727339076) (lf 6125012661583527231496) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244383) (lf 1071978764487606342) (lf 3244383) (lf 3244383))) (node (node (lf 18143888236565) (lf 100067101327404) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734143692867) (lf 1035951066443415628) (lf 46734143692867) (lf 46734143692867)) (node (lf 16175194343) (lf 5534689831825006821388) (lf 16175194343) (lf 16175194343)) (lf 83572212531224))) (node (node (node (lf 2483134469) (lf 105562445086784) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 981883680853688372) (lf 12148056197) (lf 12148056197)) (node (lf 101553901283135817486237712) (lf 1103469879568367636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 936830091722801172) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 8486204919017992585240) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 1117010367546851414) (lf 62125695672337) (lf 62125695672337)) (node (lf 794701) (lf 134703328591940) (lf 794701) (lf 794701)) (node (lf 3178801) (lf 7674728328156437577760) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 810733699934355484) (lf 1237015) (lf 1237015)) (node (lf 2040001) (lf 1116998268757901376) (lf 2040001) (lf 2040001)) (node (lf 61029808136231) (lf 720650714149552136) (lf 61029808136231) (lf 61029808136231)) (lf 3309929)) (node (node (lf 846764701413228684) (lf 94566456180780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47834058006599) (lf 1080983764853276756) (lf 47834058006599) (lf 47834058006599)) (node (lf 141303419117745) (lf 6051207673089068548108) (lf 141303419117745) (lf 141303419117745)) (lf 85771235573788))) (node (node (node (lf 1105927) (lf 9328820300) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 8486484157588052852788) (lf 11208532105) (lf 11208532105)) (node (lf 14698602707) (lf 1103489670912180246) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 6272631657866327261206) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 100065759150104) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1035933474257109050) (lf 1466419) (lf 1466419)) (node (lf 1008928926708973774) (lf 6124949611188743929864) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309887) (lf 855775193363628070) (lf 3309887) (lf 3309887))) (node (node (lf 18143619751945) (lf 1008892084880883740) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244511) (lf 109959619117128) (lf 35738356244511) (lf 35738356244511)) (node (lf 62129454243913) (lf 6494019600652427411464) (lf 62129454243913) (lf 62129454243913)) (lf 3408249)) (node (node (lf 18143888220177) (lf 1116987273641558060) (lf 18143888220177) (lf 18143888220177)) (node (lf 57729796874309) (lf 131949851967572) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007219) (lf 720652910891106316) (lf 2007219) (lf 2007219)) (lf 1026915282369413164)))) (node (node (node (node (lf 286731) (lf 12214919244) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 981884786405228596) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1103463281693196296) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 6272586620770541846548) (lf 16577781943) (lf 16577781943))) (node (node (lf 221195) (lf 131948912214023) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 12214845498) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101255881) (lf 1103489671851704356) (lf 15101255881) (lf 15101255881)) (node (lf 3326231) (lf 999881586957139990) (lf 3326231) (lf 3326231))) (node (node (lf 12013707411) (lf 83568521478168) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 126450682986554) (lf 12148170901) (lf 12148170901)) (node (lf 15504023779) (lf 6051207670890045292552) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 104460584534078) (lf 3293515) (lf 3293515))) (node (node (lf 1253513) (lf 1035913683047972892) (lf 1253513) (lf 1253513)) (node (lf 17248559265) (lf 125351037141068) (lf 17248559265) (lf 17248559265)) (node (lf 1974509) (lf 882780300735184904) (lf 1974509) (lf 1974509)) (lf 117656804573195))) (node (node (node (lf 1335435) (lf 109960491499578) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 8043645206227906461748) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 1103463281961631756) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 8191102047635353419796) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6346382602072256233604) (lf 1117015862219309152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 126456051843148) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066955) (lf 1103489672657010736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 7231871362397781671968) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 8855464059666025971736) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 105558754033728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099008066820260036) (lf 7231817306008113594376) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375457)) (node (node (lf 18143888187405) (lf 981884785868357676) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1035953265466703948) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023)) (lf 1008889888743620632))) (node (node (node (lf 4630814725) (lf 1116998270033264704) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1080962874132234292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353743) (lf 1103478675661520916) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260675) (lf 999880488116797460) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 774702703892070424) (lf 1695919) (lf 1695919)) (node (lf 1369155863667154960) (lf 1080987068085960800) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 630813) (lf 134706147213382) (lf 630813) (lf 630813)) (node (lf 3326257) (lf 87967910117408) (lf 3326257) (lf 3326257))) (node (node (lf 84023517438318590189256710) (lf 8855247889082935050268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 8486484164185122619456) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526567) (lf 738665110377365512) (lf 131407143526567) (lf 131407143526567)) (lf 3260783)) (node (node (lf 2214846487) (lf 8043645201829859950636) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1035951066443415636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445818464107209818288) (lf 7231799293808627335180) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 85770967351324))) (node (node (node (lf 581639) (lf 123154362794060) (lf 581639) (lf 581639)) (node (lf 1450149) (lf 8486529193584326639668) (lf 1450149) (lf 1450149)) (node (lf 14698569875) (lf 1103512760656707606) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7674593214670058078230) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 1026920780799967256) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 1008916274136809530) (lf 3959840803) (lf 3959840803)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 999890383050162214) (lf 3440961) (lf 3440961))) (node (node (lf 1261025489527668744) (lf 900805692481929244) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1432213954964701214) (lf 1117002666804412488) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 66527500738633) (lf 7453250292487068925960) (lf 66527500738633) (lf 66527500738633)) (lf 3506553)) (node (node (lf 53330676293657) (lf 1116987273641623596) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101532530700077006856) (lf 9150666042126304673878) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795)) (lf 100067638861876)))) (node (node (node (node (lf 548899) (lf 12214501387) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1080963978207559732) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 7453178241490100633620) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269899) (lf 136347495596043) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1026926280371372096) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101141145) (lf 1103478676869480486) (lf 15101141145) (lf 15101141145)) (node (lf 3195163) (lf 6051252716781923729434) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 1116976278525280280) (lf 14161207443) (lf 14161207443)) (node (lf 12819292339) (lf 1026938369496236090) (lf 12819292339) (lf 12819292339)) (node (lf 1892579) (lf 7010438362724686807048) (lf 1892579) (lf 1892579)) (node (lf 3244369) (lf 107759119417412) (lf 3244369) (lf 3244369))) (node (node (lf 85231410240267290920763402) (lf 8486484144393913319452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 8456405068) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 999873890375745544) (lf 16175177901) (lf 16175177901)) (lf 774702707851493400))) (node (node (node (lf 1597603) (lf 5637619723) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 8043681235024925491252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040845519) (lf 1103473177566429196) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884026638398) (lf 7674638249566820237332) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 647185) (lf 1117019160485757030) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 117659958689876) (lf 12819226795) (lf 12819226795)) (node (lf 122060489244874) (lf 1103503966308384816) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326247) (lf 8191102054232423186464) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 9150666008041444212760) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581239) (lf 1035933474257207360) (lf 1581239) (lf 1581239)) (node (lf 1099008066820014244) (lf 8191047997842755108872) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391845)) (node (node (lf 88521223397517) (lf 1116992774689718316) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 1080990361923141708) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457)) (lf 1080947482513244184))) (node (node (node (lf 13221568645) (lf 109960491597896) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368157466630) (lf 1008905279020630068) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 132506252353681) (lf 134700107366420) (lf 132506252353681) (lf 132506252353681)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 7379508360984463310872) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 125356540412004) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451415) (lf 1103512764549021776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 7674701308757696561188) (lf 3424565) (lf 3424565))) (node (node (lf 963853893275631750) (lf 864791194482769948) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414162721943142426) (lf 1035933475868033088) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130857387704486) (lf 6272640657369000624136) (lf 130857387704486) (lf 130857387704486)) (lf 3408241)) (node (node (lf 4228112411) (lf 8486403088396713525292) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1035953265466703956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 5903651734897633214476) (lf 974899) (lf 974899)) (lf 1116978478823964700))) (node (node (node (lf 1122313) (lf 131950455947340) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 9150620987438333214772) (lf 96768164659336) (lf 96768164659336)) (node (lf 1761367) (lf 1103473178908606496) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 7674611229068567592982) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 83568521330712) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 109959619084346) (lf 12148170915) (lf 12148170915)) (node (lf 15101321425) (lf 630578721601978376) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 999890383721447462) (lf 3178821) (lf 3178821))) (node (node (lf 10805780631) (lf 900805695837372444) (lf 10805780631) (lf 10805780631)) (node (lf 105565935550638) (lf 8486529204579442917448) (lf 105565935550638) (lf 105565935550638)) (node (lf 13282196226605860044872) (lf 7453277314084833198088) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3416479)) (node (node (lf 87046201075363972919787536) (lf 1008900882987483180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027399305) (lf 8855473106447699329120) (lf 14027399305) (lf 14027399305)) (node (lf 2040053) (lf 936825693676290060) (lf 2040053) (lf 2040053)) (lf 98961684070407)))) (node (node (node (node (lf 1204357) (lf 126456051843079) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 98961684119604) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 1103486371437723656) (lf 7449747535) (lf 7449747535)) (node (lf 2105593) (lf 7231844334202947633172) (lf 2105593) (lf 2105593))) (node (node (lf 24740957921293) (lf 1080981567373705302) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 105565331112000) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354475983000) (lf 1103492970520854566) (lf 136354475983000) (lf 136354475983000)) (node (lf 3326235) (lf 720660607472500762) (lf 3326235) (lf 3326235))) (node (node (lf 1220629) (lf 1080947480969510936) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 1035953265466703930) (lf 12819292311) (lf 12819292311)) (node (lf 1859747) (lf 7674521149379438624776) (lf 1859747) (lf 1859747)) (node (lf 3490133) (lf 999913472794427462) (lf 3490133) (lf 3490133))) (node (node (lf 120407060603027) (lf 810742496564248620) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1080983764853276748) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574799) (lf 909801898499457032) (lf 69826572574799) (lf 69826572574799)) (lf 900803497686532120))) (node (node (node (lf 1409359877) (lf 136348770959418) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 8855337974269622157364) (lf 99517413499043) (lf 99517413499043)) (node (lf 62127843418185) (lf 134699570216972) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952513) (lf 882786895523250196) (lf 17248952513) (lf 17248952513))) (node (node (lf 1187979) (lf 136348771008632) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 126456051843156) (lf 16040583343) (lf 16040583343)) (node (lf 999919527894007962) (lf 1103496270666399806) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 855771894828744736) (lf 3260715) (lf 3260715))) (node (node (lf 702645114753925252) (lf 774704902915325980) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581237) (lf 1008911876090396736) (lf 1581237) (lf 1581237)) (node (lf 61029942616103) (lf 7010483398720960593928) (lf 61029942616103) (lf 61029942616103)) (lf 3359079)) (node (node (lf 103914654638221) (lf 94563637608492) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026930679425286276) (lf 1035945568885194836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657386792662138928) (lf 8191020978444014092300) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 810733703893778460))) (node (node (node (lf 11074183301) (lf 1117002668079775816) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 1116991671688134708) (lf 15503646887) (lf 15503646887)) (node (lf 8855446076609906933904) (lf 1103472078725873686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178761) (lf 7231844335302459260950) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 8486313005409049673752) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 131953610178672) (lf 12953460881) (lf 12953460881)) (node (lf 123710025195735) (lf 5534653800828964536328) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391803) (lf 936838887815823396) (lf 3391803) (lf 3391803))) (node (node (lf 1253401) (lf 1080963976596946972) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 1026930672914759752) (lf 12685058205) (lf 12685058205)) (node (lf 62129454243941) (lf 7453232278088559411208) (lf 62129454243941) (lf 62129454243941)) (lf 3359091)) (node (node (lf 6375858207) (lf 1008900880974053420) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1080990361923141716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 693631313126834188) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900814488306286599))) (node (node (node (lf 9740205138888510980100) (lf 117656804573268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1342104577679573002) (lf 12214435898) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 12618104419007622332438) (lf 134700912394272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 7674701301061115166742) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 864774696976515096) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 125351037075514) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 17248821457) (lf 7010429355525432049672) (lf 17248821457) (lf 17248821457)) (node (lf 3227975) (lf 855780693203468336) (lf 3227975) (lf 3227975))) (node (node (lf 88520954912905) (lf 1026906483658948636) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 8855473093253559795784) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040878251) (lf 7453340364479616499720) (lf 16040878251) (lf 16040878251)) (lf 3441023)) (node (node (lf 123708011454621) (lf 1035922480751755308) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175256455500754599946) (lf 9150621013826612281444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147495) (lf 6272568606372032331796) (lf 8121147495) (lf 8121147495)) (lf 963869285364187188))))) (node (node (node (node (node (lf 286725) (lf 12214919226) (lf 286725) (lf 286725)) (node (lf 1008911880453030032) (lf 864791196093382708) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535388921925) (lf 1117019159881777254) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 675621314945531924) (lf 16712130791) (lf 16712130791))) (node (node (lf 7379382255801213173892) (lf 125353386082388) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 126456051843130) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577650839) (lf 1103475378200330276) (lf 16577650839) (lf 16577650839)) (node (lf 3227927) (lf 8191237156723686408214) (lf 3227927) (lf 3227927))) (node (node (lf 3422773267) (lf 900803493995544600) (lf 3422773267) (lf 3422773267)) (node (lf 1387137825643986964) (lf 119852807913530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7674728344649111994430) (lf 3195211) (lf 3195211))) (node (node (lf 10805780617) (lf 981870486714220572) (lf 10805780617) (lf 10805780617)) (node (lf 12953575585) (lf 1117002667207360584) (lf 12953575585) (lf 12953575585)) (node (lf 130857723052202) (lf 7453367386077380771848) (lf 130857723052202) (lf 130857723052202)) (lf 12214919179))) (node (node (node (lf 1335431) (lf 131953610285168) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 7379562419573154644020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 1103503963624030216) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 7453223277486374420500) (lf 2007229) (lf 2007229))) (node (node (lf 86321394720901) (lf 1026943869403299936) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 119858981978188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376087579) (lf 1103496269324222506) (lf 6376087579) (lf 6376087579)) (node (lf 3227941) (lf 6125057710773940551712) (lf 3227941) (lf 3227941))) (node (node (lf 46731190542357) (lf 8855446045267516456984) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 900825484228100160) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603338648727339044) (lf 6272586614173472079880) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277151) (lf 1071978764487688286) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 864791195556511788) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 1080987063388209228) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175194319) (lf 5682263784414951669772) (lf 16175194319) (lf 16175194319)) (lf 963853892201398296))) (node (node (node (lf 4630618117) (lf 963875882433953856) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 1008905279020564532) (lf 15369412773) (lf 15369412773)) (node (lf 101553901350691461298454544) (lf 1103472078591655956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195139) (lf 999880487445512212) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 8855139800492854706200) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 117659959017558) (lf 62126769446929) (lf 62126769446929)) (node (lf 794653) (lf 134704133701702) (lf 794653) (lf 794653)) (node (lf 3211569) (lf 8191237162221244547104) (lf 3211569) (lf 3211569))) (node (node (lf 47830433718291) (lf 810733700471226396) (lf 47830433718291) (lf 47830433718291)) (node (lf 2039961) (lf 105561572671552) (lf 2039961) (lf 2039961)) (node (lf 108203214782563847118798918) (lf 6272631650169745866760) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342697)) (node (node (lf 846763051944411276) (lf 7379562415175108132908) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 1117012562409111636) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153054011731837136) (lf 6124994649384040972300) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 85770967285788))) (node (node (node (lf 73735) (lf 117656804573260) (lf 73735) (lf 73735)) (node (lf 1450151) (lf 8855419039062914973748) (lf 1450151) (lf 1450151)) (node (lf 14430134467) (lf 134700241305622) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 864791194214334488) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 105561572507706) (lf 3959857203) (lf 3959857203)) (node (lf 123160269373646) (lf 6272523563778688778248) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 855775195645329446) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685140) (lf 7379562406379015110684) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956091) (lf 1026930672914825288) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500755017) (lf 7010528434717234380808) (lf 66527500755017) (lf 66527500755017)) (lf 3424633)) (node (node (lf 35736342732825) (lf 94566456328236) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120437257) (lf 136347898544212) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7453205258689818394636) (lf 2023651) (lf 2023651)) (lf 1116987274648551468)))) (node (node (node (node (lf 548875) (lf 12214435851) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 1008906384169500724) (lf 3422871587) (lf 3422871587)) (node (lf 5436448837) (lf 1103464381204840456) (lf 5436448837) (lf 5436448837)) (node (lf 16577650871) (lf 6493947549655459119124) (lf 16577650871) (lf 16577650871))) (node (node (lf 352267) (lf 131950455947348) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 105565330702400) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711950551) (lf 134701180829732) (lf 16711950551) (lf 16711950551)) (node (lf 3490073) (lf 82470351978518) (lf 3490073) (lf 3490073))) (node (node (lf 14161191059) (lf 1026904284635693080) (lf 14161191059) (lf 14161191059)) (node (lf 12685058197) (lf 131948912214074) (lf 12685058197) (lf 12685058197)) (node (lf 1876195) (lf 6124994647185017716744) (lf 1876195) (lf 1876195)) (node (lf 3342667) (lf 936853183077679166) (lf 3342667) (lf 3342667))) (node (node (lf 1269787) (lf 1080949679992766492) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 126450682986572) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941733) (lf 8781532959386884407304) (lf 1941733) (lf 1941733)) (lf 126452897726475))) (node (node (node (lf 1597579) (lf 5100748811) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 8486367063997741006900) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040730831) (lf 1103464381473275916) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640414) (lf 765693305211404308) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 702640716170477700) (lf 1035953267681312868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243183) (lf 131953610063948) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066907) (lf 134701986136112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 747685503771656224) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 9150611964845915668504) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953510069) (lf 981890277923455040) (lf 12953510069) (lf 12953510069)) (node (lf 1099008066820260004) (lf 693629114103578632) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3514795)) (node (node (lf 2214830101) (lf 1026920782142144556) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 1080989262411497548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080995317645164718) (lf 6272559594774731063308) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026904286984699928))) (node (node (node (lf 9463472261) (lf 109960223096904) (lf 9463472261) (lf 9463472261)) (node (lf 161630826807302) (lf 1116991671688069172) (lf 161630826807302) (lf 161630826807302)) (node (lf 132506252353737) (lf 1103489670777962516) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293443) (lf 6125012669280108625942) (lf 3293443) (lf 3293443))) (node (node (lf 927837190414745734) (lf 8855211858086892765208) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953460911) (lf 1035953270835429476) (lf 12953460911) (lf 12953460911)) (node (lf 1826911) (lf 1103496271471706186) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 747687705076613156) (lf 3195187) (lf 3195187))) (node (node (lf 10256777031044749778950) (lf 9150395794262824747036) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1414164371814629418) (lf 8855419045659984740416) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805726941351) (lf 7453223270889304653832) (lf 135805726941351) (lf 135805726941351)) (lf 3285391)) (node (node (lf 4228128799) (lf 8486367059599694495788) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1080987063388209236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153054011731607728) (lf 675616914617319436) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 85767544340491))) (node (node (node (lf 1122439) (lf 123154631229516) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 8855464075059188760628) (lf 11879620745) (lf 11879620745)) (node (lf 5704933397) (lf 1103478676064174106) (lf 5704933397) (lf 5704933397)) (node (lf 3260685) (lf 8191102048734865047574) (lf 3260685) (lf 3260685))) (node (node (lf 10805715081) (lf 1080963976328511512) (lf 10805715081) (lf 10805715081)) (node (lf 3959840787) (lf 1026930672914726970) (lf 3959840787) (lf 3959840787)) (node (lf 53332689952801) (lf 630578719320277000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473729) (lf 91266445000742) (lf 3473729) (lf 3473729))) (node (node (lf 84122774184073) (lf 900805693018800156) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 109959619182664) (lf 105565935550638) (lf 105565935550638)) (node (lf 66528037642313) (lf 8191120055436793167880) (lf 66528037642313) (lf 66528037642313)) (lf 3539321)) (node (node (lf 87045020344130017658339344) (lf 94566456393772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399365) (lf 1080981566769725526) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763)) (lf 98965106671668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659959091286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1116992775226589236) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 6125039689778361270292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1400971) (lf 136348770959444) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 1035933479626129472) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711950489) (lf 1103486373450989606) (lf 16711950489) (lf 16711950489)) (node (lf 3244315) (lf 6272613645666841002010) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 83571340050456) (lf 12013756563) (lf 12013756563)) (node (lf 12282388647) (lf 1026940568519524410) (lf 12282388647) (lf 12282388647)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 8191291225207982391364) (lf 3342673) (lf 3342673))) (node (node (lf 85232590831888008332066826) (lf 1008892086894460956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1035945568885194828) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 74773770584072) (lf 15906676909) (lf 15906676909)) (lf 810731504870522904))) (node (node (node (lf 7158066364012550996100) (lf 9328820282) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 8265042163909842763828) (lf 11611185315) (lf 11611185315)) (node (lf 1712209) (lf 1103475376589717516) (lf 1712209) (lf 1712209)) (node (lf 17249018097) (lf 855765297758978068) (lf 17249018097) (lf 17249018097))) (node (node (lf 253963) (lf 1117019160754192486) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 119858981978196) (lf 16040452267) (lf 16040452267)) (node (lf 122060489244826) (lf 134701986414640) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 747685506053357600) (lf 3162411) (lf 3162411))) (node (node (lf 99516339658901) (lf 1080947481909264408) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953510041) (lf 1080969471202000960) (lf 12953510041) (lf 12953510041)) (node (lf 1892455) (lf 693629116385280008) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 86322065875085) (lf 100067101884460) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 1117019159478976588) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856716849) (lf 666609715362562060) (lf 62129856716849) (lf 62129856716849)) (lf 1116976279532273688))) (node (node (node (lf 10000375941) (lf 981894678989979720) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 1026919677798547508) (lf 12282290339) (lf 12282290339)) (node (lf 1008921229322158224) (lf 1103512760522489876) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3482023) (lf 6051252714582900473878) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 810731500911099928) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 1080990366620844134) (lf 16174686381) (lf 16174686381)) (node (lf 69825364418639) (lf 134705073422430) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 855774096133701668) (lf 3473717) (lf 3473717))) (node (node (lf 7896026202252887867526) (lf 100066027733020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 9150666030031676768320) (lf 12953559213) (lf 12953559213)) (node (lf 135255434215590) (lf 7010510420318724866056) (lf 135255434215590) (lf 135255434215590)) (lf 3441009)) (node (node (lf 6375596059) (lf 900814491930394668) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1080989262411497556) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091)) (lf 100067101212679))) (node (node (node (lf 40133852209157) (lf 136348502523980) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 1035926878798266420) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 1103475377931894816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 7674638250666331865110) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 1008889885857628184) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 5637767226) (lf 12148170899) (lf 12148170899)) (node (lf 17248821471) (lf 5903624711100845686792) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 8781650069469870669862) (lf 3195205) (lf 3195205))) (node (node (lf 10805780631) (lf 85767544733724) (lf 10805780631) (lf 10805780631)) (node (lf 12819284142) (lf 8855464086054305038408) (lf 12819284142) (lf 12819284142)) (node (lf 16040960227) (lf 792708308187611144) (lf 16040960227) (lf 16040960227)) (lf 3359103)) (node (node (lf 123705863938201) (lf 9150611975841031946284) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362699776136) (lf 9150666047623862812768) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007269) (lf 76972793839628) (lf 2007269) (lf 2007269)) (lf 98965106884660)))) (node (node (node (node (lf 1335429) (lf 126456052113510) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 981883680853540916) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 720657308937617428) (lf 2105589) (lf 2105589))) (node (node (lf 42334217805837) (lf 1117010364392734806) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 109963377213512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136353804779672) (lf 1103496269055787046) (lf 136353804779672) (lf 136353804779672)) (node (lf 3178785) (lf 747682205236772890) (lf 3178785) (lf 3178785))) (node (node (lf 29138736029715) (lf 1116976278525345816) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577454263) (lf 1080989262411497530) (lf 16577454263) (lf 16577454263)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 114356189265990) (lf 3539285) (lf 3539285))) (node (node (lf 85772310036618) (lf 8043591158634331406380) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235375299) (lf 1117012562409111628) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 936823496263729160) (lf 69826438291535) (lf 69826438291535)) (lf 83571944030232))) (node (node (node (lf 2483101701) (lf 900825487919087680) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 9150485879449511854132) (lf 12148121765) (lf 12148121765)) (node (lf 62128917192781) (lf 1103496267310956556) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248821441) (lf 7453367392674450538516) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187975) (lf 7084252369413516525592) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 131953610063956) (lf 1450033) (lf 1450033)) (node (lf 745557) (lf 134702925938750) (lf 745557) (lf 745557)) (node (lf 3309867) (lf 7674701306558673305632) (lf 3309867) (lf 3309867))) (node (node (lf 810733705035423890) (lf 774704903452196892) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482905) (lf 1026926274868314176) (lf 1482905) (lf 1482905)) (node (lf 57731273252903) (lf 7231844327605877866504) (lf 57731273252903) (lf 57731273252903)) (lf 3457383)) (node (node (lf 103914386137229) (lf 981879282807029804) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 1080981565829988436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657386792259289136) (lf 666609717644263436) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 810733704162213916))) (node (node (node (lf 13221666949) (lf 109960223506504) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 98964502904884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 1103473178237517846) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 720658408449245206) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 8855247886883911794712) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 136351656689784) (lf 16174817457) (lf 16174817457)) (node (lf 123710025195727) (lf 5682227753418909384712) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 999889283538534436) (lf 3440955) (lf 3440955))) (node (node (lf 18143619768341) (lf 900805692213379100) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992669) (lf 1035937872303718472) (lf 12684992669) (lf 12684992669)) (node (lf 66527500755045) (lf 7674593206973476683784) (lf 66527500755045) (lf 66527500755045)) (lf 3391859)) (node (node (lf 1318945) (lf 1026915279751970860) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 1117019159478976596) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023669) (lf 6125039685380314759180) (lf 2023669) (lf 2023669)) (lf 94563100622855))) (node (node (node (lf 9740205143287027277830) (lf 117657073008724) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745468587) (lf 12214501434) (lf 11745468587) (lf 11745468587)) (node (lf 14967038163) (lf 1103496268653133856) (lf 14967038163) (lf 14967038163)) (node (lf 3326223) (lf 8191210135125922136086) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 8412580072309605793816) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 126450682921018) (lf 1482805) (lf 1482805)) (node (lf 15101206689) (lf 7231790284410349322248) (lf 15101206689) (lf 15101206689)) (node (lf 3260743) (lf 882802290967740464) (lf 3260743) (lf 3260743))) (node (node (lf 10805780629) (lf 1035913683047907356) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028256) (lf 9150620998433449492552) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040681643) (lf 7674701293364533772296) (lf 16040681643) (lf 16040681643)) (lf 3473791)) (node (node (lf 123708011454609) (lf 9150666019036560490540) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198019) (lf 1035953267077333092) (lf 13893198019) (lf 13893198019)) (node (lf 8121147479) (lf 6493929535256949604372) (lf 8121147479) (lf 8121147479)) (lf 1035926879402246196))))) (node (node (node (node (node (lf 548869) (lf 12214951994) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 100067638345780) (lf 2617548835) (lf 2617548835)) (node (lf 5436448843) (lf 1117024657439916144) (lf 5436448843) (lf 5436448843)) (node (lf 16712130775) (lf 5903651739295679725588) (lf 16712130775) (lf 16712130775))) (node (node (lf 1138699) (lf 126452897726548) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 131953610063930) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653068439) (lf 1103478676735262756) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 882787997316579350) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 8412616101106624823320) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 123151745450042) (lf 169328347742228) (lf 169328347742228)) (node (lf 6778806339) (lf 5682272789415183171592) (lf 6778806339) (lf 6778806339)) (node (lf 3244363) (lf 882809987549134910) (lf 3244363) (lf 3244363))) (node (node (lf 10805780617) (lf 1008892084881096732) (lf 10805780617) (lf 10805780617)) (node (lf 106115691323553) (lf 119852807913548) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757540335786) (lf 7674728314962298044424) (lf 129757540335786) (lf 129757540335786)) (lf 9060319243))) (node (node (node (lf 1597575) (lf 136351656796280) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 864790089602433076) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 134699302060040) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 7674584206371291693076) (lf 1941693) (lf 1941693))) (node (node (lf 95118293082253) (lf 1035951068658057312) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 123157516910668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521051) (lf 134701583761450) (lf 6107521051) (lf 6107521051)) (node (lf 3309861) (lf 7010501426313609642016) (lf 3309861) (lf 3309861))) (node (node (lf 29138736029701) (lf 1008889887871205400) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505322663) (lf 8412616123096857378880) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603336999258325028) (lf 6493947543058389352456) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163)) (node (node (lf 2214830107) (lf 100067101474860) (lf 2214830107) (lf 2214830107)) (node (lf 46734412161093) (lf 1117015860944044108) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194287) (lf 5903624713299868942348) (lf 16175194287) (lf 16175194287)) (lf 981868290710913048))) (node (node (node (lf 2483200005) (lf 1008911878976176192) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 1026919677798481972) (lf 15369281669) (lf 15369281669)) (node (lf 123709085573321) (lf 1103473178103300116) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 81370840350740) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 9150287705672744402968) (lf 1433735) (lf 1433735)) (node (lf 1369129474381414416) (lf 1026940574022533210) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 696397) (lf 134705073340486) (lf 696397) (lf 696397)) (node (lf 3244337) (lf 882793494874718240) (lf 3244337) (lf 3244337))) (node (node (lf 47830836387863) (lf 8412526031313100505116) (lf 47830836387863) (lf 47830836387863)) (node (lf 1116998272919437464) (lf 963875881829974080) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 108203214782563847118798886) (lf 6493992579054663139336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162479)) (node (node (lf 846764701413179532) (lf 864785691555921964) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56630687883331) (lf 119855223881812) (lf 56630687883331) (lf 56630687883331)) (node (lf 1153054011731837104) (lf 6272568601973985820684) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 85771235721244))) (node (node (node (lf 188423) (lf 117657073008716) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 8855446060660679245876) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 1103496267982045206) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 738672806958759958) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 100065759297560) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 109956263641146) (lf 3557187619) (lf 3557187619)) (node (lf 123160269340878) (lf 6493884492663606050824) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375425) (lf 909818389160575014) (lf 3375425) (lf 3375425))) (node (node (lf 1261021641035644936) (lf 864776895462899740) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956063) (lf 1035937872303784008) (lf 69823350956063) (lf 69823350956063)) (node (lf 66528037642341) (lf 7231889363602151653384) (lf 66528037642341) (lf 66528037642341)) (lf 3449251)) (node (node (lf 53328528777233) (lf 1008900880974118956) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729259970569) (lf 8855446079352376918102) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 7010501415318493364236) (lf 2023635) (lf 2023635)) (lf 1116987274916986924)))) (node (node (node (node (lf 286739) (lf 12214952012) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 1026920782679015476) (lf 6644097059) (lf 6644097059)) (node (lf 44535388872717) (lf 1103466580228128776) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117028512710705334) (lf 7010456383720266088468) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 614411) (lf 131948912214027) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 105565330767936) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101255833) (lf 1103496268921569316) (lf 15101255833) (lf 15101255833)) (node (lf 3522841) (lf 936831192845123606) (lf 3522841) (lf 3522841))) (node (node (lf 10403111059) (lf 1035911484024651800) (lf 10403111059) (lf 10403111059)) (node (lf 12148056213) (lf 136347495596090) (lf 12148056213) (lf 12148056213)) (node (lf 15369789635) (lf 6272568599774962565128) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 936856480001867844) (lf 3178833) (lf 3178833))) (node (node (lf 50031738724379) (lf 1116978477548601372) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 131948912214092) (lf 1597507) (lf 1597507)) (node (lf 1941677) (lf 909801896486158344) (lf 1941677) (lf 1941677)) (lf 702645113813434392))) (node (node (node (lf 1335443) (lf 9328754746) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 900818886621462580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 1103469879031496716) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 7674611227969055965204) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 774698310208405636) (lf 1117018060974129252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 136351656640588) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 1103492971191943216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7453232291282698944544) (lf 3260711) (lf 3260711))) (node (node (lf 83417800140907063963435012) (lf 1026904286380720152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499317) (lf 1008911876090331200) (lf 1499317) (lf 1499317)) (node (lf 1099004218327990436) (lf 7453178234893030866952) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539297)) (node (node (lf 1946329101) (lf 1035927981396901932) (lf 1946329101) (lf 1946329101)) (node (lf 97926090784102505085681668) (lf 1117018059967332428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385)) (lf 1026904287253135384))) (node (node (node (lf 10000343173) (lf 109960491532360) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368157466630) (lf 98964502839348) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 123709085524113) (lf 134700107087892) (lf 123709085524113) (lf 123709085524113)) (node (lf 3318163) (lf 7010456384819777716246) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 9150359763266782461976) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1080989267109216356) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701911) (lf 134703731245130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 7010555471708161441828) (lf 3375413) (lf 3375413))) (node (node (lf 10256777031044682629126) (lf 810733703289798684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629402) (lf 8486529200181396406336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135255904018658) (lf 8191093033839028895752) (lf 135255904018658) (lf 135255904018658)) (lf 3309935)) (node (node (lf 6375612447) (lf 900814488574951468) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 1117015860944044116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153054011597390000) (lf 7674521151578461880332) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 85771235786780))) (node (node (node (lf 1237127) (lf 125353386082380) (lf 1237127) (lf 1237127)) (node (lf 1351817) (lf 9150611980239078457396) (lf 1351817) (lf 1351817)) (node (lf 5704818709) (lf 134700510019610) (lf 5704818709) (lf 5704818709)) (node (lf 3293453) (lf 747680008495218710) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 100065759707160) (lf 11879456905) (lf 11879456905)) (node (lf 11289668610479358230546) (lf 1035937872303685690) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6510223393) (lf 7453115184498247565320) (lf 6510223393) (lf 6510223393)) (node (lf 3522881) (lf 8191264187117543702566) (lf 3522881) (lf 3522881))) (node (node (lf 10268893333) (lf 8265042150715703230492) (lf 10268893333) (lf 10268893333)) (node (lf 12886466742) (lf 8855401035659521736776) (lf 12886466742) (lf 12886466742)) (node (lf 13282196226605860044900) (lf 7231916385199915925512) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 8412697176895033917484) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455598217) (lf 8486529217773582450784) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 855760901994168332) (lf 1728691) (lf 1728691)) (lf 98961147199499)))) (node (node (node (node (lf 1106053) (lf 123157517230176) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 900818886352912436) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 1103475376321282056) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 6272613642368306118676) (lf 25233924214) (lf 25233924214))) (node (node (lf 1663115) (lf 9060728916) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 1080969475899916352) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354475983048) (lf 1103489671985922086) (lf 136354475983048) (lf 136354475983048)) (node (lf 3277083) (lf 6493974574551758274586) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 1026904284635758616) (lf 14161240211) (lf 14161240211)) (node (lf 12282388631) (lf 1080983764853276730) (lf 12282388631) (lf 12282388631)) (node (lf 15504007331) (lf 675614715594063880) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 936856481612562500) (lf 3391829) (lf 3391829))) (node (node (lf 85232590957989897477251082) (lf 7379508371979579588652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 1117010363385823308) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 1071931485487415304) (lf 1957999) (lf 1957999)) (lf 810731505138958360))) (node (node (node (lf 1089541) (lf 117656804573242) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 8412616116499787612212) (lf 12148056227) (lf 12148056227)) (node (lf 53331750412361) (lf 1103478675124649996) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018081) (lf 7453340371076686266388) (lf 17249018081) (lf 17249018081))) (node (node (lf 647199) (lf 1117024657037197319) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 123157516910676) (lf 12819226791) (lf 12819226791)) (node (lf 122060489179290) (lf 1103512762401538096) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 8781397864592202580000) (lf 3195179) (lf 3195179))) (node (node (lf 99516339626117) (lf 819749700650762268) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499289) (lf 1116998268757835840) (lf 1499289) (lf 1499289)) (node (lf 57731273482279) (lf 6051252706886319079432) (lf 57731273482279) (lf 57731273482279)) (lf 3457381)) (node (node (lf 103914386186389) (lf 900814488306401324) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357748953282) (lf 1117024657037197388) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454063665) (lf 7453151215494289850380) (lf 62129454063665) (lf 62129454063665)) (lf 1116976279800709144))) (node (node (node (lf 11074117765) (lf 1026930675263766600) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 1035926877187506228) (lf 15503515811) (lf 15503515811)) (node (lf 1080978823360086160) (lf 1103466581167652886) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3514795) (lf 6125039690877872898070) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 810731501447970840) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 126456052039782) (lf 106114751766673) (lf 106114751766673)) (node (lf 105784551419033653416149022) (lf 134706147213416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 882795691616272420) (lf 3522869) (lf 3522869))) (node (node (lf 963870386017198214) (lf 100066027798556) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559197) (lf 109956800544840) (lf 12953559197) (lf 12953559197)) (node (lf 135255904018598) (lf 7231871349203642138632) (lf 135255904018598) (lf 135255904018598)) (lf 3457393)) (node (node (lf 4228112407) (lf 94563637755948) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1117018059967332436) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059)) (lf 100067101990956))) (node (node (node (lf 9739988966106397196292) (lf 136347495530507) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520700901422022666) (lf 9150666023434607001652) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12618104422856248672326) (lf 1103478676466827296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 855766397270605846) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 1026904284635545624) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 119852807847994) (lf 12282388643) (lf 12282388643)) (node (lf 15101321377) (lf 6124985639985762959368) (lf 15101321377) (lf 15101321377)) (node (lf 3162439) (lf 936842186350706730) (lf 3162439) (lf 3162439))) (node (node (lf 10268893321) (lf 981870486714155036) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 16040960203) (lf 7231979435594699227144) (lf 16040960203) (lf 16040960203)) (lf 3383707)) (node (node (lf 106113677893777) (lf 1026915281496997932) (lf 106113677893777) (lf 106113677893777)) (node (lf 99739700883462732043010058) (lf 1080987064327864416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221)) (lf 98961684070411)))) (node (node (node (node (lf 1597573) (lf 126456052146278) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1008905279020417076) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 134699301781512) (lf 6375989323) (lf 6375989323)) (node (lf 2105581) (lf 7453205263087864905748) (lf 2105581) (lf 2105581))) (node (node (lf 80999653353768227677749252) (lf 1117010364661170262) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 109963377279048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1117015867253129368) (lf 134701315325990) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244321) (lf 8191102050933888303130) (lf 3244321) (lf 3244321))) (node (node (lf 46730922074131) (lf 83571340115992) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282290327) (lf 1117018059967332410) (lf 12282290327) (lf 12282290327)) (node (lf 57731139264549) (lf 675614717875765256) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359063) (lf 1071971067906097222) (lf 3359063) (lf 3359063))) (node (node (lf 119857170497674) (lf 9150395803058917769260) (lf 119857170497674) (lf 119857170497674)) (node (lf 1017928978064244931) (lf 119855223881804) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1648379043718676558) (lf 999873891047030792) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 83567984181259))) (node (node (node (lf 4630585349) (lf 105562176585792) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 900818889976905780) (lf 11611185285) (lf 11611185285)) (node (lf 53331750363153) (lf 134699570495500) (lf 53331750363153) (lf 53331750363153)) (node (lf 1157561459784024256) (lf 7674728321559367811092) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1433745) (lf 7379400274593406222360) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 136351656640596) (lf 35737416605713) (lf 35737416605713)) (node (lf 745549) (lf 134703328313412) (lf 745549) (lf 745549)) (node (lf 3391789) (lf 855771897110446112) (lf 3391789) (lf 3391789))) (node (node (lf 810731505810817156) (lf 9150359765465805717532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2039989) (lf 1035933474257272896) (lf 2039989) (lf 2039989)) (node (lf 61029808365607) (lf 720650711867850760) (lf 61029808365607) (lf 61029808365607)) (lf 3178857)) (node (node (lf 720662262378037388) (lf 1035922479140782124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357547602052) (lf 1117010363385823316) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507191877809) (lf 8781316788803793485836) (lf 132507191877809) (lf 132507191877809)) (lf 100066028216348))) (node (node (node (lf 13221798021) (lf 5637767175) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 8855401024664405458996) (lf 11879637157) (lf 11879637157)) (node (lf 5704933443) (lf 1103475377260806166) (lf 5704933443) (lf 5704933443)) (node (lf 3227913) (lf 720658410730946582) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 9150395792063801491480) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 900825483422728250) (lf 16174686353) (lf 16174686353)) (node (lf 123710025162959) (lf 5903588682303826657288) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 90166933372964) (lf 3522875) (lf 3522875))) (node (node (lf 13745439023113) (lf 85767007715356) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044384964764) (lf 1080973869248512072) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 57731273498697) (lf 8191102041038283653128) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 35736342749209) (lf 1035922479140929580) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453641) (lf 126452293746772) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 6272613637970259607564) (lf 2007267) (lf 2007267)) (lf 94563100622859))) (node (node (node (lf 13490004101) (lf 119856096297044) (lf 13490004101) (lf 13490004101)) (node (lf 11611234467) (lf 119858981978170) (lf 11611234467) (lf 11611234467)) (node (lf 14430134423) (lf 134700912672800) (lf 14430134423) (lf 14430134423)) (node (lf 3195157) (lf 855766399552307222) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 8855301930079440338968) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 131948912148538) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248821409) (lf 666607516339306504) (lf 17248821409) (lf 17248821409)) (node (lf 3293511) (lf 936845484885590064) (lf 3293511) (lf 3293511))) (node (node (lf 10268876937) (lf 1080949679992700956) (lf 10268876937) (lf 10268876937)) (node (lf 175926222913568) (lf 1035937873914544200) (lf 175926222913568) (lf 175926222913568)) (node (lf 15235375275) (lf 8191210127429340741640) (lf 15235375275) (lf 15235375275)) (lf 3506559)) (node (node (lf 864779649611399312) (lf 1080958477025542188) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14698537163) (lf 9150666049822886068324) (lf 14698537163) (lf 14698537163)) (node (lf 8523800679) (lf 7010438369321756573716) (lf 8523800679) (lf 8523800679)) (lf 1116991672695062580))))))
set_option maxRecDepth 524288 in
private def p25069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x562042c06d010902ae04880aa82ab01bc0aa415380de054a295c5f50a5514ce2fa85328a5f17d429745318bea14c20cec09303393d260298f489e5301c479446b58d6a09e20a8c06f02a107b60f6807682a305cc0a850638a3200d2830c1071f9b01bc0a84e1f81b63f320b8c06f02e205426f2cde5034a068c6db4de59bca06a470f46c581be0de416346b78d8a1ada7fcc1d300d23fe282fc04d01ca02b282ec4f70401080e27b8202a0b71394273905988c612e282bc0f508ad1b8e39386e28e1b1b9438646918ede1a427f7c08901aa0a2c021809e8d6300547f786b0a0ab03f40ae8148a0a700c41df505181264122827c033077d3f161ee8fc49f373e6c13d43ef80a60fba816c52117f119e6071902c849f01a412740b98cf202e2826c283209701340728fa8a09303dc823c42b019941161a58806a0870b340665041859e033281fc5b5088540f622685cea07702347e950398dee196a81bc47309d13ee607a8fb8a06b0e4c1fd50338df21c163b88704a06303cc0664faf81e63eba339c065017219cc3b7865b00f600147c64faf871207fa37dc0b91f5e052a33bc0b90ce619dc3b7875f0cb61bec03c8007079540be1928374a05b16d47c1502b80e20aac066502983a6022c0808fd29f7305cc7dc50278cbe1ae2812c0db083a405a810c41500ca0e4c810502380ca40861ef83cca03f036c211853d202d407638784428cfb19f405c501b817219cc3b7865b00f54066032816102953d162768f44a02f0f847e3c0651f8d3fce0b08ff2a02b19cc05c501385ba0e327c6cf8d049d1d763b9875d0bb54036032900ca023197c363500f89d6115203ec06500f9403601e8076a017058406c8f98a01301947c0500786f20b2a7dbc4ed08893e660328fb70e4e1ac4126800f000a3e627dbc0650cc61a247db46e18e9a1b82802c6850d291af639386bca00701bc24181528e031b9438046758cea02e27cec34b01723e740c94f45817211147a28672a0030abc2e24fff9fe20dfa0f6cfd703d93ff603280d1013e01e47fdc65f0cd53fe6080814884ef0d2c13b4ff7811a09da7fac36506f51b6e3b986da9fe7019406c81cb03da0524342869e8ce31c5437286709fe31d943754fef8e4e193232bc6570e351dfe2fc86148ecb1d9c3b2467b8cf602e2390c7210e5a1dfa38bc7730e2d3d7617283028d6b1ad47ae82c69fdb3dcc1804feb85ca0c027f3c5f91fcd3fa61808fe78dae1bc43b686169fcb157479c4f7f81ce3dfa3bac7770eea3de27f1c42d01993f8621984e49fbf01bc7ef4fa185763e827efc31b02a1094e03486790d5e02e42ce82529fbb09e47cdc0b91f361ada7edc76f0d693f66105854304a51ab63af86ac9faf1a7c32fc75f0cbd3f360348fcc9fab05840f64fd380ce02e47d7814e8db31ddc36c4fd185660dc27e7c6b70d8a0b220bdc04f02f53f3601d80768cd31dc43344f839f060b22057c091015d192605c86770c921ab41284fbf8ee21ada7d5c09100ae02be07580ae8d5301a47df465181aa0a2c164464f8e0202e4328867c8c871aa435886430c9e196c37f8faa9f9719dc05c4fc986360dd27e3c0b90ce619dc32186490cb61bec7d5cfab00f53f1605c83cd0cee3f0e3af86fa9f831ac439386fe9f7f082c1274fbd872611d41e94fbb81ea3ee627e82049f6f01dc00181489f6b027c1638fb38cd21b163b886c49f63025c21480cc9f5b3eb405c46858ebe1a127d7c6850ebe19da7d6c6791eaa0522364c64f0d913eae00383cc9f5302440574fa786320dd27bfc09103723dfa340c76f0d013e0603b80b91f02196a34bc74d0d2d3e4e7c980b8815b02440564f959f2a1aa27d2c1d102913e8e3b786a89f430dd419983708d271dc434946f78ede1bda7cfc19501723e763498f9b8ee219d27c9cf930cf51a1e343874d0d5d3e660a480771f2f1a047cac76f0cb519fe3b8867e9f2709347c8c64f0d613e3e0fd85009f1b1ac405c864f0cf53e2e18d8f89870a0dba0cfc093033d3e1e105824c833f043c0cf4f85858e3e0e05c86c31f031dbc3394f7f80aa02aa3abc0bf06e9195632a87569e633cc43094f7d8126067a79ac5f91e693dae15d8370843f3dac36c421d843a087c2f846578cae1daa32cc6590ee93dee16f85c69ef317e43184f679ece1b627bbc2e51eeb185c1818f738ec61b463b986d08ca71d9432986eb06f5196632c87610c2d3dc62fc86169edf07ac1be4f6d8eea3dae3bb86ce8d1b195c3464f69870617327b3c7770ec11c7e3bb871e8da71d9c3694f6585660a027b1c2c503d20dfa1d7c3af0de70054379876f0c810a5610a829505013d867b08f630ab6159c5da4f63976e15745d94f61975e2eb42b08baa9ebf1aa47aec76f0d853d6e1aa86289eb30304100417b80da03b40bd80849eaf1bf47aac74d0d0d086606280c90069085e10b82190be13d4e0c484a09ea301b407a818707e602127a7c0ed02e207fa7a6c5c50b9e0abc7a5c43301993d26076806d030e0fc40424f4789f210ac22d4f458ede1c3a7a1c2af0b593cfe04b83951e7d3d0627c842b09c90fbe03680f107de021279fc42908053cf61ab86289e77086c1404f398c2a149479bc7630e671dcc399444f888e113c0664f358c2a3cce3178f318ec23cbe3bb87749e5b17f430b4f2b858216f2794c21b05620972793c2c10519) (q (ReplayFast.packedGroup 6 0x3782706c287051206ac74b826b1d25382604880931b4a0a1c1448e0d04d638226f3c7630da23faa6efcde7050e3b3a6ebc0951bae377c0d281a91c2d377e6eb8091012a36b40d18dde9d2b07ec0e1486d90da130443147bd8f7a3a543cb812d0f453a5609281230ff11ef63c887bd02561f3a705c357012200a400c809306820cec09f81c49baf024404a80931bae3a540d58e0aa19f10748674dd99bc2376274cc02902f23f326f0d11b1c3206a46f04dd99bb23a6288fc091012607d40e1511d8122024c0e14dd99c1e06ac6ec511b834606946d851199f2e0522111c5d10baa11da110c221044617c288bc0af06ba02b288ac41d07260f4c889d03307f5444627b84e68c8301a41038640884310841c9854307a5443e2a183d0a21b076c7e5510b8bfe18ba884c2a90522441e10a8280a20b01440424b7b8ad6159c5bd4b758ac215942ae8b74a2071dd43b04f379e6e1852437c4c71771215e42b884d075621ba42bc3ad074e215a880c409080a36ca5cec4c7173943fe2dd86550ed1430686083caa1fb03d40738db8a1f7105c1ef90cb07a143e601c8409014143de02d813e8327074408081929ff73fec04f50f59f5216541df46fb80ce1bea879c05f00693fde10482891fed1ade16386b71fed43c6104828504f143be2128539079943b62da82caa1d7043c0ac50e985660db214bc29701d23ea2873c6d30dd53d0e2198f428e63141429241418e761cc209ec141003604f214ac2b5052943962c58628860b0c142eb8526878316442e743b7876e007c1e050e3872a0ee2870c36506a1437e2cb862ca1bb183424450db8c760b742e350d98c7218a236ec6dd0da63d7286bc50d0b01143e288850f006943567f8837c911307e4066487190e2131c44450d38bbe160a868c50d0a590d4e17283529d4310ac22980cc9cfb0acc1ba4e5380d21bfc7e18f911f96002c1274e4f9c9e074473e4e4f9ca6393c0ec8ea09ca7075c0e981db1ca539f60ea81d31cf9433e1c983e1219b0f34865d03900f5411e07a9046a193019c23a841f1eae053a863c03f01b60f9c03d50c58a261602861c3790cf61b8c1b450c1a07201e285fc10f02e113862708463096542f62d885390b3d07b61bc81cd03d942ee0a9833702b142e608481b1033941de2c690769f9f0a141048fcea16f196c03d50b580b23ea2859c08b00d2074c7c950b189e642be21584e6a15b00f403d50ab8b7e42a683985aca0c7146c83150a78d5a3e1a852c2ad05c1428e38083ca9f3b02347ce4f9b811a0d2c7cd50a19f2a093a7fccff90d0e093284fc1890409427602c83990771116e21583f308b5426e7ca824ca0eb41d412750998cb6425e20c872ca12b01547d4509389f20812848c03907ca103c03c8ffb014105ce0b981fea11f005c056508d8a1a14aa845c6ad0499170e2e185c10c5142262828526a10f0d2c0e98192a10b0d742c982a48d4b082413c86a5045d420e2d690818a26161a83fc391079541f62d280cc8dcb1b94359507b849e004c1e65079886641a27a5c2bb1e9541de2868586a0eb3f041e850738a2615527ebcfd703dd41c6172834ca0df103c050429b817e0dc214cc29b053218a2836c475029d4076396901ca0d700bc1255069857616b2802c14b200a0652833c48302ad41562c3850d0a36092a81ac0c706d9409e03d90259f2a3e1a811c65f00f540662fb85f3068d405629e87730d510a862c7829e853b0a84313829c9f9f3f3c13c500b81ce3ea27fec37706d93f6632f80769f7b03ac22b4fb79f2e01da7dad02700f53e96377837c87330e641cb85f09f1b075439646b985760dca352c6a50d711dde02d87768ee30354021828b0ee13d3e06a8043040e0a2c12686ab1f4619a4361809f058e06841bb8f4e9ed305847d24777861e04fa3b9cfc107991dc60448fb48edf01a47c6464980d219223b3c08f2049190e03586428ebf18f47b44277811a09da3adc4191f6d1d6604790348ea301ac7ec441f883e3ef23a7c0891ff91d360e590548e8f072c80c47458396402a3a1c417204501ee032807a80ef019403b407980ca01e20c9c08b03250936034824c814702240514279811a09e20cac08b032906660458198879f01ac1e743cd80d60f3204fc089013d0fe604783f8879701ac1e543d380d60f4a1e8c06b07a1065e045819684a301a4128414f80ce053a0a5c06702950536033814c8293019c0a443f7811e0fda050c089014109ee046827a87f7023c1fd47358ece1cd235fc7730d7d191e3af86468e831d7c3a046a58ebe1a92396c76f202919063b786408de31dbc3a346ef8de21bba36fc6f10dbd1b5e37886d68d1f1bc4347471b8e5a1c6a39ec7590e791c0e3ac87028e6f1d6439b45db8eee176a39dc7770e751b9637287508e531b943a247278dca1ca238ac6e50e291c96393874e8deb1c9c3a146a78e4e1a9a366c74d0e491a863a686a085df1dc417746458ee21912351c7710de919363b886a28bb71d6c2ed42ef8d9a0bba00ac64d0029192e32580148c8f191c00a46458c8a0052320c641002907b606c806503d941961a581d306d13e1e0348f869f4b04040338fa482fb0c3c02d817d02713d9604a8f64852b025414a4f4781ea3d1a201c097080514b62fa852c862317dc188425d80e20972140c09505013cee04a8f3a82af01bc0ab415980de) (ReplayFast.packedGroup 6 0x3b76103824c9db306cc0564ed78b321512764c06f0bd617942444ec581b61cb437d865b000601da761c023002e0d641ae81389d0b08ac18385298f8214a2725c0c9017a2e6c22b4e45817a3912724c0bd07aa391606484569c87075c7cc4d87a2061dfa454c0bd002e445c05788a58b2618a2055c0bd002e02aa2abc36d1af113be01380170bea0ef221fc8a507aa01b40138017087e13bc2798d931b3e0f641dc8d8889df10fc277855707aa22a41eb806d21c6362a69ad1270c5122a621f84ef0aae22160368d9c90af215c43083a91109155e1ea806d07ba0f648718d8689df10fc1ea806d004e005c6c884ef07c60ee46c1422384461512277c06d1b2a10fe45284ef0aae10fc1ed83e707ca22a42798f20915301bc01180171e363a240c184f7027e04ec764830f034203640b081cb114e3b6a21fc4ef030613bc4528557115213cc27b8d35087e03641ea806f0046005c09f813b061e06848718e4507be3a047218ed69c8b03640378e831db2390e0e588a69a6b0f54013801707723b041ef8ec291530f540138017115234d41ef83b91e2a13f47624d35804e005c1dc8f10915310fc0378023002e03644548e8b0306072c09f813b061e06844538edc91530f541f090e31e31229e7eb900c887f0f540138017077201bc45383df1e223a0427b843e914f229c78a8e8309ee058476148a789e613f474281611d89229669a84ef9c9213bc721912f102f0f5487144ef8aae392472280c91c8e13cc40b88a90aca15ac45388a509de139a724c3d5019202f485083df07c2392472584f308a9438e0138017077142860368d0300da438c03681bd2141083e107820d0bb500462a18fcb1f860f4c0088fd2a1c713cc850d1371a01155e1ea80c9017a01b427582010aae428422a8d00916722b445950a189d634d26d0c3d91b0d36366d083d91b19423e285852c915b15942b588aca0671c143554d3587aa205c69a4557902e0f5469a820107aa032405e855707c211547244e9b8da20c1a2abc20107aa032405e8e9a8aa7155c2f285529d3711547214de3817a427a0dec3d51e4902ae0de80aa9bb702f4847420184020f5440b84968f531ea474d81a91bc51ea60d581a31bb510fe0b08ec0840308040ad83d5086f205c250420184021ea421f8437226211cc1f4806f1d1a391c0c4803b01fa3b2c7db874689df182485044398bf218b221bc18321c5080621c87a900da364c3c38437087e0324100815b0306062467f8d3f09de11cc27344ef80da01bc68b81cb01fa1bea100c7a900da01bc68b8437087e0f5440b80bd093e11cc2778d3f040208141c28d7903ae40a469681b3036233b467f808901fa3f4a3d4c43708720f5440b80c9225640cc23984a102b61ea42724b9b804e005c2c883ba8f530f741ef806d102e0f5469a8d05226a44ac5cd913303121ea269ac18309412e6e0e584a301fa2e6c0a58d350d0612bc38287ff1b3540ce1ea84969ef340cc1fb48af86ca3de23ffc39307ed1f963f287ff045622ba89cc6d1060134862828522900f201c30c4cdfa272337c0d48d20a27306ac0d18cdca26f01b468283dd19fd205e40b84c10672204240bc339102d43360098005219944d6037806d1a3e0f7468b513380da350c1ee8d3e8f531ea4898c4390f3944be89783df07ca38ea897c06d19fe0f5c67e512d8cb61bdc1e5512b80da44ac79083e91b2544ae1ef83dd1b3d44a680882c8a24f008c00b813b06b604fa892c24f0d0e053a891c20506ae0802792c0c9017a115277ac33f027d3bce7928ef31dd614e477a4f259e4a3c8429d8f229e4b14f42a18f24a2431304443511b8dde1e02701c6d106051eee0b081631c051e3e3dd878ea1c713043d050a180e2142c2aa457f8afa15fc2a746438c86093a811c207049d039622090230e25013602680e5010942562d485130a9d40be15b902ea1030e5420144ad895a3df2829c4a9033140160e88101029d173602e83be8b93172430f85cc9787075c0a74b9b83a204040d1815d2009251e1ae81c3038e04247be48d9918212fc25e8b8e91832f0c2638b9a8f2b1e5446c88c10256262246cc123025a245a3cac8d9128e049452a478f8f1e1e8409687948f77414c3dd812b0f95414e09281230fe93d6e037815300520332767c7630e66148a38ec5fb0c251c6630685f08bab18f47ad430587560c1423885d50bb2149c3e08302860b1c6438e87370dae0c1274bc46309113a5631381c3212a070214ac50d20ee0a542c04e938a1614aa1dac52d0a56017c87143b387660ed401a4e0d8036414a705c097012a4202704c2bd0b751cd639a87549bbf428403d48959156130444a4dd5812e024c25b47cf8992132c43147c78f9e131c3e3486d898e21b26e9c5970c5d37062d185c6900f1d8c3cbc6d11eb90d563cb87d705a20d5404880950b1e0a8a3f5c5250f831cdc36a47af8122024c0e247978f2e201a3ccc3570122024c74a47979c160cec1a08029003204e43cb8389070a1f043d78283012e024400c809500561fac3cc812320ee38241258819069608ac6ef47af8052006409c8091012a1fac3cc81231b5a027440747978f8200a41a08019067604e41418e99012e024404a802b0126375c7498e091c1a37046e9815d0f2e41dc12587af04563752749c341067600a400c81391bae030c048834b06ea))) (q (q (ReplayFast.packedGroup 6 0x367471d8d428717196431643818d56093218ec38b1bc50c4e27984a309c5022640b8da1002202b41ea80c9017a170434f87e508aa056c0c480891be60f0c07e84f3063a186c18985f5108a3402189c0bd002e445c189431d839601b46b78d8901be11d421186fa8627032401384030702189430d843f0a1a40d4258831d062617c21e1c0fd07aa01b40318cdf07b2221405b80b3078633ac67988ad1a8533ce0368d7499d701b46c048ad819202f41bc88ac99bf03f41ea80c9017a01b40318d3d1ade35dc0e580df06f20f0c456d00f03e51f960568da10d3e02242e0818902b6004407e806d00c61f9420e88851a7a35bc0e580df1f59221603683d91a860f640368d7501be072c07e80631f591f960368d8507b2366a3c3c1cb01be1bea21fc11b00da337c0df87cb074e1f12044c089004a0f5406480bd00da11543c3843f0f120e9c60e4089811201b467583d919e500960458089011a031c0368023004a1e3466e8ce505020d740ce478d817a005c88b469f9b4222121e1c69f0d3a1a1439683c3029517066d080ad002222140368e490b7e363403885530b820d1403680fd00e2018c16a826b067a14cc3f28d611b1635442a183910092081c3c686b120451f9603683d9115a1f946a44df380da34f41ec8d429b43205c6d080ad07c20f6c0c48ec69b43368405683e107b600441ea80c9017a115406c803b02b603f4013801709d613cc67e83b91be3072c07e8df30d0a1a7c0f781ab1be133f606c8cfd1f6e37ce3d88f1899fb13bc67e4da1815a0f841ef83db07aa36826edc1cb01b200ec7494da1a1c63c5a3cec3a70f3933f672580c9017a005c22a8457222e43623d8c1d908ea052a100c4a5032902b61ea80110f62080471d80ac8f07081c3c1908b0cd51e0e145809e815b0624056807119fa057c3c18da1070a378c27b8ddb07d23ba477f8f1b01b607647cc4ddb82be01c40318eed1e3a3c0479080dd1c3e076484c4da199fa01c46d08eed1e3a3c2c06e8e429b4301c41f48ee91dfe3c2406d8e4299fb01bc74483e91d192e6e3d084c70f391e4e160837e815b1e4c67e80ac8f270e241ea8e3b0f261ece3d983e507ce3c723c9c0c7017a009c00b8b9b05c216541dd40ad815a0e2406380bd00de00940c48de303fe13f427f862906ba0a041358da107d23a2476d8df30f263bda6d0c06f1d1a3b7c77c8df50f27057c1448792837706ec3144cfd87aa13bc664829787ce32fa056c3d5017a005c05682971f520d7467e85f509de186c65f4cfd871218a427f8de284031ec410083d521c63b041f38eca840333f410087b107d2376c00880d900763684722420189d60802722c06f1d1933f66ed8cfd0f6200440378e89039603f40b180d900760f5403b8e930cb613ac340874708e612641a284969bb733f400880230342068c6ed819d1d45376e00881a10f620fa40d58ddb1be936860e58e929a6b072c06c8e9299fb33f40e5806f039e3a2c27981bc99fb0f5406480bd08aa1ec4008816301b200ec67e8fd90d3d33f627587b10022058c06c802303de068467e819d0f51340627d862899fb06846ed420189da08023d8c7b107aa009c00b83b911091ec603683d5004e005c1dc8d83108a423430d401187aa032405e801108aa1ec2459ce5307a622a600680130edd1ec640b87b1110b01b442b88851b05215e2988d8b07ae3672008c7b1102e01b400888571b0634fc27e88859b220f8c6ca485780da215c69e84fd0a62362a42bc06d07b2215c27e8d4290af0f641eb888480231ec440b806d1e2600446c18cff10ae365221fc4fb087e18a2055cec30155215e03683e31b2213ec0c183d51a6a162c722443f8c3e032405e88a908ad004621f84cd03ba205c3d880110c3e14040368857108a33f242bcef5102e10fc26683d50046005c0c1813f061e215c29e833f093a3b2429788b3113b01c4432c6090aa9215e40b87b100da362c21f84cd03ba004430f8501108b0f5406480bd08ae164430d4011887e205c3d88efd1e2601b431484fb0a621e2c23a80108f1701bc0368d1507ae346a298c3dd1b41004621f84cd00223b2440b87b11e263bf431484fb0f16008c0c18017027e0c3c298861b00da362a30dc3d510ad004640b87b11e263bd477e86290c7218f430d88a1113a21142fc86170ed21954008478b80da44bc6804011913615b43c5843f0846073c3d88063214221940c1843b0f4a16e40f480109e2701b401180170bee302c0c1813e9e1f01bc0368d1507b2347a77ecefd00da0f647874efd80da3bf46824f0f99fa3bf60c191269deb1ec440b807100da35646ab83d91ac13a4e0b08e479fae01da3d8c7b107ce3bf472387b1007e0f9c1f28efd087e0f540378023002e060c7468f1d03b23c9471d84eb1d9603640b080770cc21a840f781a102753a0614580a29c7713f479247b19dfa205c3d887b39e1e0fa478947b187aa3c9440b8efd1c76060c0378e810046005c27e8ec102c244ac3d68ef50f691eb62b2856d0ad61ec43d987ad0b223a4a895c8171dfa3c4a881c7690c311c9e26b87270d153bf61f083df07b610fc211881707aa032405e806f00c6390478b8cc31d0e060c22a845703b211d427e8ec702c21e0c7628efd224e170a850c86507aa032405e806d08ae226c21d8d009e2b01bc03681cf03b23422788c71708e1) (ReplayFast.packedGroup 6 0x18242a845298a520c02519ca33097e28ba5f6c5f90bfa2fb289dc5f915b529c62ae856714e144e607590b486e702fc1b94a3d94ee15a451e4c038abe300a898d0c90c252a9625e84c7154940f6115903ca20708ac740ce810bae440a528c3ad2261290e5218a50a26f006409f87aea26b27f41158a76a267131c5db4fed9fb23fb25e3cfd9178d2b0e3008ac29fcb446c3174bc5818213a25cecb9d097a3f925cecb9d17893bfe2668efea2630eac5b04aa7956e131c55345158982130c55144fb8c1217c428a84fa8e431c8423c5103a2061492897c60b04b614542aa4bc98982130c5c94ba197422f225c5c4c11715440e39b91029743131c5d0512b831a0702835c05b20d5447687383029717130c5c551178382070c887c055027d3cce7998616a21b01640e2510b84c215525e8c2c10b752ea65d48bd0974b131c5d250ff8b3216ea5e7c12b060d294e26084c31481291652984c714892e9e5d384c109862e425d3cbcf098e2e9a87dc60b0aa943b62cb84cd0871438e2c88532a017070480581c4a1af091c29950c98bf217ec56b50c18986292a85ecfa9038d428605d8205223942660e081c501ce0812848c2c106f5422e305825b0a161542837d0ff0efd414e2cc85610b7141061158567207b17e481e4ec79d8e0c1a81ec77f1e721d8c2eb9138a06b3f34244500f8b2e171a803c2670aa5144628882390a5927ce11589f28fd71fac1834ab5954612fc55a46538ca61852800c4bf16553fb65e384bf17252f065e084bf17153f9625f8b9094a3294425f8a40973312f42638b989fbf04ac7654a43897a290a7ecc4bd098e2e7a521c4c714852ea62638ba891c304944704fd78bba177c2a74fb78996275a4a2ca41099625124c0c4c713013e9637a86fe9f3b132449d4943898e13244a14f9b898e281a523c4c7148d3dce2638a4e92b313044ac4f6d8e761d827b3c22b1eb314142fd8fe49e770b7c2e747c18f820c1a798d0010b9d3bd6285860b1de922fe09588be9e4b0b7c0664f2185be410278cc4cb171525ee263897a9e2b0b745ba4f0f84ca171a780c44d0b893bfe0ee8df297133bfc5c489750986261a5c4c4c509962e2277fc4c7098213244bc4efd931e132c5c84ef99656132c4b44ef7884e3e0a77ac25b0aa92d1e2fe8b468b9710a421885ca9ddb18242a74edb9f4a1e0276bc6050ab13b3e7ae8a829d9738ec30b4ec79ee6186251dc5670ad628ea42cc01110b13b0e018801f027d3b062f986370c513a8e7ff86169d27096c2a9421f843e41c2748c3650efe3d9c8384e479eba3dcc3bf439d873a0e542954df18ac2391c6f8877a8e3b158438e4e879eda18ba741c5990ac23cd2740cfed0c31392e2b385ba9c931d8c30c4e478bfe16643164e458c0a153a464c12d0256232271dce9b0ec5387e23385f09beb0d846c348bd825a04ac45e4df38c72140216bc2d7054d37c63b2877e9b9716648854da18a7a13ba6cfc7630c25214600888509b370d1424c40e581ba03926c6c1d31f3935d60e98f9a8d6b023435a40898aba02226b7c5ff1dad354607190ec9a9301a48864cfd81ba43ea679c1d9219133ae21290bc88f717f423d461b886a186a66fc0431d0114c61f08530852b189c14a4c6383aa414a602c425221d2dee2ae8b7a97f7035c8374b7d855a40c25bac63920792dce06b90908eb703843ad497781be401a456c41d0eb1107e035841e8e9f00e43a7431d89fe0c723a6c0670e9922962c690d6910b0ac479d485780ae092a422c1751eb1205e2a186428fcb022c04683528f6b10cc15a80cc8f631fbc26387f68cef19dc000800d21811eb62f685548f4f14342c6852c8f4b036c321479d82c600ec0f6478d87220f3a3c5c2850d89190e86686428e0712f438147278ace158458d447b88ba11ea381c4c9098e25da34fc6030bfa180460246598ad2158c2b68bfa8c370f7c3d945c18ab615a42b38b7c8a2f2ddc5ba8b72896300e425844ad822e12b227dc517006913be2fc8f310c5912c60688ffb00ed0fae08b84b11ef90f0e21784af09c906f60878fde815b0d7431c88a4811317ec2828ecf0c2900962a1824e80230044037806d011202b41ea80c9017a00940de84551a3506f60449134804b01bc1ef83e1037a3a3a008c089015a00441ea83c3004a0f6c1f083eb09de13ec03786291c963a1a277c06f09de318a1f5c3e109e613f403783eb086e073c748443780de397a1f5c3e109fa01bc72f83db07aa0fac05e806f002e445c8718dca87d7058c06c803b09d606ac7234025878601bc0368089015a30341f58d010f1a009466d806f00da02241e184fd09e6347478a8d0901a6347c036808900de01c468680ad0a7a108c32443eb87aa392c78743c387aa02b404490e300de1e2c1ed83df1d05022605683c307b60f7c1f088171e2e0f5471d808907aa10dc00883c302be02b41f083db0076205c07e83d509d613cc76380d919fa37c21e1c011015a205c1f5815d078510fe2f085dd09110f0e1ea806d10ae10d471d83c307b234f21f5c817015a0fac1ea806d1e4a215a1f5c817011202b403683eb0f6a123442b87a509e611d46c483d91b3d0fae04483d50c2212740448817002203f405687a107d60f5c20b84bd08e613ac03687a709b636240ec87270f610fae04488170f5a18643b487030f421e741f543c380da)) (q (ReplayFast.packedGroup 6 0x48944b184c112c1489626284c9160d488e04a809720ed48861ac823d053d1cd62b487349fcb0d947f29168a43f309c90d8cd0a433486452d51f18be617dc53b91f117c1487630e86230b9d486e1ef8cc894e329c4535856114d948661d68a4ca42f12bc271521581ba036c658420d840e083418052138bae0c02908c42908ad3d3e65a8c91187e3d3c64f520f876e330a906c395077d3f067e083d2a41719a4050510d8bea18941ca9081077e12bc886520981e60a9a903c5f5076d48161db8c1ca4071874311842b1e9948065b2856716d147fe2fa85f323f9404e312861d2025263e2b0892a929b263c095894ca3fb2f5c5f0855b17b947ee7e6802f04b947e62618b8ca3eb17d48fa91f78ac2159c5e951f58bea47ce5ea855d17b547c60958932a3df178406291a309c547b6305832aa3d3163c2898582a3cf1844250452d8482165429651a5886646920ddc5f50376165485a51e383a2072468451df81b616dc165477186f21dc28eec62703850b1e163900c8e4318043908630a313144c8c444b58996337a086c109021a12d28edc095056a46a28ebc6250381205e29e88a89003109440b46578512102c32b47e781a201ea3f1c3a90a4506966da8e1d034a38423e8c8b10fce08ac40046a78fa21f8c1448dd68cdf1a9c33751c7853244e20a5c1010295404608081949d830d5c0e1422184420a02729cd930952363a6fec42f21010b1e80882c69a2333ec71a83e11c7133e61c9841d079927866fe8d1119f11ade10482850d6d277e1ae858f1d812776087815293b3013c09f49b981da0812465c53b20461acc39485709153394c45483cc8fbf16348e345a1884e16823eec10702a91bce0958e028caf47744f186f313c2159c2b089dd13be142c32b852f044e269c19b91de8caf47744f186f313c215b432b89ce8de747744f191e323ba278c8ed89d90bfa475c4cc87df0fba0f548f388cb23d2271c79687630ec21db438b871f0dde477c8ec89db0c7211344dc82bd06fe077428084cd13ae1174095847908ee11c47ba81450722012c29083b105ce1bca4dcd1d913b611348f491dd13c6271c2e4859713ca3ccc1b289b8a3d7036c894807aa3bf47744f191db13b2232c8eb89990bfa477c76551e98666269a8f3c337134d195e4eb83a123b627648eb89990cae232c260849313b5195e22e812b08e2195c79651e580be413c12551dba3b647744f191e3939e15ac4ee856513be3bd44d351db8916476a8f0c05f0495477e09589d6a3bb0ce44d351db93b6476626089d6a3af0cbc4d351d5885e100a39ac43b075216e439a8522a3a7182c8e8c5130aa1172e2e585a50b01261e20084b292f325e426389869f0b038c20c8f84a39f017c8b7503f81c640fa80dc0652035473607182c908861c5436551cb883a0e4c1e5506d83b241b28e4c3f301e213cc8ab4dfd82c605846fe51c78a1a160a8dfd1bf0dd1471606d807aa38717f47bb51c186c246ba3b9c425040e1dca8dfc6db237546f626187c4a3770b941a7471d8ed61c728dcc86b0982225a6d0c5431b4146de1ed8f16a36b21ac430c4c1098621826a1c15f02ba350a85bc2e50bb5190601e8641216d46ce239849aa36301b423a816119fd22062c9863b05b2171a435c86b098e22028d7c07100de182c87d85ed06551ac610386b11db945b60ae916ca313162c8c44f8f8c7a3e3a66fc0d519bd1e0e06887829f5b019c7d650c3839a430a453c0d9114d1dce2a18773004945b60e5916ca35b013c042452b8a5614441d951ab86b218a28d4c0f51fc5469e86a8614a34b0abc818511da23a45a216bc0a705ad468e049809709714686049809720b637528cfc5e70bd2046284ec2cf0b4e1722299c5910bea43441ae824105aa14cc29682a70bda179484e518da31a467659684c7167121a625e84c710d1466e1b28a169a23058c0ae8d1084ab095411251998a9a17c28cbc35703f6071a471c36511c5138627080cca32b00444044bcf8da22f3a8c9c1c70386042487b519180ba04fa5f4c2f91ef90e7e232839e8d3f1a7c5f4518586b6071c0e1813323093a1e1b28e871fd5463e2638a5ca31b12f4800518b898e26e28c4c5a30b05461e14290709c3f182470f5185812600d28c1c8850aa5460631081c6979316442964ba997922ea28b7c09722dd45fe1b289a2a2fb0d941a7517b8982130c59551438336450a38cc4630e3145e615482af0b0545c61da88a4a1a345c4868517785520a028bac3611e692fee0228bfaa2e7043c7e651718b2214341da915ea2df0e5401a50d18b2243428b6c0fd02950e6e1cd8402a2d717ac25c516986ca0df28afc50d0b2222942c3821522bd459e20088a4a2cb00f467e51638c1645642f8514da29a2a62240c59122be229210bc47d0902085a8b0c60d1c3d457e2c385a7050145760998034a2b70bcc17a8034a2b30bdc8ac4317862e17c28acc2f90069455e2158454a2ab347c23a8d949e6717e4799438b8bf20e2a762c0691d89454e306846705f217c2588cb111fd629728a8c365069919de03586768c1f183c2f8514f840e42ca8a6c3651511042e085810d0be12b0e2fc8ac2a297030410251499fd60d9410f51479bce1dfa6bac20b1ae945161b28dca928f222406680a7128d450e23584b497d317ec5f451418b1e17523f5c22b0fd544fe0149136a27b) (ReplayFast.packedGroup 6 0x6401583b8865b0cb41aac86910fe12fc431432d81760cb4049809720ba12da196cdd509ee00a405d820506ae44dc196835480430084048802d00520064015813b230a04fa1dcc2d504950a7606291a083530a241438e22832f0b542e340d58b1e382a043c087067e021c1978826813717a42f6854e810f035404a91890136021c45a92230136021c06a80731162157c42d8d930136021c44a40d58136021c45c81972446035445841978136021c4134139a1061612043c02906720d140cb8343018602ec00c836d035204e40ff87bd012e024404380931b4a384c7078e111c0e034401c81cd07c2107480d41a980520d140488019012606a20cbc345012200a400c8093032e06a60d4813f037d06a61a181a884ef0b9488e41a9805a006405d8205012e024c7dd84f7092212dc1dc81a510d2214a0d2c3e10f65065e1a180bb03fe1ef400c80290272025c0488093034a065c6f283e103521e6c24887a309821eaa0d4c34307c206a441e84911086130442341a98186024401581e51b4e034401c8339219e14d429e825d1c29069600c802902720d0c3e180c300520ce47e6836d034a0d2c0d441a5812a375c70b81a51bf506a60488de11c3237fc0d2c1610f21065e3d481a48327133c0c98ce1050a339a0c9c2870512351a04dd2230135056628586050aaa098484740d384d2155204dc09b01a60564413418f8bd21eb20acc0bb012200a400c80950126062c042834304e209bc19f849107e60fc414e89b913b206fc3de818f02b2203a0c7c091012606fc04b8e251c7a14843538db682b30244880815882fb36a42908db282b3024404a8e271c5e36e432b8e3e81a70ce445880d3117203562ad88b50c16096c83940d3813622c445d8097012a162c8c48585116a165c2af85ff10b6020c3db80d31096035445581eb1fca20ea06ac27116e9034e16e863b07e6173a04dc0d30136035419c88b481ab034c06a855f0ab60ce442d88b91b26225206ac3391161034e04d818f01a6030c015825d012a024c6a98d2306ea41146aa40d38a7a207a04dc0c30136034c305837481a705f406a80d30286026c0c780c302b217ac24483750672025c04988a3113e11d46cc84a71a6505662aa809b018605620bec09b0186025c04984b90bce17ac2aa815984b60dd2069c535031e025c048802d003205f40ac8cdb1a32035425180d3072610741ec840b1ef20f3206ac18f018a00b400c84e509d2035424584f3077a14c442d41598136120c06280970052024c0ac84e9064a45ac87d417d82fa026c0618fc882fb14d40c78097005a00640498d071a3a34642548423072605f41fb87071f860f341ea83d9077a34520bec0971a32024466d802d0032102c069c3bf1a29026e29a818f00d6025c0488087005a006404a80930fa60ce474c884f02fa393c0698d0719b6343c68e8d190952108c1c981931a36026c1fb840b1a2a0fb41dd409b89520d2c38587090e1a1af434b867d18c6065c04d800f04ed064e03580d71f8905f619c8e99109e031404b809302fa06a482d8095012e35ac0488ce5005a006424883bd09e6064c6b341a9812e0244016801901260d2c66e8d2f103212441de84f31a56064e298882482fb031404b809320b600b400c8491077a13cc298882a81ab0314272848d09d1034e19c8e99109e075c29a806b012e02440438029012a024c06a8d9919e234cc6b6841d0696107c37c8fc31f7e1a4c7e58ff70326034c6a781a1035235040be8d02883f025c6cc8393083a00b400c83cd07aa0f641dd8d8881ab075c3028535012e00b400c80950126108c23a841f1a5e35ac1a580d507a60f441c883d5077a361206ac097012a35ac0488cef084601ac04386f91f863efc7e58ff701aa35341358d72883f14d40488093083e1be43498ce90fae33741a5810118c533a620f86fd1eaa11d404a8093200a34923ebc535083e3f0c21181d700d60314061808701261f5c7e580d501ae349c69882652156154a427c535012e024c6bd8d29109e344c3eb8d7e909f025c6bd809119d200b400c881909220ef427985311aee2096205884e9033025c062809320b51f5e0808cf28fa714d40c780c5018602ec04b80951176209c305883b04b6155c19b90fb109617b41b2832b1af635946aa8f5b083a0e4c35484731f81155e1998354899f33946a2828b1ac5063e40c85570fa6468c45180931a5a02546b484cf1076063c1a58d788fa7030c2f385eb0aaa3e9c3eb418f818620ec1b8818f0f321f4a3ebc0931a5a02546b48d79069620ea2abc343067e0ce43eb8535012634b404a8d69018600640158d5904161aa43558fbf104a352c12582830aad209604a8d690416024c696809119da030c144855784ee155a3ebc339012a35a4048826504c235c414e8d4b050a1f5a40cc0c3017600b40148019005648947298d8f10320d0c1a2833f06723f3412e8d171ab214ec6cb882519fe34fc1028d93077533fe014801902ba04fc67f4825812a35a410580291f9a345c0498d2d1ff21ae46bc4819904a0ce440c48258ab60ce44124d8f812233b404b8d8f1b06102c19c880e9ca7024467680971b1e394c6c1840b10f1394e0168019077d364e0168019089a0efc1fa44cf9176031404b80931156416c0498d2d012e364c72984cf1146227c23184baa44b22d419c881e92c7)))) (q (q (ReplayFast.packedGroup 6 0x1f5e1348cd88f8f09946d742c799b236c41bc80d904c236a401e82c7050a36b47948db50a6a15f48678db68f8716cc165476f81ba406a2b7c15b0292072c0c48da684cf36cc1c887c282fb099c3e38dae80a309a46da8dab1b7a14f47a48db307b20e444158dbb08460f3437f8f910d5236b4028826f04e236a43b78dae80a33d246df88951b6636f46d5853b030e01446d4817d10a6408c1ea83e30d6636e439484fd23ce15ba028cdbd00a23d446dc87d71b6922566de85b30fa5214e6d4817d11951dbe15a809501da01b48ed8db90ede03323d6c1d700ce1eb47e58fd30d5a214a3d6c00900164492372c5b501c60adc1598dab1b5a1eb46d486a91ebe1b92441c2ab1b56082c43fc24f0d0e4012192cda3064a36c243ecf9500f521b60ad81611f9a368a434c2851ffa0b1a268c1d903aa073c6d18da51b4e42fc2688cd8822b0adc615802f022a21a42f891610c120972434c02f056e152c18c825c90cf0f846de486388323d1242dc2611b51215e1378da890a7003c127484f80da03bc066484d87be13cc6dc484b83420672423c1cd0e5920f67ca8250907710b427984e6906b0e64879482f863e368a415c06d01da3d246d991c91b6a36e41c8841707ae36f401087d70866033415a82b91b5a40546d5482789062772412c1772005207e1ee8dbc8edf081c20b80e3086610c46dd8db7011e207c6d381cf10321dba40fc4170f56207c37f8f910499207e1c983cd103314f46de44d18f5636bc071803d00f6196c7d184d11dba36aa268c7ab1b5e038c01e807b0cca1c5432d86f70826134429a87b31b7e10cc2188dbb1b6e023c8e5847308ea368c0ba91fb13ba0c946d28db103a6406a268c41301c640846db84311b7e16d42688444901f00f43f847f9807a433a3f8c0dd00f51ef63de83cc8faf3d246d983911b7e1bc42d88daf04da1f0a3e9c2711b5d1f3e07185b708891f1e3788dbc8f570f7c1eb8cd91e9236ca372c285059113461ef84250e8640841e887ab1b6e13443728dba8f8714e46d9817d07b243bc3decfa50ae11ede034867d0ede1c3400983fa8f5b1d243d64025802600923a4c0e307be2002339c7490ce51eb61378cd88e9300040058dde8dcb105c3d687491f860f3400983910dca36ca3d6c5b5082e167a372c5b5082e37f42578da503a607446d88da30f5a36ac2a1859f0dca093a3d6c32502a11eae00685b501c6105c035867d203a1c543d546f18b6a038c1ee841719d61bc438787ac8f6736bc07183df100236ac1308daf07be16d420b80e31b5200f403d86650e2a1eb681f87ab898611123d4c4250af236fa0a8c7a91b4e05440878da503a63e246d847a9839236940bc91728f4700946da479b8a860e4421283d28f231b748dd472f86ba3d92395c35d014e071a385cb3d06ca2c22384ca9306ca2a0a1ddc3bb15291c1e4d2917f1369087610e88ee8d4f453456e467198b60a24616465781b23f52319c63305120a146e446339b860a1c7324607842e247a0a6c1610299142e06f8fce89e30e4487744a799ae12666648543193d11f602f83be86bf01641aac5f524190d162fa801d209d0a9601582a4860b0c1429d853d19950c16650853919310b3e3388442853b168c8e842999186262c0958948843b238c47241b78be618d42c581b70c51085e46488e1129d06de1aa8435099a162c31a84f3043a0ce41a18345042e06dc5608ab7151e0a640f588e8853313c4395872f1e5e1bbc1bf8abb057a17fc86f85c6836f0a741aa84f3068a0cfc0db8298853b1e9c12090d085330a6426084c914d22dc414e8995060a0d744f9429d924e04ac534429989822fc20dbc355239206da10bc5a30a263b5a0dbc35509e610ac09a81b701ee0b3c14e41b78c6a0d54279834509320cfc1a18339043a133c0db84cd0b1617cc2e382730b2e169c1ba8217094e06341af835d053211f42858dd9098225e2285c36512c50d7e1af81bf238e423442b44a788fa130425386330ef21b6c28591bb1419142e47a8aeb143e04ac68844a786ca2a0223ec4c115210a76272829d0199087631a84a70b163c3c1aa84f30b4e168c10e847d1b3508762f9821d06720972267c4f301ea062489141b7867206da17dc0f1235906de2c58635094e060c186813d036e0d54279849908fa10ac2f9850b003a006c17d84cf0be1142e2c58635094e060c186813d036e0d54279842b0be604fc08584cfa0b615e47bd8454894f0d542798607215d0d561aa858b0c6a17142d285cf1e6204d419c84a710a63c92253c4c71539102e5b684c716c50eee1b28a8486ab04d42c5863506aa102c7a686350b163cea1aac355077614c420f8f1707b6367220fc3df07ae362a1aac355026a162c31a85c50b4a3cc42e783bb1b2a1ecc792840b803200b491183bc8777162c31a82710b9d0d562c586350b9e09c42c586350b9e0d546c883e31b0609ac3d383b6876b0ed41db43558f660edc31a858b0b9e0cb613587a6826b004442884c71099021e26484cb17190086043802107760d6c09a87ae810f025c049832d02360d5482c84a7083e021c8e1840b098e21f2253c835098e20ba20fc7f9098e1fc2196c32d083e21b444184c310c5107e01081f507750cb60488093083d008619680910126008420fc1bf0775102e41791c310cd0eee3e787c68773024404a90848057) (q (ReplayFast.packedGroup 6 0x21fc2398751032236ec35588950d2636e41898198832336d421280251b4607440458119032236aa1b6cdb5084a04646d58543004a368c0e8808b0c920ca66da80251b4603ec0118029019e22540668db9085610a46dd8cf31b6d04666da80251b4603ec01180290232033c44a889f1b7236bc155902b117641242148dbf1b7636dc6de853919e504660c68329023200946d181d1011636d41b68dbf04d236f466c8539202d0db604580251b460744033818d0652046405c8f551b6a03ec8368dbb086620aa08ccdb5004a008c014802f082610942118dbf1b760ae412e80cd05f20464235846717890ca61948dbc840736d40128da30116074407d8fd308ea36ec7d6815b00ce19ec37186750d26421c1a590650342430c1bb82031b4d0ca60c68db5004a368c011802906520ae426c836d0826105c0668db921fa23940788da70cb633643408f6886db00940c683290572136429a80251b4607440458db504d2405c66c4329a33e026c2a785eb0231098e1348daa83cf0e141b641e3a38a05ce002824c82a31a1c3544111a14e1a52012cdb5004a04446df82b91b56054415a8dad041620641274151804a04446df82b91b56043c6d282bb1b620ad46d6834b04161d2a088c1730d5600940888daf055636ac154815082e7043c6d28025022236bc1568db1055236b41a582ab1b56082c25c41119b6a078c6d581e719b201940878da5004a0adc6d882b11b5a227c08880bf011603ec212867b1b1a1b240d0826306ee0de40b98da684c7227c3e18dbc83cf043c6d2802503c636ac15b8db1056236b41a58db100a2369c1bc889f0d6e098c6d441e391de227c088810f1b4a022c6da81918a8619220a8cdad04161e8a088c025019602fc0878da5004600a405881d50392074c6dd8da71b623d2c0288b7d056e36fc66c8daf1b5636d4400874907aa21348ab8db8804b36d40888dbf0052008c01280cd019e152c6d5810f1b4a022c2a1842502a2369c0e4864882a3033c02890fd02271eac4008cd8822300a40118025019a033c0f38db10a9636ac034810f1b4a022c089811118560ca46db81e302a216842f8857b1b5a082c7c386ab0d5a3efc3828fcb04f6064447a415183ce05446d841e39856044408981e71b620ca46db853503c636d2194c57902a217c20f1c0290046009406680cf0a9636ac0878da5083a078c0e48da700a243f43d5864319b1078e045864882a30ca41ba4025804a079c6d8854b021e044c44a84d91b7210ac21484bb02a2336406d80d91b5e369c1c38fb882a3369444a8db9085236dc2158dbb095236fc02881bf0aa601446d38dab1b6a150c4c981e30316248a012c1e71b62009418d8150804b104c2a58dab00d2043c6d2808b003619ec7e5867d1f223f0c38684871b7e10ec2148db51b72150c012841301820f343a183d519b205dc042443b821e369404584130a9636ac034867d0e1a121c6db8dbf0826022c034867d0e1a3f2c7e1867b0e4a1b342548dbb085636d46dc85430726167c1e6843b07f11b3620988f4890f104c21984311b6a36ec3668db683cf152c6d58069021e369404581d303ce13642438413086610c433e8db51b7636dc38686cd89521d62243c1e709b2043c6d281d30a9636ac0458113022230ac36685351b6a21146d684870afa36ec6db842309521eda422c20b06961aa43a5c6ab09733efc13d44878af615f42f884b9090d1b360148023019a079c26c810f1b4a152c6d5811302221684366874b1b6d1b360f388451b6a13640878da50116074c2a58dab00d204440898029004603342d0867d0e1a0e4c0348c2b07f6128c24385f10af61b32243c48709d121160f384d9021e369404581d30a9636ac0348111022600a401180cd0b4219f43868dbb108a36dc25488f587f60e4c6da48459b4a1d2e034857d0d9b35d46d645a18d9a16846dd46cd985636d420b8db90d9a10746db46cd8b5a114c2bc85f1090e139a2d0c4231b6913660118029019e2254066842d1b71079e0878da503a6152c6d580fb004600a46df88f5019e22540668db9085636d46dd85430c56079c3a585a083cf22546dc842b1b7610a46db84a901661a5c366819509b2068427581e7108a369a47acdbf11de36d42a58dab0a86043c6d2808b03a61922477c4251b69152e18f854a90cf10940be8cd907be3f1c29c8dbc8a9736d46158113022200bc12e854b1b7e14d40878da511de09a466c88f510ce07546dd842f085636dc6dc87f90f6523d621288951b7210a42158db71b7636f41c984a907c2444c1e648679856152c1348cd91b7e109429a808b10cd23be6158113022200bc12e854b1b7e008c01480cd11de33640be80f11b7123be0148023019a033c6158113022200bc12e854b1b7e109429a810f1b4a022c477886790ce3f1a477c029004603340e48da721fa40c43d9482ba0da05240a78dbb08e6139c27b882b1b4d23966dc90fd01e2369c66c816107c201f23fccdb504ba097c29a90071b5233643fc8dbc91c7053c7ab91ca8a97152c8cc48e184ca36aa465c1db02a20c6c6d84863839e218a43fc4750a8621fa464c5350e8636d2461c41b1f9522ee1578fe291733e4435448b587d236f244ac0dd01c22252458c3d720fd22ae8848dac914715f46db489f81be036c44acda700a23362429c3e901ba106480d482b82c2) (ReplayFast.packedGroup 6 0x36e406780cb055e0aac1548dbf1b5636b429d86a90d661c046da8113072236cc27e811787da115208ac58f054d044e1f090ee806303dc45d40299b4e3364014803082233e646d54031816200c41579048816300846de402980e200a2018cda719b236bc3a28dab006236c408884f31b4e0de466c80b7082630ac27384e5016211cc6d2814d0d121b8c8328dad0af60c5438c411199b205841638dbc8063369c66c8745006236aa058c3c31b6e10746da40319f4e0ae4014c7451b5500960188db5022236940128413084610740a78dba804b04446d280251b4603ec011802902a236ec08b80b1022636fc1058433019a04546dc90fd20a203c46d38daf19b205843c34115816205446dd8191022e04546d58db5004a368c0be8da7039604620bec1131b7e05446dd81151b5636d4011802900a246943d58cd91b5e05f437f87011f2219940f1417d9b6a1eac0898dbf02a236ec08b84330222369401891cb029f0c4c6db4113816205446dd8023022236940a78daf20a236e46da81151b56150c0c88117004a368c45981cb1b4e0144089414f9b6a04546d5854302a236ec0588191022e00946d18023005222cc0e58da700a2411c66c87491b7102c608b81151b5636d40128da302fa02c40cc8dbf0a861eb46d882ad056636bc6d686e50d5236e4359870108421e6c6db8f3f1b6502c608b81151b5636d40128da301f602c444f8daf055e0aa40a78dbf1b5a1a242a188b88333045c0128da301f60aec15a8db11b5a075c81d417d822e05446dd81111b4a00946d180fb095e36dc047817d033236fc15d8db103ae3f4a0ccc1111b4a05446dd84af1b6e128c08b81151b5636d42a1911482fb045c0a88dbb004a368c07d80b1029e1a0c382817c822f04546d581511b7636d42398117112a227c0c88db91b5e032c27982af0552138c6df8dad0a861aa4819817c822f36d40128da308e604546d581511b7604446d280fb004600a408b81cb03ae369c6d8805109ee10a466c836d1b7e36dc2a183930332411c6dc87490e8636bc37e9031070e3d542b7914a8333032c88841179b6a11cc08a8dab022e36fc1058819022a19246d54117822e04546d58db50a8619240a88dbb022236940118029011e36dc21784af178a033208bc1511b7604446d280cb022e023c6db84af09d1045e08a8dab004a368c0338fcb0d5a045c6df82b51f0e36b208bcdb50a86094208ac1511b7604541588dad011a0aac6d7889f004a368c03382b71b62075c33e870d02fa3f2c34280cb01f6045c6d390370e8e1f5a0bec1111b4a36d425184af115a36da08bc115056236b404682ab1b5e227c0128da300ce0adc6d881d70cfa1c3406581511b7604446d28db5022e11cc27b836d09c636dc25188ac822f014466c8115055636bc44f80251b460adc6d881d7056236b404682b91b7e02fc0a88dbb022236946da80fb0df6056c82e87b303363d046dc411582a236ec0888da5022e00946d180fb004600a40c8834b02fa36fc1058433019a3f4c0e581d71b4e36c408a84e703fa0dc20bec19902fa33646da82650f650d2e0cc81511b7606440888da51b6a00946d184730696051c21d8dbf02fa33640b08da709ee0db46db808f10cd10ee0128da30696051c0a88dbb032236d403380fb041610cc05c8f55105505f60be8db4869700946d1847302a236ec0c881111b4a03ec1a58fad0396075c6d38db109ee0db46db84291b7e36d40cc81511b7606440178dbd06321bc43fc8dae885310cc888436d885e485a1a5c1511b7604446d28031011e36dc194c42f062712bc201419982a236ec0c881111b4a36d40128da300ce008c0148db9208e10ac6d380cd039603c466c8161033211cc27984e3095e36dc047872d0cb623946de419982a236ec0888da51b6a00946d180fb0df619dc04783db1b6e36cc2578f3e8323008c01480cf112a03342158db882a336d407d80251b4641b4345870102a236ac0ec847504ca06446d783cb113e00347e9419184d236f41f08cd882a306646d78db5062636fc2a18151065206420a8cdb5004a368c07d82a91b5a05448364313833236bc0128da303b236d423a80fb055e13647e9820b811a023c4518dac8407150c4594199913e06460128da303b236d423a8119903222ca088c19102220464012818d233e36d40cc841d1b6e1ea42aa4199811604646d580251b4607440c88daf113e044429a8648832306446df80251b4607440458db501f6008c01482af09b20664066884f01e603dc66c8da71b72058420b8fac833306446df80251b4607440458db500ce104c2188433085a19f46db8dbb1b721c041c98475103e0f2a088cdaf022204646d58db5004a368c0118029033236bc1018db1113e06446df80251b4607440458db501f63f4c23984751b7610cc83c883b0b16139c27a85ce8407044444f81911b7e04646d580251b4607440458db500ce008c014820b0cea40a4101870508e611d46d68dbb090e03342be8db707260fec2518bc4841736d40128da3004600a40ccc413082e03346dc80f121fa33643a28da68223227c0c88dbf023236ac0128da303a236d407d82bb056a36c46d6834b0222080c0cc8423082e128c6dd8db909e63f820c8c20b1b5e227c0c8420b86da032c6da81191b56150c0128da303a203ec15482ad1b5a36c410588830696))) (q (q (ReplayFast.packedGroup 6 0x1943968fcb1f023b1432d86ad000a01f412783c51b6901d608c8da30162033c0288cd901e6369c0e58f98801b04646d180b101e6369c0e580f71b72033c0288cd900ca1cb432d88b500f9002e08c8da30162033c0288cd91b62075c0058daf01e6369c0b081110f8e002e05880cf00a2336403281191b4636c40eb800b1f961ab4342872d0d3a196c0068dab1f32078c0c880750405003603c81191b4636c40eb805119b2019405880cf00161cb432d800d1b6603e401b803d1b52084c05880bf017a014466c802504ba14d48b78db71b6a1d9c6de40f980f204646d18db103ae014466c80650162033c005872d0cb600947c0886d1b4e094487e400d80a2336401f80f8801701e405880bd004a02340478001001636b46db800d1b5208548e78db301f2196c7d1824d04c236aa07cc0b1019e014466c8025022601dc87e814e801b0af4028822704e602c46d8807901f2369c87e805119b202346d6800d0002033c7948dbd07d201ec32d86f7119103e60288cd90116369400081191b4600940b0884b03d901e608c8da31b62075c05880cf017a014466c802502e636ac0be808d011e00246d68db7043601e46d991cf1b5203e487e8da702c207f207cc08f1b6e02c40458da50012000408c8da300a210d413280f904a2196c3408bc308e636d48368dbb09ee0db2128c05119b2080e05880cf116a01ea0fec1491f2e403203cc17d0012000408c8da303ae02c4067805119b207f46d780f701e636e46d383e502c2446403c41fd82fa022c6d2808d1b5a002408c8da30162014466c802503fa43f46d3837910963fca0fec0b1019e07f433186c91b7a16dc1648283110907f6028811319b105f608c8da303ae02c4067805119b201943968fcb0cb61a74342819102fa044c6d941918232368c0eb80b100a233640128db921fa03dc6d38daf1ed20de46d2884b0cad05f608c8da303ae014466c80b1019e02f405d802518560c5419081791b5200f445a901a82f3084c41a41738232368c6d881d70162033c0288cd91f3204646d18db103ae02c4067805119b205846d390fd01e636bc6da83df02e60004005909b238904660bc88e1016205e40798da701ee36e40be8473090636d46dd8417039e04620bccdb503fa196c0bc8dab02fa11cc40c8483032236ea0fecdaf02f236ac0be847303fa120c6dd41fd80a2336405884230232073c6d390fd0f56098c0f1800721461aca08cc0b1019e04620bcc02502f20c7c7e6419188461bdc05880cf00a2336403283d107a60f7c00690fd03fa1cb20bec025217502c60588db4822f406c32d800b1f460932089c03f07ca1fc205bc1cb1b4d02c601280b1016e045c0be8473217502c60288cd90226227c0588dab1032099c6de417d822e01bc0c8841d084636dc0be8dba8323044c0588dab113e04620bec17d1b7210ac0288cd91f6206441ea884d08a9064608980b11b56014466c889f100236fc6de82b50a7a36b435486b31f461c0432d83cf000e471208bc17d1b72044c0588dab00a2336444f8da3022e14d40c88dbf1b7a00841f082670ece108c6db8dbb005213e410182511b623d2c1c28de284a309443578fa31eaa196c5e180032389080e0be8db909f211cc1b684cf0312071482e4191822602c46d58da302fa36e444f8425040611cc23a90b11b75045e08980b11b56227c08b8dbf0a8610944388648822f368c0be8db9022602c46d5805119b236f4216853d07c221c43d28767203e36dc6dd802909f215f46d686a91f46196c86381171b6505f608980b11b56014466c889f07be105c40c864282e701947e5901b0d5a05ca058c0b1056236b415c8dbf0226227c6de85b304c23f3c6d440b180e205f46dc8fb11b6e36d40be8db900e206446dd842b016203320c8c17d1b7201c46de811300a2336401080cd085a36fc29c82a90ecd05f6038811300a233646de802107d203341638db50de236fc0c88433086209746dd8db702fa20bc23a88e32396000c380866504c50b1e6de8db50a6a104c0288cd907d2044c2db889f0de236fc21984311b7636dc81086ff1f861c0436487130cca1f3c3ad807d09d6369c0ad820506ee477a154c8cb03b2368a089c1131b5d098e1ef87f08227044c6de414f90da369a089c8e1022614f46da411380a233640898db507c201c46d5814f04d636a4105d023007a21f2089c8e1041636fc010805119b2098c06681131b6a1094133426380a2336420982631b6a099e1f0864284c701440a78cd8841700840288cd900620abc6dc80cd112a10c46da8db720421bfc7c890cf007a36a412f8dab0d5222aa028c7d3041636e40788dbd004201446d3806d1b6a098c1338dbf085a033415c82b5057636ac6d68db10d521ab4363878b10ad099e6da820b1b7236f42d9826f04ce062c1f7426381e236f4010806d0a7a14e46d58dbf05723f8a105c2631b7a0aa46d1820b1b6a0aae20b83dd0a7a1f3c3898fc30d5a41ea154c89f1b7a01446d381cb1b6a105c1ee8816841701446d3802509da20946dd41fd839e369a0c8c2bd1b7e10c46db84331b76023c03588950826084c10d8da91b5a064433d81998d7a43c20c8c0cb09a205f60ec81db064905460bc81531f9a11fc2428316829f03646d38189112a36e406c8da71f76227c6d780d90712369a089ccd901b2369c44f8daf112a) (ReplayFast.packedGroup 6 0x196c32e86650cd21c542228793013e373404583d31ca106ee0f2861b0bf6185c3b5868d02ca05a401d876d0dde04ec0d0869b026a004405e806f00da009c00b853d086e08147dd831d09d63a3c1fa80dd082e1fc432e86650cd21c541df844503761e4c04f8dd083cb1a2434d413b8d3604ec245886b098a1a6c09d848b237a21aa09dc13b0d3e1f2a09dc135027613243d0413b8d3602f409a81ff10c221ac248861b064601c403781e50992221c448887b0276395c72e853d1cbd04ee30d8f2d0ed61a3419188870bf61e2409a8023002e04ec05e81ff002201c4036814510220cbc3fa878f1d9612ac67a8e151c3a0f1c320469b80221a6c19788088d37004435b8135068e01bc42884a1093a12f4306885509b63a5a191c3230d36216435bc33923291a6e191868990c221ac248869a86470c8c00880710aa6165c344889d1d9213341c5885d091646e2344c0710aa6165c4508f3306c246bc40a432380220c8c35b885c8647186c1918361235e20a41b28804864701c42a985971e5a1d8c38b86111e6620a409a87b900e2154c23980c9018e01b4197860b100642a4191889702560fd422e8688848b09143d346b780e2154c2cb80111e66470440446a98d522232358c35d053d1aa626388728d3f131c3e24135826a46d234ec7bf0996202a09ac49302691a6e44884c710e91a5626380e48c37186c4204689874211c230dc4c7107d107e20f8d9d236e3c72110c5810b0e0ad4110441f8c36107c6ca44ab83d23a8c06d816a873712ac217839a896b17f425a46878b262dd2342c5f10cf311ac33c411983ea046233cc469006919de2658b8e8cdb106c2da84448cb3143427cc4f90641195e2c7851b04fe160a327cf290b05192604a87b48117022c7c6464381163e7a319c0db2252431a303c131037d1816263893a8b97172c77e45a187fe1682301c111118a04b446e45d189962e4a2e5c4c9130106a60d480028b8327e44fe855b13e9168626e84b68b2b3b6c6e54579844e3faa2b7c55f0a0a1f8a12ac27f0a360952112c27f044910f621e85bc8a97337c7d986508a57174c701452986ca143a28bd1bf06f9090612087a68a1f0df47f8877e842f085c303899102462972281c7970dd113e62d590c489e3280c4a8812d14f908fe11a823f006913b64c884c7130513a6274894d024a048c52d44e9923a231c09688de89cf1dd436744e5961a158458544e3947628f226cce211a86397a268c4c117ed133e134832a864f081c193824c8347068c8b444bb8e122b4a25cc365237512d62fc8ac489532b0c56e414d8396053220fc3dd083d121e06d807c890b106c81f44838b16172a100c1d504010b5e1ab82d688ff10743ff446787d2203a07bc4171161009607b8024887747d48ff442980721f9a1efc61107bd10861f9817887ef163484643e5883619e21efc5f90d3d0f4e0738ed8829707440a543d1a2d23fc47b8434d811a0d321dec60106ca3fd488d8630870f046c89543719f56464a1b6d193054d0d2e38d871c864f1aac33484b51fdd0c9627083ff01990c8e24d844d09390c862c38581062f0ad42d6408d811a3f7204cc0990c66371a18ac337065e04f2189c0f304090bee4e884c7139d0b1e32a86d4855308ac39986d12426149214dc5030ba2374c2c142999bce3dc20bec06b02f9099e2b485671709098e5d684c717a907be0e581ee84a3048c0958968832f18d40cb422385ca14a210dc6030e3e1cec111405d80ba3b0c1de4099813218cc731828b1ce1084e51783ad1461080e302826920e507f614c81fd024a04b446d41fd9232048c52b41f784c6105c89641f3838601540e041eda196472a0f3c63921c9067621890808323162c2c782e08017002c32c81910ad615945fc41918cb22ffc28e8659180506062b38f3482fb13c4212864e82f3060417d41738a56144428783b321ad053e2d3907c82330d740e0411182220494095894a822326340918a5881f317dc8d540cf8b2e1f7a05bc58f23d20a7c2cb8e08816b006c099900a81631654120908e80f310640ed872c80ef037c7e5407583561dc2028c0fd0d6100a61ab838c800f106406b84090952065434d86970e1a19b41fb80070141009615785bf05c1003607090968017145c5bd85c1170100262d684310b0d000e0018db50232368c0588051082e10942118db921fa36fc0148dba800701d46d5800b0232368c05880bf00a2336400181611b4e0c640f340038232368c00180b7000601e432d86f71fb604646d181d91b7607446d2800b00ea36ac004800d1b5e009403b8323064e36d405a8da921e236b410d819d1eca1cbc08a40b5816243f405e80bb00a233640128c2b02f236cc1f28391079611cc3d984291b7d01de05880030232368c0e88da5001601d46d58009001a36bc06780bf00a2336401280771b5a21a442d4077833a07dc8744003801204646d180b1019e014466c80651f02000c7d640098232368c05880cf00a2336405a80010012446403b40758016014466c81191b4601d40b08da7070a03e203ac00b0232368c05880cf00a23364088837700ea19841c286a11b4e072c32b84c503e501d605880cf00a2336403b8079000201d2088c00b01f30a6c0584079816204646d181cb1b4e43f4067805119b201f43d58db480eb01d46d781191b4602c4067805119b2)) (q (ReplayFast.packedGroup 6 0x49c0b5803d060d001e003861b0646079434d91b50916004c3b686ef000a00040598811065e1fd41be87630da208341268fa30cb61acc38a86af0dc21aac1bf8789110e05140a385fd0ec21c7c3b4873d09d604d4008806d00c647143228461078e142469f84770eba3eec1728d9106d6038c20c87cf1ade1112002c001016605140f285fd011e0c8c30d869b236a122c009876d0dde1dac34687630e2e1d8409d8007002201b4031845d00e2057c0958129019217dc1ad8005022e083c12686ab00de040432283c71a7e0c7431480e5018e01b41718349062235a42c7910682030cbc3c2406f849a1aac177806f00da1d7429f85370a82040208bc3230d3646d4245861b03ca43540094101a2aa086a072c5090eb9032630d801103ca001c191869b236a122c00987610ec61c5c3b5868d0eda1bbc05980710256079430d87ed07a2200a038c5fd00e205aa059c32303ca1a6c8da848b00261d8c368887b03761fec09580ab9eba20da047c69b236a122c09a8023002e04fc0dd81e506461a6c8da848b002e04d4011813f000a17ec08d861b00261dac346816b0eda1bbc3b187170ec2001c00880e500e311741078471049a0dfc01f80279f46196c8e240138c2e3cb42fd8898800f00040f28611026a004430d80bd00e201b4003886b040a07ac7568d3902be38540138eb100263aac01f8391236607da009c135017a0814038806d1a723ab40f286110022008c8c88eb509361ddc17e84731d4a00f42338cfd03ee19742ae80130c9a08c2013c135017a0814038806d1a723ab443581e50d360c8c00883ed1d6a3aac01f8391004e197435191210aba130c1d84027826a02f410280710d360fb47558eb500da34e46398011019210a48638ddd1d5202ac2e18458800f00040f2869b064604d4038848b000e3eec279844d004e058475681ff1d65009e038806d1ab235846af84751132158444d4007800202cc34d848b09d6079419180110c3601c4036800703ba05740ef81611ab2009c26684751be6226443d889b06960592013c06d00e200040038161026a008c0ae8cf7002e04fc8938d5d1e26186c0f481dd016604ec27580c9017a009c6af84f50c52023c6ad84030b1e12bc74a408f80e201b46ac8011011e1104388870508fe12f4072c32f1021023e05e807100da009c00b84050812355c87a8ce2800f0004059813b09d604d400880710046001c0ff83c902be03947588e151d6631cc06e91270eee13d43148ea5007a1fc432d86650dee1c5422281011d5e472c0a3808e8203031c05e80710aee3adc0c885b51d51023e047901a81cb13ac0d080c900e2009c27b8ef11c5606c40dc8e9f1bd6074408080390852039432d84090d22045c77743c980e201b469c84f71abd07fe00080b30d36122c27581e5064600440ec8475113221ec2fd86170ec61c5c0b2812b0ff606ee197881482cb12f426b87231f8641fc1e5845f08e1001e0d080c900e201b40138ee91ab23ab40af84f71c523bac0d881b903b23a746f481010852001c32d8ee70d22045e20184a3032902ce038806d0166045c20b84191ab23bac0b084f71d59045e038806d1aba3ba40b084231d6213dc77840b3826a01c47dd84f30166058475684231d6502ce038806d1abe108c6ac40018c3601c403780011cd2045c0f5886b0166108c20b8e6d09e639aa059c07100de01b40008d0d0022186c08b81e9026a008c34d81eb10d6058c6fc87771cc200f403d86650e2a079405981651cd611142b08e6e82cb01c4037844d1cde1584354411783ca186c05985fb0c2e1db4377876b0d1a01c4037806d00023434734813b034204d400880bd00c6005c72b8165040a3eec27b803b09d639ac73687f101ba105c32d865d0cca19a438a84450f26027c6e2808b07a63932059c07100de01b40008d0d1cd20c8c09a8011017a02cc0dd8e570ed608147dd868d09d639ac0b28887082e00ec34a40b3864601c4037806d0002343409a8023002e058c6fc813f000b0cbc40e40018c36079434d83230002045c00281eb10d6122c44c88871e5a17f422e87610e3e11ec2118478800b045c0598005000200440dd876b0d1a059401d883d00f506ee19181e50d3604d405e806f0046005c7968899103a122c1978887040a04fc3fe812b1bed045e002800103ca04d400880bd00de045c0dd82051cba1e9472c826b1caa081c0ff8f2d20e907fe7ff861a8377000400281170646186c0f2869b0022122c44c88871e5a17f43b0871f08f61e9475141178c3600440f481df0ce50016000861b03ca1a6c191806f00da345c08b81eb10d6122c44c88871e5a17f422e87610e3e11e42118004822f079434d8323026a02f4037806d02d2342434782050eda122c7968898800b01bc0368d170002004430d81e903be22a2000c06f00da000468b853d1a3d000634d861b037607ac43581df03d2079409a806f0046058c0008117007a001470087771ccd00162458004822f1a6c43581e5002201ec32e864d022e079409a806f0046005c2ae853d1c0204fc17e87771cce081c1184117891601bc746800588460f246d088a08003045c000800500c63e4a08bc011022e01ea0ddc1e50c3617ec30b876d0dde1dac346813b034204d400880bd00de018c00b816502d200ec0dd8e5d040a3eec27b84eb1d123a2c06e84190fe2) (ReplayFast.packedGroup 6 0x15842b68686817b08840b9807717da1e9c11380bd1fbe2f8c14c8b0c82033bd403b40bd82e6040426880bd17b6246c2b2849316d102f63068173017a131c2498910817b15940b980bc8c1b05cc2638bb28bb318f479e410182e601dc0588337126a233419988f9020223fa296c32f14b1088611080768a23158432085d889a305cc26884c11749088630685f5004214342c687a707ee1a6c296851109ba0bbc1cb822089bb091c11c803482e701dc2c8817309ba2dd416f80170042053a34fc35b21b11a7651784cb1281137603b824121a201da0b9c611066e126c03b84dd0b2200840b9869b8bea14348a945a58b4a4202342c63b06c20e0c8078f3282033dc43b686ef0ec61b6c1b28299230e3fd203bc10100ee1a14010858b16ea005c16f814e8d2b1504347cf1913111a262638b3284cf1324263897c810f021c4c541018d12099c2b28b650aca0402133c2670d122f4c2638baa8d1315ac133855d16ce1a1e2638b5c8d0b1a145d0868504ce15742ec46859716099c2ae86408cf329242638a568c8313048fc45d99746131c5e5453780363ea228fc4cd071513ee2b28bfc89c707cc7d48ec088a3112422880cc89bb0cdc8f344d59286251224fcf7314b911863208bd8853b0b54343426780ee050e305825b053901de3088077028615ac24f848f0ace122c133890916d217e43088461065e138a24fc32f0286159c33c81430ace0cdc24f84d1979a130c5c7449f8286159c24f85f909a1127e2b3846109822492238c4c71ec105a626e80cc80ef0ccc0b481430ace15ac03b8b6f0926159c490832f14be2fb45de84618256185c7658f750ec614842ec8f1080ef13ec03b8143065e159c1e8ca59024f131c52540778286159c03b88ff1682117409585fd1e5a1d8c38b847080ef159c28f8077161a0f445f140778ace147c447888b12362f8c58681df1e5a1db437787611e5e1d8c36885fd1eee3fac4578ff5093e049c08e822909aa01dc23086468a3f3cb43b187170da21d842fe856708ba127c238812b11f111c62388eca89f705a424981430ad613ea24fcfeb0a3e42da0b4c1430aba159c0b4853717e50abe15780cc82d318440b48337093d11c6290847082d30cdc19981688cf3430453341698286159c197867912362f345de8a5916823cb43b1876d161a1b443778feb1ede089c1b081688cf319e42608a668cf313045f38b19124a17f4008414382860cbc5368bd5066e24ac60085f900222c72339c48b0015050e308853f028615b4247867304ce241c2fc832f146e48040088aec8ce7050c245853e8a8313244bd42639fd6439c7fa41438286098c2b08bfd066615845a786490e4d050e0a1826288f3131c48641438666050c59e814308f21924584447997b2050e2a083330286059e2638b3082870cbc12d860b0c8219247b8876d0dde1dac34687610e3e1d8c38b85f90ada20e45108b1302561bcc22e85091ec63b2c23882e306c20d9c025832b028611e40b384d5203519261b285088c83131c5d845418666150230dc4dd0aef0ffc25945418ada14fc2a08b27092623f22a0c541125e14241b288f68a8315b429f86110926099c284836515d914fe5c58ba08a6f18442618f6082d33cb43b5868d0bfa44bc12d802103d63a8c15e827300e601fc0b481e5028647b2284cf710eda1bbc79985b306f513ee2b38b5f098e4802191c465064513862cb917489af168c86d44af898e28ba255c4010b0111fe263890288f718f40fd8028828b09d414d412982522daa064c0c9028911de54e84c7153d099e5bc82671705117e2d485ab0199113e01e8d34888b131451a4437886e132c2628b58886f25bc261896a8807023c2c443d3895a3e3a1e4cf7d1d8103be0778084878f45cc84c43b39eb228e21d8c125117d083e16d820e80030004324436b80021a121a5c0010cf108fe000823e864b0004192434980023c82191c00109f5053e000814e863b00047d842ef8002473a018c001006108c6000916284370004901420f8002410a106c001235105ce0008172840b000427041ff800245ba0fbc00122b507960009158837700044a341b180020eca0cbc001111106460008ea082cb0004823415380023d2a066c0010199051e000844e806b000401a414592da132c5ab4125825a049446940c98992032209dc2a90ea504d605e8b688253131c5b0411796ca04062638b5a81cb164c0cb40cf95ce131c57440c9898e25aa063d17901d20b8205ec4c716bd02ce5b58a5116ed02ae0008679130e00d2047c00120c501c613a80ce80db163c3144023800204dc8ae40178c723c02009c10702a500060008017026a008c009833b027d004e000806d06ae004c16880bd002e42f4000806d03f646d2037c567220501b600083330d39018e1c887728027000419988110002031c26084c910d61efc31e81fb06ea00a2008c12b1eed001e2c78582800b05840ae8c0a8003000409a8b9a80031a6c8da848b0646001c0f280130ec61b44002800102ba06ec05587fa800f0004002815d03ca004400391c31061004603184c70021018e0f2845d06461a6c8da848b00261d8c38b8001000a057423883a102c204d40368023002e04fc8d88d0309e60fd2008c32f1015001e408832f0fe9001619181e50d3646d424580130ed61a343b186d1000a204419787f5000e))))) (q (q (q (ReplayFast.packedGroup 6 0xd64053825881271b8c19f833d0bee0c2c09b830f005a08942c781930936035409980f909ea02ac2a985ab0b5206ea016c33f0a2605e419d802d010209a41f883f301a6154c2f385970a22468c3d5402d8dc604cc09b830d06160c3c0bc833d067e0cec2fb802d04ae07fc0998137034217dc1fa82330fba126c2758d0109e613f4093809301562e741b787e30e2e0e62119c5f70646122c850402d867e1b8c099813703420c34185830f06760cf42fb827307ba1e8411987dd093613ac22783bf072e0e54019802d0a32154c0fc80e90b2e070c7be80ab099a13643538403155e10442038dec89b30e2c37f444f82f20c3c1ee83f4883f2e5c2638bbe88073b4c6be8e7b089e3af21cccd811d7e3b542278e7e83ff0efc0ff839887bb0cec2a643738c2e1db43778f3306f62a6a119c373214905e63f886e306b6068419f840300160cf419d82fd09b20134138826f04d20d640bc8477038e07e41b7808500a61ed476a8f071df63b946f7828b040e107c1194179826e05e423b8085076e0dcc3da83dc89b311dc1db833f08060cec1b787b50a3511962c7922088070cf419f840304d213621acc3590229100e1db84030dc61fc41ad85f70b1e11dc68081a4844b144c12b822488071b8c19e833f08ee100c0d2846504c21362232c35b062211942f4909488cb0d6c23280af20ae071a232cfbd00c1100e19f86e3067a162424e8133026e0c2c1878513067617dc30485f108ca1fd412b80230176100a3fac273004a44f22c4c1a508ed15363fa827283ff144c12b88850a9a07fc2c447f5804a154a26cc7a1093911fe26c847f1a091fc619f833d09411cbe69d8ebd1d4e459475d451b8fe21cba136d10504da146a3f8c7f11aee0f8478147f187ce0f646bc47b58f6a1f0c25d83ab07761a9c25d8d2121923cda28dc4530b9d0fbe02983ef1e76021210cc51b04311fb653d8365151908660478219012a1612288c5111739049e27e81268a231f8c28847a985ea1ea238bc8d90ace1c5a3f3cd811d7e39fc6ed8e388a8b2d045a18e83167d05062828545028214923dbc53b0a723b8a1eec7b707ba3c0c1f18f088f6f3c2c3db8f0c8fc71f0c26384bd165a2bdc1b28b9e8ecf38c471c8e3519f61d9c71b4575817e03042d64219811e15ec2ba80c304311f5e73c91151ced1f3e3e78ba88fa71bfc3e7c38b0d4d1efe5bf8b850aba2de23dcc7b90f7e2f5a3e5c63f01f11f1e2d180168f8b47cc5f047c395822a3c1b28a7c8f7f0e9c1d58bae8f730ea41d58b9089ff13fc07c460f8ab624ca28cc5190f56183a3dbc3d71e0d0f761ee83d91e09100e22b80cb0502100a3dac3bb0abe12ea3d9d1890b46460a3d6ceb90b6e3af23d5c45f0aa51ea67be900a843314642c282190b591e964378be48f470eb45f0466f8b762f522f7d13317c117b686486168787244c263891c873f0d3c590401f803e17b42f485ef073e12241e1900a883f0ea41d589d6835327d42b489fc8327382c191409983260264337841f19fa057c0d48e2c89b313640b181611c090c8e28983228f431824839479b8b16173a191ce1f064600d2337c66f02be000c71982871c5d19be6e78e73050e39d2119c04305163fbc337823288ff350c68f43fd88fe241212cc45f04b243141fe80cc8807115c216831d018a100a3cbc0090b051e4e15a82808b0b160c2c28097011d1e3e3ab8456883f00ec01c8002834b069420f478981960dd23c3cf6d0c291e167db893c83e7065c0f941a38972068c7ae4783954a2ad23bac2271d010a962c9809501220a941514773898e276a3b8c4c315e91d765238a548eb7131c4cd4445888a25023acd17b1676131c59746038ea223a2128c8bd04a223ea1d8c12b100d044630181111235049609283b112811d4626388e68e97131c46a47499682131c59a469f8bee1a7a336c0e30cd912a62fe84a88437030410d40f581ea424a028c06900a11d1e01c87828e87037c423400d839e003205ac35b01691cee1f4921a885f10bc886421b818a086a1d2c3a50a0e148a397cf0b1b020f6c7834727832e0702391c2c11fe9034e06983f48e3f07ec8cb81091d811c763208abc8a6314c4565467780ee2b3c2ae8ad48a5b14b433b471b80ee2af42b38ab887770eec56b471797322f02388cb0904cf131c57d408784ce021a386c0770a291c265298a448dff2b042638ab08dfb1bcc1b28a7b0df7131c53e46f3951e1bc62638a8c8a2b145455346e588c6450c81a45d180460c42276c4ed09921742272cef90992131c4b344c589ca1312371c6b70d9b2a8c26589568d6f132426389548d5f2ecc2638bda895f12bc51846a9898e2aaa351caad0996256a298c4c3155906960d285311b060f8c6c846878bf218ba33bc6771319192609e80028c83131c556452d8992131c4bf44c5956e13144ab425f84be154a272c4c912b10c6655c84c7155108860958ece82e72fa41954127815e4772080c05700b6071a05ec31904e501de1978077017a15840808a75066628b43248a22817b01dc0b9852d065e01dc0b9812680ef01dc05e8561044205cc080864117be13942b0864906662cfa320c3df002213462638afc80ef134405e856d0ac201dc77a891916ce2e342618493179514467998fec89a302f42b0810109a214442638493121d18362638b948a2302f4080851089a3) (q (ReplayFast.packedGroup 6 0x163c200809901550c362c5814f0b8904b64f5812d127d0ace28982b284ab0bdc12a43098756290216cca770ab629ca0a0c22b02810b5e5dc83ad17c90aee313858284ab08d412a42b388be1542152c5f9168d09e613f80aa84bf0eac1d48b2a8263006c0cd8131201508ce36886db03250816125821520a9026604c858083cf007c04d40aba28602aa04dc087040a07ec04d856b06ae184428e823304f2079c2c5825f0d0a404a119c09b0ace1c72102c09b0aba15ac01082050c76162c16e90db04661e6c2d384511541081604d85670a61069e083911683273d741c391ba8137026c28a40f981f21dcc4f3409b8136021c168847b06ea0acc15d858f21a645020c7c273056e051a09bc609091217ac776409b8136021c16b82a48137021c04d8611034e13340c782db059a05542568193026d063e043847b1bea063a0d3c7991f1e069c23d834105b60b3424e8137063a081216bc2db059a04dc0aa87990326051c1e942a5810e11ec1b08357068207ec0c78d87099a3e3c1f98375056e0dc413941a78f121e3c7c7409b8a3a021c1ab81a7054a0b6431d809b05ae1e6c184888085af0d048f3409b8682164c16c863b06ae07ec23d80ad0bbe120c04d82d7014e464a04dc09b01990c2e88189ba834f162c31d82dd034e436c2e783098b4e0c220c7c18f093d0c262ab8450834f021c1a0861105ba08cc86481a7094211ec27083570b1643642ef847b1cfa160a17acf0b0a863b9212fc2330f7d021e00f84c503ee089c26a8e810ace3d6429681f7010e18e411b85a304bd0bce1728a8684f3162c78a42598eea07da112ce8109a908763b1876d0da21b6c37781a283ff09d417941f7844a051600f81ff0dc601dc10e84d509ca440c0fb858f09da1dfc3b686ef0ec61b6c36881450992068c57a41458efe1d8479785f912be25d41728e47028a11b42ed41ff803e1354371807704b23a0411481ff0506132c263827885e7165c8f441459d220d940a2427989da25843e487cd0bf23a441b285290ca609e46c38f3501be3efc21381cf0ce907fe0ff86e284b3087427242459452090e88189c8847b09d48a842378b16370204dc58b0566026a030c07700c108ce2c584d683ff01dc0ff42258f4e1a520ffc1ff09a9069e0d38d9e843b0ccc37141ffa20607de3c284c71f3907a630887bf0ad613ea0ddc58d037505f61ec817c80a3011c02841df81c2218a055cdd5015506ee0658658834f1ccc0dd82a9034d06ee5278a750ade28fa0d3c9fb13aa15bc4f2419f8b16171a0c9c7990c3603320c7d10302f3279426389ec826f04dc0aa41738a1a16342c385a50fbd055e0cf8172826f3df429b813682ab07ec1ab84e2826f07ec38f83c88267007c26a412f814e02a4047c45f011d049e31481c703ea18fa04ec09d13d504162c587c681fb1f7c45282810196420205ac19b016903e626191d8803f0cbc00f40d587de09ca05dc0bb010902ce3dc80b2815f1e8c5db409b829e160a047c585012a023c2558034813310cc1904061959e15845664059898e2c1a00fc01f0a2a162c34f86e2805b0af4807401f848a0cfc00f8abf098e2aba00fc6ff003e432402c833b013200b42b085990dfa3cd2016c33b067e007c02c90c9013221c41dd80610c2a361c79a87630eda166c36d86ef005a143c1bd80df039e0af42328275013643848a8881b094a069c0828f9e81371344585409986762b543a480990aba2b3a04cc09b0c2a1db4377809881370d94543409985060cf479a859d150e3fd48b48821104623b40f481df1f05016619f801f067601643d286a7012617bc6e585990efa1e0432a86ef0132156c58f89f50e462d4204cc5bb15320b044d9409397ba131c5da4059867e007c19d86ff0dfa0164030855d0ac211c45ea40618cee159c2848b4e80b3432430a87611e5e01646e5871c80b31abc30a876d0dde00b41bd82c1135d00b6344854480472f5c2638bae803f1b8c011835b0f5e007c11e8311013616ac2f4858f212a0cfc19e802d093613fc39580cc805b05e400f833b0b1e0cfc24587ca803f17dc00f82370612008c371835b0f5e090c191826b04de06840bc833b067e0cf424d84eb02ae402c02c85970b5616a40cb81c71f560fd47068f7d015613343e9836f0fce01841e185ef0f5a026401640619e661bfa02cc01f04c2154a00fc6e306b6008c188801f04d2063a00fc0230dc60d6c3d7831105ea0bcc2f482e302f2144c0d0853507aa0cec19f833d05fa01640fb838f0136155484a85970b560994442801f02aa126c2758727032e1ea40c681c70946100405580af099a1f4c1b7806108060e642548093078617bc04cc7ad0b6e2782049cf331e5a0dcc3b185b70db60e7a00fc35b062207dc1c782f50bd206841ea82fd08e6122c00f83ed072a1ea41e384a3064a1b94266809301ce0262049c36f0f9e018639787d703961d9c0ae80fd22da1a0c345867f0e0204bc1e780471da1007e7e6801e80b3008c371835b0f5e0c4419f833d013616ac2d480590936065c04981c680b31b8c1ad802306220bcc19f833d02f2026c2d582810b52165c2f48513067614d4239848b0aaa099403083ed00b20f1c04cc0d50e0e026410e40d5974e3ccc5d4406180c20fd4052845881270294066402d8f7635f2011c30f06161b8c016858f01aa0894011809304ca) (ReplayFast.packedGroup 6 0xa3c20881af0082028433586ad049a0984770427b844e01dc1c086c10eaa01c483b87df0b2e09ec1b4c58d073909ee1999223044e0e043bd807709ba1a6c15286150ec61b447f5830105ce09ec35d86e115ca1a1c1b484ee87031b4c3b284d1060109e61dd8380811f023c13c4397811e0e5a1b6c08f06d90ebe04783ae82fb023c0be400d811e0032028c08f00a101e604780788af7023c8044575811e230a2b0c08f0edd077e04781de8ab3023c429454d811e406a27cc08f1f090f9604783e489e3023c6a444ad811e4072241c08f0c950eee04786448773023c33e40b9811e02e21dac08f0ce90ece047872c8753023c7e5426d811e19ea00ac08f0029094e0478646842b023c1294143811e3e0a091c26d024618e403b8143042a1d8c36886db076a08ac0fb82fb05aa02b41ae83b90776177c13a827d0906033c7ae835302360634393426d803e12bc03b826d095a451c3b18e9b02562ba2136cb6d02563b1a091c143044e056c28e8077003e048c13682150ec60ea44cb8bcf13a10ea688183b284db162c14180ad05aa0edc2d78cc3196a09b42788c268247050c0ad801f0246089c03b801f042a1d8c74d869c861315d41ad842d242213e2109c21307520c222a2c4f300b114fe19981e68a6f125402c45158a2a109c20c8f1e8a2b3c6c20d8f2285131454144828b194514566428287190d119630e8625071a4062187d117027905463bb830f20d5043e0878cad02a10c46274807708c9086617985148197032c7f2408f811e08643b184d5101a131c4094219803e1b6c10c88330fca1fda10cc6db098e1fbc3f2882c811f14fc29b80588067163c0cd82190066023c1884537803e12543d885370672204a29bc537098e1e7a29bc12b0a6e131c416453f9126131c43b45378dba1f92296c01f1451146e00f8a408a33165c26681dd057a195c27fc35d024a040405541398ace13fa061cc51189616d462a4097812a025c06180c50271145618083d08a23122c02c45099eba268a0dfd17320c23f3429b81be89ff007c1e8406180c2159c33b44fb87a6007c16c812b0f8a47dc8fe43d387a624c449484f58ace024a278c03f23d5138e72d8d3d02be386a270c9ad03ce26ca26cc01f14ad02d600f80b480db0d7403644d783761e9a262c4c511e113462e980770c29131626388f286e71f041b9443781ae43e217ec5670b7107460e89010825f163c097426d8c7209b210cc513043105b6022816c858f0d9411e429b88ee0a6c08b4027807a009c76e429b867204a403b8437026a0bf4120833309a2422c3d38597044e0a6c25691470ed21954262429b9652275414d82c717a1134603b8437026a134410a44d580ee1862268c7630ed21b4432a80f9098b01dc5798adf136e0b045e884a50b2e422c57744378a6604c421b44ad80ee1dfa255c58d02b112a630a87630ed21afc32a80719e4e01c45e844a58b3215848374481984e0f6e66483db198511b603b82d908da12040494489919e267c09589ea890304ac1e9446d80ee47f2232c4e9010e1e521a3c01f068d117e2b0856502690dc61b889b28177168c05d43cf8262016214ac4f1060d04c631c87a70bea4394098829482df05bc1e7437186e22b421b4c1db06d1116600f8a1288ab13a43244451809a02d2227c49100b111263a588d6880f17ec3c3854685b329c416c440381b643c401e8fb487df0d940fe43dda04a10a213cc9770e861b0a0ced05f015a412a0b6c417081e0f5c16740fd833a03f2027c107009e05b413c43d387a6263c49643d38aba183a1e7c10723210b3e06b82cf014109e600f813e81eb314c31440598a2a016403b80f480b3007c384805901eb0ce45d3405981ea18441ee805922061d8c29f86d101f315e43d340f581ea03e41a18ba70666079c1e740f584f203e41e983dd0ec61d645d38b8906ba01645d483650a52077411980f487bb18645d343d38e1a2e9a1e7c2410a7d0f2603b8d8681971de40ee823280b3032c02c8af884f30ce428a41258b1e0d7415382a1015209e2091c125120a25b40918a3082e705cc1fb43c78c3e0d7405392090e550c8e2fa832287830ae47948796877f10ac06643bb8b261ac21dac01f095d0b6616c8a6e873f184403b81e7068d0e66705845e81372b6404d8ace806300c42198500825b04b44cf405780ae2f2210fc21f1eb90e5e1b2855d0a52440c79a8d870ca6037c0e785991ded0c7603b903c861b089c3d340bb8a26391200cc0190175068e37786d70dbe068a14dca3f1fd62bca10ac6150efe17ec5bf41b1a3362892098c131012e164431c83c10b8a067e2188348826304c41f683f6826316441fb850d076902d60e381c30212276202dc4490619015e05a824b00ae016c10a8281033e02fc31c863b213e460207ac01f0e11032e2608770816b0a6c7d580cb012a08541fb81b100be067c8af86210c763cfc05580b5026203d48c9429b842a442418e85c88197032c31c819e8197085414080bf0196115484e419f842a0a0488485a7033d092e10a801f049508f62eb823d05350e3e0ee9168837741dc0dd910686e308ac1b84373845642221b8c01f14290db6071904d1f050d6e21685ac86b310cc2ac433f805e006c12541fd80ee3cd2088c111042e16640fe433d86ba0db2197c42d06410c8e2c685d8863b15ec2be84808623))) (q (q (ReplayFast.packedGroup 6 0x3bc0638c3f04ca327c15e8e4b0b7a106c07b80d7022e010c81184c90d56131c90540f784ca327c13a85f717be295c82089e905260a4461f8c911616035c1038353216641c2077c0250132034415e85f517f20b9c3b4865501de2fbc21e8baa81df02642fa8bfd0bf22f4c2fb8a6b091e24a40088b1a81a30094065c5f50be614440054099804a0264288845e8133177c012862322f21e5c04c857d0196335a04cc5f5004a03442fd85df0c4645e423982bd01320c8466785810826165c1ad843f19920e4c07786130df21da4382865507f612f433740d18bbe009431191790f2e11cc2ae80d119ae0d6c2d68f4308623344209843f1992333c1c980ef0df21c141fc8409187e031e14980c681df332466891cb01ee0f5490f8cc300a605dc07740d18aba032e1328498818f177c311853f018d009613880248057122c050402584ca17cc06582dd01a200ac0498129203204d464f8c27007a309c16a85e10692104c10d8cd5199243742a1831b19ae32f401281db243e1584668413585ba09942f980d10056024c0948135182a00f416a847319320c141f08025193a03740f6819f193504d616e80cb04ca17cc068802b012604a480c82d50a7a14ec09a831b0692086c60f803d199632e4663802503b6156466241358be60344049853b0a7a099406582dd05be00ac80c85dd0bc60cac6658153087d04a608b826b190614f464640d181960b7406885f3022e01dc1a3411784d63242068c2dd019609942f9901900ee327c0348c2708e603442df8cd71dba1acc3568701022e128427984fd19aa31fc21381cf01b20ea208bc3d5180a3322068c511019f487c050402b85aa17d42f985f7004200ac3e88c908197123c02c401385aa163c04b83370196004c13285e30bbe163c8bc85dd0c4a17dc1958107222e0b4c08b4013812e177c8bc85f50bba178c2f981b9032e42e420980cf0f2e4424132832b0026013c245800b197a309c6488c9f187e31bc068914e81970cdc16a858f012e177c8bc8625019607e40cb80cf0f2e0a4c0e28265022f17742f1832b02ae0c944ee40cf8bba4252065c2d50b1e025c2ef91790bba18940e3872b05261e5c12d82b2805b098c0168e86819316642ff836501964512050c0a1067211da050c477066604a412680c908ee13543b686ef022e04d403b801f0346028451f8a25036206046c390910a1e0dec2cb84cd132e077415e865709fe28ca050c40b0252093408b80c9026a11dc26a876300de068c36d86d100ee033c05089c5047a3a441f781ff0a2609d42cb82ba819f11dc1c0835d00ee13543b186db0da2033c0ffc52903ba064a0d1c129049a032423b8077003e04d408b81a304b225cc4a0896512ba0a9474883ef03fe25c212cc01f099628bc08b807704b1068e094824d019211dc26a876d022e04d400f80a10536132c17d899713aa068c4e242fb80de28ba14dc93900de2502091c04d235a071a064c4770246032211ec01f022e04a43ed899713aa274c05089c50bf20e5a091c129049a016414d84d50ec23cbc3b18077003e162c08b812307fa07d417d835d066a102c08b80cf0db61b44399823d03260e065918369898e090a11ec213144a06c411e852283270d940c9429b89aa1d8c03b801f022e0aa4257424d8252147400f84770702093409a85330536093409a81310889093626a87690caa1d8c35f8077049a1e9c113807106d10e0628e829b003e09044cb436986662892123c2470f4d0c2e88f913e85eb089c09240298052155c107421984320f420b9cfeb14f5015e02b817285cf1354898428f8c1a2eea128c7b705e9090e2728059003e2d14514825f06ba090c5a08a8f051e2d0c26a87690caa1d8c36d86d100ee094459f884320022ce457091471eba089c08d80b704ea09f41a9818d0b421c9a12fca8f0672097c59e8243168227245a1806f0a59097e547828f168613543b186d115c2007c12f87a684a32a3c128833916850b0e071841904d909461288b3d061a2a3c26a87630da2007c5148feb15c109465a28a8f04862d041528b4304a2113c59242a58b32156c28284d5080e37c42528f5903fa1da476e873d0caa1ab46b79053082e038c27842518a0a090c5a0859904a1097e2bc8a2884a31cd4595424380b20a9414e8b2504a22d0c0988b3d04862cfc12f808884a317cc1528131167a090c59f801f053a02b45148b25076e097c24a813d04a2157c72042a5826209141478b42848b007c59e8243167e15741224243803e0164082828f168601640988b3d164a15ac514824300b218e416a8236851f0ce4547428d84b60cdc4ee91ec84f717e4254424d80821e9a0ddc1af1611028605089b6835f0c2c50d40a1803e2bc408b8af3063a285a020c077044e0e04360875500e2488c2d7828304f609d4146828f0586093402084dd06d206ea020c333044e0e043bd80770d360a9430a87630da20c0418385d705ce06bc02080a0849b0ccc911822707021d5403b85b90b2e422c452824d06d21372126c3810eaa01dc34d82a50c2a1d8c3688feb15c6414c57240a180ee0ccc34d82a50c2a1da439e82390b6a1044050866b0cce1ab412685470f26422c5a988490d0e01e4277427b80ee089c1c086c10eaa01c419992230fbe41dc2cb85bb0b720b0c1b484dd0d360a9430a87630da20c0418382e704f6) (ReplayFast.packedGroup 6 0x1bdc67c8ccf0afa100c65340a38026309a04fd21f07ea028204ec2a719220d7c01e91c5199e40e4810405b8026001465a401384c2016c00280131832012c65883e9014214d464384670cc61bd40b7405b800a004c60c804b19620fa405080dd0a6a18942f986230b6232dc65683f5082e09848668c8708ce00f432e90cf0cd21934657835f186e0a9c2be8129045e028c04f856709920272009c5350182004c2db804b198a0f8405083f5000a48542fa86250c46098406d803d215a433c32e8ccd0cd20e541af8c3d054e3fbc0d085cd00b5004e29a80c10096004c12d83d5000a48542f9812d02df15cc2b881658bee0164249839e825b1d0439486c70cca0b2c243837702b60d1a06dc261191d004e2fa80a100860fa400940c1809617d406080a100864812060c25b0096308c2db85350bea030456781e700b2124c80c40c187aa012c61185b7000a17d431285f30c4617dc2b98bff0e7e1bdc1308c13028e44d41538c1f06be33e461040958bbe188c03b83c10c9d01d62ad84f480b707dc2fa85dd0be617dc201828b025a17042bf8c488097012c02d80a1012217d41db805b8096008404a80050c4a188c03a80c1085a0ae406d805b054d055e2908c70828f304c2908c1c81b701d444280750182036c15c842d0b2e012c0108095028e016c0944147809617d40a3807702ae27dc2b389fe82af17d42f98f3309c21c1a0a3c5f304b626ca09ac05d068d04a60028289186e30c41428c3481b70ae41ad40c18a8a01d40258021012a00142ef85dd0c4a17cc31185e10a9e030406d829f1e520cdc18f90dd028e126a06dc0750bbe188c44285828183177c31182b10b0501d604a80ca80970254002807502520f541f6804b1986309c65a8cc9238a196c37b80c108e61e3483f85350846109466a907919ad030609483d5184e02541f6804b000a32d464891c50cb61bdc06d8cc900ea17cc09a84f31076126c8f78cd71002327c15b8165077e03ac060828b187d04d666483ed19860e441ea8cd508460f341e5853508ea31a409a842d20d104d681780ee8253035c6134117856e09ca068c5f309fa03440ba84a0821317cc27e8f5281a317cc7a384fd087e125a063c5f309421274279843e80eb025402c8c27192200f465e84fd18fe332403a80c68197001413940c7839a001465a80db1992034403d854d0cc6109420e86c919ae333c3c5857d194d012e0658c1d0096304a03acc27007a001465a85f50c4a18743118c7f039a031c20e8ccf06be0e5461f85cd00ea03d2063cc27000a32d406d80c70af503be18284a6812b025413085dd0bbe017c2aa835501dd03de1ea83b681df177c311832f0b01025607785f3012a17d4238843a81e7313c29e8c46812b02541ea8c27198600fc1308005196a036c66485df0bba155464f880119ae03cc8138ca681e710b418b40ef8bbe17748854095812a028206cc83d2389016e07580cc800b09c406c8c2701b2001460f80a10bea0edc02d40d9800a035e05085f5076e0346039809107b5032e01f803d19150256240809180b60a5c60f405b87b20f8460e404387ce0f8c6114025814217d4668801d87ae483a009c3b7198100160028095004202441ea826504e2327c6138ca707ba30fa002c3d50bea17cc2fb805d0026099413582710196010c002813d062231146238c43181600f406c807b0cb63e8c76e400580ba004c13880cb0086099401285f30bee007460880d113ba303400281090936464402d83f481a309c4132801d182a004c02e80cb008600942ef85dd0c4a18742f981c301d2126c02d850101a215441ac82ae81a317d42f985f7183e14f40498077073e2b3202dcc150bea177c2ee85f3089a03bc60f401d80ba004c13880cb008609ac13283d5004a17d42ef85dd0c4a17cc2fb801d18e231cc02d849b01a2445c0e1802f01ae037463e844d18f603be2aa853d00c2024a06bc03d204e31d4149917681a3081c1ea81b5185e426c214405b8c4a310c0e0815f13ba316200ec05d0026032c012862502c2058c00e81c113ba310200ec05d0026032c0b080d9034209ac13283d5004a17cc2fb805b18b6126c01e90ad09d6197433086690d42034408481b5027e30b400e809f050619c48bb8c5e81a3317406c81a10bba178c31285f30bee445c0e18c57005e07240f88377068e0cac81382ad18be0a4c140405b8c4a17dc4ee81a680870094312861d0c4617dc63f8c270086058c63480f513ba016a065c2710bee0094312861d0c46034408b8c7f184e032c0d0813d035a03d2065c0cb09d600f469a88a718d207244ee8c6e81a317cc1e182650bea177c2ee862300ee406416e82db07a60e642a8405b820e0c3a009c0f300ba177c2ee861d0be6188c1c483471f5e0c4c8bc819700b6425417087971fa2004a065c5f30935031e312861d0c4617dc6138c7f02c6058407a816f18d103060ad86250c3a188c6138c7f187e1d3c0c181ab01e9016e060805a813317842bb405d89260162021c16104e2309a012c265004a177c2ee8554804b0094065805d008617d42f982d106660dc408b405d80b200942fa85f30ce6123c2458271008617cc1e18c270142189430e862300ba03d40b18c7f1f76487a02ec5f50be617dc02e80b31985010e01280990d5e009404c80d105ce1da432a87630db6177c31191790f2e)) (q (ReplayFast.packedGroup 6 0xfc6238c971c1a04fa022c5f50be617dc022805f8666026a022c005001209cc00485f5008a327c02f8283031240640a8807723e2311a02fc009008a327c02580050086485401781890bee406403b91f1188e04f40d081b9186600e601c8ffb08510116002804b008648540178001008a0b24363865f0d5a078a022c0010be617dc021802f0142012c2fa8283067e011402f8be115b20cdc3bb91f118a213041558c4e80bf17d403b8165159d01162fa85f705060cfc1e882270c4a1874311804522062f5456783370eee24ac09580f4808b17cc2fb83d10bea2ffc02280d9007600fc74240458bea17cc5ff85f707a21cc439c8ad90dae0cdc8f883068087010c04e81831815010e04e8c0b00be010c60e800100123054034804b1846038c01785f71d8604f40d08045184a023c614841b013e10142078c2118124754194910f0372128c60780fb020e478c321408f805e012c6118009182a01a40008043183a017c04e8c0b0bee04f40228c25034202842ef85dd183e034c20b816d20f2302460d81b9011e304204fc09d1816017c0008009182a012c61180e3005e17d48e6844305061c4c0a886ad1dba304a022c1a10832077c60881b91812103c02282ce813b17dc02f83d1008630740008009182a01a40258c2301c600bc02d91f1013e027420c80a31e66076c20684ac8147016c00485f50bbe17742f985970aa2028a04ec5f300b617d404e80a389f6309a04fc93502562f8a04ec05f00b647c400485f50bbe17742fb8551184e165c1c58095873e300202fc0010096017c611407d840e01a42fb807d1482112408f827880fb01f4237890a80fb04ac08e83ae80b700bc02d40438096308c000804300bf16dc6134043807a010c604804b184617d404a823500be102470682ef1841017e31280050c46010c017804b18460004071803d1812017c03e82c90d961c5404a82a3239a121420a8c290afa308204ac5f70bea479203ec5f505060a1c1258c168087309c021804b18460d7c610800100123054071802f0b6e0b243638fc3183e14f467c404386be00f402f85f50c4617dc1418204805f17d41ea802f240a012c0178c2307c6309a017c04b0e7600bc660804319a101560dc813c807b00240654001809600146588c1900020fa465a4001809600146588c19242a002464980550002046c0c182730be60f0c2fb8449000a17d42ef8227196a0f4c03b8865096a3b2a000c04b000a32c460c80091926485402a85f50be617dc6258001007a016c03e403d800a30dc01e865d0cd2197c2fa81a109622dcc21b8283195632bc1ca8345085e11f46598289083213c47b28ca8800300140258cb11832002464992150002016e02e80a08003001462580550bea17cc2fb807d000a312c01e86610d42196c34886810cbe01940008c611c8632a402d814b22da31b40d98c7680b700140d085f3078611cc2fe849b09d607bc63b8ea303660e1427b890118da32cc26981d08003016c0d0800518961a4463691d701fe039c7c58ca903a601e484385751966328c0008cb680ab00f432e86690cbe196c03280050c4a056c02a8c4b02c6057c63b8c6100b602540738f8b195201e4659906720ba13dc1999098812b001462585f50c4a17cc2fb81c500fb0c4465a405b800a177c0de810f104e32a420b84f1196501560ad80050bea17dc761813d0342015461b8bfb0b9a32aa02ac15b0bee04f4002910f0372041c63b816118c100f600285f50bee044c655803d00f601f401d815b18963b0c2e6403d800a044c655802f8bea03da009c009009600146118c9d191e485410540098026012c00285f50be617dc0048cb119a20b6404a80db005e08ac1428bff194a0b04794833316a100be002804b00b6485400985f50be60024668800b07aa036c85686630d92098465886250c4617dc04e82a7053e3ca405e833708da32ec62886c5027a06e463e400980b6004c13080090506221414185f50be604a401e800b005e01742fa85f30bee0f4c27d8c451efe015409f8c71020e058462d402f812a17dc2fa85f305b208ac5ff85b7005e0cdc18f846d01460f4a017c005012a17cc2fa85f705b208ac5ff85b70b6232dc15c800b04ba00bc02e80050bea17cc2fb84fb221e312a01ec005196a32441428ca680130984002804b00b6485400986250c4600241bb83331e520a7c04e8cb51922329c10486b480130984002805b002617d431285f30c4617dc0048f29017a0cdc18f809f012a027423683d3054e028c2db803d16aa31146448379062a06e463840a3800a312c63083150372058463b403d807a0fa42db91ea813f0014025921500ca32d46488cbd18d200f40eb83e519ae15f40678ccf07aa10542a6400984c2001402580130c4a188c14f809d243e001400986250c46098414f809d0012016a04ec5f50be602542e04009800a177c3118cb51922030466b82b90011016e1308013184e02542f985f5000a30640258c230b6e2ffc45b85f705b2038c31286231826051c89a822b054e0a7c1af8f29184202f418f8415183630340eb81428027004c61380050096028c02d80130a6a18943118cd11992487c04f82610139030601e85f70b6a0f442fa91eb238a08ac3328bd50e2a130433640a38096028c12b805b002614d42fa85f719923f5c90f809f23c2324401e91c50cb6) (ReplayFast.packedGroup 6 0xc00085f50c4a18742f986230bee05dc0268fd70016335c66480250842034407a81c70221002600480030002001430e86230b8e3f5c006801307aa0fc402e805909d613dc010801d004e16cc00c801b18f1009e00285f50be632b403085390125006600e80010032319463382690556317200cc5f30bea13ec0308019012614e465f40218006001466b8c69196a33446648c7f00ce072c33680e3082e1c541dc401d800600040028cb719a631ac6408ccb01c6105c0e58269102e328200dc00118fa31ec20b83910a7209bc0ab87bc8033019c2d980010c4a17dc06f81cb02fa3314627841b06da02d409e401380063f5c00286230c3a171c2fa85f30142002c668801d1991003607884f308b500260008009001a0fcc06340098026006421f80088033000c002800107aa0fc465f8cc9195a332c6328cc7198a14542d9806703b2038c256840f06da30ea009c43f000217cc009818b0935004e21f80090c3a14040018fd7087e00042f9826901de024c14783df0c2e1dac346802f18d211d466a4009800218742f9849d092e061c2804003800209bc0018001000a187431183f30b9e0fc40c58013001217d42ef85dd0be617dc06984fb196a324400c84890516412c61f401980060004002861d0c460fcc2e780130bea17cc0c585df07e2177406984fb04d2327c6648cc3072201246688c9107aa189414f857d00fa1014667401380b200240068001003217dc2f9804f13b2004c27b810d173900660008269000600242ef85dd0c4a18742f9862301ea0fcc1f880d301e6024a006c18b0001000e000818b003202840048001000a17d4312861d0be6188c2fb826f009a114415384e9001a11546228c4b051609a400180f501aa06a200cc0a10012000400285f50c4a17cc31185f701da0614137817b010a00640268053054e000c2448129056a053c1cc820d0f72002c0128cbe8007188c0028625054e17d430e85f301ea31146258c4d0006148414589f48013000400286250c3a188c2fb8009030a09bc00d8037004e05ec02682a7187e32d464880f50516008201bc5f50bee01dc1cf8ad2804f0004004801b00fe09a401380050bbe177430e862319aa00dc2e78039197a155483480991fd900de7a880008037165c1c58f33003600dc01cc1db000209bc0028269196a324464f83f300d233441618f911db900de00d8f710ed61a34004802f80023d24000818503ba01cc00285f50bbe177430e85f30c460fcc2e780d309f605ac1e9401b8b2e3ccc1b08001001209bc0c280ed014205ec042804d0036014c134802f02e200e42b68565006e00ec645810907c6323a01dc005007632ac6308c4b19260e8c028403b8076325c61983a70a9500ee103824f0d5a1b1c3288c3908de000a01cc005187e32d46488327193d00be00080050bba178c03b8f4f0655009e00484f700b1008646889ed02562682004c5970c4a17dc00484cd004e046c01084ef005e085c0e08827002500be02e802e804300bc0048001000a008403b808102a6020c232402f801213342cb85f5014200bc1c5856d0ad607a42d18c00805f009c00484cd0b2e0004277818b000218942fb8451042d009e0008027031600ba01bc5f50ada15ac2b28bd50b462f4a017c0010c4a17dc137845103ed009e00484cd0b2e00042fb83f303160e2c01389d9020e004a013c0050c3a188c2e785f50c4a17dc6258c5101ea16dc04a4013800200142ee85e31f42133c232400d800217dc0bf813c8013016400086250c3a140407883f3031609bc09181f68003000400680130011003606b80a1240e0032009c44d00b100360488c2680130004002921c800300bc050805d004e00140258043242a00bc05080010012004c01b803b00f6196c13980650bea17cc2fb8227007216dc2da8c7f02c60f0c224800d09de3a0449740398bea17cc2fb8c7d19a2058c2d98311078606840b2879d1e6624ba01bc013004e012c0218001001217dc01e8037193a31f462890f7020e1d1463340378c4a187431185f70b6e31fc07a8c9f21ee041c3a28c688027010c01780010012012c2fb8037193a004c628813d007206840dc8c8f0e8e30f2009c013009600dc2fa85f309f63342009c04b001200dc64e8043005e000429a8013007200fc6284039800a48542fa85f7027a05440d081b9050600e461e40378012177c2ee8555006d00fe01d80d8806f000401385b50b6e00140258043242a00bc00486250c3a188c2fb8c9f19ae00dc32d842900f630fc01d805501e900de032803719aa106403c808b076632f463781d9037a31a201bcfa308663e1c18b8ca6804f17cc2fb85f500be00040258009005e010c02280370be617dc1e8805b2032009c01f809b011e2d5412188ff09aa04ac71d409b8bea17dc6388c7f00ee47c46218ec302a20a0c319847d18f1023e2fb83d1004e019405085f503be1d141bc808f00ee0f247408c00811f17cc5f083c303d62fd42458beb08ba1c84603403f8be631f43a28c6719a20c6c03b8cbb06f22d5201bc005242a3274639803f011e00ec01b8183188d023e03d865b0cc6199434086c90e2a25dc64a808f066e1ae4650841b0cda35440f0854c811f17cc2fb83d120320c6c62e81cb02c21d340a683c3029217f40818f74807f0ddc1a0803700f6198c36482ca806f17d42fb80370076)))) (q (q (ReplayFast.packedGroup 6 0x1da432a86db0e6601dc0448731081a089c03185bd057a163c15382a1024a029c032c27d02d1018e1e88b0d006a2f8a02fc1f7044e007c02f4053803e002c02c86390002014c113805f80ee0892029c00b03ee00561ae859300a60162009c4b30011002e29f801300b2002c00a80772206018a00ac01300160054037913b04560bcc7f440158016018c02c40138026271c1b4801380160164031801309aa1db437787690caa01dc005806513fe0054162837f01c216f200ac00b003e004c26a87630db61db4377806513860b9403586d11eba019c03b873300d23a0411682290fd227fc12987690caa01b4005801f028a13543b186d113863d7403387e900ee3a0411682290e6601a400a86bd09061a5c36d81a121e20d4c0ca84bd00bd01b672585750b7901ae1b1837d03920d3a034c5070a4611bc02f40678242017a032c00b002601dc74084d50eda1bbc3b08f2f0ec61b6c0a2803513820a944df8065005e41ba032c00b028a004c03b84d50ec61b6c3b08f2f0eda1bbc740803513820a944df85f900ca00bc316406580160514009807709aa1d8c36d87611e5e1db43778e81006a270415289bf00ca00bc0fe4065801601642758145002601dc26a87630da21b6c3b08f2f0eda1bbc740803513820b143ec8229045a1da432a873306ce18ac17e807908321c3c1da8337098a019418185d705d2148c1dd840d074a1102032c12b137500d60d083651c8e3a448dd88af1fea03fc10081990d31004e00580130ace26c2009c01300b2002c03187071d0208a430a91a70ca61d8c06f86d10db6142417f81791b0e3cd40e7842713461f541a640138bf226d2005c14500b2162c34f801309aa01dc033803505520194005918b035d002e36885af05ca3fac005817880cb01944e340138a3a184409a801280cf14743b184d50026016408284d50bd9019628e84c7048900d60328a271432293c01a821301121ecc33c403586ca113401a8077140d01968c7836900ca1bac3b284c709aa2822032c06700ca1d6a033c51d0026019c2638a1a80cf00947fa40658b5e01dc26a87630ec2131c3998f2f035e1fcc1b288af1fea0fbc2948035084e0afc0e7844d04da0284392856f0b3d018e09c806309aa1db4377801f07a201942638a5d048606bc391899a80cb26645138a190e46293a031c611068e1474030c4930025017e4f68a5d00de2f8a01ac50f1dfe361a019c19b006600d202ec1170199016e0d280a080af08ac1b94001800201b202ac0010339014e00090d880a30004093404f800218a2026c0010159012e000836a80930004118404780021c62022c0010215010e00085d4807f00042e1403d800217c201dc12b0a563b2a01cc77f1581004e00f86110072004c1a340398632028401c8059010e07d401d808706ba15ac01e8a0915821dfc3b186d10db6064c53e403d810e0d742b58619098e1bfc3b18a070da21b6c0ff8a7a807715ac01e856b098e00ec724403d94122b0481e89a88077281c15489a68073004c379402d803e1d72013c8eb004e2ae2009c0130682079c016803788f2245a016c1e71572079c013c0210ec61b4411040219ee22b4a00ec0012281006e25e800880270cec0f38a0e801f158c05040098f060ce45e3801d0012003c00d80210506004c5634025857a0012010c02100360074004801313dd0086007801b04822b1a00dc001003a2e7400d858b0bf2002402c80ad0d3e00844e587e1137a26741cb87b313e10086004801d001e162c02c869f141600845ce801b003a016431c858b0bf2440c1158f670ad600b405081051695008653f800f973a13543b686ef0ec23cbc3b4873d0ec61b6c03b85f9003a16bc00d80090342009401389cb0fc226f42948ff507de22bc0e780df084e00841da808d0d26003c108819522f9009e5ce84d5004a002400e8013004e162c02c831d0d3e290a013c7630da200742d7801b1692007c58a8a611fd60b9400540258002002400e80ad00b100861b2915106a2175c17682eb032a1a6434b8725042a02e42cf806b0a91007600f801d14ca006c5a68b9d004213543b18b170da20b94180800b178d0086564801d803646745ce8021004a00dc8818bc7004e08a400e89ab0fc226f43bf876d0dde1d8479787630db612e47488529115e3fd41f781d501be109c046401d973a2f1c01280370efe1d8c36d86d100120d740ff801c806f007c5058021178e007c00d8a2b173a0a9450e8a6307de00be12d859723a500865e38021003e298400d8b49004a2e7458a800386ca000c7484025973a00840124027973a00847408ac709aa1d8c3688feb1629009603b8567158d008600d918d11821e9c1138b9d00422f1c01282c10082098c53f4025973a09044d58077228e26f2010c241003e282c4ce84d500ee1d8c3b486bf0caa0c34038401b8042006c1998ac6804314fc5ce401d95ee131c582401b80120c8c02c40198f4e135c1fb823901f9004e2868056801b0eac050400b8eda1bbc3b186db22d23fd4285915080131c0c5c384cb130900162c58b74800717e472391470ca6011c14286a48003000c002861d0c46171c004800b000209bc00083f107aa000c009800d19ad004e00180011fae0fc41f98177000a17d42f984fb04d2013c07780c3188a40b4626400d800233246618c9104d2018c64f400b8012) (q (ReplayFast.packedGroup 6 0x1f60338007000501ee1e280a080f315a405040098802002203bc4db001101ce231800880e300740aa4031818a00c2037c0370097131c020403b8076131c02540238456010a001c003004501b600185c080d7000c2f7406980060f0a033c0030125019600182d680c7000c90c4061800602ba02fc0030165014e001841e80a3000c2e5404f800621e2025c0031685011e0018b90808b000c55740438006278a020c003149900ee0018b368073000c50a40378006296a01ac003157d00ce00189ea805f000c4fe402d80062802015c0031771009e0018be48043000c580401b80062a2200cc003161d00460018a7880170ccc3ab40078abe0282001c0030482002a001c003000e00dc0038461003617e400c8011000e1c4200cc02d0016006c003824300320d74584870b0042135455c40218ec61db411986ef071d00660168007003e2ae401984d48007002c12083370016000c1ae805903ea0d0400d800700421d8c25d82331505000e00180070a81000e0058241000e0c641a08007167a01dc0038bd90036000c584400b80b2009c005833306461b8a005c02b0032009c017801b0072002c01a8ef5097a002402384cd1be21e9c0208007139a000c4df4035807200bc01580190efe1d8c36885f9004e006c3d38227006a1e9c11384a90de1002e01c802b003200bc26485f9004e00ec3d389370016254a01dc01b005e132401387a70082181201cc02b0032009c01c8027061a009c017802b00321dfc3b181310036451c01d833711f100e63bf87630da204c400f87a7044e086200cc019005e01dc35b4019804e1e9c1138077005600bc098801b0032011c26684c702e61fb4273402b80722a2c021802700721e9c113801b1fd61b5c3b686170c3212d42b6802a8087009c01c813115b500e601784c71606009c26a87630da203e400d402f804e007c017803909aa1d8c368830d162100e6560802f8036009c01782430646007c19987a7044e3f9c01c402f804e04c4017802700361e9c113829914f900be01387a7044e006c2fc8077228e26ec2548b0c804f001c0138ab9004e001c34784d50eda1bbc3b08f2f0ec61b6c3688077004e001c0168b3d00362f6400f802f037500b619980071572009e016801b000e009c02c8061005b0ccc022802d000e099a016c01b005a010c26a87630da21db437787611e5e1b6c03b802e808b001c0b3402d800e1a5200dc133003e127c02c801f005a0f4402282410036266c2c6832304be0b0425284d9211e089c13d80771411006e025801a8033090400c404b80b2011400f802d07a2011c2668df10096165c8b388a50652013c77a8678809f011491191670f4e13743ef8247064609043089107017e3ea41a381f50c0d012e022851f008f091c05582390f4d011600f80070eb900b60038059026200b2021c00708c100e67f58294806b3fac4d14033800e2f641218a5513120874584402f806a3faa005c2270951001e005800700b2021c026802f0066159c5564033805e001c0f38a8d005e001c558877f0eda1bbc3b08f2f005e001c043800b03ce1fb43438d870b2e133432b8a7b22d23fd40ee82bd09fe1e0a017c4c7005e001c043800b00b201340f3851d0f861c6c00381e7151e00e43b187610eda1b6c79786ef097e0dec00482bd1582021c005858f0bf20b1c4578f39099a0bd2017c6fb000f011426380530016163c04b86110a7e00bc02284d50ec61b440198aff054a132457e895f06ba001c17182f105ee0be450c84bd060604ac004811b11e204bc02840078992257c00d8aff054a2bf4289860b007a002c1ae858f012e13543b08f2f00ee1844235804f08d218fc02185a1008e0e6c02585970cae001c1a5827d03e5012e005906f057a08fc0924047a18a43b425b40438a26011c305803d07d643147b5828c80672c0c017c00b0b1e00bc0218058805f011402984d50ec61b4403b800b005e13b47ec84c700b200cc48a83b100bd00ce1ae80010b1e025c19881f5149e3d7408d872b0382460412a80a9006500be02284c700a6002c2c78097008a13543b08f2f0ed219543b186db0da201dc02c84bd0012018c2728b3506ba0a94599860b0a26012c05b802f04ea09f413f84390b2e431420083ff032e01945138f5d070e0d4a032c2f10ba1012e1138feb144e0bc411d8249009500be266800b005e0492031c00b0b1e13543b686ef0ec23cbc3b186db0e6601dc45791691fea0fbc16384cd03ba0af42cb85250cae089c27f81f680bf007c5274045808a165c02f4045808a014c5c78b93054a2e340058af509aa1d8c36d91e904ea018c838851a80c7002c0228af517260d94034824280bf002c0228053171e2bd45c9885f09aa1d8479787690caa01dc14183ef03fa10e417e906f03b613e2022c00b00be0d7402984d50eda1bbc3b08f2f0ed219543b186db00ee007c033860b097e002402c801d0616090c0358e81044e018c2898255005e019408a8045025d00be26a87690caa0af40178e4a80cb0d7400080b7024a0f1c032406b8016017c26a8059003a090c25f8009003e1db437787611e5e297450d8ff507de22bc28c916880cf002c0338069803a0162033c00b00be0d7426a87630db61b4403b824300ce2c2c5ef81ff09b1019e02f801f00160d7426a876300a6016418584bf00121db437787611e5e) (ReplayFast.packedGroup 5 0x431f858f012e01bc1ae801d007600640088365097e0324033801300121de4247802280130d9403780130dd21de400440138b1e0d7436d823320e207e413a839923d1002628983650b1e3fd48b482bd03ba008c19e807700e602a400980090091007601d8003000a0064008804700820084027804306ca0d742c780010c7e12f400e81dd04661ba43bc8ff5228a0af4033860b0a26008c247807700e60cf4009803d015200240f2402380a63a4c3008dd2803b0d9428b8277031a046c095811900d1000e01d8019058200e40178263044e08ac3d38002803300140354011803a00d2002c05900220014019801500a100160088027003e00dc09880030c7200ec002822b0032088c13182bd0b1608dc5ba807c8023007c025803b000a004436a86cf0e6e3cbc36c802d0262000c2638051009a00ac021822b0a4e162c1634011805a014409880031fd608ac0268028800b00ec00f8051000a00dc00a8033002214cc02f4011804e00641e780030456098c0128058800b0044028801500460f3c001806500b20eb40068005057a098c01040238742089c8718003075a008a01cc01f00dd006e0958056801f131c019400b8686007c007833300a2002c23d83610eae01c40c680390f22006a018c02b098e009a007c00f04ca0e242ab863d041e00c42a9402f803200b626380208053131c021401d898e0112007c32d001d004600f804a801f0d0c16882dd057a007c00180670016003c03682d900ea018402b400f8006002c00780630006004401983ad0085004628287ea801f000c69087330ea6003c742802d21fe00ba007c01121fe0f42005c34300a2046c8cb801d0c7a07ec014850101d6002c01f848b091a123c825845700d601a42168333037e04dc033800f08fd00fe199811b232e18f40fd80290a0200747d5904b068200fc31e81fb0a021e641c18343031e127201fc11b003a465c825834103f60d5c0e090eb0c7a00a42808fab22720e341a1826500d2127423f803f0bca14bc001805500ba057469e85211a6d017668585211a29015608d816302be138c2908e54807f18f40fd80290a02111c034811b08fe0b348cb801d2272002c854855307ee13ea014c11b03f60d5c00e91970c7a0d04199803f071a00a41a1827101d210ac26f8055093900fe08d81fb003a465c1c18357007d015685a83f4807f412c3ab83751f520adc08082728017046c00e8799232e00fc16e847b00aa002c7d581170321002e08d9197007e0b7423d8799001602940a9875e8017046c8cb801d05ba11ec0058fa8807f07ec1ab8df3007e07ec6f9811b232e00748258fab0896114c3cc805d08f5))) (q (q (ReplayFast.packedGroup 4 0x8e2818722800b2af45598601000a29f410f8f5d04ea1b3c3688f2f0dd218bc6e587230b2e2aec8f489a88033002437f40178b2e0064011858b002e0162011c0090b321c7200cc0090b3200640118acf000e0092011c0230012166400c84590b2e1f7c3d38275044e452454340258012166400c8acf004a26c435180350a61009628280090b32006422c801311da1fac0958abc803300242cb80310b160062011c5990b2e002400f8023005200942c58031079e00e42e38027005609ac132800704563b342a18ede804716642cb8009004a162c00b802f0986008a00cc0370b8e0994779862b00320942008c03b00b2004427e803f00b501160958004807f0164008803f076d010e55d812b142101060058058800702ec001403f8956000a01ec159000500ee1018002807303940014037836e000a002c0050f8500d64ef8002806718dc00140318c6a000a017c005151900b60028242805700144d24029800a2812013c005152500960028a96804700145484021889e000a000c005000618dc1218abd004200044d4813b1e55000600086cc8043000c2488078803b000c19c848d15650066002836e802714dc00140118922000a007c0090dc5002e246800280130ce4001400580160162001c05900160144018801f00060074007802f000a) (ReplayFast.packedGroup 3 0x7c0048019000a04ac5608019000a04ac55e8019000a04ac01080590002077453e86cd00162acc019802d006a26a416083bd04c61334115800f0a0100060028019025600b4011802100b2002c019837d0b2a1bb437386551e5e010c0088025099a140421a80011e5601e4007c00f15710006095800102b604ac4d480b1006a1e52012c6310c022aca011c019008a001200cc0190012282200cc0091f3500160028009003e3e6c504400f8b1a143401e830922e100160048005005a131c017400580b200240078025000a00640138023098e269a013c4c714f5003e01a800e804b00140048640800b010400c80090009)) (q (ReplayFast.packedGroup 2 0x16004800506320004004801900162b0436685ff002e00840038059009a00744d4807b0281002e004801300320034115800b075a2ac401785ff002e3a1c53d400d800200340048059098e0a744d3400d800200240098019001a002c26386e3002a269a005c01b0ea100161e780018026000400486028003) (ReplayFast.packedGroup 0 0x7c002800300010016003800500122aea003c0090d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25069 : (runProg 6 (evenMask 217) (s25069,get4 s25069 0) p25069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h27 h28 h30 h46 h64 h79 h84 h92 h93 h99 h102 h106 h108 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4308,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u79 79),(R Z5312 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u117 Z1914 117),(R Z5861 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3030 57),(R Z7046 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4562 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1070 u93 93),(R (R Z5424 u27 27) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z2221 108),Z6346,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3422,(R Z7265 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R Z4837 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5540 u93 93) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2504 u110 110),Z6743,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3651,(R (R Z7716 u99 99) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u108 Z587 108),(R Z5010 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u92 Z1633 92),Z5705,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6854 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4357 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z5334 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6006,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),(R Z7080 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z269,(R Z4618 u127 127),Z269,Z269⟩,⟨Z1125,(R Z5449 u27 27),Z1125,Z1125⟩,⟨(R u108 (R Z2294 u106 106) 108),Z6446,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3472,Z7367,Z3472,Z3472⟩⟩,⟨⟨Z450,Z4873,Z450,Z450⟩,⟨(R u92 Z1376 92),(R (R Z5585 u93 93) u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3722,(R (R Z7830 u99 99) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z652,(R Z5207 u127 127),Z652,Z652⟩,⟨Z1712,(R Z5732 u102 102),Z1712,Z1712⟩,⟨(R (R Z2851 u23 23) u53 53),(R Z6883 u116 116),(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4430 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R (R Z5363 u102 102) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2052,Z6102,Z2052,Z2052⟩,⟨Z3317,(R Z7150 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),Z4745,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R (R (R Z5472 u27 27) u106 106) u127 127),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6610,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3530,(R Z7461 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R Z492 u106 106),Z4940,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5614 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2629,Z6790,Z2629,Z2629⟩,Z3795⟩,⟨⟨(R Z701 u110 110),(R Z5232 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5762 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2920,Z6901,Z2920,Z2920⟩,(R Z4064 u27 27)⟩⟩,⟨⟨⟨Z87,(R (R Z4514 u102 102) u106 106),Z87,Z87⟩,⟨(R u92 (R u84 Z998 84) 92),Z5391,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u57 Z2097 57),Z6190,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,Z7202,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R Z4798 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,(R (R Z5511 u93 93) u106 106),Z1232,Z1232⟩,⟨Z2438,Z6717,Z2438,Z2438⟩,⟨Z3610,(R Z7576 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z551,(R (R Z4969 u93 93) u106 106),Z551,Z551⟩,⟨Z1553,(R Z5661 u102 102),Z1553,Z1553⟩,⟨Z2671,(R Z6816 u116 116),Z2671,Z2671⟩,Z3858⟩,⟨⟨Z768,(R Z5265 u102 102),Z768,Z768⟩,⟨Z1828,(R Z5786 u106 106),Z1828,Z1828⟩,⟨(R u121 Z2952 121),Z6937,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4322 u27 27),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z5317 u27 27) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨(R u121 Z3058 121),Z7054,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4571 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5429 u27 27) u93 93),Z1082,Z1082⟩,⟨(R Z2241 u99 99),Z6366,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3428,(R Z7273 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),Z4846,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1316 92),(R (R Z5545 u93 93) u106 106),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u57 Z2521 57),Z6749,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3666,(R Z7777 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z5015 u106 106),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 Z1649 92),(R (R Z5710 u102 102) u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6860,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4366 u27 27) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R Z5342 u106 106),Z873,Z873⟩,⟨(R u71 Z2007 71),Z6026,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7100 u99 99),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R Z5458 u27 27) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z6498,Z2310,Z2310⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩,⟨⟨Z455,Z4889,Z455,Z455⟩,⟨Z1386,(R Z5597 u127 127),Z1386,Z1386⟩,⟨(R (R Z2586 u54 54) u58 58),Z6770,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z657,(R (R Z5212 u27 27) u106 106),Z657,Z657⟩,⟨Z1724,(R (R Z5737 u102 102) u127 127),Z1724,Z1724⟩,⟨(R u117 Z2863 117),Z6887,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4449,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R Z5368 u102 102),Z907,Z907⟩,⟨Z2062,Z6122,Z2062,Z2062⟩,⟨Z3322,(R Z7165 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z329 71),(R Z4750 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5485 u27 27),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6646 u99 99) u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3550,(R Z7469 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z514 u27 27),Z4947,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1458,Z5626,Z1458,Z1458⟩,⟨Z2637,Z6798,Z2637,Z2637⟩,Z3821⟩,⟨⟨(R u7 Z707 7),(R Z5237 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1782,(R Z5768 u106 106),Z1782,Z1782⟩,⟨(R Z2927 u116 116),Z6906,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4081 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4524 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5402 u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u121 Z2126 121),(R Z6226 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7220 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4803 u27 27) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R (R Z5522 u93 93) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6722,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3615,(R Z7613 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4981 u106 106),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1574 u23 23) u27 27),(R Z5669 u106 106),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2678,(R Z6822 u99 99),Z2678,Z2678⟩,Z3862⟩,⟨⟨Z775,(R Z5272 u106 106),Z775,Z775⟩,⟨Z1837,(R Z5810 u127 127),Z1837,Z1837⟩,⟨(R u121 Z2957 121),(R Z6964 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4249 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4330 u27 27) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R Z5322 u27 27),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u46 Z1939 46),Z5970,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3071,(R Z7061 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4582 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5436 u27 27),Z1103,Z1103⟩,⟨(R u108 Z2285 108),(R Z6394 u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3441,(R Z7290 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R Z4856 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1339,Z1339⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7800 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z615,(R (R Z5020 u106 106) u127 127),Z615,Z615⟩,⟨(R u1 Z1663 1),(R (R Z5715 u102 102) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2809 126),(R Z6864 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4382 u93 93) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z5353 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7119,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4688,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5463 u27 27) u102 102) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,Z6514,Z2339,Z2339⟩,⟨Z3505,Z7418,Z3505,Z3505⟩⟩,⟨⟨Z467,Z4895,Z467,Z467⟩,⟨(R u92 Z1423 92),(R Z5602 u102 102),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2611,Z6774,Z2611,Z2611⟩,Z3775⟩,⟨⟨Z679,(R Z5219 u27 27),Z679,Z679⟩,⟨Z1735,(R (R Z5742 u102 102) u127 127),Z1735,Z1735⟩,⟨Z2884,Z6892,Z2884,Z2884⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4474 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),(R Z5374 u106 106),(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨Z2075,Z6150,Z2075,Z2075⟩,⟨Z3328,(R Z7181 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R Z4783 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R Z5497 u27 27),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2408,(R Z6682 u116 116),Z2408,Z2408⟩,⟨Z3564,(R Z7532 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4952 u27 27) u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5641,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R Z6804 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩,⟨⟨(R u7 Z716 7),(R Z5248 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5773 u106 106) u127 127),Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R Z6915 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5409,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6294,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4815 u93 93) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R Z5530 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6728,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3620,Z7624,Z3620,Z3620⟩⟩,⟨⟨Z577,Z4997,Z577,Z577⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5692 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2689 u20 20),(R Z6832 u99 99),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3868⟩,⟨⟨Z782,Z5287,Z782,Z782⟩,⟨(R u108 Z1859 108),(R Z5842 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7014 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4348 u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z5329 u93 93) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7073,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4602,Z247,Z247⟩,⟨Z1119,(R Z5441 u27 27),Z1119,Z1119⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z6422 u99 99),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3447,Z7298,Z3447,Z3447⟩⟩,⟨⟨Z436,(R Z4863 u106 106),Z436,Z436⟩,⟨(R u92 Z1372 92),(R Z5569 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6758,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3712,(R Z7815 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z625,(R Z5197 u102 102),Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z5726 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,Z6871,Z2830,Z2830⟩,(R Z3992 u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4399 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z5358,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2041,Z6070,Z2041,Z2041⟩,⟨(R u126 Z3304 126),(R Z7143 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4724,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u71 Z1174 71),(R (R Z5467 u27 27) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6574 u99 99),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3521,Z7435,Z3521,Z3521⟩⟩,⟨⟨Z487,Z4925,Z487,Z487⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5609 u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2619,Z6780,Z2619,Z2619⟩,Z3783⟩,⟨⟨Z689,(R (R Z5224 u93 93) u102 102),Z689,Z689⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5752 u102 102) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6896,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z5379 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2080 u102 102),Z6174,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3341,Z7191,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),Z4793,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R Z5506 u27 27),Z1223,Z1223⟩,⟨Z2425,Z6713,Z2425,Z2425⟩,⟨Z3589,Z7541,Z3589,Z3589⟩⟩,⟨⟨(R Z545 u79 79),(R Z4959 u27 27),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1544 126),(R Z5656 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2665 u99 99),(R Z6811 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R Z5259 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,(R (R Z5778 u106 106) u127 127),Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4548 u102 102),Z163,Z163⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z5417 u127 127),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R Z2212 u44 44),Z6318,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,Z7259,Z3386,Z3386⟩⟩,⟨⟨Z386,(R Z4823 u93 93),Z386,Z386⟩,⟨(R u121 Z1277 121),(R (R Z5535 u93 93) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2489,Z6737,Z2489,Z2489⟩,⟨Z3644,(R (R Z7671 u99 99) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z5005 u102 102),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨Z1614,(R Z5697 u127 127),Z1614,Z1614⟩,⟨(R u117 Z2757 117),(R Z6849 u99 99),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3882⟩,⟨⟨Z799,Z5305,Z799,Z799⟩,⟨(R Z1894 u53 53),Z5854,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3019 57),Z7040,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4276 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4310 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z807 u79 79),(R (R Z5313 u27 27) u93 93),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1919 u102 102),Z5866,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3032 57),Z7048,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4564 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1076,(R (R Z5425 u27 27) u93 93),Z1076,Z1076⟩,⟨(R u108 Z2222 108),Z6350,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3424,Z7267,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z401 1),(R Z4838 u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2507,Z6745,Z2507,Z2507⟩,⟨Z3656,(R Z7769 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R (R Z5011 u102 102) u127 127),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 Z1637 92),(R Z5706 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6856 u99 99),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4359 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5335 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6010,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z7084,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z270,Z4644,Z270,Z270⟩,⟨Z1126,(R (R (R Z5454 u27 27) u102 102) u106 106),Z1126,Z1126⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3489,(R Z7378 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z452,Z4878,Z452,Z452⟩,⟨Z1378,(R Z5587 u102 102),Z1378,Z1378⟩,⟨(R (R Z2581 u54 54) u58 58),Z6766,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3753,(R Z7831 u99 99),Z3753,Z3753⟩⟩,⟨⟨Z653,(R (R Z5208 u27 27) u93 93),Z653,Z653⟩,⟨Z1714,(R Z5733 u102 102),Z1714,Z1714⟩,⟨(R u117 Z2852 117),Z6884,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4432 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z5365 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2053,Z6110,Z2053,Z2053⟩,⟨Z3318,(R Z7153 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),Z4746,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R Z5479 u27 27),Z1198,Z1198⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6622 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3545,Z7463,Z3545,Z3545⟩⟩,⟨⟨Z493,(R Z4941 u102 102),Z493,Z493⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5615 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2632,(R Z6791 u116 116),Z2632,Z2632⟩,Z3799⟩,⟨⟨(R Z702 u110 110),(R (R Z5234 u93 93) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1770,(R Z5765 u106 106),Z1770,Z1770⟩,⟨Z2924,Z6903,Z2924,Z2924⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4516 u102 102) u106 106),Z88,Z88⟩,⟨(R u84 Z999 84),Z5392,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2121 121),Z6202,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4799 u27 27) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5516 u93 93),Z1235,Z1235⟩,⟨(R Z2449 u79 79),Z6718,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3611,(R Z7598 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z557,(R Z4972 u93 93),Z557,Z557⟩,⟨Z1556,(R (R Z5662 u102 102) u127 127),Z1556,Z1556⟩,⟨Z2672,Z6818,Z2672,Z2672⟩,Z3859⟩,⟨⟨Z769,(R Z5266 u102 102),Z769,Z769⟩,⟨Z1830,(R (R Z5787 u106 106) u127 127),Z1830,Z1830⟩,⟨(R u121 Z2953 121),(R Z6939 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4326 u27 27) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5319 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨(R u121 Z3059 121),Z7056,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4577 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5430 u27 27) u93 93) u127 127),Z1088,Z1088⟩,⟨(R u108 Z2273 108),Z6370,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3430,(R Z7275 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4849 u102 102) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1317 92),(R (R Z5546 u93 93) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2535 121),Z6750,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z7780 u99 99) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z5016 u106 106),(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 Z1651 92),(R (R Z5711 u102 102) u106 106),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6861 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4376 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z5344,Z882,Z882⟩,⟨(R u71 Z2012 71),Z6030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,Z7104,Z3231,Z3231⟩⟩,⟨⟨Z294,Z4668,Z294,Z294⟩,⟨(R u71 Z1161 71),(R (R Z5459 u27 27) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2332,Z6502,Z2332,Z2332⟩,⟨Z3500,Z7415,Z3500,Z3500⟩⟩,⟨⟨Z456,Z4891,Z456,Z456⟩,⟨Z1393,(R (R Z5598 u102 102) u106 106),Z1393,Z1393⟩,⟨(R Z2607 u116 116),Z6771,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3758⟩,⟨⟨Z663,(R Z5214 u27 27),Z663,Z663⟩,⟨Z1726,(R Z5738 u102 102),Z1726,Z1726⟩,⟨(R u117 Z2864 117),Z6888,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R Z5370 u102 102),Z915,Z915⟩,⟨Z2064,Z6126,Z2064,Z2064⟩,⟨Z3323,(R Z7170 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),(R Z4773 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5491 u27 27),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6650 u99 99),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3551,(R (R Z7472 u99 99) u116 116),Z3551,Z3551⟩⟩,⟨⟨Z515,Z4949,Z515,Z515⟩,⟨Z1461,Z5627,Z1461,Z1461⟩,⟨Z2652,(R Z6799 u99 99),Z2652,Z2652⟩,Z3822⟩,⟨⟨(R u7 Z710 7),Z5239,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5769 u106 106),Z1787,Z1787⟩,⟨Z2928,Z6909,Z2928,Z2928⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4526 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5403,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u121 Z2128 121),Z6230,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7222,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R Z4807 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R Z5525 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,⟨Z3616,(R Z7615 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4991 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5670 u106 106),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2680,Z6823,Z2680,Z2680⟩,Z3863⟩,⟨⟨Z777,(R Z5275 u106 106),Z777,Z777⟩,⟨(R Z1844 u44 44),Z5814,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4256 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4331 u27 27) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5324 u27 27),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7062,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4583 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5437 u27 27),Z1105,Z1105⟩,⟨(R u108 Z2286 108),Z6406,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3443,Z7293,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R Z4857 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1368 92),(R Z5553 u93 93),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6755,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3691,(R (R Z7801 u99 99) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z620,Z5031,Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R Z6866 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4383 u93 93) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z5355,Z889,Z889⟩,⟨(R u71 Z2023 71),Z6050,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7123,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4702,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5464 u27 27) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6522,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3506,Z7420,Z3506,Z3506⟩⟩,⟨⟨Z472,Z4901,Z472,Z472⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5603 u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2612 u116 116),Z6776,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3776⟩,⟨⟨Z680,(R Z5220 u27 27),Z680,Z680⟩,⟨Z1741,(R Z5744 u102 102),Z1741,Z1741⟩,⟨Z2885,Z6893,Z2885,Z2885⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4476 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z5375 u106 106),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2076,(R Z6162 u116 116),Z2076,Z2076⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),Z4787,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R (R Z5498 u27 27) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2413,Z6686,Z2413,Z2413⟩,⟨Z3566,Z7534,Z3566,Z3566⟩⟩,⟨⟨(R Z541 u79 79),(R Z4953 u27 27),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5646 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6806,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3827⟩,⟨⟨(R u7 Z719 7),Z5253,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z5774 u106 106),Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6917,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4116⟩⟩,⟨⟨⟨Z141,(R Z4542 u102 102),Z141,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z5410,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3382,Z7233,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4816 u93 93) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z5531 u93 93) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2485 108),(R Z6729 u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3632,(R Z7630 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u92 Z578 92),(R Z5001 u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5693,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2691 u20 20),Z6833,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3875⟩,⟨⟨Z783,(R Z5297 u127 127),Z783,Z783⟩,⟨(R u108 Z1862 108),Z5844,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7017 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4349 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5330 u93 93) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z5994,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z7074,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z261,Z4610,Z261,Z261⟩,⟨Z1121,(R (R Z5442 u27 27) u127 127),Z1121,Z1121⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6426,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3449,(R Z7300 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z440,(R Z4865 u106 106),Z440,Z440⟩,⟨(R u92 Z1373 92),(R Z5572 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6759,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3713,(R Z7824 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z632,(R Z5198 u106 106),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5729 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2833,(R Z6872 u116 116),Z2833,Z2833⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4416 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z5360,Z895,Z895⟩,⟨Z2042,(R Z6074 u99 99),Z2042,Z2042⟩,⟨(R u126 Z3305 126),(R Z7145 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4732 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5468 u27 27) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2347 u125 125),Z6582,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,(R Z7454 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R Z488 u106 106),(R Z4926 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5610 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2620,Z6784,Z2620,Z2620⟩,Z3784⟩,⟨⟨Z692,(R (R Z5225 u93 93) u106 106),Z692,Z692⟩,⟨(R Z1761 u102 102),(R Z5756 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6898,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z5380 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2081,Z6178,Z2081,Z2081⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),Z4794,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R (R Z5507 u27 27) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2428,Z6714,Z2428,Z2428⟩,⟨Z3591,(R Z7547 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z546,(R Z4963 u27 27),Z546,Z546⟩,⟨(R u126 Z1545 126),(R Z5657 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2667,Z6812,Z2667,Z2667⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R Z5261 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5780 u106 106),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6925 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4205⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4554 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1049 u23 23) u53 53),(R (R (R Z5420 u27 27) u93 93) u102 102),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R Z2213 u44 44),(R Z6322 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,Z7260,Z3388,Z3388⟩⟩,⟨⟨Z387,(R Z4828 u106 106),Z387,Z387⟩,⟨(R Z1282 u93 93),(R (R Z5536 u93 93) u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2497 108),Z6739,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3645,(R Z7703 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z583,(R Z5006 u102 102),Z583,Z583⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5699,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2758 117),Z6850,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3883⟩,⟨⟨Z800,(R Z5306 u127 127),Z800,Z800⟩,⟨(R Z1897 u53 53),Z5855,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3020 57),Z7041,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4314 u27 27) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u79 79),(R Z5314 u27 27),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1925,(R Z5868 u127 127),Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7051 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z189,(R Z4566 u106 106),Z189,Z189⟩,⟨Z1077,(R (R Z5426 u27 27) u93 93),Z1077,Z1077⟩,⟨(R u108 Z2225 108),Z6354,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3425,Z7269,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z404 1),(R Z4839 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5543 u93 93) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7771,Z3663,Z3663⟩⟩,⟨⟨(R u92 Z589 92),(R Z5013 u106 106),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1638 92),(R Z5707 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6857,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z3915 u27 27)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4360 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5340,Z859,Z859⟩,⟨(R u7 Z1996 7),Z6018,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z7089,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z284,Z4650,Z284,Z284⟩,⟨Z1127,(R (R Z5456 u27 27) u102 102),Z1127,Z1127⟩,⟨(R u46 Z2299 46),Z6474,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3491,Z7398,Z3491,Z3491⟩⟩,⟨⟨Z453,Z4886,Z453,Z453⟩,⟨Z1384,(R Z5588 u106 106),Z1384,Z1384⟩,⟨(R (R Z2582 u54 54) u58 58),Z6767,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3754,(R Z7852 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z654,(R Z5209 u27 27),Z654,Z654⟩,⟨Z1715,(R Z5735 u102 102),Z1715,Z1715⟩,⟨(R u117 Z2854 117),Z6885,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R Z5366 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2055,Z6114,Z2055,Z2055⟩,⟨Z3319,(R Z7155 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),Z4748,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,(R (R Z5480 u27 27) u127 127),Z1202,Z1202⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6634 u99 99),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3546,Z7465,Z3546,Z3546⟩⟩,⟨⟨Z497,(R Z4942 u106 106),Z497,Z497⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5616 u106 106) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2634,Z6794,Z2634,Z2634⟩,Z3800⟩,⟨⟨(R Z703 u110 110),Z5235,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1773,(R Z5766 u106 106),Z1773,Z1773⟩,⟨(R Z2925 u116 116),Z6904,(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4078 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4518 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5394,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u121 Z2123 121),(R Z6206 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R Z4800 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R Z5520 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6719,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3613,(R Z7603 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4979,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1557,(R Z5666 u106 106),Z1557,Z1557⟩,⟨Z2674,Z6820,Z2674,Z2674⟩,Z3860⟩,⟨⟨Z770,(R (R Z5267 u102 102) u127 127),Z770,Z770⟩,⟨Z1831,(R (R Z5788 u106 106) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6940,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4327 u27 27) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R Z5320 u27 27),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u46 Z1935 46),Z5962,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3060 121),Z7057,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4578 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5432 u27 27) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2274 108),(R Z6374 u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3437,(R (R Z7276 u99 99) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z422 65),(R Z4853 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1326 92),(R (R Z5548 u93 93) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6751,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3670,(R Z7789 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z599,(R Z5018 u106 106),Z599,Z599⟩,⟨Z1656,(R (R Z5712 u102 102) u106 106),Z1656,Z1656⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6862,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4379 u93 93) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,Z5347,Z884,Z884⟩,⟨(R u71 Z2013 71),Z6034,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7111 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4674,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5461 u27 27) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2334,(R Z6506 u99 99),Z2334,Z2334⟩,⟨Z3501,(R Z7416 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z459,Z4892,Z459,Z459⟩,⟨(R u92 Z1421 92),(R Z5600 u102 102),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2608 u116 116),(R Z6772 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3763⟩,⟨⟨(R u46 Z665 46),(R Z5216 u27 27),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1729,(R Z5740 u102 102),Z1729,Z1729⟩,⟨(R Z2876 u127 127),Z6889,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R Z5371 u102 102),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨Z2073,Z6138,Z2073,Z2073⟩,⟨Z3325,Z7175,Z3325,Z3325⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4781,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1213 84),(R Z5494 u27 27),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2401,Z6654,Z2401,Z2401⟩,⟨Z3555,(R Z7499 u116 116),Z3555,Z3555⟩⟩,⟨⟨(R Z518 u27 27),Z4950,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5629,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2657,Z6800,Z2657,Z2657⟩,Z3823⟩,⟨⟨(R u7 Z713 7),Z5242,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5771 u106 106),Z1788,Z1788⟩,⟨(R Z2929 u116 116),(R Z6910 u99 99),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4528 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5405,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z2143 46),Z6250,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3376,Z7224,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z365 71),(R Z4810 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),(R Z5526 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2463,(R Z6724 u99 99),Z2463,Z2463⟩,⟨Z3617,(R (R Z7616 u99 99) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z574,(R Z4992 u106 106),Z574,Z574⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5671 u106 106) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2683,Z6826,Z2683,Z2683⟩,Z3864⟩,⟨⟨Z779,(R (R Z5276 u106 106) u127 127),Z779,Z779⟩,⟨(R u108 Z1855 108),(R Z5815 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5325 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7069,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4584 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z5438 u27 27),Z1107,Z1107⟩,⟨(R u108 Z2287 108),Z6414,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3445,Z7295,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4858 u102 102) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1369 92),(R Z5560 u93 93),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7809,Z3696,Z3696⟩⟩,⟨⟨Z621,(R Z5041 u127 127),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5720 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R (R Z6867 u99 99) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4384 u93 93) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z5356,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u126 Z3301 126),(R Z7138 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4704,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R (R Z5465 u27 27) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6526 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,(R Z7421 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z478,(R Z4902 u127 127),Z478,Z478⟩,⟨(R u92 Z1426 92),(R Z5605 u102 102),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2613,(R Z6777 u116 116),Z2613,Z2613⟩,Z3778⟩,⟨⟨Z683,(R (R Z5221 u27 27) u127 127),Z683,Z683⟩,⟨Z1754,(R Z5745 u102 102),Z1754,Z1754⟩,⟨Z2888,(R Z6894 u99 99),Z2888,Z2888⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4482,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z5376 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2078 u102 102),Z6166,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3335,Z7188,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R Z4788 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R Z5500 u27 27),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2418,(R Z6702 u116 116),Z2418,Z2418⟩,⟨Z3568,(R Z7537 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z543,(R (R Z4955 u27 27) u102 102),Z543,Z543⟩,⟨(R u126 Z1541 126),Z5650,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6809,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3828⟩,⟨⟨(R u7 Z720 7),(R Z5257 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z5776 u106 106),Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4193 u27 27)⟩⟩,⟨⟨⟨Z156,(R Z4546 u102 102),Z156,Z156⟩,⟨Z1023,(R Z5411 u127 127),Z1023,Z1023⟩,⟨Z2207,Z6302,Z2207,Z2207⟩,⟨Z3384,Z7243,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),(R Z4819 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2486 108),Z6733,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3633,Z7631,Z3633,Z3633⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z5002 u102 102) u106 106),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5695,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u117 Z2746 117),(R Z6837 u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3880⟩,⟨⟨Z797,Z5301,Z797,Z797⟩,⟨(R (R Z1867 u99 99) u116 116),Z5850,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7020 u99 99) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5332 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),(R Z7075 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z267,Z4614,Z267,Z267⟩,⟨Z1123,(R (R Z5443 u27 27) u102 102),Z1123,Z1123⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6430,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3469,(R Z7325 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z443,(R Z4866 u106 106),Z443,Z443⟩,⟨(R u92 Z1374 92),(R Z5574 u93 93),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,⟨Z3715,(R (R Z7825 u99 99) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5200,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5730 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,(R Z6876 u116 116),Z2842,Z2842⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z5361,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨(R u126 Z3306 126),Z7146,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4738,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5470 u27 27) u106 106),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6594 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3524,Z7456,Z3524,Z3524⟩⟩,⟨⟨(R Z489 u106 106),(R Z4927 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5611 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2623,Z6785,Z2623,Z2623⟩,Z3789⟩,⟨⟨Z695,(R Z5227 u93 93),Z695,Z695⟩,⟨(R Z1762 u106 106),(R Z5758 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6899 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4510 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z5381 u106 106) u127 127),Z969,Z969⟩,⟨(R u57 Z2086 57),Z6182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R Z7195 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z4796,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R (R Z5508 u27 27) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2429,Z6715,Z2429,Z2429⟩,⟨Z3593,(R Z7549 u99 99),Z3593,Z3593⟩⟩,⟨⟨Z547,(R Z4967 u93 93),Z547,Z547⟩,⟨(R u126 Z1546 126),(R Z5658 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2668,Z6813,Z2668,Z2668⟩,Z3835⟩,⟨⟨Z758,(R Z5262 u102 102),Z758,Z758⟩,⟨Z1824,(R Z5781 u106 106),Z1824,Z1824⟩,⟨(R u121 Z2949 121),Z6933,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4209 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4556 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u117 Z1053 117),(R (R (R Z5421 u27 27) u93 93) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 Z2216 108),Z6330,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3390,Z7262,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),Z4832,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5537 u93 93) u102 102),Z1288,Z1288⟩,⟨(R u108 Z2498 108),Z6740,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3647,(R Z7710 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u92 Z584 92),(R Z5007 u102 102),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2761 117),Z6851,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3884⟩,⟨⟨Z804,Z5310,Z804,Z804⟩,⟨(R u117 Z1909 117),(R Z5856 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3021 57),Z7042,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4316 u27 27) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z5316 u27 27) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u46 Z1926 46),(R Z5872 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3047 121),Z7053,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z194,(R Z4570 u106 106),Z194,Z194⟩,⟨Z1079,(R (R Z5428 u27 27) u93 93),Z1079,Z1079⟩,⟨Z2234,Z6358,Z2234,Z2234⟩,⟨Z3427,(R Z7270 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),Z4843,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5544 u93 93) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),Z6748,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3665,(R Z7774 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u108 Z590 108),(R Z5014 u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1640,(R (R Z5709 u102 102) u106 106),Z1640,Z1640⟩,⟨(R (R u117 Z2770 117) u125 125),Z6858,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4364 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5341 u102 102),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z6022 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),Z7090,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z287,Z4654,Z287,Z287⟩,⟨Z1128,(R (R Z5457 u27 27) u102 102),Z1128,Z1128⟩,⟨(R u46 Z2304 46),(R Z6486 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3495,Z7402,Z3495,Z3495⟩⟩,⟨⟨Z454,(R Z4888 u127 127),Z454,Z454⟩,⟨Z1385,Z5592,Z1385,Z1385⟩,⟨(R (R Z2585 u54 54) u58 58),Z6768,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u46 Z656 46),(R (R Z5211 u27 27) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1723,(R Z5736 u102 102),Z1723,Z1723⟩,⟨(R u117 Z2855 117),Z6886,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4444,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R Z5367 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2061,Z6118,Z2061,Z2061⟩,⟨Z3321,(R (R Z7156 u99 99) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),Z4749,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5482 u27 27),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6642 u99 99),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3547,(R Z7466 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z500,Z4946,Z500,Z500⟩,⟨(R u92 Z1443 92),(R Z5624 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2635,Z6795,Z2635,Z2635⟩,Z3818⟩,⟨⟨(R Z704 u110 110),(R Z5236 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1779,(R (R Z5767 u106 106) u127 127),Z1779,Z1779⟩,⟨(R Z2926 u116 116),Z6905,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4520 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z5400,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,(R Z7208 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4802 u27 27) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R (R Z5521 u93 93) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6720,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3614,(R Z7612 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4980 u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1563,(R Z5667 u106 106),Z1563,Z1563⟩,⟨Z2677,Z6821,Z2677,Z2677⟩,Z3861⟩,⟨⟨Z773,(R Z5270 u106 106),Z773,Z773⟩,⟨Z1834,Z5799,Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z6950,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4328 u27 27) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5321 u27 27),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨(R Z3069 u127 127),Z7059,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4579 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5433 u27 27) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2275 108),Z6382,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3439,(R Z7285 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z424 65),(R Z4854 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1328 92),(R (R Z5549 u93 93) u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 Z2541 121),Z6752,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7798 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z609,(R Z5019 u106 106),Z609,Z609⟩,⟨Z1659,(R (R Z5714 u102 102) u106 106),Z1659,Z1659⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6863 u99 99),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4380 u93 93) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z5352 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2018 71),Z6042,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7113,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4686,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5462 u27 27) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,Z6510,Z2336,Z2336⟩,⟨Z3503,Z7417,Z3503,Z3503⟩⟩,⟨⟨Z461,(R Z4893 u127 127),Z461,Z461⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5601 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2610 u116 116),Z6773,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3764⟩,⟨⟨(R u46 Z670 46),(R Z5217 u27 27),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1734,(R Z5741 u102 102),Z1734,Z1734⟩,⟨Z2878,Z6890,Z2878,Z2878⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4472 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5372 u102 102) u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2074,(R Z6142 u99 99),Z2074,Z2074⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨Z334,Z4782,Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z5496 u27 27),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2407,(R Z6666 u116 116),Z2407,Z2407⟩,⟨Z3563,Z7513,Z3563,Z3563⟩⟩,⟨⟨(R Z519 u27 27),(R Z4951 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5638,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6803,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3824⟩,⟨⟨(R u7 Z714 7),(R Z5247 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,(R Z5772 u106 106),Z1789,Z1789⟩,⟨(R Z2930 u116 116),Z6912,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4530 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5406,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u46 Z2154 46),(R Z6286 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3378,(R Z7225 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4812 u27 27) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1256 u27 27),(R Z5527 u93 93),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u46 Z2469 46),Z6725,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3619,Z7620,Z3619,Z3619⟩⟩,⟨⟨(R u108 Z576 108),Z4995,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5677,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2688 u20 20),Z6831,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3866⟩,⟨⟨Z780,Z5286,Z780,Z780⟩,⟨Z1857,Z5838,Z1857,Z1857⟩,⟨(R u121 Z2963 121),(R Z7007 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4342 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5328 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z5982,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7070,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4586 u106 106) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5440 u27 27),Z1118,Z1118⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6418,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3446,Z7296,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),(R Z4862 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1370 92),(R Z5563 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u121 Z2548 121),(R Z6757 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R Z7810 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z623,Z5196,Z623,Z623⟩,⟨(R u65 Z1694 65),(R Z5723 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R Z6868 u99 99),Z2825,Z2825⟩,Z3988⟩⟩,⟨⟨⟨Z35,(R Z4386 u93 93),Z35,Z35⟩,⟨(R u84 Z892 84),Z5357,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2035,Z6058,Z2035,Z2035⟩,⟨(R u126 Z3302 126),Z7139,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4721,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z5466 u27 27) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6530,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩,⟨⟨Z483,(R Z4922 u27 27),Z483,Z483⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5606 u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2617,Z6779,Z2617,Z2617⟩,Z3780⟩,⟨⟨Z684,(R Z5223 u93 93),Z684,Z684⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5750 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2897,Z6895,Z2897,Z2897⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),(R Z5377 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2079 u102 102),Z6170,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3337,Z7189,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R Z4789 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5502 u27 27) u127 127),Z1222,Z1222⟩,⟨Z2423,(R Z6710 u116 116),Z2423,Z2423⟩,⟨Z3570,(R Z7539 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4956 u27 27) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 Z1542 126),(R (R Z5653 u102 102) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6810,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3829⟩,⟨⟨(R u7 Z722 7),(R (R Z5258 u102 102) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z5777 u106 106),Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4196 u27 27)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4547 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1044 u23 23),Z5415,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2210 u44 44),Z6306,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,(R Z7258 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),(R Z4820 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R (R Z5534 u93 93) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2487 108),Z6735,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3642,(R Z7668 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u108 Z581 108),(R Z5004 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R u117 Z2748 117),Z6848,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩,⟨⟨Z798,(R Z5302 u127 127),Z798,Z798⟩,⟨Z1893,(R Z5851 u127 127),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7038,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5333 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z6002 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3201 126),Z7076,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z268,Z4616,Z268,Z268⟩,⟨Z1124,(R (R Z5444 u27 27) u106 106),Z1124,Z1124⟩,⟨(R u108 Z2293 108),(R Z6442 u116 116),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3471,Z7329,Z3471,Z3471⟩⟩,⟨⟨Z444,(R (R Z4867 u106 106) u127 127),Z444,Z444⟩,⟨(R u92 Z1375 92),(R Z5575 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2564,(R Z6762 u116 116),Z2564,Z2564⟩,⟨Z3716,(R Z7826 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5206,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1706 u99 99),(R (R Z5731 u102 102) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2848 u23 23) u53 53),(R Z6881 u116 116),(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩,(R Z4007 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4426 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5362 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2048,(R Z6094 u116 116),Z2048,Z2048⟩,⟨(R Z3315 u127 127),Z7147,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4739,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,(R (R Z5471 u27 27) u106 106),Z1196,Z1196⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6602 u99 99),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3528,(R Z7459 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z490 u106 106),Z4935,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5612 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2626,(R Z6786 u99 99),Z2626,Z2626⟩,Z3793⟩,⟨⟨(R Z700 u110 110),(R Z5230 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5759 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2914,Z6900,Z2914,Z2914⟩,(R Z4062 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4513 u102 102) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z5387,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2091 57),Z6186,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3353,(R Z7200 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4797,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5509 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2432,Z6716,Z2432,Z2432⟩,⟨Z3596,(R (R Z7550 u99 99) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z548,(R (R Z4968 u93 93) u102 102),Z548,Z548⟩,⟨(R Z1547 u93 93),(R Z5660 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2669,Z6815,Z2669,Z2669⟩,Z3854⟩,⟨⟨Z764,(R Z5263 u102 102),Z764,Z764⟩,⟨Z1825,(R (R Z5782 u106 106) u127 127),Z1825,Z1825⟩,⟨(R u121 Z2951 121),Z6934,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4560 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1056 117),(R (R Z5423 u27 27) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 Z2219 108),(R Z6342 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3413,(R Z7263 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),Z4835,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R (R Z5539 u93 93) u102 102),Z1296,Z1296⟩,⟨(R u108 Z2499 108),(R Z6741 u99 99),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3649,(R Z7713 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u92 Z586 92),(R Z5009 u102 102),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5701 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2764 117),Z6853,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3885⟩,⟨⟨(R Z805 u79 79),(R Z5311 u127 127),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u117 Z1911 117),Z5860,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3029 57),Z7044,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25069 ok25069)
