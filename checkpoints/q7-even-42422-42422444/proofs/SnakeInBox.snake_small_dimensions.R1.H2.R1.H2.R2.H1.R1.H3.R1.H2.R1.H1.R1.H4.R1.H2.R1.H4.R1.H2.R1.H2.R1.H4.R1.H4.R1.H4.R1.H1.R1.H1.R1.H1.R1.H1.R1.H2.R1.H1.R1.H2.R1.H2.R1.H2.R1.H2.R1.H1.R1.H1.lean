import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 127555160834056) (lf 57349)) (node (lf 3422871587) (lf 123151745466379) (lf 7674728328156437577760) (lf 3422871587)) (node (lf 128107668971721) (lf 109958276907062) (lf 128107668971721) (lf 128107668971721)) (node (lf 1630363545429098570) (lf 1103472078054785036) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 24740957921293) (lf 774704906874748956) (lf 8781343810401557757964) (lf 24740957921293)) (node (lf 164929764409356) (lf 7084387479601361141788) (lf 936839987327451174) (lf 164929764409356)) (node (lf 14027448523) (lf 8486511182484352008250) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 137999044624410) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 112159514787892) (lf 747678906701889556) (lf 12013756563)) (node (lf 1414162721943142426) (lf 900814490588217388) (lf 1071975470918910040) (lf 1414162721943142426)) (node (lf 12691792317210438565960) (lf 981894677043822664) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293443) (lf 138002266718282) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 918839882200645643) (lf 882787995034877974) (lf 1279038238836817932)) (node (lf 6644359235) (lf 112155823800372) (lf 6644359235) (lf 6644359235)) (node (lf 13134604255219359170628) (lf 136347495776342) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375413) (lf 909804095508938760) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3424615) (lf 936856480001851400) (lf 1138823)) (node (lf 6778363941) (lf 119853881704459) (lf 936845490522816548) (lf 6778363941)) (node (lf 120410416455883) (lf 119852807929910) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833871) (lf 1103509461450686476) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7526974222789667537028) (lf 85767678558219) (lf 747674508655378444) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1116978477548601372) (lf 936842186350706730) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 8412634137495366893632) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583256) (lf 1103509462792863776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856606773254) (lf 136347495333899) (lf 7674728321559367811092) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 8265123224305089069100) (lf 8560226106682844512324) (lf 12953559197)) (node (lf 1126020867820241050) (lf 1008918473160179788) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244301) (lf 114361558278224) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 109956800512011) (lf 6125057707475405668378) (lf 8117414157133615939724)) (node (lf 97926681115941660810297348) (lf 123151745466420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1035953265735155812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244351) (lf 693636807732150280) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 5903624713299868942348) (lf 1409392645)) (node (lf 6912663591) (lf 1035953267949748324) (lf 8560226089090658467876) (lf 6912663591)) (node (lf 1495239061920055308) (lf 125351439925302) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974965) (lf 1103509461987557396) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 94567328546860) (lf 7453340366678639755276) (lf 1302667)) (node (lf 12886352016) (lf 9150620974244193681436) (lf 1044942877501489220) (lf 12886352016)) (node (lf 5704933443) (lf 8412697187890150195264) (lf 5704933443) (lf 5704933443)) (node (lf 2056379) (lf 1130496976098770982) (lf 2056379) (lf 2056379))) (node (node (lf 972878685320429716) (lf 123154362794038) (lf 7674539171474529533974) (lf 972878685320429716)) (node (lf 105565935583390) (lf 5637586996) (lf 105565935583390) (lf 105565935583390)) (node (lf 712783) (lf 119852807929940) (lf 712783) (lf 712783)) (node (lf 3227927) (lf 138001863196740) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 112159514869836) (lf 7674701303260138422298) (lf 12819112095)) (node (lf 56630687899719) (lf 1117018059967332404) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999206) (lf 137999044263944) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 101165807435784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3416479) (lf 792716007184711692) (lf 581639)) (node (lf 58827026571307) (lf 9150359765465805717532) (lf 101166210400294) (lf 58827026571307)) (node (lf 8707854109071898132676) (lf 8265042167208377647162) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1026915279751708683) (lf 6051225691885624573972) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 1026915279751790636) (lf 1071961177267748926) (lf 11363716796102272647188)) (node (lf 5973401671) (lf 918844282260521032) (lf 5973401671) (lf 5973401671)) (node (lf 9445858999802391134396) (lf 138001058709546) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 102814874558611) (lf 102260219002891) (lf 828755799991205910) (lf 102814874558611)) (node (lf 106115557105825) (lf 105558888153140) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214430625952) (lf 1117018059967332436) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3326241) (lf 1130534362313244752) (lf 3326241) (lf 3326241))) (node (node (lf 12953329823) (lf 123154362794068) (lf 7453232291282698944544) (lf 12953329823)) (node (lf 48933703852101) (lf 918839882200645686) (lf 48933703852101) (lf 48933703852101)) (node (lf 991337) (lf 7852310536) (lf 991337) (lf 991337)) (node (lf 3375445) (lf 909818389160312840) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 111063023042568) (lf 155659)) (node (lf 12013838499) (lf 126450683002891) (lf 972865486348402720) (lf 12013838499)) (node (lf 127557845983428) (lf 1008918473160097846) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906676941) (lf 1130496974353940492) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 7674566187574735667212) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 7379562406379015110684) (lf 7969930279830390702118) (lf 97318390292621)) (node (lf 1712209) (lf 1035930175990972474) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1130493677161185312) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 5771788299) (lf 101166882127892) (lf 29139004465171)) (node (lf 105015911276715) (lf 94563772039212) (lf 936853181466984510) (lf 105015911276715)) (node (lf 136904298930377) (lf 1008916274808094792) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 127555160940648) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638235) (lf 105558888153099) (lf 936831191234428950) (lf 103914654638235)) (node (lf 14161584323) (lf 1026932871938015284) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219358924836) (lf 9150593986731289870426) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506485) (lf 738671705165299720) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3441003) (lf 114354578571272) (lf 1204363)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 101166076182564) (lf 125905692565667)) (node (lf 927853687049044106) (lf 7114244150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958118) (lf 1130491477332590612) (lf 1958118) (lf 1958118))) (node (node (lf 253969) (lf 1008892087498440732) (lf 828755799320117260) (lf 253969)) (node (lf 8707709976289488437388) (lf 85769021210652) (lf 107764488994884) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 1008911876090396736) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456473) (lf 138000521789476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86871553228934) (lf 105562176487478) (lf 936830091722801172) (lf 86871553228934)) (node (lf 35738356244535) (lf 8412724198492798189612) (lf 1044946171204288582) (lf 35738356244535)) (node (lf 15101305051) (lf 8265123241897275113548) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 130854232694894) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1008916274136809483) (lf 828753601236353050) (lf 2214846491)) (node (lf 125907840344261) (lf 136347495612468) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 16845283336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 882787994900283400) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 792714907673067532) (lf 4630683653)) (node (lf 126455045701766) (lf 126450951569419) (lf 7453250308979743342630) (lf 126455045701766)) (node (lf 114912724082829) (lf 136347495776310) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1130491477466808342) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 864785690750451723) (lf 909804095509413900) (lf 1695903)) (node (lf 3959857203) (lf 900814488306352172) (lf 127555160834118) (lf 3959857203)) (node (lf 6107586627) (lf 8412724209487914467392) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 138001058676774) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 126452897726518) (lf 720658408449245206) (lf 1269787)) (node (lf 12819316894) (lf 125351036895284) (lf 12819316894) (lf 12819316894)) (node (lf 6510288929) (lf 7114244180) (lf 6510288929) (lf 6510288929)) (node (lf 3162395) (lf 1130531062973005892) (lf 3162395) (lf 3162395))) (node (node (lf 855771900802187414) (lf 1008918476045942860) (lf 972862187813519386) (lf 855771900802187414)) (node (lf 98531217821735768159698950) (lf 864793387331960886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 91267317153800) (lf 1908841) (lf 1908841)) (node (lf 3424585) (lf 972865486348091400) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899086345) (lf 3539325) (lf 7453160222693544607756) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 1026906483658752028) (lf 1044936279760633894) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1008908577555513402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 8559982885914686996500) (lf 1543675923)) (node (lf 65424633159703) (lf 8264979109117012951084) (lf 972885284000301124) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 1008916274136907848) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640652350) (lf 1130514568553513002) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120409073868947) (lf 981886979388424203) (lf 882802294054748182) (lf 120409073868947)) (node (lf 141300197630113) (lf 1035933474257109044) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 1008926169741606998) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 1103512766159634536) (lf 3309863) (lf 3309863))) (node (node (lf 106113677893777) (lf 125351037141003) (lf 855780696961564704) (lf 106113677893777)) (node (lf 48933166948361) (lf 1008911876090232886) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608659657) (lf 138002265882632) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490133) (lf 96768432095240) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 130854232637448) (lf 548883)) (node (lf 15235080355) (lf 9329000534) (lf 792724804888477732) (lf 15235080355)) (node (lf 58829174317131) (lf 1117004865827602486) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 138001058463756) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 900805696709787676) (lf 828752500785184780) (lf 81000834017453136196747268)) (node (lf 103915728511141) (lf 8412580074508629049372) (lf 96768432324650) (lf 103915728511141)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 138001058627616) (lf 974903) (lf 974903))) (node (node (lf 46732801122309) (lf 123154362794036) (lf 972874286468104212) (lf 46732801122309)) (node (lf 9224227824150620029082) (lf 94565114216492) (lf 8560226103384309628990) (lf 9224227824150620029082)) (node (lf 136354476007624) (lf 1035937872572366920) (lf 136354476007624) (lf 136354476007624)) (node (lf 3383707) (lf 138004682637422) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 7674755344256643710998) (lf 121506572230797)) (node (lf 1613893) (lf 5772050484) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 9150621008329054142554) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 855765297221763080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3285391) (lf 936859778536783880) (lf 1597587)) (node (lf 1026915284114751620) (lf 123154362876000) (lf 1044936279626416164) (lf 1026915284114751620)) (node (lf 1679437) (lf 1035947767908483126) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 138000521658388) (lf 16040902862) (lf 16040902862))) (node (node (lf 385031) (lf 1035913685262712860) (lf 7453250294686092181516) (lf 385031)) (node (lf 4228243495) (lf 9150566931048665137180) (lf 127555698294888) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 1116998268757901376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185273) (lf 1103489671851704356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458903) (lf 112155286749191) (lf 7969930269934786052116) (lf 12416458903)) (node (lf 4362592303) (lf 8486529189186280128556) (lf 1044953867785797702) (lf 4362592303)) (node (lf 15101304989) (lf 8486511192379956658252) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 138001460543550) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1035937874518523976) (lf 8560036932408750424090) (lf 2080595991)) (node (lf 1026932878649893058) (lf 119853881704500) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108203214782563847118798886) (lf 138002668888144) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 972859988789870600) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 666609715362562060) (lf 13221601413)) (node (lf 7046750245) (lf 136347495776267) (lf 96768163889190) (lf 7046750245)) (node (lf 130305886871693) (lf 864793388808405050) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 134701986791446) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 94567060373548) (lf 8781559983183671934988) (lf 2214731789)) (node (lf 3959840803) (lf 837764092583657516) (lf 1071971072335528016) (lf 3959840803)) (node (lf 119860928987282) (lf 1026926275271098432) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105565) (lf 134701315047462) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 136347495350283) (lf 792723704437309462) (lf 50031738724379)) (node (lf 21475368992) (lf 864793387331960884) (lf 21475368992) (lf 21475368992)) (node (lf 123709890961617) (lf 119853881704532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 138002668585030) (lf 3440925) (lf 3440925))) (node (node (lf 10625612834976808796176) (lf 1117004865827602439) (lf 738678304516898848) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 102260353220662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 16443113480) (lf 7047274569) (lf 7047274569)) (node (lf 3244363) (lf 90164651393032) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 3441023) (lf 6125012663782550487052) (lf 221195)) (node (lf 94569476931722) (lf 900805692213346332) (lf 7674701309857208188966) (lf 94569476931722)) (node (lf 663631) (lf 1035930175722405946) (lf 663631) (lf 663631)) (node (lf 1728691) (lf 765696606900404250) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 9328574516) (lf 720657308937617428) (lf 5570256915)) (node (lf 16711688377) (lf 864785692227010604) (lf 118759604551750) (lf 16711688377)) (node (lf 66526426882133) (lf 1117002666804412488) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303889002688) (lf 12349472885) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043618171440365453450) (lf 1026922978950807610) (lf 1071953478404653078) (lf 8043618171440365453450)) (node (lf 9445602264933595480224) (lf 109956800512052) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181459491) (lf 1117012562409111638) (lf 7181459491) (lf 7181459491)) (node (lf 3162411) (lf 693631310173929480) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454609) (lf 9329000532) (lf 882806692772347936) (lf 123708011454609)) (node (lf 57729796874249) (lf 1116998268757737526) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 134705744510984) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227993) (lf 1044928579017981960) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 936853181466918920) (lf 1138821)) (node (lf 1351717) (lf 1008926172358901850) (lf 7453250307880231714852) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 125351037141046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909415) (lf 137998105100300) (lf 909415) (lf 909415))) (node (node (lf 112710479093893) (lf 85770967351324) (lf 792724803277864972) (lf 112710479093893)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 1044936280029069354) (lf 130304007577741)) (node (lf 6510223433) (lf 918839882737614912) (lf 6510223433) (lf 6510223433)) (node (lf 16645021926) (lf 134700912394272) (lf 16645021926) (lf 16645021926))) (node (node (lf 10537312403) (lf 126453166161972) (lf 1044936278552674324) (lf 10537312403)) (node (lf 12953559227) (lf 1026915279752052780) (lf 1044942872669372484) (lf 12953559227)) (node (lf 1558295504352788506) (lf 1035940071327039564) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 134703329247300) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 1116998269764829248) (lf 8781695096670051434518) (lf 121506572181645)) (node (lf 55530505183301) (lf 126450682986548) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 9150612004428334268512) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 936830091722391560) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3457393) (lf 1044953867785797640) (lf 872488965)) (node (lf 1368103) (lf 1117015861950873696) (lf 936838887815823396) (lf 1368103)) (node (lf 44535388872717) (lf 1035951066443415606) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 1103489670777962516) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1044931879969292300) (lf 1187979)) (node (lf 105564995944592) (lf 9150593952646429409308) (lf 1044939578966605886) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 1035933474257289280) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812229816) (lf 1103496268921569316) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139157) (lf 9060401206) (lf 6125012669280108625942) (lf 14564139157)) (node (lf 4228341815) (lf 102258474139700) (lf 8781623070961850581072) (lf 4228341815)) (node (lf 794711) (lf 9150611993433217990732) (lf 794711) (lf 794711)) (node (lf 3227925) (lf 1044939575007182910) (lf 3227925) (lf 3227925))) (node (node (lf 253975) (lf 1117002668079775816) (lf 936845489851727898) (lf 253975)) (node (lf 1026932878448541828) (lf 123152416636980) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 134700106678280) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 84667093172232) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3187075) (lf 8559955859918876213260) (lf 1105927)) (node (lf 162734700544008) (lf 7084324429206577840156) (lf 1044931881714122790) (lf 162734700544008)) (node (lf 121510062301325) (lf 8486367067296275890234) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 1103489670912180246) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 981879286095626284) (lf 792716007721582612) (lf 5436088337)) (node (lf 102266595197074) (lf 94563637575724) (lf 104465953243198) (lf 102266595197074)) (node (lf 12544308436063486623764) (lf 1116998268758081600) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007229) (lf 1130522264866586662) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897477251082) (lf 900822189384204346) (lf 828753600967917590) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 1116994970222805044) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345375905) (lf 123152416637012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178785) (lf 1130517869235929162) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 5772050443) (lf 792724804620042272) (lf 10625756967207516209168)) (node (lf 44535120453641) (lf 1035930175722176566) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 16845832200) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 101166210138120) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 9328574471) (lf 7231817308207136849932) (lf 1269899)) (node (lf 1417261) (lf 1026906483658768412) (lf 882796791127900198) (lf 1417261)) (node (lf 7449731147) (lf 8486484160886587736122) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 138001058578458) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 105562176487476) (lf 738671707447132180) (lf 14161191059)) (node (lf 32439015923739) (lf 8486367059599694495788) (lf 972891881070067792) (lf 32439015923739)) (node (lf 53332287332425) (lf 1035937872303800392) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 138001864065092) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 1116994970222804999) (lf 936849887629803542) (lf 18143888236557)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1117015860944044118) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 96766418583560) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 119855827861590) (lf 7674701306558673305632) (lf 2885984291)) (node (lf 99135754527527676485861384) (lf 981894675969933366) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355080077512) (lf 1130484879725854732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440987) (lf 11811733512) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3244383) (lf 104465953177608) (lf 90117)) (node (lf 6644097059) (lf 123154631229526) (lf 7969876233336327274528) (lf 6644097059)) (node (lf 1044953874766045380) (lf 1117002666804314166) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1630363545429098538) (lf 1130493675819008012) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42334217707533) (lf 774704900767711243) (lf 6051252709085342334988) (lf 42334217707533)) (node (lf 1351104630041640972) (lf 837755298369716252) (lf 972868784883286054) (lf 1351104630041640972)) (node (lf 16040730831) (lf 1008908578226700346) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 1130514567479771162) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 9060384820) (lf 7453232284685629177876) (lf 14161240211)) (node (lf 105016045559979) (lf 9150485875051465343020) (lf 1071984267011932264) (lf 105016045559979)) (node (lf 12691900403601495457864) (lf 9150566955237920948296) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3318163) (lf 134704134488144) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 105562176651328) (lf 7674728322658879438870) (lf 1279039888305586188)) (node (lf 5570650179) (lf 112155958018100) (lf 5570650179) (lf 5570650179)) (node (lf 13134604255219359170596) (lf 8412724223781565628506) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391797) (lf 936825693675814920) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3457383) (lf 972885277557686280) (lf 1204359)) (node (lf 6778429477) (lf 119856096428122) (lf 1044931881579905060) (lf 6778429477)) (node (lf 120410282221763) (lf 123151745466422) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833839) (lf 1130534357749841932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046280383705464964) (lf 85771235803164) (lf 7453232280287582666764) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 1008892084881113116) (lf 1044928579018211370) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 8486421113790339317824) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988130267224) (lf 1130534359092019232) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10256777031044682629126) (lf 136348770959412) (lf 7969876226739257507860) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 8486484153190006341676) (lf 8560262135479863541828) (lf 12684992669)) (node (lf 1126020867820175514) (lf 1026932871938097228) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260685) (lf 134704134553680) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 109960223178824) (lf 738675005982015514) (lf 8117414155484147122316)) (node (lf 97926681115943860034904068) (lf 125351037157428) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 9150621013826612281444) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 720658405899026440) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 6051198665889813790732) (lf 2483134469)) (node (lf 30239724199971) (lf 125351439925259) (lf 792727004045983782) (lf 30239724199971)) (node (lf 114912724082885) (lf 1117018059967332406) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 1130531059751780372) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 94561624227851) (lf 882782497476739084) (lf 1695883)) (node (lf 105564995944592) (lf 1116978477548781596) (lf 111062486171718) (lf 105564995944592)) (node (lf 5704933395) (lf 8486484164185122619456) (lf 5704933395) (lf 5704933395)) (node (lf 3113076) (lf 134701986922534) (lf 3113076) (lf 3113076))) (node (node (lf 118759605059732) (lf 123151745204235) (lf 792721505414021142) (lf 118759605059732)) (node (lf 12886466746) (lf 5771804724) (lf 12886466746) (lf 12886466746)) (node (lf 12913153246644708950046) (lf 123151745466452) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3277079) (lf 1103496271069052996) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 981896874993221643) (lf 882790194058133530) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 126450951569460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185963174) (lf 137999446966280) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3227975) (lf 882793492458504200) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3441021) (lf 828744804203675660) (lf 1237127)) (node (lf 58827831877675) (lf 85765531271196) (lf 909828290939273254) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 8486403096093294919738) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1130517865746268182) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1035922481624170540) (lf 828747003763834900) (lf 14027071633)) (node (lf 1387172460461588500) (lf 1035922479140749356) (lf 107764488126532) (lf 1387172460461588500)) (node (lf 5973401623) (lf 9150503904843137646664) (lf 5973401623) (lf 5973401623)) (node (lf 974959) (lf 1130507971483648042) (lf 974959) (lf 974959))) (node (node (lf 120407060603027) (lf 102263641784378) (lf 765694404723032086) (lf 120407060603027)) (node (lf 106115288670369) (lf 981890277923356724) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214162190496) (lf 126450951569492) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162407) (lf 1103509466550960216) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 123151745449995) (lf 7674593220167616217120) (lf 10805813393)) (node (lf 57729796874309) (lf 105558753935414) (lf 57729796874309) (lf 57729796874309)) (node (lf 860233) (lf 16442245128) (lf 860233) (lf 860233)) (node (lf 3391829) (lf 936839987327189000) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 114361557975048) (lf 286731)) (node (lf 15235063971) (lf 126453166162006) (lf 1044923081460072480) (lf 15235063971)) (node (lf 127557846040777) (lf 1026932871938015286) (lf 127557846040777) (lf 127557846040777)) (node (lf 15906676909) (lf 134701986709516) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 85771235541020) (lf 7969714092754625363980) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 864776896133988380) (lf 8560226090190170095654) (lf 130304007577771)) (node (lf 5436465229) (lf 9150620990736868098106) (lf 5436465229) (lf 5436465229)) (node (lf 8121147447) (lf 1130494776672829472) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 119855827861556) (lf 882802293920530452) (lf 46732801122323)) (node (lf 105015911211163) (lf 981879282807242796) (lf 972881979022819390) (lf 105015911211163)) (node (lf 15101272265) (lf 9150593976835685220424) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 134705745100904) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 981890277923356683) (lf 972859988790263830) (lf 86322065875085)) (node (lf 15235326147) (lf 1035940071326974004) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132963) (lf 1026940568922259546) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522869) (lf 747678904554258440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3457387) (lf 118753161953288) (lf 1335435)) (node (lf 125905692565637) (lf 1026943869403299936) (lf 909828290805055524) (lf 125905692565637)) (node (lf 981897982156300426) (lf 136347495612470) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 1130494775867523092) (lf 16040902862) (lf 16040902862))) (node (node (lf 385041) (lf 1008892084880637963) (lf 7010528436916257636364) (lf 385041)) (node (lf 3154468903) (lf 1116978477548617756) (lf 12349472838) (lf 3154468903)) (node (lf 123709085556881) (lf 1026926274868314176) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 134702523777060) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805764245) (lf 105557411676171) (lf 972858889278636052) (lf 10805764245)) (node (lf 4362592315) (lf 8486511174787770613804) (lf 1071967769371164742) (lf 4362592315)) (node (lf 14832853197) (lf 981896876067078220) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 138004682702958) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1008916277022687304) (lf 7010510430214329516058) (lf 2214846487)) (node (lf 112713432342661) (lf 1008926169741606964) (lf 112713432342661) (lf 112713432342661)) (node (lf 56631493189671) (lf 137998776573974) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 82468069883912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 828743704692031500) (lf 4630814725)) (node (lf 15436406918) (lf 126453166194790) (lf 8560054953404329705510) (lf 15436406918)) (node (lf 121509793849541) (lf 7379562422871689527354) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 1130493676490096662) (lf 974899) (lf 974899))) (node (node (lf 927828394321723526) (lf 900814492534374444) (lf 936825693676290060) (lf 927828394321723526)) (node (lf 3557187619) (lf 94563771777068) (lf 130853695766598) (lf 3557187619)) (node (lf 6107586579) (lf 8486511185782886891584) (lf 6107586579) (lf 6107586579)) (node (lf 2056381) (lf 1130507971215212582) (lf 2056381) (lf 2056381))) (node (node (lf 32437673631771) (lf 126453166161974) (lf 7674566193072293806102) (lf 32437673631771)) (node (lf 1581121) (lf 126450682740788) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 136347495612500) (lf 6510223393) (lf 6510223393)) (node (lf 3195163) (lf 1130534361507938372) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 1026932874287022156) (lf 7674755346455666966554) (lf 1318945)) (node (lf 1646665) (lf 900822184887795766) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 134701314785288) (lf 7047274597) (lf 7047274597)) (node (lf 3457353) (lf 1044923081459761160) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 7674521151578461880332) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1116978477548339228) (lf 1071957877524906022) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1116994970223018042) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130491477735243802) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 6051252713483388846100) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 9150422824656682041388) (lf 1044942878038360132) (lf 11437512784544503578662)) (node (lf 1777753) (lf 1026930672914825288) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 1130517867088445482) (lf 17249018081) (lf 17249018081))) (node (node (lf 6862900449933387776138) (lf 981886982677020730) (lf 96767090147350) (lf 6862900449933387776138)) (node (lf 7121298999747529801888) (lf 105560230330420) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181475939) (lf 1026940568519524438) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 1130534363923857512) (lf 3408169) (lf 3408169))) (node (node (lf 123705863938193) (lf 126452897726548) (lf 882802294725836832) (lf 123705863938193)) (node (lf 57729259970569) (lf 1026926274868150326) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 138002668584968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 101166478606344) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 882809985133166600) (lf 548899)) (node (lf 12013887651) (lf 136348502523990) (lf 828753601907441700) (lf 12013887651)) (node (lf 58829040083011) (lf 5772050486) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960551) (lf 1130507969470382092) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 918820094950866972) (lf 738667309400621068) (lf 95118293082253)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 855785095679164458) (lf 97318390243469)) (node (lf 5436448841) (lf 8486403099391829803072) (lf 5436448841) (lf 5436448841)) (node (lf 7986798647) (lf 1130507970812559392) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 123154631229492) (lf 1044931880506163220) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 1116987273641623596) (lf 8560262132181328658494) (lf 9224227824150619963546)) (node (lf 1794139) (lf 9150620998433449492552) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 134702926594110) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 1035933476472012864) (lf 7969930271034297679894) (lf 88521223348365)) (node (lf 42336097181763) (lf 119852807913524) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307766132933) (lf 1117012562409242714) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522871) (lf 882786895388639240) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3375473) (lf 1044946171204288520) (lf 1597603)) (node (lf 125355399856260) (lf 123152416636939) (lf 1071957877390688292) (lf 125355399856260)) (node (lf 44535388921925) (lf 119853881704502) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944145) (lf 134702523645972) (lf 7449944145) (lf 7449944145))) (node (node (lf 647199) (lf 85769020735499) (lf 882802293383659532) (lf 647199)) (node (lf 7449468967) (lf 8412724189696705167388) (lf 130854233178222) (lf 7449468967)) (node (lf 941365585509941392) (lf 981890277923536960) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904835801273) (lf 134701180829732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942551) (lf 112155286749195) (lf 8560226080294565445652) (lf 14563942551)) (node (lf 4362592287) (lf 9150611975841031946284) (lf 1071975465952673862) (lf 4362592287)) (node (lf 14832738461) (lf 1008918473831350348) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 1130514569895690302) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1035937874786959432) (lf 828755800259641370) (lf 4228112411)) (node (lf 918844288368394372) (lf 1117012562409111604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118569510) (lf 138004682154094) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522881) (lf 1044917583901540360) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 7453151215494289850380) (lf 11074183301)) (node (lf 7046750217) (lf 136348770959466) (lf 909823892892762150) (lf 7046750217)) (node (lf 121510062301381) (lf 8043645209526441345082) (lf 121510062301381) (lf 121510062301381)) (node (lf 13651122103079349665842) (lf 138000521674774) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957261) (lf 94567328809004) (lf 7969930265536739541004) (lf 5435957261)) (node (lf 3959840787) (lf 864785690750533676) (lf 1044953872617767000) (lf 3959840787)) (node (lf 46734814781461) (lf 9150611986836148224064) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 137999849930790) (lf 2105533) (lf 2105533))) (node (node (lf 50031738707987) (lf 136348770959414) (lf 828752501456273430) (lf 50031738707987)) (node (lf 106115691421881) (lf 900822184887795764) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890896033) (lf 1117012562409111636) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 134705744511046) (lf 3473693) (lf 3473693))) (node (node (lf 10625756950164884652048) (lf 1117004865827602443) (lf 7674584212968361459744) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 981886979388424246) (lf 40136939708425) (lf 40136939708425)) (node (lf 860263) (lf 16845766664) (lf 860263) (lf 860263)) (node (lf 3260747) (lf 936838887815544840) (lf 3260747) (lf 3260747)))) (node (node (node (lf 352267) (lf 3473791) (lf 6272586616372495335436) (lf 352267)) (node (lf 102266125508746) (lf 85767678771228) (lf 7969849215037097885734) (lf 102266125508746)) (node (lf 7449747535) (lf 102261695627322) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1130496975293464602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 102263641554996) (lf 7674566191972782178324) (lf 10134659219)) (node (lf 16644571321) (lf 8043645201829859950636) (lf 127555697705030) (lf 16644571321)) (node (lf 53332287348809) (lf 981894675970048072) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 16443179184) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 1035930178205564986) (lf 855785094336987158) (lf 8043618172539877081226)) (node (lf 9445602264933327044768) (lf 109956934729780) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504023779) (lf 1026943867054456918) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 720652908340805640) (lf 3195179) (lf 3195179))) (node (node (lf 8265006124671624773776) (lf 136348502523988) (lf 101165807747104) (lf 8265006124671624773776)) (node (lf 57730333745161) (lf 918844280247222326) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 138004279394312) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277145) (lf 12349472776) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 972881979022753800) (lf 1204357)) (node (lf 3557072931) (lf 1008926169741606923) (lf 101166882258980) (lf 3557072931)) (node (lf 99740291179273090748661770) (lf 126450682986550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 1130514566540247052) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552835717) (lf 85767544340491) (lf 828753600296828940) (lf 112711552835717)) (node (lf 103915460010125) (lf 9150485866255372320796) (lf 7453340383171314171946) (lf 103915460010125)) (node (lf 53331750363153) (lf 918839882871832640) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 137999447277600) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 7113965579) (lf 7674701299961603538964) (lf 10537312389)) (node (lf 12685107373) (lf 1035922479141011500) (lf 7674755369545411149892) (lf 12685107373)) (node (lf 121510733373595) (lf 112157300260940) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 16443179078) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 1116998270033264704) (lf 6051252716781923729434) (lf 6936696433977169445004)) (node (lf 55531042054213) (lf 7114227764) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1035951066711900256) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 972858889278226440) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1071984262045827080) (lf 1409359877)) (node (lf 3154436131) (lf 1117015860944044043) (lf 972867685371658276) (lf 3154436131)) (node (lf 1495239061920104516) (lf 123152416636982) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 24696963152) (lf 134700107087892) (lf 24696963152) (lf 24696963152))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 101164465569804) (lf 1187975)) (node (lf 12886352044) (lf 1026906484061798428) (lf 107763951255620) (lf 12886352044)) (node (lf 1728595) (lf 105560230510656) (lf 1728595) (lf 1728595)) (node (lf 9187586568371679461560) (lf 1103509463061299236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139169) (lf 9328836662) (lf 6272586621870053474326) (lf 14564139169)) (node (lf 4228341807) (lf 105557411676212) (lf 8781695132953935151192) (lf 4228341807)) (node (lf 794703) (lf 1035940071595622476) (lf 794703) (lf 794703)) (node (lf 3326229) (lf 1130531062570352702) (lf 3326229) (lf 3326229))) (node (node (lf 516127) (lf 112159246417996) (lf 882806692369694746) (lf 516127)) (node (lf 1026932878649892996) (lf 1117015860944044084) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 137998641561608) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 909811792090447880) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3219847) (lf 8781316788803793485836) (lf 73735)) (node (lf 162734700527624) (lf 8043555121041219354652) (lf 1071953479478394918) (lf 162734700527624)) (node (lf 130306155323533) (lf 9150449853951027707962) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 1130511268676403222) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1008900883591462956) (lf 7231799298206673846292) (lf 10805715085)) (node (lf 29140480991253) (lf 94563771793452) (lf 936853188446388286) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 8043699260418551283784) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1941725) (lf 1071947978631921702) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 918836583665713163) (lf 7010510428015306260502) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 900825483422728244) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430691536) (lf 1117015860944044116) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211553) (lf 1130534361910591562) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 9328836692) (lf 828753601639006240) (lf 10805829789)) (node (lf 57730333745223) (lf 102261695397942) (lf 57730333745223) (lf 57730333745223)) (node (lf 860261) (lf 138001460477960) (lf 860261) (lf 860261)) (node (lf 3178833) (lf 855775192826560520) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1400971) (lf 112159246352395) (lf 693631313126834188) (lf 1400971)) (node (lf 24741897609229) (lf 1035913683047727132) (lf 7674728331454972461094) (lf 24741897609229)) (node (lf 647239) (lf 981886980462428218) (lf 647239) (lf 647239)) (node (lf 958549) (lf 1130507970409906202) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 105557411659787) (lf 6272640663966070390804) (lf 10403111059)) (node (lf 1414164371814629418) (lf 9150449846254446313516) (lf 1044949475108126800) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 109958277021768) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 16443113542) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1116994970222805003) (lf 1044936278686892054) (lf 15944730714125)) (node (lf 5033730115) (lf 1035937872303685684) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 125351439925334) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 101164465094664) (lf 3391789) (lf 3391789))) (node (node (lf 3422855203) (lf 119852807929867) (lf 7969849211738563002400) (lf 3422855203)) (node (lf 119311039013061) (lf 1008916274136809526) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076801099) (lf 1130485979237498892) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 111062486171656) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 107764488110088) (lf 155653)) (node (lf 11208532131) (lf 125353386082390) (lf 8560172043696106668064) (lf 11208532131)) (node (lf 118761216090308) (lf 112155958018102) (lf 118761216090308) (lf 118761216090308)) (node (lf 1630363545428901930) (lf 747674511809495052) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 24740957888517) (lf 774704907143184412) (lf 7010483400919983849484) (lf 24740957888517)) (node (lf 164929764360204) (lf 8264979100320919928860) (lf 1044926379994955814) (lf 164929764360204)) (node (lf 16040714443) (lf 9150593969139103825978) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 1130517866014703642) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 9328820276) (lf 7674593213570546450452) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 8265060173910305767468) (lf 882809985267433534) (lf 105016045559963)) (node (lf 12691900407449987498056) (lf 8412724213885960978504) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3350935) (lf 138002669371472) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 105558888153095) (lf 7969876227838769135638) (lf 88521223397525)) (node (lf 6644392003) (lf 981896874993221684) (lf 6644392003) (lf 6644392003)) (node (lf 107598678058756990325784612) (lf 8486511200076538052698) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 675621309442588680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3359083) (lf 1044942872669356040) (lf 1335431)) (node (lf 29140078338053) (lf 1117012562409111559) (lf 855785095276511268) (lf 29140078338053)) (node (lf 120410416439491) (lf 125351037157430) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960495) (lf 1130485979774369812) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980976582794) (lf 981870486713761803) (lf 7674593209172499939340) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 1026906483659030556) (lf 7969930282029413957674) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 105558888316992) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956300009) (lf 1130496975964553252) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256777044239291965446) (lf 102258474139659) (lf 8560172037099036901396) (lf 10256777044239291965446)) (node (lf 864795044787617948) (lf 981879283881033772) (lf 8781623064364780814404) (lf 864795044787617948)) (node (lf 9224362949183415074970) (lf 1035940071327055948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 134704671424600) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 109960491614280) (lf 8560027925209495666714) (lf 8117414157133615890572)) (node (lf 125907571876035) (lf 126450683002932) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1117018059967381604) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 96767089754120) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 6124985642184786214924) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1117018059967332363) (lf 828755801064947750) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 126450951569462) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 1130534358286712852) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 94567328563244) (lf 7674728317161321299980) (lf 1302663)) (node (lf 1466419) (lf 94561624293420) (lf 114361021104198) (lf 1466419)) (node (lf 6107619411) (lf 981890278997311552) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 138000521805862) (lf 2105595) (lf 2105595))) (node (node (lf 118759605141654) (lf 123154631229494) (lf 7010483406417541988374) (lf 118759605141654)) (node (lf 105565935583390) (lf 119852807667764) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 125351037157460) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 1103500669115629636) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 981896878281670732) (lf 7674728324857902694426) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1117019159478976564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 134701180551176) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260743) (lf 87965628104712) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3473789) (lf 7231799293808627335180) (lf 1368199)) (node (lf 58827831894059) (lf 900805692213329948) (lf 936849888703545382) (lf 58827831894059)) (node (lf 8707854109071898132620) (lf 9150485882748046737466) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1103500666028621846) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 94565113888779) (lf 693635711173345300) (lf 14027202705)) (node (lf 30239992635415) (lf 1116987273641377836) (lf 909834889216999492) (lf 30239992635415)) (node (lf 48934106488855) (lf 109956934828104) (lf 48934106488855) (lf 48934106488855)) (node (lf 974911) (lf 1130511270018580522) (lf 974911) (lf 974911))) (node (node (lf 120409073885339) (lf 102260353220619) (lf 7453250300183650320406) (lf 120409073885339)) (node (lf 141300197695665) (lf 1008911876090232884) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746396616225063072) (lf 1117019159478976596) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227943) (lf 1130534362850115672) (lf 3227943) (lf 3227943))) (node (node (lf 12953329821) (lf 123154631229524) (lf 765699902281170976) (lf 12953329821)) (node (lf 44535120437257) (lf 105558888153142) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 16844898312) (lf 8121032777) (lf 8121032777)) (node (lf 3424597) (lf 1044926379994693640) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 118759604551688) (lf 548875)) (node (lf 11476983971) (lf 9060565078) (lf 7969930276531855818784) (lf 11476983971)) (node (lf 1044953874766045380) (lf 1035940071326974006) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15906480301) (lf 138000521592844) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 837755296490422283) (lf 6125057699778824273932) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8043645193033766928412) (lf 8781587019075087368230) (lf 95119232770189)) (node (lf 53331750412361) (lf 1116994970223198266) (lf 53331750412361) (lf 53331750412361)) (node (lf 974951) (lf 1130496975696117792) (lf 974951) (lf 974951))) (node (node (lf 46731190509573) (lf 119852807651339) (lf 96766955929620) (lf 46731190509573)) (node (lf 102816351084699) (lf 1008900880974118956) (lf 1044939574134489150) (lf 102816351084699)) (node (lf 16711950553) (lf 8486529204579442917448) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 138004279984232) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 981890281211904064) (lf 1044917583901933590) (lf 103914386186389)) (node (lf 14161633475) (lf 112157300195380) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 9150612001129799385178) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 96766955520008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3506539) (lf 127550328717320) (lf 1597579)) (node (lf 94569074278532) (lf 1035951068658057312) (lf 936849888569327652) (lf 94569074278532)) (node (lf 981896882577490058) (lf 1008926169741606966) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958094) (lf 1130496974890811412) (lf 1958094) (lf 1958094))) (node (node (lf 647185) (lf 1008892087766876188) (lf 7231889365801174908940) (lf 647185)) (node (lf 4228243499) (lf 8265123215508996046876) (lf 114361558761552) (lf 4228243499)) (node (lf 123709085524113) (lf 1035933474257272896) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775325369) (lf 138001058660388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416376981) (lf 109960223064118) (lf 1044916484390305812) (lf 12416376981)) (node (lf 35738356211759) (lf 1008900881645305900) (lf 972891874627551302) (lf 35738356211759)) (node (lf 14832853149) (lf 9150566957436944203852) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1130511271360757822) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 747682205236772890) (lf 4228128799)) (node (lf 125907571875973) (lf 1026940568519524404) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 138001460928574) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 909809593067159560) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7010429357724455305228) (lf 10000375941)) (node (lf 126455045701766) (lf 1117019160485757030) (lf 101166882275366) (lf 126455045701766)) (node (lf 130305886871749) (lf 7527136375461634375738) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 1130494776001740822) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 900814492802809900) (lf 972854491232124940) (lf 1187857)) (node (lf 3557187603) (lf 1008900880973856812) (lf 972891880533196880) (lf 3557187603)) (node (lf 14698569923) (lf 1008911876761583680) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 1103489671985922086) (lf 2105589) (lf 2105589))) (node (node (lf 32437539397651) (lf 9329000502) (lf 7969714098252183502870) (lf 32437539397651)) (node (lf 21475369022) (lf 7113982004) (lf 21475369022) (lf 21475369022)) (node (lf 53332287299617) (lf 1008926169741606996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 138002265882694) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732817) (lf 112157300195339) (lf 7969930273233320935450) (lf 35736342732817)) (node (lf 44535120453701) (lf 918836583665713206) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274597) (lf 137999849668616) (lf 7047274597) (lf 7047274597)) (node (lf 3162443) (lf 96768029392904) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 3383707) (lf 8559964867118130970636) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 837755296490635292) (lf 855775193363628070) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 981886979388653626) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1130493676758532122) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 9060139060) (lf 828750302298767380) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 111063023042630) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 1035937872303784008) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018049) (lf 1130531061228175402) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043492070650799079562) (lf 1008908580172857402) (lf 936845489583292438) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 1116998268757737524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 1035947767908483158) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 666609712007053320) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454621) (lf 126450682986507) (lf 96767761236000) (lf 123708011454621)) (node (lf 57730333810761) (lf 1035933474257109046) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899593) (lf 134704670638088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 855777391849848840) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 104458302767112) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 136347495612427) (lf 7674593222366639472676) (lf 15235113123)) (node (lf 58829979623499) (lf 119852807913526) (lf 58829979623499) (lf 58829979623499)) (node (lf 909419) (lf 1130511268005314572) (lf 909419) (lf 909419))) (node (node (lf 112710479126669) (lf 918820090991050763) (lf 7674584201973245181964) (lf 112710479126669)) (node (lf 130304007577765) (lf 9150449837458353291292) (lf 909828291207708714) (lf 130304007577765)) (node (lf 6510223437) (lf 900825485704495168) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 1103489671583268896) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 125351036878859) (lf 101165002440724) (lf 10182981046450943836164)) (node (lf 9224218816401005428890) (lf 981879282807259180) (lf 936856480001867844) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 1117002666804592712) (lf 6107586635) (lf 6107586635)) (node (lf 3211529) (lf 138001461477438) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 1035933476740448320) (lf 8560226081394077073430) (lf 121506840682637)) (node (lf 46734143692867) (lf 123151745450036) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474179749) (lf 8486529217773582450784) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 81368558239752) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 972891874627551240) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 123154631311456) (lf 855774093852000292) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1117012562409111606) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317522337872) (lf 138001058529300) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 647215) (lf 85771235967004) (lf 96766419058700) (lf 647215)) (node (lf 7449600047) (lf 8486511165991677591580) (lf 104465416372286) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1008911876090413120) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 137999715713060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416458901) (lf 9060384822) (lf 5903651740395191353366) (lf 12416458901)) (node (lf 34638576148527) (lf 9150620983040286703660) (lf 1071984262045827142) (lf 34638576148527)) (node (lf 6510305367) (lf 9150593979034708475980) (lf 6510305367) (lf 6510305367)) (node (lf 3178773) (lf 1130517868430622782) (lf 3178773) (lf 3178773))) (node (node (lf 253979) (lf 109960491778120) (lf 7674611231267590848538) (lf 253979)) (node (lf 8412634141899923931268) (lf 1026943867054456884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777123) (lf 134699569741832) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 720660604922314760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 7674512144379207122956) (lf 13221666949)) (node (lf 7046733833) (lf 774704901304713244) (lf 936845490657034278) (lf 7046733833)) (node (lf 130306155323589) (lf 8265006138411358617658) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 138001058545686) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 94563771711499) (lf 8560226075896518934540) (lf 2214731785)) (node (lf 12550824099) (lf 900814488306368556) (lf 1071975470382039128) (lf 12550824099)) (node (lf 48933972254741) (lf 1035933474525855808) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 1130514568285077542) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 864793387331960843) (lf 7674584207470803320854) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 1008908577555300404) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 1026943867054456916) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490077) (lf 138004279394374) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516225564) (lf 1117004867103031372) (lf 8560027928508030550048) (lf 10625756967207516225564)) (node (lf 48933703852103) (lf 1008908577555300406) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274569) (lf 12348989448) (lf 7047274569) (lf 7047274569)) (node (lf 3375437) (lf 765703198936973320) (lf 3375437) (lf 3375437)))) (node (node (node (lf 614411) (lf 3539327) (lf 828747003226963980) (lf 614411)) (node (lf 837764100167843978) (lf 981870486713974812) (lf 8560145025396877279270) (lf 837764100167843978)) (node (lf 5302214727) (lf 1116994970223034426) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 138000521707546) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 102258474123275) (lf 8560009907512451268628) (lf 10403094675)) (node (lf 1531963) (lf 8265006130714777223212) (lf 130854232637510) (lf 1531963)) (node (lf 66526963769431) (lf 1008916274136924232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 138001461411902) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 102261695397899) (lf 882806692101259286) (lf 1286173)) (node (lf 9445602263833815416992) (lf 981894675969933364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 1035951066443415638) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 747674506507681800) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 136347495596043) (lf 1044936279357980704) (lf 1335331)) (node (lf 99135754527527676485877828) (lf 109956800512054) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 138004682096648) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359067) (lf 104465416306696) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1071961172301299720) (lf 1335429)) (node (lf 29140078338083) (lf 1008926172627337306) (lf 882802294994272292) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 7114227766) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 909359) (lf 1130517865075179532) (lf 909359) (lf 909359))) (node (node (lf 112711552966797) (lf 85771235786780) (lf 7010510422517748121612) (lf 112711552966797)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 8781505956480817807402) (lf 130303739076749)) (node (lf 5436416017) (lf 8043699256020504772672) (lf 5436416017) (lf 5436416017)) (node (lf 13872496543863466164312) (lf 1130514567882424352) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85771907383428) (lf 136347495333895) (lf 8560145015501272629268) (lf 85771907383428)) (node (lf 12685107357) (lf 94565114232876) (lf 8560199085085080240196) (lf 12685107357)) (node (lf 120410684874907) (lf 1117004865827668044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 16845832262) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 918844284206678088) (lf 720660607472500762) (lf 8117288054694580748428)) (node (lf 55531042086981) (lf 136347495596084) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 9150621011627589025888) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506491) (lf 1044916484389896200) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 5534689831825006821388) (lf 2483101701)) (node (lf 3691307043) (lf 1117015862219309152) (lf 1044925280483328036) (lf 3691307043)) (node (lf 1495239061920104460) (lf 1117015860944044086) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317522337872) (lf 137998641971220) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 909828289194442764) (lf 1302673)) (node (lf 11879678096) (lf 9150611967044938924060) (lf 936856486444400708) (lf 11879678096)) (node (lf 5839167571) (lf 1116998268757917760) (lf 5839167571) (lf 5839167571)) (node (lf 9445854496202495295672) (lf 1103512761596231716) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101165808402580) (lf 119852807667723) (lf 828747003898052630) (lf 101165808402580)) (node (lf 96111964126363120197550110) (lf 109955995058228) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794655) (lf 9150621000632472748108) (lf 794655) (lf 794655)) (node (lf 3162391) (lf 1130534361105285182) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 112159514853452) (lf 101165405093914) (lf 10805829787)) (node (lf 47833655337027) (lf 1035953265466703924) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365787996386) (lf 134700240912392) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342661) (lf 747685501624123400) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3375485) (lf 5682272791614206427148) (lf 188423)) (node (lf 1400875) (lf 8412490002516081475612) (lf 855785095410728998) (lf 1400875)) (node (lf 121509793800333) (lf 900822185693216826) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 134700241305622) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 675621312663830548) (lf 11879456909)) (node (lf 1387172460461703204) (lf 981879282806997036) (lf 972881985465417790) (lf 1387172460461703204)) (node (lf 12544308434414017740820) (lf 8265060189303468556360) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941693) (lf 1130534359494672422) (lf 1941693) (lf 1941693))) (node (node (lf 102815008792731) (lf 918836587893719098) (lf 747680006213517334) (lf 102815008792731)) (node (lf 106115557171377) (lf 918839882200645684) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013430876934635680) (lf 1035953265466703956) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 1130522267685158992) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 119852807913483) (lf 7231871362397781671968) (lf 106113677910173)) (node (lf 48933166964745) (lf 1116994970222805046) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032805) (lf 134703328296968) (lf 8121032805) (lf 8121032805)) (node (lf 3244369) (lf 882796790993436680) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1663115) (lf 9060384779) (lf 7453178237092054122508) (lf 1663115)) (node (lf 1351104630041640972) (lf 85769020948508) (lf 8560172046994641551398) (lf 1351104630041640972)) (node (lf 7449731143) (lf 9150566947541339553850) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 1130511268944838682) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 109960223064116) (lf 792724803814735892) (lf 12013723795)) (node (lf 1414164371814629402) (lf 900814489246040108) (lf 1071971072872398928) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 1117002666804428872) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 16845766726) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1116994971498381370) (lf 855766397270605846) (lf 18143888187405)) (node (lf 5033746499) (lf 109958276907060) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1117018059967332438) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 882782497342062600) (lf 3457325) (lf 3457325))) (node (node (lf 6644080675) (lf 119856096297046) (lf 8560145022098342395936) (lf 6644080675)) (node (lf 128107132035269) (lf 1026930672914726966) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 1130488178260787212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 114361021104136) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 12348604424) (lf 548869)) (node (lf 11476967587) (lf 126452897726550) (lf 936836688792567840) (lf 11476967587)) (node (lf 127557309112516) (lf 981896874993221686) (lf 127557309112516) (lf 127557309112516)) (node (lf 1630361895557480490) (lf 1130494775330652172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217805837) (lf 85770967089180) (lf 720652910891106316) (lf 42334217805837)) (node (lf 97318390292645) (lf 9150422815860589019164) (lf 8781559997477323096102) (lf 97318390292645)) (node (lf 130855844045002) (lf 9150611983537613340730) (lf 130855844045002) (lf 130855844045002)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 9060401204) (lf 8560036929110215540756) (lf 1220629)) (node (lf 103916399583387) (lf 9150503889449974857772) (lf 7969876249829001691198) (lf 103916399583387)) (node (lf 12691900407449987481672) (lf 8486511190180933402696) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3416479) (lf 138003206242392) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397517) (lf 105562176667712) (lf 8560172038198548529174) (lf 88521223397517)) (node (lf 13624713411) (lf 1008918473160097844) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 1008926170412744794) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473717) (lf 720657306387382280) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3391851) (lf 111055641034760) (lf 1597575)) (node (lf 55528894341157) (lf 1117012562409111563) (lf 882806693040783396) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 126450683002934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 1130488178797658132) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980775231620) (lf 981870490002604060) (lf 8560036924712169029644) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 1035913683047989276) (lf 104465954111550) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 981890277923520576) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956299993) (lf 134701986906148) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 84023517546408279781031942) (lf 102263909990454) (lf 909808493555925012) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 9150566939844758159404) (lf 8781695121958818873412) (lf 1564735)) (node (lf 1126020317460381850) (lf 1117004865827684428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326221) (lf 134705745166440) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 6272640667264605274138) (lf 1302559)) (node (lf 125907840311491) (lf 7114244148) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1117019159479009382) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 101165136265224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 6272559594774731063308) (lf 2483200005)) (node (lf 11208507526) (lf 1117018061242564708) (lf 7010528451209908797478) (lf 11208507526)) (node (lf 130306155323595) (lf 1117019159478976566) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 1130488178931875862) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 837764098019508268) (lf 8560172032700990390284) (lf 1695879)) (node (lf 3691421747) (lf 864785690750517292) (lf 118759067680838) (lf 3691421747)) (node (lf 5839151171) (lf 9150566950839874437184) (lf 5839151171) (lf 5839151171)) (node (lf 2056429) (lf 134702523793446) (lf 2056429) (lf 2056429))) (node (node (lf 118759605141652) (lf 125353386082358) (lf 7231844335302459260950) (lf 118759605141652)) (node (lf 12886466718) (lf 123151745204276) (lf 12886466718) (lf 12886466718)) (node (lf 6510288977) (lf 126450683002964) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 1103509465208782916) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 1008918473160097803) (lf 936833390257684506) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 136347495776308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 137999715434504) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342663) (lf 936836688792256520) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 3506557) (lf 675616914617319436) (lf 4899020805)) (node (lf 58827831861283) (lf 85767678754844) (lf 972878685722574886) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 8265060181606887161914) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1130531059885998102) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 94567328989228) (lf 7674539170375017906196) (lf 1204243)) (node (lf 34638307581975) (lf 7084387488397454164012) (lf 936856486981271620) (lf 34638307581975)) (node (lf 5839052823) (lf 981894675970031688) (lf 5839052823) (lf 5839052823)) (node (lf 909375) (lf 138000118366250) (lf 909375) (lf 909375))) (node (node (lf 120409073901723) (lf 102263910219834) (lf 101166882144278) (lf 120409073901723)) (node (lf 141300197695649) (lf 1026926274868150324) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 136347495776340) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 1071984262515638376) (lf 3260711) (lf 3260711))) (node (node (lf 15100813469) (lf 125353386082388) (lf 101166882226208) (lf 15100813469)) (node (lf 57730333745221) (lf 981890277923356726) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835916005) (lf 134703730999304) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473749) (lf 1071947978161569800) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 127555697704968) (lf 286739)) (node (lf 12013854883) (lf 7114244107) (lf 8560226086891635212320) (lf 12013854883)) (node (lf 1663051) (lf 112157300195382) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 134702523580428) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81000834017453136398098442) (lf 900805696441352220) (lf 792723703766220812) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 8781695105466144456742) (lf 130303739125925)) (node (lf 5436465225) (lf 900825484228100160) (lf 5436465225) (lf 5436465225)) (node (lf 974935) (lf 138000521756704) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 119856096297012) (lf 936845489449074708) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 1026915279752036396) (lf 7969930293024530235454) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 9150611991234194735176) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 130853695823982) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 1008911878707740736) (lf 1071939182068809750) (lf 103914386186381)) (node (lf 15235375299) (lf 1117004865827602484) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 1035947768177016922) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 101165002031112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3539307) (lf 130849266253832) (lf 1335443)) (node (lf 125355869642914) (lf 1035951068926492768) (lf 972878685588357156) (lf 125355869642914)) (node (lf 981897982089117834) (lf 1026940568519524406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 134701986775060) (lf 16040902862) (lf 16040902862))) (node (node (lf 385035) (lf 1026906483658555403) (lf 765688907164893196) (lf 385035)) (node (lf 7449468971) (lf 981870487788011548) (lf 118759605272664) (lf 7449468971)) (node (lf 1008921229322191048) (lf 105560230494272) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185305) (lf 1130507971080994852) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860629) (lf 109960491499574) (lf 8560199058696801173524) (lf 14563860629)) (node (lf 4362592311) (lf 9150593961442522431532) (lf 1044949469739221062) (lf 4362592311)) (node (lf 15101305037) (lf 8412724216084984234060) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 134702925660222) (lf 3260687) (lf 3260687))) (node (node (lf 270367) (lf 1026930672914726923) (lf 7453232287984164061210) (lf 270367)) (node (lf 125907840311429) (lf 1035947767908483124) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 16845283398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 936831191234035720) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 7231790286609372577804) (lf 11074117765)) (node (lf 2617548809) (lf 1117019160754192486) (lf 882802295128490022) (lf 2617548809)) (node (lf 112713566560397) (lf 864793388674187322) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 1130496975025029142) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 918828891312324652) (lf 1044912086343794700) (lf 1140957193)) (node (lf 3959873587) (lf 1116987273641361452) (lf 1044949474571255888) (lf 3959873587)) (node (lf 14698569875) (lf 8486529200181396406336) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 1130511269750145062) (lf 2105581) (lf 2105581))) (node (node (lf 50029725442067) (lf 136348502523958) (lf 8560009908611962896406) (lf 50029725442067)) (node (lf 175926223028256) (lf 136347495350324) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 1035947767908483156) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277083) (lf 134704133701702) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 112159515033676) (lf 792723705108398112) (lf 53330676293661)) (node (lf 48933166964805) (lf 102260219002934) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 138000118136840) (lf 8121032807) (lf 8121032807)) (node (lf 3195211) (lf 101166075904008) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3408255) (lf 6051225687487578062860) (lf 106507)) (node (lf 102815948431523) (lf 864776894657511452) (lf 7453340380972290916390) (lf 102815948431523)) (node (lf 5436465223) (lf 1008908577555529786) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1130494776270176282) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 3624304651) (lf 7010483405318030360596) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 864785692092792876) (lf 114361557975110) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 109958277005384) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248821441) (lf 1130534359763107882) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618172539944263818) (lf 1008908580441292858) (lf 972874286602321942) (lf 8043618172539944263818)) (node (lf 9445602264933595545760) (lf 918844280247222324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181459523) (lf 119853881704534) (lf 7181459523) (lf 7181459523)) (node (lf 3522857) (lf 675616911396012040) (lf 3522857) (lf 3522857))) (node (node (lf 15101075617) (lf 7114227723) (lf 1044931881311469600) (lf 15101075617)) (node (lf 48933703852041) (lf 105560230330422) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020816129425608) (lf 138003205521416) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178841) (lf 93463186325512) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 909831583300042760) (lf 1106053)) (node (lf 8338730055520019054755) (lf 136348770959446) (lf 828755800930730020) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 123151745450038) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960495) (lf 134699570216972) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293049477) (lf 918820095219302428) (lf 6272640659568023879692) (lf 95118293049477)) (node (lf 103915728511117) (lf 8412616103305648078876) (lf 936849888971980842) (lf 103915728511117)) (node (lf 5436448785) (lf 9150485886046581620800) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 1130511269347491872) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645083369476) (lf 126452897726516) (lf 936849887495585812) (lf 10182981059645083369476)) (node (lf 9224227823600260169882) (lf 1008900880974135340) (lf 972885277557702724) (lf 9224227823600260169882)) (node (lf 6107521051) (lf 1008918473160163404) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 107764488511556) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 105560230330379) (lf 8781623039076013375510) (lf 103914386137229)) (node (lf 46734412161093) (lf 125351037141044) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 1026943867457142880) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 909808493555515400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1044949469739221000) (lf 1089541)) (node (lf 125355869642884) (lf 1117015860944044039) (lf 7674701308757696561188) (lf 125355869642884)) (node (lf 42336231399437) (lf 1026943867054456886) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963176) (lf 1130507970007253012) (lf 24696963176) (lf 24696963176))) (node (node (lf 81605370723245044590002182) (lf 1116978477548142599) (lf 972874285931233292) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1008892085552283676) (lf 972881984928546878) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 1026926274868330560) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812360888) (lf 1130514568150859812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563942549) (lf 9328820278) (lf 6051225692985136201750) (lf 14563942549)) (node (lf 34638576148511) (lf 1116987273641803820) (lf 8560262142076933308496) (lf 34638576148511)) (node (lf 794715) (lf 8486529206778466173004) (lf 794715) (lf 794715)) (node (lf 3195157) (lf 1130522266477199422) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 96767358582810) (lf 4228112407)) (node (lf 1026930679425286276) (lf 1035951066443415604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726957799) (lf 137998104625160) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 101165404733448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 7969660049559096819724) (lf 13221798021)) (node (lf 162734700544036) (lf 774704901438930972) (lf 972874287676063782) (lf 162734700544036)) (node (lf 114912724033677) (lf 8412580091001303466042) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 1130507970141470742) (lf 2056437) (lf 2056437))) (node (node (lf 5435957257) (lf 94567328825388) (lf 8560262104693537964044) (lf 5435957257)) (node (lf 12550824083) (lf 918828887084285996) (lf 1071984266475061352) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 9150620994035402981440) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007261) (lf 1130517866820010022) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 864793392365174842) (lf 792724803948953622) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 1035930175722176564) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 1035951066443415636) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 138004682096710) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516225552) (lf 9060401236) (lf 6272640670563140157472) (lf 10625756967207516225552)) (node (lf 57729796874311) (lf 1026922976333217846) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 16443179016) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 96768163627016) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 85770966892555) (lf 7010456379322219577356) (lf 1155211)) (node (lf 102266058326154) (lf 1008892084880850972) (lf 8781505954281794551846) (lf 102266058326154)) (node (lf 647243) (lf 8265123232001670463546) (lf 647243) (lf 647243)) (node (lf 991349) (lf 134702523695130) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 102263909990452) (lf 792723704303091732) (lf 12013707411)) (node (lf 34638576050203) (lf 8412580083304722071596) (lf 1044946176573243466) (lf 34638576050203)) (node (lf 66526426882121) (lf 1026930672914841672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 134703329181764) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 102263910383674) (lf 101165136658454) (lf 18143888236565)) (node (lf 1597507) (lf 1008916274136809524) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 123152416637014) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 765688905285599240) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 136348770959444) (lf 855771894828744736) (lf 2617548835)) (node (lf 99135754527527676485877768) (lf 109956934729782) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355080093896) (lf 1103463281961631756) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 107763951239176) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 107756837699592) (lf 1597573)) (node (lf 3557138469) (lf 1026940568519524363) (lf 96768029671460) (lf 3557138469)) (node (lf 99740291233317385788735498) (lf 136347495596086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 1044912087216488460) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 85770967367708) (lf 7231871351402665394188) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 85769021194268) (lf 8560172049193664806954) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 8265060184905422045248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 1130517866417356832) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 136348502523956) (lf 882786895523250196) (lf 1237015)) (node (lf 12953559213) (lf 1116987273641639980) (lf 7969930296323065118788) (lf 12953559213)) (node (lf 1126020867820241098) (lf 981896874993303628) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195149) (lf 138002266783818) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 109960223162440) (lf 7674566195271317061658) (lf 8117414157133615939732)) (node (lf 97926681079912863791333380) (lf 119852807929908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1117015860944126048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 1071938082556772360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 5682263784414951669772) (lf 4630585349)) (node (lf 3691372583) (lf 1035953267681312868) (lf 7969930278730879074340) (lf 3691372583)) (node (lf 1495237412451287052) (lf 1035953265466703926) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 24696914000) (lf 1130514567077117972) (lf 24696914000) (lf 24696914000))) (node (node (lf 1695889) (lf 94561490010123) (lf 936849886958714892) (lf 1695889)) (node (lf 105564995944592) (lf 1035913683316555804) (lf 972885283463430212) (lf 105564995944592)) (node (lf 6107603027) (lf 8265123235300205346880) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130534359360454692) (lf 2056411) (lf 2056411))) (node (node (lf 118757994446996) (lf 119856096297014) (lf 7010456384819777716246) (lf 118757994446996)) (node (lf 106115691405471) (lf 112155286749236) (lf 106115691405471) (lf 106115691405471)) (node (lf 745559) (lf 1117004865827848268) (lf 745559) (lf 745559)) (node (lf 3211543) (lf 134703328313412) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 112155958018059) (lf 936849887898239002) (lf 10805829783)) (node (lf 47834058006599) (lf 125351439925300) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 137998775795720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 96767760924680) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3391869) (lf 6272568601973985820684) (lf 319495)) (node (lf 32438747504683) (lf 774704904928591900) (lf 882806693175001126) (lf 32438747504683)) (node (lf 130305886822541) (lf 8043681238323460374586) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 137998776188950) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 1008900883859898412) (lf 7674521155976508391444) (lf 14026940557)) (node (lf 1387172460461703188) (lf 1008900880973873196) (lf 1044939579503476798) (lf 1387172460461703188)) (node (lf 12544308436063486509076) (lf 8486421118188385828936) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1810621) (lf 138000521838634) (lf 1810621) (lf 1810621))) (node (node (lf 120407194837147) (lf 102263641767994) (lf 7674593214670058078230) (lf 120407194837147)) (node (lf 106115557171361) (lf 105558753935412) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214430691488) (lf 125351439925332) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277089) (lf 1103509466014089296) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 123151745449991) (lf 747685503771656224) (lf 123705863954589)) (node (lf 57729259986953) (lf 900825483422728246) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 138001863180296) (lf 8121032777) (lf 8121032777)) (node (lf 3342673) (lf 91264163037192) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155085) (lf 9060401163) (lf 7674539165976971395084) (lf 1155085)) (node (lf 164929764409380) (lf 1116978477548355612) (lf 909818389160575014) (lf 164929764409380)) (node (lf 909391) (lf 8412724206189379584058) (lf 909391) (lf 909391)) (node (lf 2040053) (lf 134700509741082) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 109960491499572) (lf 828753600833699860) (lf 14161207443)) (node (lf 1414164371814563866) (lf 8486403088396713525292) (lf 1044953873154637912) (lf 1414164371814563866)) (node (lf 66526963769417) (lf 8265123239698251857992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 134703731834954) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 900825487650652224) (lf 7969849206241004863510) (lf 1279039888305635340)) (node (lf 5570617411) (lf 1117002666804314164) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 126450951569494) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 76970511663112) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 123154362794070) (lf 882793492593016864) (lf 2886000675)) (node (lf 128107668906181) (lf 1035937872303685686) (lf 128107668906181) (lf 128107668906181)) (node (lf 58830516477995) (lf 1130491476795719692) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539291) (lf 118759067680776) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p38281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fde14981a48f3321843fb47958d220b3ca32946f0cfa0bf43ca879910da21443c0879105ba0bac111824128d6195c33386c728e651c435f8d8f0a7e35faa39c6bf1b1614fc6bd54718bce166aa37c6bf28db2ec429f8ba6a8cb1a4433b870728ca1a7c42688610f2e513aa32c6570cce1b1c2e485dd0b362efa383c677059e1c1aa31d465059e518aa35c6bf28d3364c29f8d80a8cf14fc6145465969a0b24a31c2fd0f2a21b43d4834c909f214442754618e6202daa2fce7b046e395a3f1c8610fc5517633e82c905bd516e2178f32a8b30b2416e545780f21b041395455837a4f9211bc1c3046d514603c86bf0d825142a29c0790d7e1b0401c803b1c2638dca28c0f5031605c2a27c2cf06720bf2a26c4830c591cde39b885b0e29512e73985fd1d054da69b48dc0a893120c065544788f63b4aa22c1c50691510e07a93cea77702f406093ba9c4f510c7138df902ee37f2713c17d02f2389aa21ce291cd605ec6ff543b8cfa50eaa20c349287f0324316543d8c2a3caaa1dc2c92749189e02f872f0ece02dc31382448ee321643b8543981920d22a1bc6bf085650ac2188039011550d64248764a867048472754318eba1c5e4248716a85f017405b93fb024d4e9616e93a505f950b64368794a8571afc03e842b1c3211247a854299daa16b47a6542790b61c7aa12ce6f0b5a3a029afc6530d864d7c4205423a69620429e3c653278e2042a10c04f013d507e42d8772a83b07b41ba541b835205e405b808b28331ca442c871c99131b0430a8c888ed312043b4541788f211f47a647058f8e02dc3828732a82b1cb405b5413816e0f14396941190921f0aa07c05f00c23b4a3b4c0770d7e1da2a06c37d2817139c1e454098b5a0f12a03c02f04ed50169f28e8ea80711f477e54018bfa0df428b841e846f01e411b4a5b8e82048220ec41d14b650029f0c6c103820d229e9c07d278b12040654a5ba7c24f1403286cb0d921b0435f93d30692091c06080c9038a00cc10281a1085e3a3c73a8e0d1d523b7c78081790a2e09ec52d441d80ca4ed420e54018d961b1436093d103820dd41a153ffa7f602da9fcd3f9016d4ff64248740a7f71d04424872ca7f31cbc9c18120a7ef01c40398e728e7b216439e53bfa77e1c4a20ec41d27eb0194123441d8d961b1c03b93f305423cac35f801d00664f4405e80c9034e028c04f842f086205d476f802f279e01cc9fa8e751e0203b423f85170bfa10743e981568e9f20c43a753f58d820d240e38e52a7e71b041068276a7e3168c1e453ef869607429f6c6fd0eb14fae360835506854fa61a58342a7cf06c409053e5830e4f523b1c8590ec54f8e42d874aa7c31b2c36386c1054a0aa49efc07b040e09da9eec431089e11247ab8f4b1ec20de41e686f48dfb21643df46f588de01840da80b70e521cb437a86fd0fb61f0c24f853507854f6e42d872aa7b30704360835b06891f4e3a788310fa54f5e3ac81d28df303b402e86f8a7ab1b0435f816f80f205ba9ded3bd02f201dc71153d38d8207041ab83448df31ca4395872d0dea1be437e87590e961d040e981570a6a048a9e8c6c106914f3e0e28792a79b1d0c4188766a7971cf442c8712a793216c39b53c790da21029e2c6c100f609ca3b4c44908551c0e3818768a78321bc413c861104d08de36086bf278108be117801d046d4f0e03c93c181f605ca9dfc8590e514ef60ba817702f2391471193bb809a027a9dcc47b1ead4ede36080c506913cae36083431e560d5478853b5840a091a41cc6370e171c2c41c534d8d0a1ba49a6869ca767007c019822ca7631a34435c6e90e2321ac388885d90ba1b0a3c9c6c10d7e1e3e03c81728e1f1c3c3c9470785fa1e543cb87110e0e1e04425878f05ba1a7c12882eaa74b4e943ca53af841e084433941e9864214cc0f4470d8e1a21523c1c8610f051c2642787090f5a0d329d6c7b1069d4eae3d4878d90da1e329d4c1cf069d1e163c2834f0e121eb29d3c86b274b21b43c053a385be4dee361937b0f091a8633b86a0908b211432953a18ea21f9642887e48fc31f843fac86d0fe91fb643687eca73f1b04188831305aa09c29cec8510f094e6e299809503d606829ccc21504e107a60f48095034112e619086e0895f12bc05f84b8a72f1a4419782eaa72b19ec27784bd09ad4e4e00d803107654e46104820727154e3e9c5938d80f6081c1385387a70e40d41eb902a8d7b1bac35e5387a70e40dc1ed9028862b1b0418d8314a7171b0418a5389863e1b829c3c3ed07aa40b2000c007000a000423783d509ca0f0c09193858f8a4e0e4188742a703030c0638034a6ff19e42c4937d8d8620549bdc85110c5082e104820b0ce54de637686bca6ef1a5c35d5375806204729b9c52f08d14dc605d80c503e54dbe28486bca6db19fc35e536b81c215661b182c08aa715642a986e0a6d3145c6f4536780fa0e1c2218481084d4d96361834d10be21843d553638a660c8c37053618a661b829afc86d10b94d7620a8604a6b719dc34f858326b32134409c86110254d5e13f93558d861df441d8864a6a719a432d860d26a314bc370534f882a1462256c4a5095a032a9a6c84b269721b44355349820605b29a3c66d0cc6091c2e153458cee1a2c35053438cee1a8432582dca6830834126533f8482095a34ec6770d394cf624984991a69) (ReplayFast.packedGroup 6 0x6f40d3805b0e521cb442c88490eb21d04090812501d21efc714c53903a51efe6ff94511c511c7e0a48707037a032406a80d71d3e37fc3b48ea51d3909860ba94a102921c1c0de81a700b601fc067871f04f2098413d80b70e5221643ac94b9040a5224116471f819e0cb431081c5034e016c04487210e3e212442d87410e56049405b84e7055a3cc2196c413037a07140d380c90182016c35f86c10f7e51547658e8b288e3bb475a8ec128ae09dc13c802f006605c421781751daa01d4196885b0e3e022470394ad1d890cb6395875b016e0cb40e84eb58826511c0e28ecb28aa052438381a70192016c03982ad016e1cb442487c31d6a3b542fe8f3b8c5a3b72776c0390076381ca288e2a9d6b104ca2386210192030402d86bf085e3b4c1bb838709ce0f0c1e98ece8f7f03243df8e8988fe18b49dc47bfa94218840e28eb50f7e1f0c3e28859109220c438e872d0e863a247768ee3297a0abc79e82551bf63cea776ce891d6a1f0c424872d294206f40d3805b1eaa3a3406a8255276a3bb403a8dfb016e4fc615a8eee9eab3ad43e188490e5a052438381bd034e032402d8073055a02dc06a93b51d4b17f4a414e899d6a1f0c424872d037a07140d3805b1eaa3a947578e8900e60ab406a80b69d4b52847aa8ea49d6b3ad49da424d8192031406086bf1e6610bc798803306ee139c9f8824ca76b52840de81c5034e032406280c100b61afc3608247005e00cc0b8842f02ea3a747998ee901aa01cc15680b70e5221643ac832f03a13ad6a50862102921c1c062805b1d6a17f412585a3281a3b9a7aac0c527693ad631080c500b6091c12582050b4650347ab8dfb1d6a09547aa54c387a60f12733c5a3049137ee06485b90c61188611b84131c9a528472781490e0e032406280c10d7e4ed4123824b1c9600cc12a842f1cce39842dc85fd1cd1104e0de81c5046e069c064805b082618847248e5701aa0ac4a608dfb298602dc39688490eca093c725949b1c9e07fc12285a30c6251ba6fdc2371ca618860de8dfb0c42532e06a8e8e8c4337ec20981c502921c1c0de81a70192016c1278ef51d1e3aa431088310e861d7ca0594c70fed532623f93b8a98f1afc360832b17a5502e3af8743034e030402d86bf0d82048409280e70a6a05c40ba81d29bf702f416081bd049e51ac064834b1bf6502ca63862d0dce3afaa63d49b019218b4a5fc6e71ddd5216746949b1d1151ae05e80d5019e3a24a358dfea817104c0a48707037a069c064805b0c4220c43a1875f290a1fde0d380c100b61afc36087f69bf7104c0a48707037a07140d380c90182016c35f86c11d263abc06a949b1dc6188441887430ebe1fde09081d101ce52fa209c1490e0e06f40e281a70192030402d86bf08260b9c749824f047e090406a8ef51d5e526c77180730c5a3cf423f85fd016e3ccc396842f10923cc41bb87c32815104e0e2823727de08dc3fb8dfb007253040e28e57056206f472480d5034e016ca6180b70e56216c37b872910b21d6438e81490e0e02f406086bf0d8208f4209817102ea0744044834b298b09e415c4413846e06f472480c901821afc01880e701ea10bc00a8e251cc2104c0be808a8fef08dca6081c51cae0ac40de8e4901aa069c02d94c3016e1ca442c875928a2093c72587f72841530e039806f1c9e52b46fd54c188f6397aa5fc17502e152f60e281a700b652f471b80e90246139c79854bd838a06f474980d5034e0324060805b0d7e1b04a2880f51c2605c40378175016e11dc238847b286e3cca9f7cef505ce394a3fbc175037a08dc0d38e4b1c924fbc3fb54b9834e02f436586c7054e3a249f782b88c430aac0ff80730e5e1d9c05b82450b461884a5c42c3819a03540678e6b1bfa0d8c14982c2a97703b40d8807305ee0b9c0aa949527bf4ff43a653db802a02dc9ed86f68eef201c3bb4ea98d823aa49ef8ede8e6307fc398833d05ee1b9c3168e868e631e843d28849100e1d943988245016e168c23f94b98c5e4ee2a5bd4b71d0d526e103949aa96f0bdc77754b5885e3c023ddc8490f7552ce10382a4a9631e9c3e354af86aa0b02a56c0770d820a241395419a83202daa55c04f051a52a6103822ca94f1cac05b545581aa033c74594551c0d529607580e91cde08dc72654a39dbe0bdc77a54a180f64fcaa38d47106a1527e06e82b8a93b05d40bc94211c21526e360807b050e09d2a4cc05b019e022403594978e2e1c82a4ac0ed0241524e17b8268a92301949da548f8c5a3c42a46c07304d11e5633b8794a9171e4c07a81a4a91301e436586c90d7e1b0400d8053009e05c40b981bd0349521e195834ca90b1b9ca41c62d1d451e5e4308796a903016c06a81ab03a20484a3fd3fd0eb951f605e82c0a8f70374a35547981c20b02a3bc7a70e4d51d63bb88070e49508603b80dd05265082a39c1ef0ac951c642787aca8df1b9c734546b85260af2a33c69f28c71b0c426886110bd4efe3c3876d90761db2639c0b7277e01aa383c70718e60ce4a3154658c5a39a2386c70d0fd11c1e3838c738d7e1b046398c7a8fef1b2c36480bd037a1fdc15c4c738a7e31ca383c70728c54e9633e82c9043e4e92a31c6bf28ce30ca3cac6850d3d1c1ea3186c1059e1e5410c8707068636b49d28b6a8e0f1c1c78a93d1038a39e2383c6910d7e0bc4a35870728d9)) (q (ReplayFast.packedGroup 6 0x30435f87a31e1a0f7c19683c506ee0df4a5a432d8192168c2d2832c8f47019c6fd82c38dce3c42126c1a7058602dc39688490f8609323d0c4e7285d09ae03394a11dc609849fb80c90182016c35f803d03f2005413583770bfa516a3b3c0670e63031412346f9a82e3d5c23a8f5a8deb1ca405b44138ed23cca033c0c90c5a019a17cc2f718ed0b0e23d8f3080cf0b0c0e3806702b3056415982b51d95056676e82b11e79019e20982c3037e071c06086c100ce3b747518f3d02b23bbc13b8207049e3afa0acc2611d0e01c40d3805b277202dc395885b0ee61d2c06480bd01821afc17b81ff04d209e49de815502b2004400285171eb610ac2178f5708620e1ca0d8f4b1c460f4c3b486f51ec1019e16181c705f2019c37c824f1d51019e17c826100ce39d217cc47f082609840d380c90182016c35f82f90e0e39bc39893f7289602dc217872d284a3a041bb8387109239f43e194c28e63098438fd49b049e39b217cc2c3037e019c17c8e8b049e52121c1c24f1c050be620980670586071c37c847f034e016c03880b70e52216438e80c10d820be413994ad293609e4127871f1c050be63738ee280cf11fc20981a700b601c405b872d10921f0c395885b0f9e1ca442c871d058606fc0e380c901821afc17c842b085e10c41bb8383070e12243b487310ece019c70c8179286d1d9e0388ecf1c0e00fc0bc808a80cf01c402d85ad078a019c1e9941b1c291cc602d8e8b1d363a5c2d694c28707030406486bf0586071c0df847f034e016c03880b70e56216c3e782f9085e0ddc39688490f860e0c7458e9f1d360f64a0443838586030435f80c9038e11fc0d3805b00e202dc395885b0f9e0be421584310e5221643ed86e71e6a3cc42a583d9093d0be6038847f0d7e1b043738dad1e66145c2fe8c7b083e0be43718382870b1afc36083851d25104e16181bf038e098435f86c101aa033c06b8e6b1d263a8c7478dff1d3e52b43b48e8d070b3a7417b85fd0a2e31ea161c2c301821b0472683851c9e09dc103824f1c950e1616180c928ca0b0c72682ab2982098472380711b56069c02d86bf0d82104c73085170bfa31ec37186e705f2395c9f08e4901aa02dc395885b0f9e107c1c1c383070a4d7a209c41304c2391c03881a70192030402d86bf085e397c1bb83870b5a396c01f83d3078a1f043e1885b10921bdc3968015016e03ac06a8e251c9204d472a441381821b040fa81ff04ee393a161c4130ece38a471882e7056209840d380c900b6093c3d08e6b1cf239d4736836329360b0c49587311ce51e8612782e70562069c064805b00e23844747946b290a07fc17b833d0f421e8c42488310eca189c12287bf1d45384612782e71c220bdc7548ead06c61fdc0a8853714de077c5f44ead9dc2526c7564e118d7e1b047088bd29c63104c7188e931e2a3bd41b18eb49ddb17f47714e3188264f8405e8e91295e3a3a714ce290696104c05e8eb527c238c275ac0bd05823bd2421c8611086194a714ce290ecd3a260ff82f704f209a2718c2c11d1d38a617394c706563846360853f17a1314e1978bd094b70cbca63476781921d9c79d47f78d7e1b045f3833918a51d9e2098e8b27c21be63738eca882738a452d84130df24fac76446f994b638a4762841381aa09840d380c90182016c35f84130df21d9c3ae875f109220c437d87410e5e1fdc11f823d1cea01c407680b7002a11dc1bb94b48fef03540d380c900b6000c0028039024608fc05b84e708e211dca158f008ecf069c06a81d103ae1b1436083430d96072c37c837504c239d40bb85491c6204e478346f9a7d61be41278eac8df3098473c807101aa069c06480c100b6526ca4e8ee103a21be4155875f016e20c4238847708f61c8ca1b8f1e882709842098e751cf20d543fb4413834e035402d807101da5254a40874302ea05e441887f70e5e1d9c127841306aa3844a108eac9c531b041a5834314b7072c08f826103911c7e01c871e8fef098405e87f7058239d23fbc1a701aa016c03894950e8620c4397876728fa093c20947bf8b4618c238fc17901111886777949b1d7d104e0d380c91d5207fc15580b7048a500c2d1832d8c623c42130c1a70192030435f86c1038a06f42098621065a0984a2a8ecb1d163bb475a8ec128ae09dc13c802f006605c421781751daa01d438f94c71d8a502ca5688311c0e1c8c044471f9dda51540e894810ebe52944188e2b0e4651440448e0684c318840de80c929421c7c74482608e3f1b24362807300de01d47468e091dd23b9c3b484e70ac23bac2a58a0084c352841968621037a07140d3805b04c23b8c74680d50f7e02dc396871f1092001452d47bfa942032415a862d1ddd1c7e31081bd29423a3406a832d034e02f4060805b0d7e1b04394872d10b2212438e87590e8204843fb80e7069605c476f817505721efc13c808884c31c7c1968621038a069c02d8261000a514c09082ad27fd098638f832d0c4207140d380c9018a030402d86bf0d8209840b8802f0062039c21781210e8620c439787c5016e0ab41248f330b465034798471f819e1c7a130c1bd04c2532c0e282611d4a05d41968621037a069c02d80b70e521cb442c88490eb21d040928e291d1d3a961568ef484c305d40e281a70192016c130871f0f7e02dc15682af0c5a3cf23dfc32d0c42) (q (ReplayFast.packedGroup 6 0x19c3608dff0706056415983451d8a0d5476443838d7e01f43608277006610b4218820704e609e432f86670b8e53240da807100b602dc39488590e3a3be41c1809d0c2a18646448151157d3c7e7958f3c9e1b3afc3b38ee29e0f09843b48f049d7f37ec0098dff1d7e5284a5f424b80ca092a6ffc07d00ce1b0406680cf01ae37fc13b80250196120478294ad1c393afe009832702b237eca6481b500e2016c05b872910b21c743738ebe9df300e404643838706381a75fc07d00e21afc3608eef04e609dc13c8033040e10b475f843127ba00f40468e229dcb04c478f4eb7817e0b026fdc51700263d6c03386c10dce37ea757c7170ee93836236805b06fa3832747c05b1c1b0f641e2476780ce4f42134c5a30c5109860678e0c82a7016c3e183c507a63be2009c62d0026145c03386c1090a37ea009d44d1b5a054c1568eaf0a2e06d4130807100b61d9c7ac80ed01ae11c405b87290e561cb442c885b10921f6c3a587730f8605543168f5908e2035c06180c7017e3d341ec80131d1e09a20a9c5170d7e053c0a9807d090a009c2174eafa89a018c1308153055a36b431680710a2e3d6406b81b500b611c405b872d10921f0c395885b0ee61d2c39488590fb61c4c03180c3017e3d341ec801304d23a3c0aa8e67800a01aa009c05b03ea004c0ff83c51cce3b52747c1750d921b1c13c8e8f013e029402884609d1f3d642388e1b010e14dc24f4e29804e032a130cdad04c2145c03386c11bf70d2479942618a2e1afc36082f704c200940108027018e09dc6fd4dad890a18b21c2c6c100f609dc01986bf090a10ba130c2f7289a054e28b80670d921afc363814f00fa1214215842f00660e1c23486c1019609dc06e8ede829f1b04774807b27e609dc76a8207049e3ada033c0c904c2053c06780d700ce37f474287690c5a38a2033c0671d5e053c06780d701923a3ca15838503821afc3608dad18f63b9437381529dcb3abc36086bf1b5a03240a780d70c5a0e140df8e691ec231b427185391eca155c63b4dad870a07047478dad00cf0324033862d070a0704a5086249d9f155c25b4e8f870a07040df814f01ae033c03394a10d7e1b04a1f8eaf0c4a3ad417b8c7b18da3b3c2fe8e8f1c113b3e2738e689d6b1afc72b8f3d1e6a384c273876902a635ba757d43f070a07040a780d7019e104c74785171c113a3e3738e7d9c461da47b04e098dce3d6a209cf351c26145c2094dff9c123bac28b87691dd10e160a780d51d1e0e149f58e90870b053c06a80cf1bfe035c74f876900ce5284746943f070a3a8a72ace691e7a03b417b815a9c07001c0354dad85ee3cc2399c6e71e611896a5f8ee283931ccc05b414f829e07240e086248ecf145c730432d9c223b920e4c767065a09840e493eb029e3c723b3c14f038e1896a1f8f31049b1b9c7ab414f84c2019ca5093f7034e016ca1f847b029e3a1c7398e7d055e02da0a9c5fd1e65053e35f824d02a61b040a78c7b1d5e50fc130943d0391053e1268eaf08f650fc130806729424fdc0d3805b03923cac0a780b7055e3b3c0768e4e829f053c1268eb4829f0934757847b287e053c7678e54849b3abc3b3943f00ce528435f81c11dc63cf47018e5709ce3ccc2fe85171add054e1268eaf08f650fc130806729424fdc0d3805b02a636b405b86bf039218947954dad9d5e1d9c196826100ce52849fb81a70e56216c3a5815701da36b472b4153849a3abc23d943f04c2019ca5093f7034e016c0a98eb51d9e02da772cee3055e3cf2767c067294209840d380c90182016c35f81c91e560abc72784e70a2e39b47748743085e20c41bb83870f8a0f0c1e98ee49d6b1ca442c87591d5e0cb413081a70d8207249f58e9127d20742757c76708f650fc130806729424fdc0d3805b038e3b8c79e82af016e1cac42d87cf1c0650047994e0384c2019ca5093f708f6069c02d8767287e3cf477182af016e032406280c10d7e09ae2178e03070e3cb2126c767287e098403394a127ee016c35f8151029a09ac0df81c11cae3b8c79e84e7055e35bc2fe824c84d750fc1358f2b038e019ca5086bf1caa18961578e4f09ce18946b74e5584d6071c196806727d611ec13094a127ee069c02d80b70e5a21243a08e551c6f139c736426b82ea1d9c23d943f065a098403394a127ee069c02d8ee31e7a3a4c157817702f202dc71b8e130e5650849dd885b1d5e09e437b877304d53ab69fb8e9b02b603b4a374e9b8dce52da73ec47b287e019c13080c9018a030435f8e29085e380c1c38e7c9d2f3a340bb8e2c9cf310c424f4e6d80b6048a72dc0f302391d9e03394a1287e52fca1f87671c52098403394a127ee11ec0d3805b1c2202dc395885b0ee60bdc736826904f2396a736c067018a07d41234e5b865a392605e82bc9c63016c05b872d10921f0c1e98379078a168c1254e2980ce52841308e258e0e512c7434e158bfa107a708c2ad27e11d9e06480c10d7e10bc01987669c071cb442487c306ee00cc02d83d31cce0f126fdc42f1dd136b69f58e549b571c5c3ee432d80ce09840d380c900b639d41968ef5038e107472986311bf603b42d18f0d1dfa0f7c23d84e702464e141e3432d81920cb4a01948e865b0cb477e47a3855a0bdc008801302b6105c136432d84c2019ca5093f71dbe0ab40d3805b016e1cb442487c30192) (ReplayFast.packedGroup 6 0x3a5e316824d80ce1b041a4824c9c2b0df470a4e919b0e36be29c8d6e8ab31afc3608c770a7231b2126cdaf1e6215646d7824c9c8b185463d4daf829e019c72281b3036236bc72b4e45829e52842ac832d07b215640a7801300e2019c02d80b70e5a21243e18e451e3e36bc35f8e5709ce35bc30f83c69c8b01c402d80b70e56216c3a5872910b21c4c1ec80131c8936be0328247005e04a22acc14f2942004c038805b0d7e1b0424281b50ab23cc46d78ee71e9a3a3617b82ad18f602dc2ff86e50e56216c3a58ead02b51566038805b1d1a02dc2ac8e91055a3c52748c14f294215647704e8d890a3a222acc485017e053ca50807100b63a4474480b70ab23a4c1568e8c9d2312240a794a1002601c402d86c90d8a072c2b08e89016e152c35f86c118ee361c132833b1dc53a26134872d10921f0c395885b0e96383474793bd1e6516ae03386c1068a0d549ec8e90829f1d9c2d58013029e18b47448f309d171afc03d8eed14453a2678f8ecb0d7e199c32f8e8a829f053c2d58f351d96004c35f86670cbe120c74b8f308b5716ac703d4c908d618b22d5ce890c5a381c0d9807100b63a2431681590b5602da310c0e50f4516ae00986bf0cce197c2e3824d1c961cac42d874b0366004c03886bf0d8236cc31082f702b631e437280f101de16ac9af4e89829e3a240ac8ed89e831b9c7b04ed98dce06cc038805b016e1cac42d874b00261afc3608db31ec218842408e0905ee31ec76bc15b0bfe1b94756c0f101de4d7a744c1b3029e004c038806700b612142418f591dae3d441be82b1016e1cac396885b10921d2c3e18269281a0f1473183dd1eba04cc9ee4e678f82395642d87ce8f4701ec065442b80fa10aa0a7c14f08e23cc43d1862d02b201c40d9805b016e399c1f78e190dce06cc03880130e56216c3a582f91caa04cc7b24e678e56216c3a5872910b21c4c0d9801300e2016c722ce1905ee399c0ad4e198dce18823d1c14f1e62053c009805b0f460932703c6e71db91e8e0d9846b018601c436084851e9a3b4c15880b70e521cac42c885b0e3a1d2c3b987cf1c0e106400387a31dce52b41398e1904f20232703c2b1017e030c0388431086610d47a08e19295a01447738e890145053e00986bf0cce197c0a7862d0b8e381c7658e4b1e3d381e0a7862d02b20f64237807100ce016c35f81b3016e1cb442487c31c8a3ab40708e07191301f46444e078e5a21243e1872b10b61f3c237801300e23b6474793b7285216b420c8e15086a3b04a568e06a76f1cb442487c308de004c76c8e8f0e56216c3e783d900e21afc3608f5b1dba188427084190b520bdc7b284331ed6317c1ff8f4a9db30df47044ead88de18b439688490f861cac42d87cf0e52216438986bf05f23ab403e842f06ee18647474ead87b211bc00980711c063a3ca148613083d0be624486c50d92158400986bf0d823a8c310854b05f1380e02d8e029c8b0f0c1e3837706fa3d54a148f5a829f004c35f86670cbe053c76581b51c8a3a5e78f8e8b8b8e392e2d686151b1d3916237801300e2016c2428f3306fa39141348e0c9c8b1f043e1885b10921f3c3968419016e10d41558e2b9c2652b4771414f87b211bc038805b0366053c0ac80b70e521cac396885910b62124389874b0f863a2c7258e97025601ac003803b1d1e39142d68e2a9d2f031c00980671d2d392e03881b300b602dc395885b0e96004c0a48ead2936139c725824f1c993a2e39688490f861ca442c871307b211bc3e3c05b276d053e0d9846f00e2016c745814f27c202dc15884e709c239340998ed8829f12140d980c307b211bc038805b0d824fa405b82ad0562053c760837d295a09cc1e18e0704f21f1c21a94771df14fa602d872b0e5a216c424874b0f864ef41e14e8b890a06cc2378489002601c402d86c90d7e1b14363856127c202dc15682b1029e3b0474594ad0a96119470384351a514f86242846f0e561cb442d88490e961f0c9de82691d1d4f760638e97825206cc06180710d8200bc07380f304ee056c0ab82f71d2d4ef60d9801300e200441be815b05ee053a9ddc0b727f6048a9dcc0b70e521cb442c88490e261f0c9dbc06b000e0f0a9dac0dd1e593d5635f8f3d80fa10ba79dd3b701953cb603280ca9e3b3874a568eea9e1b3bbca568e229e0f0f9424f4ebfa862075a6fdc1b300e237ea73ec0bf05791886777807b27e63b7412786209cf339e47a6846d289a3d4273cc47508de51347ac4e2985623b126fdc0ed157f0b9ca1744138d2a4d7a1c1c61302a70f6403e805b0d7e3a3c1e383770a6a39e421640139bf6019c714801301aa033c06b84131e0e37fc9ec8e9e80270e0c0098e291e3e0abc6fd94c9036a01c402d80b70e521cb442c88490fb63afc77e87c300fa1afc55f8e7d26ce120421783770c32054a75fc013299201c40da83831c523c7c157805b016e1cb442487c30e5221643ed8dfb00ce37fc73e80670d822afc798834506aa3c726ffc07d0d7e37fa73ec0670d820d2479a4e29802637ec1c181b500e21b9c71480cf01ae39f2714c2ad2992016c05b87290e5a216442487db0f863c4435f8f5700fa53240338abf1ec237fe24080e5191338a42174abf80b60f6403e86bf0a7e14dc1e1849f06ee10c4216438380ce1b0475f838329420d2477143839e1a004c75f8f1f1bf6)))) (q (q (ReplayFast.packedGroup 6 0x11ac009870700b606ec243842d0862054c3128073016e1ca442c871d0fb6127c2a2854b0ab2098c04783830c2616ae75193e51c450e0e35f85391ad9054e70883d901ae004c383805b02a616ac03980b70e521cb442c88490fb61f0c24f83830a6a39a455f8edc8b573bbc2d68ec082a7384406b805b297e01cc0a9433b80261b9c7434153816e1ca4396885910921f6c3e18152849b004c03386cb0d921afc360944d0ed2093473d8f3500f24f540b9802301ea317c009945f1cf6514c02d846b090a3ccc798837d14b5093631685ab289a1da400980670d7e1b04061846b090a06ec399824d1d0a3d6411b817300ea398c07384e718da0cec3a14733802606ec23580c7018651343b4806700b61afc36087331d0201cc156823702e602dc72f80e70e5a21243a081211c0e0b9c769424d802606ec242846b018616aca26876900ce1afc360824d083a3a0c03982ad046e05cc73080e709ce31b43a1c339285d09363d094a1037611ac06380c3289a1da4033805b0d7e1b04126823702e600bc07382490b46383407787c5055a20c472787430f9d09363d094a1002606ec235944d0ed239cc156824c8f43004c0dd848508d6030ca26876900ce1afc3608b231daa107474182b100e61e82591c1bb08d6030c03386bf0d822c8c0b9802f04ee38241568e1385623b02704d44d1b1f1da41264b23802606ec235944d0ed239bc158824c8b5751343b4801300ce1b2c36486bf0d8216ac73d8f3500f24f540b9802301ea317c009945f1cf6514c383805b08d612147998b231e6131e603c93d502e6008c07a8c5f98f2032a2d5d44d0ed216ac31647698026019c06a80cf01ae3a7c70e93e51d0916ae00981bb090a11ac06380c30b560ab4039944d00ce016c35f86c1016e1cb442487410ed2381c6c78e85046e05cc62f8e629c0f004c03386bf0d823a046d9c1731b6300bc1234d8f8026019c02d86bf0d820934741823702e6398462fc0e70f9f139c09147698b5601cc15681bb08d6016c05b872b10b61bdc24280c3289a317c3e787691eb1317e03980130e0e019c02d86bf0d823a047698f4d02e607fc20b80e701ea005401d8e3c8f9f004c0dd848508d6030c03386bf0d8209347418ed50f4308dc0b98e6101ce0b9c3d045aba89a004c03386cb0d921afc36087cf0b5652847758e7308e201e49ea817301ea317c7968c7981ba03840d24c5f802639cc11b8e4f0d7e1b0403c806702e603d4716803b0e0e016c242841d0e662c8e20b8a5b87b2139c03583c30fef1bf438947d18026019c35f86c11cf63b8c196c079065916ae31687cf018612142d58733083a06ec15887688f9f033c06b8f1c8ed301d4235801300b602dc39688490f8609347428269046e503473147338026019c35f86c11d020cb477345ab8026019c35f86c11cde0cb4760441d8026019c35f86c11d063ba4196d40702e5093613480ef80b601d43828e0c8027019c00980ef019a035c126832d04c23c1403b841d09063cea196c24d01de03542d5424d865a0934038801301de02b43e7832d0ed23c7c06b80671e62033c3998dff1e6638543e888490f86035475a837d1d26016c03483c30266138479b47698f9e0bdc033801301de035c1968733019a1da436086bf12d63cb407780130d7e1b040348c5f094a15623b4c7cf002603bc06780d7065a1ccc3fb8e131e3e1da479985fd1d963c7c35f86670cbe171c79885ad1b1d20fe41f87b50f660d423fbc6c10d7e004c3e782f7065a199c32f85c718f20cb435f80130d8231ec30f8edd04822f4a3e7c32d049a03bc0678e2b01de033c19686e71e191cce7a08f34865b513419645ffa7c61f02196c0ef01ae033c7828f351e3a0bdc07780130d921afc36286c100d2317c2ac850b0ab50be652d87f681e310c425940ef81e203bc0098f05065a0be420ecefd083a3b1478886cb0d7e199c32f86c70d8216b42e38d8f18f2093c754825d0bfa098c7808b230ed20a92196c0ef049a0be607780f1289a3c12078c47101e1053e17b82e717a503c607880ef1df903c607780130d7e199c32f80f1029e107479585c71c963b120a7c0ef049a03c631680ef002603c4a50814f083a1afc36094a31c8a3c420a7c1b500ce1b041a4814e84d7139c729414f890a03bc038805b029e03c4a5080ef1dbd03c603386c1069203c4077824d85863bd2078c1b500ce1b041a4848501de3bd4077807100b638a4078414f9d4a03c674480b681df381c0da80670d820d24077824d029e5284032801300ce03c4316826b05f21892135cf351e3e03946ff826b01950be635f86c105f103c63998f5709063d42077c0670d820d24126814f2942004c038806700b603c431680ee85f30bdc4b586e7019603947b040f1849a053ca50801300e2019c02d82f901df0cb405b872b10b61f3c0778ee31e6a3c7c6ff8e151e6503be038805b016e1cac42d874b049a053c03280130d7e1b0470c82f718f638c40ad86e70dca3d2c07880ef1b663d849b38e090bfe4d7a17cc0710d7e1b0424284831eb23cd46d88e8d1dd509360da8767049909ae7458f32849b093474b82f91e610936126814f29420194009807100b61afc74b832d016e1cac42d87cf05f23b8c78f8e151e6601f413542f9849a053ca5080650026052403386bf0d820be407080cb1d3625aa17cc6e705f1) (q (ReplayFast.packedGroup 6 0xc5a189c6c106250c3e360830e98bf01e49a4416d80f205b20b5c07902d505c603c81708a4f1afc2934c0580ca4d025e9c0131bdd2c8e0098dea957f004c6f24a818026377a52dc0131b9928260098dc6900f004c6e147d1802636fa3e7c0131b751f0e0098db68f4b004c6f947a18c121b823bec27904591dce03880eb02ee05523b4c45709651d9e3c3819d90761df20cdc19d0dbe066a3b2c60d05411d2e0d9874b28fe07423a5c1b300be0b9ca4a43b58b2a0ed23a4c17902f6478409a91028e87201c3d243738da21b7c1b6436b86e61b4c1b5474180ce4fac17c47338a722c52396c71d048f21643a4417380ca36c2033c0670ab102de074812080cf02dc032806700f21afc3608173037a36ca0b9c0b700ce05cc799814900ca52847718707048e17f40178f1f287e1e4a19dc2a704d70374160417380ce052438380b72942019c0098de91b9e05cc2fe8df484d300c41dc41738026370c0d680752942019403c86bf0d82513438f826b0b4618c412480c9005e05ca05bc06700f21afc36080b7037a05cc01782690d8209da134c067016e004c6ed81bd27ca0524383823704d20be60098dd884d30d8c17c80130d921b1c6e68de91b7e373c17384150bfa09a46fa944d08c902de16180b700cd09a619d8be082a7088c9ad40b7846e01e40098dcd1bd2370c6df82b1035a0b9c0a9807500be004c360944d1bd6093423680b70e5a21243b28269048a07d40ff82771b9d019e24d80670ab11cbe009936880cf019c394c0e10e520b02395c03307711ca600983631bb11c7e2dc862887070814119426b8026373c1268deb1bca37cc156846d00c20df41eb941280cf004c6ed826b00ce5284a2680130706373a37cc69126bd0cee195833a8c4b004c6f445ab8e5e02da033c0670ab3004c6e9438385ee0e0a24dc0131b81019e00980671bb510be02f94ba883b142c2b243838d8a1b242b080130d7e1b049b48deb1b86152c63b433b8d7e1b045ed8bd3082a2f32161c0131bb509ce0098df480cf019c064862d04d5019e0098ddb00ce09ae00981538dce37d2033c6c100ce01ec13b94ad0d921b1ca26846502a63a0473d8e831cde3a146fe82c3086a391c17384e71809054e03386c70d9252b4a2684650d8201ec13b825d0d7e054c7998f351c563cc416184350a2e395c2738d1e82a701c40a9944d00ce01ec360827304f252b4a4d940f1cf2004c1358de8858700bc012812884d7004c6e68deb1b8e36dc1588043086a034c130d4190119019e0338153836a06ec73d414f94da0cbc540406780263704033815900261afc3608dcd1b7e376c9b4814e80cf05640338e2500261afc3608ddb1bd237d417b85fd26d231ea033c62d002637040338ee5281e11ac033815902a64fdc130885b0e561f0405b8517281e11aca2680130d921afc36286c11bb637ac6f282f706fa09ac63b81330ab509ae29c826a84c31dcc3a58517002637346ed8da903fe0bdc76b826c80cf51340a982611d0a39ac06c80670c590986316944d02b2054c033826105863d6406c8e9c85870bdc36286c90ac2145c2ac426b89360f0a130cf3501b23a4a126c0131b8603646f541598026373a0a9c153055a0aac76541539c263b8a033d40f08d64fdc05b8067289a1b143648561002637040098ddb00260bdc9b4855880cf1cac42d874b1dc63ba4739851727b9004e3b381531dea054c0098dad0585004e0a98efd0676054c009870702b252841c1823704c21ca470883830d7e1b0403c806702e6039c11b86f900261c1c02d824d00ea02dc39688490e8238dc3128e68849b016c7748e6100e6139c9dd415983760cec0ac8153049a01e411b82610d7e1b04033817301ce1be402d842f016e1cb44248741083a0cec0a98159049a08dc35f86c100f2019c0b980e704c21be4135442f8cbe199c2e380751eb63984a1484e7141109ae78093ef1ca609ac03a942e86770cec316426180ce0354a028260883b1f3c726433b82a63bf40a986c101861afc033824d02e600bc13b842f01ea06ec24180c7067609242d1841c885f3a9476f441d8e863c1219dc15309063c14780846b02a638a40dd84831b1d09360098e7482a7004c383806700b61afc360824d02a639eca2f8f1f00f205cca298031067601cc15785fd1e6610bc798846b09021da479a83d9037231ca19dc7d102a709340a9806706761b2c36486bf0d8231e21c1c0131c49054e0a98383018e0934a50873300261c1c0338e851d0e37fca254383849a054c03383831bfe3d021c1c013037609340ac80c30e0e019c35f86c1083a08dc0b9802f01ce09dc1c180d5019e52fc2d585fd1d3a4f9470d441d80261c1c7438e6f0e3e512a0a9c0c70186019c35f86c102a610746d987a0883b054c0dd824d02b2035c23580c300ce016c35f86c10f4208dc0b9802f01ce09dc7738ed31cbe01cc17393f8870711ac009870700b6107403980b70e5a21243a087c30bfa3b541c18e608f87016c73483831db9107623580c300b610747608e4f00ea0b9c05b93fb28651e860098e808e870f6406b846b0186016c077841d1c7e01cc01d8c7282a7093419d8153018e1cce35f86c10186019c6d94729836e39a473086258bfa393a1c1c2e70241054e11b865f0cce171c36080c30d7e019c0b9802f04ee3844073803127aa05d41ec80d70912) (ReplayFast.packedGroup 6 0x4fbe0fc827b29194fa605f862ca7cf167c304860b014d4f960e180fb02514f860d593ff02494f760e2830b06894f661858274a7af180c9eac32704ba0c3a9dec0dd01454ede9ce87aca53b098c30a929ca73314cc04e81a4a70f157c2b0850b09654e162f085db17814de630c85d30c6d4dd617886ed03de0dbc1a481c726ea4dde28686bca6eb07bc17886a902894dbe2b48582a6d312f427684d8a69316c44048810a6831434298855ea3c31bb4370513f8c2a1ba2524c8251e0d27b603a807314923c1c41289ed220719ec4234f6581be12d27b0c6ed1ebb0bc435c4f5b8eae06027acc581101e20a21ddc67d108d0ec61d8801f07753d5e4238f518e1618fa7a6c82f0efe09fa7a5c0df01453d06028844f070e0eca79dc2c70f160b7279bc66f0b3d3cd63f488629e67072c2af4f31897a3cae3f184d69e3f0cac17f4f1d82ca068a78ac85d103a1812788c2c7065e0bb2786c847104a181a1c4c66d0b36166402b838907653c1e30a86049e0b07b41b74f018a5a3be277ec81d0fa93be60b285209deb15dc01a4eef8fd221543504eed8fca1362775c6850d413ba642686a09dcf15dc2ba80349dcb01bc03982809dc70c6c37041eb83d6077c0654ee1821e060276fc4f11d893b7641288469db304e40cf4ed790ba0b24a1683009dab0b241804ed380ea01bc7604ecb80ea01cc7564ec5a8c61a82760c49508793ad6038806f039e05fa756c56b0c0d3aa625f85189d4b0c2ca224ea38fae1d4a74fc01b0459208e29981e90642032c03b81a08ca716c441186529c23074470880889d3b01440504e9b80a608ca74bc1b5037606e489f4e9380ba139c42d9385024d3a3e39e871c9d1b1a041194e8b8a620692744c03f07a60f14742c7f700d539ee73c92c707d24aea73cc3d307ba4afa73ac4830c5539b60e180fb02d539ae30684669cd3142c2b1c5630da21572731c0891c22074a730c1b705ce048272fc0d3008a10e40464e5782d605bc081851e9ca71b9c31d486d880221b2727c0e5057939362ab84ae9c970d54723436987160eca0cac19505820d861b483610dc10a8e14c82a29c8f03941604e4588e21bd271fc063038e032a71ec5950bf137060298dc1106138de1ae86e09c6300e41f284391c5b01ac715d497011538a639e93d69c4b03942594e2386b651e270ec33f0195386e1bc83c29c3303cc0944e1580ae0eca709c1d301163846a13875a9b771c5c39c93fd1b7601aa704c4390115381e01982328e6b1cd43ac811303a237fe16e8dfd8f0637ee3d5834c9beb048c9c186fe9be7165435985f8853b0a7414d86e09bdf168c2fb4deba85a21726f4c6f527ad379626a81149bbf4e441164ddb82464f7c0ab4dd9804a08b26e9c2f50681373e38087809b9b0de41e242a388b6028a14fc2a30dba0a7a6e3c321033d370e2ca83b69b8300bc08e472381da06a438e8723048e1d7c0aa81d105ea0d2c1a04dbf81be115c0514dbb822a13bc0914db78d861ecc1a7438b87160e243394db3809e0a7422f80a29b630b74175878d0f0136a607184b09b1f12fc1cb84d690db1acc2fb4869803e4dd2130c06f04c1189e159862690cf0344a0d40ef88ea03ba432c0732925218606b8f0690bf0ac46fd485b88ee503242cc06f293121462e49386816f06ac05b4849835639b2422c46f1d1d20ee0378ef89063014c116482b8cfe4dba035c05b00d5161633c85848b0f19e42c3415580e20552046c06f01190246037809082af01c40ab415b80e2056a1e2c061078902260378088883701d420d43c380c20f0a1e4c06107910f1e03083c6848b017c122412780ba049a091c05d0245049602e812482430174090441980ea1062045c06f0115023e037808e85c319f417042df8cfa0b7a171c67d05c5136e33d84da89bf19ec26f44dd8cf6137226cc67b09b10b7633e82dc84db01cc136441f80ea107a34fc6770d3d1a8e33b86a289af19ec26b45898cf216222c0c6790b01160e33c858290432144422481590a220823e4c8510f911e464288790901f214440a47f190c2217a3bdc8610ef51bee42486fa8f9b21243f8473990921ce237ac8590de91bce42c86f28f6b21643e647b38f6a1eca3cfc7b50f3d1e2e3da878a8eff1ed43bf476f8f6a1dba3abc7b50ead2036407880c8ffb203c3fe47e9901e1fa23ecc80f0fb11d564078754904b20ec41548239076208a3ebc83b0fad1f2e41d87ca902f20ec40b470190da1c0240ec86d10492026436881c8f4f1e9c40447df8f4e1f7a3dec7a70f79201641888048fe720c43f9475f90621d7a37bc85b0ded1ee642d87b88d8721a4361486390ce1b0a42fc85f0d85211e43286c29083218c3614653908e194a380c8410ca5005638080148dff1bfc00a46fb8df6005237bc6f700291bce379801498f703b402e93e68ee706a43b94c798cfa516263bc07b27311af633f86bc98e719fc9bb4c6d8cfe4de2213c07d084d029e03b80a6814701dc051459b8d02166a214c07d085110b603e842c84930194124427780f609da138c07b04e109d603d827486231b0418846b58cfe1ad2290c6bf0a41148e35f85228a4b1afc292451f8d7e147a094c0630251028603b80a0813f01dc04f40a580ee02922ccc6810b31168634085a08b3b1a042ce459f8d02167a35bc67f0d6d1aee33f86ba8d7319fc35c43178d82))) (q (ReplayFast.packedGroup 6 0x105e376850f0d710cde29583570dda21e435c84eb066e234c467867b097a218c3f484d7072e143c46643378a560d5c37688790d7201dc03d8417066e22744f8808704c642a219bc67b1e6a0cda20bc52b137a19ec43187e9082e4da243cc07d00f2198c29344178a56225c0878900866f12f4276936909ae143c19b810f112e0e5c448433792020e5c47f430180fa01e41808945066e24fc49b867b10c61fa449d93690a4614b4445810f11e10cde4a2853512750c06040895306ae0c04487888b02a228a446243018dda0d5c03e8079127e0b4e29482d18a4a198c042c50d0d710206a64807d00f2221419b88d91112222c4a28081127e14a42914081926e19dc0a8885d0fea2074754847702a221e403b806d00f601e44a68263082e41cc89d8301010202140dc864f05a60b4483ac6030dee185ca534a2980f601e48d982631299222644286771112273e16788a786720bea444c337146a27c4442833706ae2364453888900fa01dc03c90ed139e021c83a8523145143b634586770fe2213435086ef09d613f44da81ef094e1592871d34b0dd1271619c929c920b041c26e48a786ae221419b88d900fa01ec8b085290a5e438c13189c5114e241444b49c5859e19dc13186c306021dfc87689c4a1c7221419b835711b245842978529116a01dc03c89cf1452438a8b0c8ad22c214ac50e8151146a0b3c90c516186ae22b44e4808700ee01ec03c90a9274a41d246cc90f11b22512482c415252920c63f484d6866f0cdc41889050a8a236285ec53308c92416418868b0cee42f444e48d9859e19dc03b8079064207940d0819b0a5a041c9d189049063151433b807700f2222c190948f126e218c3f481e50342066c296810710610cde46c8937110a0d5ca648336a1db021c14043378d1619dc03e807700da01ec03c87f1109a1a8427a83371421438e0439074866f0b3c13182fb236645848549295066e0cd40408477286d236627d867711831fc44268eea910b0d5c46288d311b2221434580770052006403c94d511be230408e810f03de43b487181792095535633b90bd89f63b1246cc68b0642243c46f90bd097e536429688d8a17b13ec03e807700f21a8442688550fc62034a6a84d909ae072c083854f034614cc4678439086642f21abc2f129a60d5aa6cc07d00f212ec25f852511b1535e16f878b10ae1a82a6ac07700f206840cd852d020e275446c54d38d0a4212a68c8170f0d526616382de921f0c8403b8079121d525608381a2a8d743ac0bc90429eb73d6c36153a584c64e92a2dc68b0d0e252a9d2c677129a28a43458529292a3b1294dd37b18f1271644b815113892226444868b043e31e43c58857147948661318300a3431a2c84251658ad6160a89bc0c100fa0d2403350858cee518c51ec5e10d3d28a6a2d88b4921f14c40f681a0920b19dc489890528d6243a50bc5db0b05275625f84d89063136425f893e86af25f4a64913706ae22f44a982cf018201dc50b89f72932248c08782df0f121fa49b48a3d03de0d2419c908486af254c01591a127ea4e9419082cf00ee01ec03c86db13ee19ec1ab88eb054a0d8c0cd81072746248a1abc52d145214cc4ea807d00ee01ec015807904f220c40cd835714a6098c20a9165253546868d088eb274a14cc29689d5145201f403d892314a6087c1318415243145968b282e72491533e26c94cd85be50ee3c587eaa74b0c8403b807903ca06828d0c32100ee01ec03c829f054e0d8c36d81a0a26f44dc8d093a5124544de8d08953005601e4a1d93f5226e087c491543b84f20064015822ca343254c167802b11d60c7ca1d93f5124619f48d0821929974dec16e51a180ee01ec03c82a70c16291c1119137a3420b9c89b543b863e01dc03d89232876086411182a70c16291aa64c0c1005204a22dac5b50ce539c6423870b0c690c0603d8079060239c46f554c79d1a0a9aa61c839108d530642388170b0152fe19c893ea97b0a94a5dc0b9058152e600c802b046552de76e8602a96b211c385863aa8b7054451150ef8bae160a387c68b0e1d4216a2d90ef02f64212a52c2950579517e3c5945e8e1f0bb4350870f10ad528e42a9344a93b12dc232549b85924e8aa4cc02900320472a4bc03900d6525c41d549593e213ec51a549383ca0dbaa47c93709f62512a42c07700f214c4a41c1e703411c3638684d8a8ff05f40bb907ea8ef2084438547581720af2a37c70b108d51ae27d84bf1ddb3bb442054659e6a135aa2fc8570d3d516e0bb81792099516602880a2a8af19f43f853b18c3e4ec217dc26310ba50b417d42138426085433954558ce608549c55453840a0922a25cf4b06460282a23c47506fa0f24733841ea88b017c0fb86f288f311e41be85ad079150f62d683c6a86f03b49dd543380ea11dc37a542b856206eca0a5429809a509606e82890145506e0e2830b02d5506634686e8a82f03840e080caa8270d8c15d540f850e081c13a53598bae16249ac869ea81b15ac2c3540b8f46032c03c938a9397502c4ce839b1395502e1ce839713595026a319344a80f18dca02c70b10a53a1674283c2a807145c20c540183fe0224a3a948ca7ff06c407681549bcb203443147378092379208ac3e909aa01ac39b8114a7f704043c753bb80ba4eea9fbc0e902f64fce0d8815527be048a9f8c5950465) (q (ReplayFast.packedGroup 6 0x3dc2a6ec06f00ea21ec7bd844f2011536e35980bb05823fcc1ec92aaa9b3516c80354d5a00e0f5c80754cf80c63ecc1eb8faa8bab28b494985d4a98f087ca6554bf839604f290bc31d242d4906920899ea91f523c1ec83e5223d523e7ca83cd1f25516e1ec83e525c54f362f1902ca75f182c37053a58fd24e6625e84d69bff0b1c6ff538985823fe2744c3791d114dd60329250a52b01941ea83ef1fbd49d611192109eb3019492a4a3f947e269c27789fe947f13b427c89a2928f28fc7ac85e7128d3d6694984f324a528fe51f8947802e009411980bb00c60b044a3824f243e454491084e524e928fe2f385ed1eb1251e05d82c1002e00941198fcd1ffa4a549ba8223128e090451f537591da090448b5361a6de4a76a6882dca53727ac1208934a52b031c05d85eb096d4a4e4a08241145949de49c8907049e0b9c1728dfea4eb28a42f59253940e090449c4127848a4f34093524b818e019434b92438c5a1712920c88f021e23f2915c34b236121d61a687b310e948661919398a42f14b40b2819ea42b14cc1d951b380ca0f7c1299280a36302ec160516184a6476289dc31906e144de29686e0a1db444c7c6825321f93f4e03290ed226e48541298fd2a26f019412882551fc543b60329037215b4a2c1279240a15301949265091849e486a7acc92d048226c22eac0650baa0f049424edb8c161682704c0651bb715cc2e14a35a00e093c9144a2f802e00941194a29818e02ec25b451b818e009c222851b084d288e36c94c68f8f1c643e283d90f8d085e3368671042d280e18d83108e5b034c0da817b0a2e38243968a02943b14b40d24a1186f20f3c1e14a0381d605ec0ab49f7a75e4fd24f8c09f0146279618e936093b7145c0ad49cf871e19ca4e4c2ab0489271602a83b8938303fc09449bd836203b40bb8dda936b103c29149b383d624024d5c847104a18024d2c8250ff525c60a482fc92df018c4b3c1ef027d257636083190dc125663779388928b193c170493b873624de2b585808c93192432594ce920314c42b048ff83821e8a2c3c22305c21e1c3c488170fd2160c32684d889a71934269858691ef20d431f48f18dba1b6c0d0819f009a028a44ec5731139239e42387d70881237e30a88d98ad63d6430048d78c2615b430048d38646183404e82a491130e941d6803484d3006c1344417865e0d3a0a8c41702a22222466c813114720d431b48899296228c47886538cfa530a0a8c08102a20c7c03b807b0ca6222430582a71232086445ac67d25352226329888901020c7c1ab8a0b116a4dd4463c539145d194e0a882cf06ae020420b88890cfe00ac9fa831f226e030c03b802900f61a4c12088cd0c1618ac46382a705b20b4c2ca85ed0b1e19cc25d88d30c2615b476d865291a726d4467cfd924be0f4c93048cd84820d5c44488b5118f030c3158151082e222401593f5299203041a488c70d520ce48ad927724da49cc30984e51421231e03d8079249646c417b9274916b1bb416986b90a1e17ca444c41702a2020418f8357018601dc03d88890be2182c31582a7043222d2462d24524c617f493548b580564fd445a8a4f12a6294c120861324d522d6a2d869f109a214c3c1876d18f223c499f89189113105c1ab80c300fa01ec444929925ee18ac52585fd2605222620b8357018618ac01593f51112228c98148ad901e20da451c6131299222612092688c73174c52744178bc2105c2e483570bc6174c52789b30a1e31b220bc15106ae030c06084170d2e0d242f089530672294c316861525c1105e2f083570b920b4c0a88081063e01dc03d8953059e176c523860b054e248c10c83378cfa532a180c69705a71bb435b415181020c7c1ab807d00ee01ec47b8151054e1834305895d12ee25c42ed856b0446160c9159091242e204c21a85fd05a320d431c4151924e05448d0897c82a30d5c1698971018602e4376815112de259c16885ed0bce256425b897309320f0497742d185a21ada169c019005615f4119408181020b4c4be91a1124d0b4e040892706ae1bb4442815105a21adc1698973018602e403e807b057a0904929924312ee18ac2fe925a85a725bc46380c30172006401585eb0bce256415e84b712e208c4110849924410b4643c888912cd05462868357121e5324014801903de04740a0408186ae0c0419b86ef0102054428686b911ce030c060869711c618c41a4861f06724b820a8c357121e030403d8151116a098c1a48339252505461ab82d102a20b4c131853f14210b4e03d807923650b461ab86ef05a2105c131807d00f20b4c51142d18dde52fc294807d00f20b4220bc0c100f60d2494940818602020406180c100f623ac1a4862d138a294a19bc081066e23ac18089f7082e294a44ec5e90b312246349856d26bd105e33d89ce866f0cdc1ab80c3017201f403b802d003201e444888790a46222c46b8a031146276c2958417076612c44e089a5010e0e5c24890c491230cdc1ab8891142227f446b807b00f2098c4518151236522461908890912f124c31a48918dda0d5c06080b906920af41b6488b80fa01e42968522866f0cdc19083570dda03041a49492866f0cdc444c5390a7e2872442c02b27e90cde03e80790a460d5c43c8077005a006403d852b082e0ecc19b89ab11be22b44f289c9072e021c85682631469) (ReplayFast.packedGroup 6 0x155437094e91f6e148c28b89f89bab28641e5835d018e02ec03183df1bda45ec2738dd5096d37b61ef8a1907960d7403280631b8628a46ea84e722b2093c8a94dd5872213ac28689d7142654243514a198796019450c8dd52a3a402a6eaca1908f60f2c0138017076610c42ae835d00ca018c1ec83d729aa3e3c7ec8dd51f4e537409b81b909ce3f0406c854b1bda158435784eb00b24f849a68a129bdb018caaa8fa694334bbca8690068abb0be41e5952b06ba009c00b86db0da20ecc29784530a56112ca6f8ded0aba445497792ed237a145c09b8a190a9647ca6f6c2f90db6009c00b83b30da254ac29594df0896114c297900b1f1e40247db8517026e28642a58fc08abb0f2c0138017076614cc229802307b2047488b435d8796009c00b835d0aba37b47a295271f373e6c80383e925c53e6e1ee83cf20093d166f6855d06ba0f2c80692f12a520f4c9744ded86ba0f2c0138023002e37b4297853107663d1408e8f9aa2471a243504f458046005c08e8f451f2a0fa488f4f4587ba0f3c7c94ded8aba0d741e580c70176018c25884530a663d147cd8ded027e0bc49b84f9b9f3644ac1e991229e8b0d741e5855d018e02eca7e84b09cf3073c2a74ded879628fca9f89d686ff03b41bf455d804a54dc6f6855d026a39e4aa792952a163d1499683e524764c5a7a2c3cb00c628fc1f7918909c6275a73cc55d026a0f2c73c8a3f09c2275a73cc85100ca0094aab83d307b253d22aec1350ac50d761ae8e792a6e37b47a28fff2a0e0f54270855d13fe04d4aa4550780c640a48158fab0a8e138c4ff855d826a15727a2d543258e0fbc9624e7986ba018c7a2954b07ba45bc1ae8f452a960f7c1ee92d32a960d747a2952d295e0f7488884e70796541ca928e78aa970d74031916b06ba3d14a9694af0796443473d92c72a0e0fcc2719525259154b67a2835d255e0f749554f4586ba3fcca57835d1e8a3ffa9a6c2e526993d167a2835d2a9654b2aa6c3db07ce407aaa5cff90796541c27083cf1fee5496244952b2a4654942ac86e0aa4b17243588a130c7e50143ca55078da654927a2cf8d06bb0f2c06380bb13960d746f68f451f2a36e47cd83cf1f26391ca919507096d3d161ae8ded13960f2c05d8f4507a60f7471c91231452391ca91950792b20af27a2cded00c6445409f83631c8d37b66f68f4522560fbc8944f4587ba0f648984dedaa0e3e521aecded1e8a0d74a9b55498a923f1a1aec35d23613d1636c86d30dba272c1e580c7017612dc2af83611c8d37b64e583cb018e02ec0318ded2a6e3d14803900d1bae0f3c8029549096d3d16a9b89cb0796031c05d8063096e3d149788f1b07d255249714f45aa6e0f2c03183d307ba3d149749549aa46154c0a25537aa6e55241ee83d925f1552697883ef25dd2146aa488512a960f5481b4ded9bda0d948d85331a6624c5c1f99318a6630fa41f593309bdb0f2c06380bb2a9a54ac09a8ded0abe12dcaa9555987a60f7c1ee9322aaa755441ec83d307ba4c7aaa8cf4f07ca3cfaaa6c9cb0dc204d42af954d236155261ee9548aa9b0f2c51483552aa2554caab83d505e253dcaa6555780c63f2481a8fb10a96555627389feaaa711ec032806300b20f641ee920d2512464c98780d509ce21fc9f05551879628a4aa7950b05e253daaa7c0631f8a40ac2a48fab09c627faaa6c3db07ba40daaa5c851207155261ec83df266d551e11382e32a8b53442c4438187960e027a2d52b1e89550e1ee83d9259955061279238aa47031c05d9522aa7f13dc27789f2aa7b008c00b811caa77093c90f5539804e005c29783b2aa6f401c80683d5201554d67dc9533863605aaa98d02d079e40926f6cded1bc60f3c6ee552f86ba391aa96d0011ff20f6c7ff552b804e005c34083b6aa53009c00b952788a60ecaa92c1350abd548e22a84b2aa4302ec15e49cb818e009c7aa87409377272c4dd839913cd547e06380bb088e12caa8ed26507be4bec6e19510aa1b0f2c03283d92a19546e0138017076e18241d95519a3fe0f649005517896618242fc551584462442a89c3cb0a215446127922caa1f0f2c2fc550da4c20fc49798dc3146953c61739308a47753c4127923aa52b01949419295250148ee91d83ef2471542ea8583ef07e24cc2a85d32d07e64cba87ccdc3049e43e2a84c84d0fc6137aa73c027002e0ecaa57c3cb14510e0606380bb09650dfe0bc94e685d301947c580bb05623e44a578f8c8407080c100870085cb16b4159941528220f24008838106fe50bc17482e50d3a1c0442555079f360f547cc5505818e18b2a81c4b71f3154061e89020a9ff15cc2cd54fd8046005c299811ca9f722e40e78998a9f317e42fb85730b3d53de05d85f90c160af2433c07110cd53d6944931f29e253ce127923ea9e3165474d54ef896e44ca2e2c78305c517062e286610b8138e601380170d020edc71c52ffa5fe0fcc1ee92f2a5ff4bc41ef92fea9db4bbca75c3d325cd370e01380171b8542a684890a8a9d3008c00b818d023928be2ca8a2e846316541498230a9cf01bc01c808b0e421c749fe86f5047e04828ced4e7233a05ec84354e782fa05dc83d54e5852e0ae29f0c2e705624f82a71c60d013a11a2a70c37d083150de0d89436a9bf0314011816d13ca1e3a7dac78305b93dcea6f8f7302f63ed2a6fc17d02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x9c00b83b30a66546c6f18abf1f223fe2174c0631f560ba41ae4189818a008c0c445d580c63eac0628023036e06c480a8fb903130624182816a85d3175481482e9200e0b941e580c7018a02ec0138023002e04ec7c48f870a5214bc298816d0766109c0508fb9203e409c7bf80490e593e2617486ef01764e227c3c2e90baa1582709c0631f5606ac07480651fbe031470981d30eba1d6c9fe93e31cc240541a9834105ea0c143b98fb89c2705f47bf80c50176008c00b817502ee54d404f4dcb82fa384a356c017004a0a7411645d5a79a0b9403182e90baa041c09f85c90912401c27583f70f96214c35186b300c63eac0328fdf129e0b9c80a8e4b1ff117560318fab0aae0d76271902a85d30f2c06380bb096e401c0318fab09c640ac09d8fc50796009c00b90290a960ba435986ad1bda0edc70485d485d3018c7d584e32a2640aa172c3cb018e02ec1ae84b705ca0ba46e59007200a0f348054dcb85d20b946e54f859f863f1c1e68fc49bdb37b480f902907c640b26f6ce3b204a0f3481b4dcb9bda3e126dccf83079a3df2393cff7079a3ff21aec2e505d20d743938db91f12155c09c8f869b731c9c17282e906ba401c8028fc1079a155c80547279b960b94174835d079606bc6dc82f91bae3e3c803900508f60f341bc900b0aa23e543938f7b1f2e065ca9e47278e4e031c05d8059004601bc068804503920ac415584b320063fac218808b02ea05e4a0d8fb69f2b401c0318fa709ce11ec06394b10792168c2d6862f202136e6172835d1b7204e47ca4f978aaa1b847c9c0c70176116c2594db983960d7417482e51f2e36e41e58ded1f260f447ce850d1431395e02c8e57039203447bc45ef88f6072c06394b10792168c2d685ef0c5e40ea7cbc5511f113e2e0318fa9079a3eba71dc3d72a0126ee1e589ba9b730ba4172835d1b723c5c71d86e10aaa3e2609c8f85a91e3e6278bc0c7018a018c01380230d7e1f447aa879309ce1cbc4fc4db9827236e250cc6cf0db628642b04e5785563fa22f7c0c701761b3c36d8561096618242f74a358796018c3e88dbd1f520f341e88faf1f6615442aa86b3146938ee71d83d102723e4a71dce571c761b7c36c86cb0dba005c01286b3045a25641794e578dba0f2c72b8e3b82723e7271cce371c8d372e172835d00ca3f6409c8f8a87f301946e58a5b14690b961ae806505ca0fe49308139220128d650c86e087f30b94009835d1c720fe478b85510aaa38ec88a8f1b0dc254f400b8025064608b451a4e3b8aa204e47c28e3b002638dc8864f859c8e443278bd4af07f30fe41f282e506ba4bbc09c91289caf1acca7c4e399c720fe41f282e505d20f2c06380bb29da12cc30682bd255538e61fc83eb05ca38e405d824f2592529491e4e3986ba0fe41f282e507961acca7b92c51433031c05d95168f9f155c514449d8ae616621fcc2e905ca0d749718139223d0b961ef83d907a60ba41ae83cb018e02ec24e83f929da12dc032925f1e2e139c0dc847b09d601642ab91f10a1a035443f8a1305ca1a8c2aed4050c790fe61e5835d05d20f4c1ec83df07f204e471c91250aba1acc29790d9221515765149120893b018c8ba813921b50fe61e5835d05d20f4c1ec83f902720f6417483cb018e02ec25994ec87f3031c05d84b322410ba61e58027002e0ecc2ae835d02720ba21bfc063035e06e47d142e98862286423d855d079654ac1ae80c50176019402c87cf05d212742978f890372139c1fc8f8507be44cc88395230886115c2ab8555225e416487a86e100ea033c1bf93e121d2444c88e83051c6e0afc90c8e569f0b06e423d80c700ca01647cc8f8b1f0a3e7422184570aae16a47cb8f6d1f0e216c0689411282a0acc3168f9e87f328641ae855d05d212747c484e7072213ac2e486b321ba0fe43e588530d46284a86ec35d0aba12741e5952b0a5e1acc86c83cb0bf2165403290fd049e43da86cc7cf1f1b53dc7c84f898a5e1f3c1e5952b00c6437ca9185550dc254bc86c449d85d21f3c50c847b0aba0f2ca95835d00c612741ef8f891452437c0dc8f8d20aa117422f8f91221d3e363e783cb2a5628a4359910f29ee3e347c8d1b11c6f0d9471b4f8d80ca441403190df0862031402c80230a6614ac09d816d21e60dfc8734f89818e02eca77449d818e02eca8142e9943211ec2ae83d907ae3e7486e8f850b2a3e2424e82e89f0b01bc03a8f6d089e3e5a174c0651f1607dc17480631f0a06e402c9415286a43c412282e71f1a43947c850f1818e168c30c862f1f3d437650c83d90aba0f5c7ce835d0d66543a50cca1921ba44a47ca83f1225a0f2c7ca806521f24402872c355236143762ae8ded82720d722d7c6190b5d28662ae835d079652bc09c8551157e54aca9185550dc2155c013801721e228641d94dd5818a008c3c7831d02d928667ca806321ba03540dc80652202151406280590862110c22b912720a211dc01c837f21ca286472b81751c25286605d831906360afc886437f81aa0dfa2aec3cb2a560d7406380bb00c6009c00b855d1432548c1d984310886115c6ea911522ee4bb485d81b908ee37b425b4f458f160b8a6f6d007019e0194930806322ee0be402c85570aaa47cc37094e906fe46f26eaca190796009c00b83b30886548c2ae82f92a560d740318dd51f1e3e9c80484e71452) (q (ReplayFast.packedGroup 6 0x39748c0918b231a13a635992151f191236a4082e7049e4c149868dc3246910be101818901220b94032806325de4a048c480e923620d2c1aa94f129010d76101818901220b9406a810700ca018c02c813d027e0d7424692812312471c27493ff05ea10bc1a583550e964c22217c03b00c64624032928101aa031405d824f24720ae4149940f04f2432c9508089085e1c8c98444e9835603a406a803b0e9a091c39c93fd049e044c73080b7058e1cd2246c4eb01220f941f886ad0a1a226444f88b9097a1a2434e8f2b10990d7643b809105ca03541e580c500b2008c0b6835d07ca0fc424684e90d5a15140d784711bd1123655f80651da249e4246928489d30314011816d0562439455f8f2f260a4c34246c48f072b1acc7c6435d804603140b582f500ca4a041ae82b105564c24a0d92a086bb019494080d50076005c012824f247208b413c8293050e432ca0092a08407062404882e500ca05d40be82032502432c96294212a81080e172817d02ea024455f83cb0176018c00b83e507de0fc41018e5d22ee419c8c0918b231a028422e86b31f1a45aa101c02302ea0314172809107ca0fc41ca816d02fa080c0c48abf079602ec0328017091a4a547689261214249e494286b3091e028404f8f8d08be13a41ae8e1289d3019455f848f1da21acc7c68e3d0541123617280c502ea008c04883e507e20e540b683ef02fa2afc1e5848d2176430c8678e17219a1acc2478f8d2169123e01380170a560eca246c0c5004605b40c4809105ca041c05d8063002e028404f860d091a04f42958abf0796123ca958f90891f2afcaa88f90891b123405d801701420f9422792ba891b13a4062802302d60bd43e5848f09191f2e03a92c289d3008c15882ab256a506c948448d8176005c04f8279035603a406a8059294e4fe4a0f8e13047a0d74a469290872b05dc0ba8abf0176005c73f919d237a470c050845d08be3e448db420383121b4c36f856103120244172803b040601fc0be848d09d212643e58dd905224b12101c1890bca0e5417281070406066c8ce90cb0d5b126445442038dbe1b6436986dd01222afc3568e131c6e080a3e5c0652a824a021cac091031e0e5485a806521421b7c36c86dd157e02ec71b82b9049e0a4484945e585ca041c2eac06302790e56172817d031e123436e80910076031401184e9093217540b5831b060e22041ca92a08bab02ec191832105724b12274c1ab01aa02ec73188a904f20c8415c8dd91c251236172806322ee462483384990919063e06280bb0046005c0c79533013d123636e8063004a05f4454831d064609d446d9163072b09ec1ca4189835e0f2c06380bb031212da1fad3fd01d202dc11e86fa872b1b7c36c8abf1bb21e9c90f4203817653920c4c09105ca041c1e580bb002e12343ae820303121b74a25845705d20e5404f850d052e0a6c2f194f925910e5605d8017004a486415e822d1c250ba6031813e8313062406a803b157e0f2c032806305d2457476880e91b760d7c94142e9957e041c1e58063049e0ba409f835f8aa23e5a174c017004a3a34759420381220b9401d875b284e1224083806500c601641af8e8b05d221dc09f84eb0a1a226444f88b90cf612f434485e50d3a214c42587cb0fda0fd42748397072a03a413686f7040642821afc09105ca035401d875b284e0f2c06380bb06be1754078808a9c2754ec9ba4dd9802e37623d3c0bb0e5b38dc15c45d58dbe1b6436e8abf217638e485a435f818a02ec011817502fa46740b5831906bd12362a2809105ca035406280bb0046074c0eb817502fa0d2c0c4919d02d60ba41afc31b057242d2174c0c502ea008c1728091031246740b6852902fa42ec08383cb05d2548c86183e907d6433486786b314310ba60318e17157e1b842aa813e831305dc0ba80c50176008c00b80a10a5e115c0c482e902da02ec00b80a1089214bc55f835f0cb6147a1afc0bb002e028429781070796018c7cb813e85d32afc1e58e7f23863e5c1f491c8831302ec0ba8017013e05dc062806500460a6c18d816b2346093c8d64091957e0b941e580bb00c6378c8038fab01d20ba4048902b03123f140d5812327fa1d741af848d205215442ea80d11efe3fe47cb8f931c6e53922eac5510a8a018c7d581ab1bc62afc0e98e1302fa3e5c7bf448d8a8a018c7d581ab01d2048c9fe875d0e8e1e9c062802301b2074c0ba81771f7205b428984710a850d7e0318fab05ca401c17481891f8a06ac074812327fa1d741e58a292052036424c81d302ea05f47bf80bb002e027c13c835f1fde0a247fc435f81b2018c7d581ab01d2048c9fe875d0e7e507c0328fdf018a008c03982ab03fe4eeca46848d05ea074c0b581771f7109b60be826c86bb02ec00b828d013d0c9603981ff0ded09b6068808a8313024409d902a81230f2c06280bb004e005c4eb84f909aa13f480f83b306ba0624048852f03e60bc451c418980c613ac083813e8123546c6f18abf01221b841b393710dd6284a048c0631f5603a40328fdf018e0314011835f0baa048c39f8745283e1c0c0488fb902d6062417a8307202a3fbc15882e703fe09b4122861f0b4618c4817409180c63eac07481230e7e509c0138017076610c405d80911efe027c14b8ff8812301049fb817b01220bd413c832486bb275c26a901f0796) (ReplayFast.packedGroup 6 0xf4c17282310796031c05d81fb096e06ac06a803b01d2009c00b85450aaa07f411e83b30862372c0c480d501764ff43ae81d7049e0d2c16090b91b86423a11ec1ab01d206249fe875d03a6075c0be834b1c8e42ca0fec5450356035400980bb002e08ec0c493fd0eba074c0eb824f02ea0d2c04f82c11dee0a7490e41fb8356035405b809107be0f4c172803b046203a41e58a290aaa14340fd81890a8a035400980bb00ca005c9fe875d03a605d4050809f08b6115c93e8ecd053a53e20fdc54503560b94074809100ca07ec84f817d1c5206220fdc2310a8a06ac27582e501d202441e5806500b2009c00b83b30862110c11e842f1b86372c70290a3211a11d41be84e70312284c39f87470d46395437b94b1109a10640fe81fb10b614543438842885f03a485382e984da3a3c0c4423d80de01d485140b781220f7c1ec83d305ca004c118804702760f2c032842f05d2179439180b7047a4a2c3598f8d1eb108f61e583d307b210bc11e84e90d66004c127872489d30f647e9423d87960f4c1ec842f07be004c05d823d264236cc96782930f4d08f61e583d307b210bc00986b3145e3e3495e40b787a60f641ef84e9016e431451790d4816f0f7c1ec83d300ca02dc9458a2f24f502de0be806f01aa00ec02c8017004a02dc39f94270efa022205bc1ab01aa00ec07480b7109208fc11e83bd077e4f6a274c3df07b2019427490ac8e4b3e34910472387a60f641ef80652a32478c9078a2f0e4517961728091008e08c417483df07b20f4c09d83cb00ca1794a8c91e3241e370c391c24f23a5179604883df07b20b9407483cb0bca0ed40c48027002e0ecc218803b00ca1cfca13826d214a43541278dc321291796118804701220f4c1ec83df264213a6359951285d30f641e9813b0796031c062802700460ba4294852f2a7214c40b684272402471498d84e70a2e26f2174c50d07960f4c1ec83df05d246c403284e885d310bc009806505d213a696792bd24aa370c1279220885f54ac7a142e99c6e3e34a8d932084630b9408382e912de024411883dd018a0194273898712720cbc1a3927724e50ba61e580c7017612dc048823107b20f741e9931f00ca4a2442883cb1b8653ca118c09100ca08c41ea84e505d221447f1842f13fe13fc04883d5008e284c1788946885f024411883cf07aa0ba481084e5008e0f2ca9c842f14261bac2b2936b1ff910be048823109ca13a2174c2e50462024427282e9295e079c217889e89d313f44eb442f89ca241c1fac10f13ad0ba608382e884630b940838063046204fa121c4e7277508c6023936b1ffd02361a8854f00d320343d8404781220b9400b802500d2090c80583cd29aa40147f9808d0082011c7bd82311f9d02362748431085e01a41e582e500c63e9c0748243201602441e690051fe60fd439f94270bca53540328fd91bae0be405d80592a36370c7e781f70dee0df4804844b089e0d847bd80d3298a0232274c0690796090c8058091079a539c802442f80d20244121900b079a40141e594dd0862539a1fac06901220b940318fa701d20622121c3cb018e02ec1fa84b68243010403780e9035609b406887210e3a4ff437d86f5048604821fac5e505ca041c0318557028508ee06380bb0ed101a6034823a876b009c00b845d076508ee04883df07b2019411d94ed24ca4bec1278a2f245908ee04883d307ba0be41e580c70176019411d92e91e32497c127922725520af47238295096e15444ac423b85f20f2c11d8393145e42a21c9d5232a56031c05d8e47096612dc15e845312b108ee1e5809107be031c05d823b25ee0cf622184b2847702441ef82e500ca49a4958824f2462018c8bd80e925fe00ec1e5805900ea11d41be823b0e7e1f3c8fa80b703560fd411f94148477018c8bd806524d202ec02c86f7064a08f411d929927f20a1c0d581b7057247d41ad92de831306e4273812281230f2c06380bb0122062419e8393076a516c21743b58726024419e81890796031c05d83b525e60fc4217cecf25dd0ed619e809100ca498400b8025049e4fc4914439385ca018c19e810702850cf60c48091067a0e4c1da92c707e610bc964448d804e005c22183b2876b0f2c1c9809103120cf43e783b5085f28bc70943b5867a4b241f891b2872702440c4833d027639ea1aec35d07ca0fac997435da62a0fc498c433d86c646c2101c3eb1e7d062604882e500ca06248f991df23da080ca90829306b9080e03291df0076421c0678203067a1c8404482791bb20d7612791d0867b018c8a480e900ca477c1e593fd049e398412991d123ee482c6e18e4b23fe0f949034203a10e018c8a480e900ca477c01d80c50176008c0ba919d02d60bd41ae91f7036e0ac41738e610e8a093c3a191d1067a0d2c15c8279050e080c8f2435d804603140b582f501760d54a0d91e5298a080e03291df03fe0aac067806f079601640138017291a1dd43bb86fb0e4a093c41d825323a210c41c9920b076a47fa0c4c18904064b1404883cb07ca0fc470992bb1b864b22101c5e5085e02441f883ef07ca0d741728107079602ec013801704060d5415c921907660bcc98b94db2631080e1e582e50122080c21783e507e206241ae84e907de1c8c074922b091913a655f83cb00ca009c00b92951da249e427492848e472afc0318027002e))) (q (ReplayFast.packedGroup 6 0x2dc03180130fa2011c04882e5079603c401d83d307b20f7c0fd8297060a08c4514826da32a1acc7c6916c84630f2c0fd80630fa21b6c368852b29be08c4229837e846310c41e5806500c608c48af919520d645042258dc300de09b4075919105d24552182c29707960c141da845904610c161e580c7017612dc1e583d303f60f6403187d10462117c7c8916c852f0f2c06380bb004e005c0c740f1816e004c04883cb018e02ec013801701e2063e25883b3046103c6172801300c6063c7b7817d039603c405b81070796031c05d823b0d5a12dc7d7423b8a6606920c7c01300c636f405b87d1008e02441e594af04623ebc1da94cf0d663e347d240f1816e004c04880f10026018c0238fa50dbe1b6436e80630fa23e42078c06300ca0f641ef94af04620c1c8ca40b78026011c04882e507960a5c0c783d3016e07ec01d85510aaa155c2a280630fa2031c05d86e106be548c8a3906501aa06bc0788dca83f7018ca958e58816f155c05b81af00c603140da81bb226a451418281fa816f0f7c2ab8063079608ec8a780b7228508ee1ef83d30796018c1a9823b06ff461c05b91688477018c11d906d016e41821a9c0d5007615146e584310701063e14b855700c6004c3e8804701220b941e58dbd1f460dfc1a982bf031e0e547b7418f88f6018c05d80170476512c0c78fa9086211247d083791f5a03ac0bb851708321f4c0ab439580c6004c14b8091008e0d4c2ab837f1f4615442a282e5008203440be839504f2398a1cac01300c636f43e8804701761cb47d2435387961b74a918a34852f004c14b8047012208c41e595392a56018c3e8951b1f223e9214bc3cb0122004c118806300ca0f641ef919522be370c14b4307a2be28bc14bc24f22a908c60318f8b07a60f648c141fd830e0282090c4bf09ad02d6405854e80b301046e5401384620b9402380910796009c00b813b002607f4a958121060e02d402c807f052e1b6c3689539091e0ecca6f85331ee61ab2174c71d06fa511214bc2e5012208c40238013024207f405a805900fe12241e5823d804e005c1d9951b08c9016604882e5008e08c400981fd024202d41eb8307079654ac03280591eea3f941da86b31f1a3f5a0fdc353068901660238231002607f40908307079654ac09d81fb2a72546c02c8f911f7d01660fe823103f60b9404880470026048405a850d07ae11bc27580e909ce03640d5854500b221fc509812327fa4f843ae81d70e121a8a0fdc2e50122011c118801303fa048405a84992aa902d609d83cb00ca01640138017047a07ec7f18fc7016a10c41d941fb847a0f2ca95813b29ce10c40fd8296853b37942a74297808203a4032829705d23ef214bc0591f7e02d6020806f01d206ac06880b504d908f61e5823d04763de41e5952b03f508f618383cb2a5604ec074806520623f8c7e38f8308ea0df40d583b51ffa139c091874729620f242d48395206d04860fe83cb004e005c1d983cb03fa009c0638f552a56011c225844d1f220a5a05ac721284e4ff411e8123016a0ef409042978462004c023813b1f7e07f42278431079612340098f790356004c172804101a2372c24c8ffc83fb004c118804705ca02440fe8297053a04ec7df8ff706f20e04218844908f6019402c8fd702423de215fc551057d0a76048823100260a5c14e81fd008e04ec17283bf1ff611d41be8ff71f7e0124074806500b206ac7fa8fd71cc20b9c158873f27f21bdc19280d103ee3fa47bc94ab1f990efe00981fd1ff6011c1838231002607f417280c5077e0d4c1fc83410db21b4c36e80bb002e0c6c4f843f982763fdc36e86df08ce03140118017004a26ec1fc8dd5060a147c0b5866d064610be116859e87f3041c7b9819b11320e5c44943bf8122011c183823100260a5c0fe82e507960efc5148307053a04ec2a885550a1a06e421786e106fa11d41e58025070210c4735827109d20f441fc8a191f950fe6032851b07f23f9228dc37d08ea395c27385ee89d3019402c8fdd1f8604847be442f8daa1a046ee846713750efe1e594af1ba20d7a183c0c527a2019a14ec0c7004e01d414e8f550c490a76183829d00ea0f2c06380bb077e11246f3835f096d0efe14e83cb018e02ec258887b06be21f41cb8ddc860f0a74038807500de0f2c06380bb1b6a1f0c7b88f810a36547c25b82bf8aaa1b8214ec07100de01cc0628023004a0a747b88f77060e09d4191816a853b01c403a80bb002e063ca2584491f7508f639f823d294d0a5e048801303fa1c9a11ec3bf024507f60098231008e04ec04882e5079607f47c28ded03561acca7b9521236253e413c834b052636e4020817d01a238420fec3cb016e07f40fdc3cb0276031c05d84b3096e54842a885550c1a07ea0fecdf107a237720fdc9cb018a02ec0118e370dc20afc1918297063605ac7b984e7113d02de4e580c701761acc72394f7096e17e415e85510d022562009c1fb016e02441e980130462011c09d83cb00ca07f48ee839323b107f60fd80b701220f7c1e980130462011c09d83cb018e02ec0fe823d1d2a48143598e4729ee12dc2a88e36847b004c1e5952b2a46539c2298f9083fb07ec1188047012207f409d83df23de093c51791ce83fb07ec04883d30462011c09d91ea83f702dc11883cb018e02ec0fd8551096d07ee05b809107be) (q (ReplayFast.packedGroup 6 0x1f64407843f04f60ef23f6c52d063a1fb24e7c38d139d3d167a286c2a12b27c44235093863238ea847c4f109f635ca846c22705c5212e043843e8f971f2c03e884b063a05940d080c9273e07941a350878a42196c3704f3b9e761b0a836c78b05c141ae04388630fb210fa833c10f1eb14196009892ca0c30cbc6db5031a9a20b82813c4fb1eb319247ac4ffb89e22e827f5c10f1fd3218c9bd82df0fd2194426e4fe58a22499a7f1c4cf02d214826bdd3691af53f7624084289fa719f47624fcb9e6a137a7e3c32f18293f16179813c9f8715ac7e0d37d0b0526ae2b589aa9f7b0e3408193811e793b8e3608ee29f77120425b4fb39e7a12042344fb181920d1a6b5c5391ad53ebe18f8e3a9f5319dc33c8bc09f4b004c4db497f802625fa7d1d4f90b4126be34489ae9f4300bc13b4f7b81923dea7cfc1c506893e76083945c9dab052476a4f99805e1e3a7cbccb1194e3e4c29b8ca89f2b12642f186349f030ea442844a98952032a013c0271f013e4e33f86eb0dc13e4633685bc9f1b51c43504f8b89ea35127c4c10724313e1e348832f0dd13e160ed80ca9f073aa4083814903453e060638f3c9eff19f4a4d4f7d8fd220624d2c4851ef520ee41d86430c8a181c4d285189077217478687f510750e3e1c783870b31085610a82070b353dee13b80331e793dde27d84fd1a113dd62788d769bcb20941938de49ee7177c34e4f71875222727b7c1c301f605b27adc32f16993d6635089ef909a1e0c3f189ee9e8750ec26c4f3f81c612da797d49918913cae2f385731d993c5e29f8d76893b179c24e4ef9904e0b42768c5e71da13b762b586249da34fd42e04ecd8d2e16f2765c61919a93a5630c8d629d274e741714e8f96b60cbc59e4e878a723502741c4f509fe3392740c10f1cdd1f8625f8ea90fc2135a73fc53f1ae939ee7318d9e9cdf073c7374e73821e39bea4c93b706a1398e29b8d9282a717740a94e59803e08ca72bc1bd06e138f627d84de889b11340a24e3b8cfe478271cc2070b3d38c61cd93949c53129c284855a9c27015c2344e1189f213b467d43ab875611a26dec67d1b7a30a2702cf070c2a379e4128de590e61ba26ecc3af0456167a6eac10f097a2aa26e5c6770cf62e726e1c619283136f6420939d293136ee2eb8db98fe221343ca48fd802623f26d9c4f909f63452686c539174d223e009888e98ef137ca1d82e294bb004c4cf4a558cf2278249dc5d91275290e2798d48946b13e42768b72945f083413b4a2381ea047250cc4f909f613b467e4a17837a07ca4ffc207046527c641288d693df136432882de93c315ac78649db8cf6043c7ad49cba8c61a8a4e4c4fb09da2ea24dec4f909f62dfa448c4bd112126be27a8ec49343172c9b0494781a2398a078c5cb01e10166068805892371b5451145af8d1a16ba3e3c0d70f8d23968b091ee91b7017ca1548a981aa074a451c1b91d2503be06b80ee89d319bc274439389120e4a192c05f064922661ef8e3a912755649984881836a276a43fc1e7268121f623e943c90f703b49f9487781a638c2432c2ad10c9216e030885a90b300e442c480b8a5a202a428c53329c520ae2e5936e8547037c15147758dd620aa1c2c07100ea3a0c74080731ce6528473783851d0e199c32f877482e31afc3608171006205bc0648f3d038a019a41ecf17157d1f2e3e5883d0145212e215842900660e3477c8274907b0074138483b8c9a1462405c1650a451fb60b287d38a4219c49c547cf80e201cc76a47cb817e09c401984288eeb16b42e389ec8e131c242bd47438302043c4f747098e861c2433e807500de1f2c3ba88470fae10fc1ce89ee8f971d0c33e88e50f4f4d54772477d941e14d45104779844e0a0a3bac60b14851da62e7869e8e9707b4480474380ea01cc783867d1db91ce628489af073a268239ac8470fae10f2384c67d00ea01cc3848609139a1cb676e8f068e4f4d5414047098e1219f452187239dba01d40398f068e131c9c391860d0e122732393c07300de089c141877f0e4b19f4361472391ca1c26765856b10521ab640786258446285a2f2c7d9107915ee48d86150af6179445f45ef905e1dfc14045e580ea01bc03982810ef22074783457b8c16245448d8ecb0bb6209c45145558b9a08849b74551805e006c119451ba772000c0068e8489d30c4418b831b18ed123633785c288b31c4c035444d9c32051a20cc0df01490fe60ff89c8877f014c08e43bd873a50321dac0e501c2158a1cac5d90ba2177c6d1439387b20d721c0c6190c2a34421bfc5e10ba6344a1afd38b050e4e3a1a9c5e30bc2343a183cd65073a34f2182c5cb0bb2175c68942e99a1e173c686426181a611cc13042e58ce60e2c14bc57b006909b61a4834706324e2a118c20d04e107ee0fd8a55044629720fdc21f044229a20c7c6190dd221c43c8881505d6193c2d840f18ad24dbc30c9348816f4f7c0ad40918122278427a89d6812313ec27889fe808f0b1c9af401380c6011c0098091016e0f741e587d107b2464c1e99185072645ba05bc0630fa20f2c7d883d5079e3ebc7d483931f49011e0318013008e024405b80f1031e04ec7d1418f8796031c05d8027002e063c1e583d307b207ec03182310276452a118c0630f9e114c8a341fb8796031c05d84b707960f4c0fd83df07b2018c3e8826c81e3) (ReplayFast.packedGroup 6 0x26403b8ab7063a009c79e91f9a25a43d4064802f1c7204a4187938b06b2062c0a149139226244489651f7892a12645b751f38a6e2ec28f8c4f3175147be5a28535168547b62b686130c0547ae5d88b75175e126430992d0a3cb14d45d451e18a7214dc5cf51dd8382067a8e7c5df16f9272e33b89caa38f2eac29f8ba0a31b0c44189807b21e9460603c807b062544b618e90f5006a05848ba510f8a92151c8fc50f585aa0b5c01a50d980f201dc0d150cb8cfa4e8a85ac4990c7d3ece7d98466a11b4d94666506b8d121a2c6114feb985a30247cbc85d0fea4d3a7b8c67d281230ea768c3870851394e34086c105aa15dc3394e3b8ada187c9eb94189bab179c35d4dbd8a7232ca6cbc8750dd135ee30a841526ba191c300825d064e19341898149269d346e64f8f8718112aa62cc90d90b4127c610f82dc8abb0fb421d444ba392112c554855d0cfa103c29b86151abe329c3768ab71a3610ac01984851da2211c4f88d4e9abf30547e390de8abb112c554867d0a6e354c30a8d5f0ae6157467385e90f2a346c019801f070e08b42ce47958c123dc22aec4990bbe15743ca4d5f9a9e173c6dc4ab78d0218244f24aa9863a19f4360840f0c2a2adc3048533155238ec34d8f97182e35267c3832f10e92ade30a8d4d00fa103c68b884710ba20949a587f50c02191c326832723024d3a554cd5b0c2a19f430490951aae3dc467485df14fb501c3ca4a5f8b9218da39ac25d22d1191e30a86010c8e1ba2225c49d08961cd45548a7d0cfa297c08788410fca42d253ec44b093a1cd4554867d156e089c53e884095771e1c40b862494fb4e743f28a7d021e0b849b482c7185129f684f8a7c956f19f455d810f10821f946bd4aa98cfa2cb455b8d97021e423239ac67d1622357c1138734850719f44208847273a06741708aa9050534ae0ce87af06992aa603f94948e6b21049ce90f4893b12746a48aa91a360e34780844b0e6a44b41ce8d2a955314cc24e831d155205943f684210a4219c41889175004a432c47f819f020e14e46de4aa988961274887867d225a2104113939d0a6e427c6194a9f8a1e31ca39ac44b221e44b411385db26fd12762258b2d1b2e089c8c6444b955212741c8867d081e112c39a8b2d156e41ac699444b955212741c8860908960ea47f58a9f1c2219f442087e5072243346ea84de953f19f43608a9f19de12643f88835238a359c8f0867d039e394c6db51c589fe42ee2ef89ca9fd719f46ac8feb156d36ce10f909e9a031a2c7e94aa9893a0e1c68d860921ba2aa4340860913ca0ea433e8d5121761bb46d98e630a6e272c2ef8d00a1770ea485d90c38a6e331285dc44f072219f485d810710821f9426f853709f2340285dc31d04763e0e0e5867d1ac71fc43d58350955312741c38d1b0cfa2aa268dc42d0a5a1f2c3f64aa99ab20c741c8840f0c12112c22790dd1b0e12fc420885d0fca1fd47c184dc893b473c33e840f23ba127439ac7350cfa103c4208863273a1f943ec91c5021e4da468d8aa91639346ea4c8c0e95531254043843c8e6b2c4468d8a9f092a021c39a449da39e471c8ee852b0c12358c6a4867d0d8221043f2849d063238ec561810f217512768ee91cf238e14ac6b18d490cfa1fc441a88630eaa21043f28609218612748f29369155232ec0e7818300fe11a46bf84890c3218ea8f2c10f2389430e561810f218547868498caea3bb473c6ac8ab70cfa21049ce810f293230ea8ecc32726c9474e10c857323a317242ce51cfa38e472629687ed0f96182486e51c79e2e46ce29b8dae9aa314dc6a84d638cfa18246dc88c10b9e46cc27d8f711ac53c5e78b8d8685cb1b0401a82d505c9471629c8aa8a387175c7dac6851f6946de29c8b1ca36717242ef85cf0b3215cc68851a3870e10b26c5c6891fa52c966628b251b1630cc8cec2271bfd3ed63ca935b109a193c7da5195809a027a8c8c2271e7546368af8c3aa31714dc6b55189964e429461a4945a73a25128c3cc35065e331a8c2c22722bd460e29f85371af146060a4939ea2eb09c49c5516d8cca0c428b4c32706250f6e1f683e707b64c528b1c755275945860e78416a2bf19f479d515d865e4d928aac61f11ae4f04a0c4e399c7209c28a9c6650b85453e2628b08a29314d46a55147844e45161978dfea28713146a551418a6a2e4289ac6870d1235fa418c2231bfd206649b8831103144ce33d87f0a25f4df449b4d2b9a6614dc695512d9b1614dc6cb4e398aee38e2894c39d2199449e9fa85c293cb1b044f25107903a441a774c4bf2199210e16388431dd1449629f8d72a24308849ad511d89a64d7a889d39d0c960b72887cb250a6e2cb2886c6e726c9442e32a86590b79441e46b8baf0a6e2eda882c53f174543e612e8eaca1ef533426f508d90824e748464f4389de12f47a14d498a72352277ac5a10b360ebc77a50f5a13e3072878cf8b1aa943a6a6882e2a1cb1a147e950df90ea3e1a86ec31d0a5610840b287ed0a4219b4338938f0622167c22782710342432c01288fea1b319bc9c750d5897a3d0ca4c50cf89e213f467a50cd8cf65192843c6c1063a059484350cb812a078c0d050c38cf6367c42087e521774da46c050b5a6d22c72856c1cb06a142a69ea86e8a14f187c5db40a7809e029a852c227213f0b1c16e43bd873a19ec431884113c2)))) (q (q (ReplayFast.packedGroup 6 0x11845f4898f0d223cdc374859b064e208a230c5331f0e250456f8f3708c110be30a8533063a10bc2308573145a3cda023c5fb008d132e2998165137a052403c867d1b0e2cb45188ccd097e3cdc3f886c310c620d43bf87fd0a32103c88684618c1218ec31b84890b9211942cd807f04320a12225c67d1ab2112c30a946f08c113262f386b1057618a495944618a66182431d8637091211841d485e319d10f9e1a3939e86b30e5c9ca4225804e08760b2852d2392148a013c0271b9608745d98b9309962e7a10ec027043a47945dd421d804e372c10e914109f650248f7421d972a132c5d0410b97722e1c041c86310ba1ff49a5881d1af5009e0138083021619f45938841273a36cc61a4111858e432a085c67d10c6217440e934b0ffa0c7473d85371af634d2041c0830216044427d8d011fa61a2461041558d9e1682088c67d161621049ce8db31829042e6a6867d099635a2041c02701060d640aa84fb097e19f41e5831d10c621046808ee90fd21ff49ce884f07221364083810b02220874264814909b6089416286a307ce0b72264c4fb097e4d3c35086a32686474c89a44c18ae6167210ec39109f60c742be8ad7043a052426d934307ce1a8a10ec931126613ec754837b073e1edc379821d2685089618e912c82ab132433e84c1099641ac58b867d0996218c3fe84bf269e01c4420939d10ba1e340ba82f510f6308c163935f05ba432c1778571044a017c0aa44cb8d123b7a260c67d098113267ba8f70898710d431d44c190824e745828db3181110be9d8861f0ada4f5a1acc53706b10d9e16394c686b319f41e581750afa0bd44f189df161a356468b841510c621043ec87fd273a305c163868b05be0b74112821d02aa193426484cb1e1a1bcc13d87b7074210fa0aac821269e06d42b780eb02a9020e013808306b20d9c2608b8f16fe2e745d98bc7097e105421744c18106009c1b383591b96130426194091689130e6e584c30aba502459e455d897e0e5c2178121082a1fa4a518b4c8987502459f44c181060d646e59463268a2d021b3c359170e2ddc5a38bbb172a0d9c5d54083804e020a217c3970922135c21d87d70fcd0f9e10c91d086cf0e5c345842e81070f9c1b3867d0aba218c361885d0fb21fa43c5881d0a6e340c61a8d93144a289c5938d2d09f20e5c24882c7219a137c473843b0c9a13042618111010611dc29e82dd043a09ec83a455d89f643921b3c31d07ce05d41b3442f9dde04821b3c67d05ea218c3ec87e90ffa157461e8d351a1628ec51b842f1b12367c8a482c7072e1a449af8415087e0d9c0da85710ade0104085815582aa1d3c37f455d8cfa217440e934b10c61ff42ae84fd1eee33746bd8cfe8abb19f443187e91a0230245fd8d8f18590f9e33e83e70a6e339c8e28d5287cf19f468b8d5b182e33a46a68d59082a1a2c76288631b721f641f3855ca25b136c9c791750b3e007436d912ca29334d42178d89269e367a896c19f0346036c05150dd803a00cc1d950d98d861e2c16e864b1d893cde2bb857522593a0e18e84db0c1216642cd83a7272244b2729c3a70b3d38f634886e8937b14cc304801f01320ebc7d94823a95208b416a830e831f1a440c744db8cde15dc8ba4487863a0c4418982d504e110be6c484bf1ab50d9e26e8d5a86b30d645bf91f117750d661ac89bd09fe2dc21accb7709fa2e52013c0270c124374405423d80ee01f405c80c32939050625e90cc812b018c0a14027885e0ea42888ab7028247fc04a802706b2121a013c3af07520e9c2998609063a35441b3830f06260b5416b90f503164e0405d8027096e08f2243c1e5090e018c0a2448783ca121c03c80c10186208a243c3af074e182418e836721ea121c9c5414182820b968f091c68283172421783a9143214441d783a7156e0c748ff809503ca05041ac8d5105ca199434183110316136a6a8c0790042463250ccf3714323a0c90344db812a041c33e842f0722136c6a88fcb2292354a6a8c5330c121a8442688530fc61c2c71e844b08ca12246a88e198c2a18d226dc095020e10bc1c884db2306362226dc6a1109a1f8c70c84db0ca2535a70ccd430a7e35320a0c3af074e0502243d3e50289050618e8141028a018c9f2918c82830cfc70c8144812b182421783af063a02541b391ff156e05041ac830f0cde0b54116859a828314cc18e814086cf08541384095863a14cc86c91ff085e0ebc1d483a7156e394c1b38359033e06940ae80951e82115c17286650d3216dc1878487240209c2172c58d05ca17da729c42f063a14cc8ff8141875214440a042e59ca644b401184d105c9394e01784d11ca5482e87a830ea403009406542e58d02394c172938100ca433e31685c69e6f48048678f36828307940cf93e5028148066a18d5b09ee33a28ffc6f1156d47e603c802b22e93cde68584ef1af138e605d9200885f2adc8fc86f10c1210bc2998fb3013238e48ff8795156e0c740f286992416394c031802708c2483c1ac830f045a3cda907c31d028a04f4200818b0b3219bc8ba520b8a6618247d991ff00ee0264729912ca40f352c2798cf0a403031c01384b708c147fe18e866d0ce213442cf8161271d47e630491f9085f00cc00f8575085d47e655b86f10a2214cc304831d1f6601dc04c809523fe118425b80c723f147fe30485331f66) (q (ReplayFast.packedGroup 6 0x3ab4417877f0ef245545954a3782ca127418e8f010ce20c449c5832704ba2e843478c06893b009c51b849d231528de68d8b1d0cf228da58ec165063a3c04338938b04ba14b468d85391a3e2c746148227058e0a0a68fc31d02ca19e442e881d271609745c94821858e1a544104d1b893a478268bc42110151cce0a4819e8b0f176c2c3449d893a1bb433f831d02ca14b4780895d0ce24e2c8ba801d05e207941ba81a1284a1144405449d893a009c399918a877b10541de47338a6e127439986791a2e18546d74d17a96a12544f14ce78bb618da231c40f0cf21b0c3bf828500fe09fc4238817281a17f41c8846329691cce399849d004e462a399c49d0e6614dc2998679108e067440b853923c235bc1138615050a50344d594b519c301fc1c8840f08c5337630a8c2899b71a3c3488c248e6714dc3994c9da74e427a636c68f0d222d0a60ac2270505301e30a8de70c0715ac3014b938ad62e1e30a86029617088c56f49e18d8251548ba47cba71614b40b287cb0a4512764f08027093a14e458c449d9616059418e8f010ce24e2c12e867d0a5a148c207849d1e1a193c10f828293c3059418e8f010ce24e2c12e8b0b0cfa14b4291840f13c21272585cb0b004e2e1629c8ba296ef046c04c81a296170c74296867902ca3c04338938b0f6e09740ed81a100fe1c9c29c8aca960b14b40b2831d0f6e076c291845103412b7e84f94d122c92b5e1138aa9a53a459241fc83f0c7d118e244846294fb0e6c2ec84bf1031244e2b686930c2616c612085b0895304b4098819e894312842544911844e532a21dc415087522466008b0123222df23fac39b1dd11a8e20a839d02421f843f38149104a43e49c5456f84460b1c4d044db873a0502264c7f51021087633c8fc282173df42c44083873a2062023c59900ae08b2013c21d008e009c5d5804723c1009e04180470a6e042c4de80270c120ea42f685990aee15d4489410b8a6e011c18e8b950cf6042a041c083004d1246240842a885f185453e4225a7921f02041c047010617242f382250dda2adc257842f170e2ee45d58b77082a429c2499107106618d2217d1f30c5214dc5c28b75175e2d1424886150482092c94642258106179c2e48047044a2adc357842f17722e54853844b8cf6530a217c2bb0c5210bc5cd8b710c2a12647878f56885f0aec314853716ea2ec427c861525a9089604185e7008e08945dc8b950cf61a8a112c4af057618a429b91ea8107011c0418533137a182411e8891074e08945dc8b95159a24445d5867b089643d442e87f10d8605243fa881d106a1dfc754840f085d089602382250a6e2e4a112c0470cf614dc5d88b7509321854a5a40838106011c5c38083008e0892041c047063a47845dc8b95175619ec04142258a6e2e12023c31d044a15bc26486ed156e011c0b28aa9144a136a554c66510f5011e023867d146f1b0c3c585370a7230846d98b14944b143c1788c6c93c714e468f49058d2e21ee17882d2899308942b78047043a1bb455b85ed0bce172433e87f1106a132433e8823892a3d5a264c4c91046126470c48238a6e336a264cce1099234ea30fc051034515be10e856f008e21ec30f88230cfa1fc443788350a6e18544f189051939278e7c38905180d277e65386151abd187e43d861f008d136e26d9175271e007401983b30b39263e4448598928318547c34905892a18ea448c9bd0a66182471c8f370b31187e33e87f110de14dc4828931058e187c66188911965187e7c385390c3e35b2498c539184124166a78ca71f8e4ec243dd1b3008d208e11286971c1215cc18e8609137a112c2cd815d068e208a3dbc347062115be2b786f38b921b8e33e85fa8adf087411285ed0bce1724023867d0fe21b8c2b7832f21851b8e43788350ade1a4437490b5070115be29b8c32899318647ca44878cfa0d9a230c13b1db1011e18e8225008e121c264856f0cfa1fc4431885d10de1ff440e861508c235ec10e867d0fe221bc616869105e21ba4169832722d9118618e8225008e121c3768ab70ade185433e87f110de345c60486910dd20c9c10e83131a52097423085170e5915be33e8b2d06ce30ea2aec8091065132611285c9090e1bb455b867d0fe220d42b884c91a65121e243867d0ade1fc4431885d10de1ff440e821d063a185468d8d7b0ab91a8e2e485fb8fe220d42b8c6150c6d15be24380470cfa089469986c310821dfc3f284c9043a2cb46ac831d09b619f46c384bf0ade09749ab8281043201fc2cd859d0db60e4448281a28adf19f41898327211913262e485ed1eae124c6844487808e132422580c5068e121a264c225008e19f42b78ab70c2a13222b7ca31089617242f387f11b3620d4265c6190c6d112e2998609063a2aa41d483af047a3a0a023c225063a05240b280470dda2adc78b844b0dda052433e87f110de1184616869105e2185437483272925118633e88630ffa132a225c67d10c61ff4230404782ca052433e844b10c61ff478b804708c1132e25f934f0a7e3482023c67d008e32fc8ae8c2c808f19f443187fd0fe221bc25f8ea9269e3fac68d86e3008d11866a68d17269e13146a1444b82ca19f41128ab70896132c3f8886f0c2a1324230855d997e3e1c61644618c2a19f40b2831d0c12218c3fe86c30efe1fc44378835137a052403c8ea9081e) (ReplayFast.packedGroup 6 0x12749a744ab9892336419784aa89b702f41a344c5966a089c5e244ab966e2f1c624919d19b111462428c8883d323040f443bd865e0d32141c39d165907a60f482830cba0b1433c80270a620c7436084510c1e1b843778d7b09560ef423184bf1dd20e7469f8c110ad61be21decb8f178e2b3c1de8bb2895719e46b38c1f1aa615ac37c86150cf214544d54463998e2c9c61a91872339114616280270a6211440f686ef08c613143e98b371b02089c25e84ab0736128c68a44c5804e243c2988d4b13e6362c33884da88c71bbc0f686790a622e745e38ba9169e15ac25e86950e02204449d84a316fd11461628463082635ec118856b28d108c633c84510462363c9af44139626359c60f84130ad635ba231c67916da2e745e38ba9169e15ac30a84bd0d1e1de2228cd71097a2b6a209cd4b1626359c60f8d53098a2e12141c80f004e199460a8283004e34d423184130bde11446628c33065e2c9226dc165146d118e6578b111736451c60e4451897e136a209cba7097a136a141c0270cca305401382c5050611442318d3508261dec11382c5162d118e2b586790d4634d42318b1515ba15fc25e87ca88c7089c231822722be2fe2351cd350d451dee25f856b0cf23ba4420839b15fa208456a4413897e15ac33c87f516e6104c59e46a38ad619e45cf8b4516ea12f434a93c712750a0e2b580270cca0b1433c85ef13be1dec351828315de2c2456c87cb904218544388f868d4719e42b589df0ef61bac3e585c90d6a14242ec86a28f97089c2b5867915be459460988110d1e1314380477b97222d7c5a08c6d0c2a13143bcd4771f0d1a8e2b58ce517ea13145bb45ef804e114618e85310d823e4c33881650a4a1144a4142d190260b422bfcaf314fa2bb226dc679219a0e6c44844638736357a0f4c1e9101e0c74231857f09b608c42f786a3135d17be29f8d268aff0c740b287ca88c7352c6c58d671a961a3c18e816506224e2c193825d180d07a66a0857f03d2118ca34457f88c6360466c853f1b262cdc0138531063a0594188938b064e09743bc81df034201fc695828088c7009c29885ef1b3615fc11886150a7e118c58f457f804e14c418e8b271ae21a3c30a8bb3044e1dec3748327061e09747a6860288c7118c866857f1a75366e18e816506224e2c193825d1016103c756882510e644fc6c7c68f0d2230aa2f7cd4b162617bc6c5c53f1aa5353e29890868bdf009c298831d02ca4e2c12e877903be202c0d0840f00fe17bc7564d178d2e345a6a0c02710ff1bac43f4d358dd614c47144d178dd61424680c5eb0d693056375850d1eb907a618e816503d11de618e91f9004e05948ba939b0ef12e162b58b778cf2345a596c39b19c52b6e33c8c3516ee46224dac1e70ac926be6b391291a7d136e6b884db1a5924469d28788901f0c7401385310d82183c7c944ab8cf2211c40b90cd281a359a251c4a708390a0e25f914e846312fc8a141538956128c0654027901e054c0138283046236648478d54901f054c0138283046236645da8d8b1ae50a0e01381530506203c5c28d010a723092407d08f1f1515e633b89ae82a715e40a98b2d1771054e0a982830af22b345a3868b1a6915e64da8283101e0b142bc8c1515b515e633c8910852f15e414b480f9a82203c6a78b2d965a089c8e182829a9f35040a9c153050535064078bb91a82203c1188bba901f14dc4074adb9b16340456d4d418c2a353a69ac56b1a6926d614189b50462363a4dac8c10505203e141880f1a82230633c88c0901f0a0c18e8165271626d440791b702a71a142b58152901f097440749b582ca09744da4d8f89ea27245c849b58a5a26d26a0c4f509f6350260ac4f509f62c22407c2270a5a059433c831d182a2104327880f21dd26d633c8847104a34344da8eac9abf4a74a064d17844e0b1c68b4d358bba4482141c2830462009c68fcd990a7235f2141c23105062cbc5dd822722be30f2141c2830462363a141c283058a19c433c891104623c0469a42839abe08c41418e630ad608c433c8d1f044e1b0c423878b102e14dc61a82c70d2244741704d1f846234d2141cd1f178e312411382829b1f14e458f4d7b8ce23c023e9c6150bb634ea141c52d02ca0b1c18e828304ba1f4a6afc2311abe2e726b7c679214a0b1c34887810e0212ec7804d5f9626089c8af8c1e9a9f175c69d4d4d8f6a1c7269dc6792985210e34588429a6b2ea429a8bb299c3444c4204a37946e1492264d43b09b91276264940c846308c424e8027186e3554118849d004e33845944d33a1c620ca670c67b10824e746d98bb497570cbc30a90de846312741188bb9187646145964b178cf2532a402c5ab100a150a231c67908c626aa55dc8cd22c908c6118849d17562c5c24e856b19c2308c5d082c7044e2aec16e4ce1893a08c429f8bab8ad62eac6b48c2d0d1e0b1c33c935f097a353258bc53f162d1dee2b5886f10e6204c3bd88270e165034142860119c218ea68dc32f1859345e34a8dcf213d2dde34a82c71b9d2c7604c823a946f14b40b2831d08462ddc87a42318a5a059433f8027063a08c4376895d1e02183c33881e983d247e41889175067e1de60128d17019508c60b2831d1e0219c48fc83e702ca0c747808671271608c412e8311064e14b451b866d0cc6127406481db219e0684291807f081e))) (q (ReplayFast.packedGroup 6 0x24e4a278f5907ea23ca11fc0f11d8a0244078850f1459024607885390a7a0244078823f120e27e44eb801313463bac42b87b310aa203442687e300c604fc0e5854f1eb212241fa8405113e0e440f284d7130e12ec59688f28123024429ec0f10a72221c078835d018a02ec4838a130a923d8429e8987058224e41a389bb0f5a0b1c3c28791272e093c7fa488786ba1c3c50980c501763d84160834713764ada29ecf61130e26ec1a7453ba2de139c963451b82ca19c4188423f81e214e400b80f1020e0d7405d8065004a241c4eb853d0a76409c7628f61047e152451f851b0d7615e62f682330582230228dc0c5017604d41a389bb058247a211fcf61018a01942bc8135002624e41a389bb23f64c2c939901b047e035428d4579818a0d1c4dd92dc86bb27e433188ed0a5a14840a48f0101e228c42bc854906ba221c4af944f0f2e1eac59648ed86ba15e427586ab80c64dc4a9e813e88c314b40b2831d08c115e61ae8579110e03c406280650e1e284c34b83471462281c19780131dae143c96e930b24e61aac2d49312910f03c429c89868af30d7444380f10af2261a443c8870d060d74476890b058e535c08381cb0d36018c7e2490b946203c2479c89f1e02258a476c6831f19221e07886830cc623b49a2884d10ae1e5c3d989070a6a242c4b8832911e63c0444381cf1f1925c65148f010a5a23cc29082cf12e128a69d488869377261c197893892774b842d692d891330594351c31d06211a8600989a2891f1e5c17e4393821e526217ec2c905f90d7624781b907260d744fc870f11321a8c16485130d06024435094d7109a03a460e83f50f2e1cfc9f18157289e24e244cc0f10e1e27e41c9835d0d06198c780889f14620b1c1fa809129ad1c3e29c80f0891f03c429c835d072624e44fc86830cc60b1c04886a10e1e213419c87830d463c0444f83f529310e4e0788539120d0d761ae8ec501e10d7607886ed12761aa428789f90caa198c0788ed7091e148451c8a292a3637b41ae839311320f4c990448f8cc21b6c247852b145216646f689bb06ba0e4c44c932093f303c429c853713f124ee49d8a2d80263b5a49dc0c50046005c51282f1089a28b449d4ed78a72268a762c539142528e641e80c500462574370832102d528c629c8938945b079408e4a2b9fb216b480349a78c32463a386c4bd0e1a1a723fac4e7000903c6a8280f0885f15cc03287f481e3004c4d3842f147228c451685d30026269c5188a2d0c32018c0788a2b0bda4664aaa933481e3004c4d38a31145a4a4ca8a80f0946301942f585c0885f28c42f0842e9d5b02444f984ed147138a62978e2881e31a3407847c788de1f1a3bdc09d0ef5145629685148e971bbc3a54dd98c1a37622a9c52d0aa5366e3058d9a9d3f19f47d44c078d82301a745c05d27f1065606f81949d0b06ac60e484987ca00fc03540058f8e0f649c18849002200147424e838cf63f2a735c2b70195398e087945c9c7301541d94e09872e1a249ca87e910aa3dca6f3c0e32891373e03b807d08cd2c5e4499023162e40e26a8c31d01820d1c6a84dcba7c61c526dfc32103da3a2a6ddc345038207140d04daf885a019a6cdc5770452166a10ac21504ed363e0b181190345362e92e824f20053606064842b00cd35c601a8161231909fe131827e9adf3ccc1a74ce585923392592c21f1649357e37392249a9f01e403d938a9a831b4c0d24d359f3209d2695c78f0341314e03e8c5295a30cbc1958ad099cb0cac17e4cc58dce4c922a9c1630aa53276370948b0341082602b8598808f19bc1048046991307143c74c69805e3a7a62ec83d0342069403c8c0701ea510c02a806718a70e1c01a44ff89fe318427e8c6889ff13ec27f4c33885a15d41c3859e983b03a40914adb95b62b3a603c033005e1afc3c793cf01922fe67aa806697b7460c5cfcd710a7236223c2c78505b92e1633e8dca96ef1a447884b5189ce50da596c32b069d2c961a693b718f12c5e1e8902a94fb1b9c9804779899e14b43bc85210852058c9c04821904229f258ac32b17952c461958bda961300ec0354b05843e095a27fc4ff18b92b7e10f8c7895bb32c41958c6a95b72d641318bc695b301446df4a7d98b60ce45f8496da4ce48bc127900c92bf257c4b684ed12c528d651a8b9109e62dc251bc1a50346076c3c749df813a42f24dac67d1dad26be1958c5292771aac35481290285230692690911fe50e2e16c838a8a37018428d4891989e0ce45f14821865e0cac5ee480f8f2221c207cc5311f2503de07b80f90ce5202e28786b48d0b1a146c747f58bce1a5c2e141e383c63e123e5d24d04a63fca3bdc5331cd51de6296851e8df30b241638bd48d4725b429c89628bdf32747c345c584824e5a2bfc6b325cd154e26785208957171441a446396760ce45a84231899a10a20f4c1e909d608c401384138a621bbc0f6855e846308c41f3c6791b7508c60f48d4109d6009c18e86c10462104c36786cd07ce154c2bf44138462009c298831d0d8217bc20986710cba145422386e08827009c5828d4e846312ac2b586a30826118c11882c70a7e30aa351cba90a7e2eca1f3c0270a620c740b286a30f6e19c428a807d07cd1a8e01381df0ac517be27580270a6226d22bfc0270a620c740b281a10892202a292d54505b914560b28524893b) (q (ReplayFast.packedGroup 6 0x99c9ed423d8c1208f41d48dce810317244a6808128ea020403d80790b9222140a88fdf062a0d544ab866505a6293a442d4bb010113a603b807b0c16238a040c4e90102030403d80790b920d1c13689570cca21ec52744e9810200ac2e493f5018201ec03c848d04d9020644285c90102252c4a9899b12ee13a44be83291fe913a603d8079062613a436e897292ef22144cd895300f600ac03c85c9149e0924520897712fa0c5c18989230cde1b742cd8dc984323cea4bbc977065216a47ed494b910a02042e4894b1b92255c4ca4dc98056292e2b98697224d29066f085a91b91252e4428a411296255e0618631005609244ab8fc69297030c318894b14961854197901c9483030c3168f2a92ef01ec03c8fef1fa23ee24abc5a912ad25cea4894fe810301dc03d902f0102182c18f82a4929b02e401080c101863c3c48cc62d0b81238e18d82a4891b199424644e980f601e418b84e922a522164428fc5018217244a689570b522904527894b149625cc471887b068d238e48c8fdf230a238a4b9c0c1069225ca4abc0c30c5e25da493c2f712ae0cbc49349778056092403e8fe100f63f547f385a514952536332802b0492030403d807904da0c5c4b9894d149625dc2d483391fb525cea64802b0492030c03d86311e2e3eb47ea85a912960ce44b94fd59faa17f47f34fad9fda17f480e4f178056092403e90171f5a3f8478b82e712953f4e0bc81d2910b3f4c2e4869701862214921502f80f601e442d4fdf80f601e418d831290b70c6418945ff90b617fc4404fd38bb6291a7e8c2f720293f1601593f51fbe00647e24fc7a05e169c7ef4fc584a208cc7e84ef58c123bd27dac03300620b627aac6090b31237e23484650722103c46f4d79863635e4137920a9af300d40b4918c94230a9c06e80a0859b17645084109859a042416f4d438d02438a086c10d0cfe350c7aa8b909a873f146bc84d50d0219fc6a18d7d04461a0433f937f1af9350e08684fb1a8535e6340867f1f6a352a254c0d71e0508060fb820105b90436254810d03ce3f146bc84d521ca3f1a7e1c2231ac135e608684a903ce3f4c7e28d789f6b35148528fb49af3430c609468b8d16517c84f410d895207bc27581070cfe04341798142821b12a40f38fc50d0219fc33a813117222e8c5d48a6709aa13f40868f1916e63c9c6eb83fd1e363c8c23780d700d61c4c37e8d79078d3d564e48ba0976b2f041108ace959b2ed41108acc895313ac36b86cd0abe12a2703c0571c0e0eda254c10709d604fc7aa84a9216a3f0c33f89c8895313ac083813f09523d569f28f549653088c10f8b28895312a485a84d51fa63f1c345822326b14396111937e895342d408784eb020e04fc0a386d70db24f942548a72a1c70a4c11750df8c9e0b7285acfc5214a42d2861c68b0d3e21343c190a5213d42d65c886811a8a19fc7da8d4aa14f1a0433f85f8a14b1a046a282231721424637e87eea11b1a046aa822317291fde3fb88429db3112406f8ed8a10f4f1c2c04059835e016283ac545096941ae22783b8a04f115c74e4f37821e2e3a6bcc5692981350e340867f0cea350c6bc8d7309aa3cdc6bb4feb81ae21227e9c67f1fa53f1e3408fc717453f4e5d4867f1a96043c5554fcb9572043c6ad4fc7821e2a927e2c6810cfe17842ed8d7c9f872a8c5d0810f1a853eae89f942322c916c634985b09f5349a48bd82e725bd2c169df8b04901320243c04a0d8c26283446b4f999472171a2bfc57f263d3e5613783149f1b182c2cd4f8b892618fa7c2d00124b2093c9114f7d80b63df2165c2cb05bd3df602e80611f553dde36d86dd03413dd6019802b004a007418e920a9ee3081474d4f65809e3d2a5fccbf9070e019a51ec68b1479168630485a09ec301ec6f34f558db21b5c0cf4f4da5b216a492e4c5998b20ce45f646479e9a209430086470c861c427a6c873108e19043744f378bae44ba78bcf1724fe16949434f178b52169c9954f118bc23c42570c21f04422f02562cac51692087c5704ac5844608845624f118bb6174c6d14f0f910a032a786c03d00d53be607681228417082c74d4eef81da055a775c32103413b7e289816c9db312042594ed782e2126a762c37d08ea0f12716c03900d537b605e80c90965372e039807120e50e2e01980310715371e3758564965b29dc1208ab4947f15cc2f3859a947308349fa487590ea370a395ceb70c5d08d602b872b046928c602b8234945b19b429048018a86055c9f1880094531864466936e9423124c1cc88ad8c6a22b42c04a0d886618d24fcc6771b7126ee77c8600934311247b249718dd6142435a49638f964ac24afc5ad0b4e4bca485c31d06221974189807b13ca18349cf48f3837a01e407193c491db06f40b546ff86f6012c37f48a9831605b244fc03b01d605dc06a81571b9601aa443c47b1421210e23a837d07851c3e07581a902ad10de1f484371c5914f62a481af1151123e240844907eb028400f8428822b00ec08a435d891e1eaa11fc22313410246387823f012213ac483835d020e3bac4268783293224e21aec091047e0d7427589871dd6215c3d989bb06990d761ae8091047e241c4fc84eb13ae221c4218eeb1eb221341fa8797113e14f429681e51b8d210e03284bb0cda170c50386771272210c2b68a0c910f17244e5453d8292) (ReplayFast.packedGroup 6 0x39c2dd90471c96413438c875f0e261dc40928e471c9e4dac1a582792082523443281ad05ea40fc58a81d08c4f0354035420f841e06ec0d7904d20820d965699478841f11f4157807306ca189c2d6820e8c4f01cc157847d00c2069c0e494b10dea1c4c1ec884486cb01840d381c929621bd438983d90b462112107c24b20890496092905083af1f7c24f41a781ae3db2092c12520aa083c822805f034e032423781d7207a071c0e181bf209a40fc82082b100e20364a0a94111eda0f641b2862709c2415c381905b0f7e0f14129837920b20ffc8274703824a41547b683d9041e411402f81d7207a06fc82080d908de070c81f8071034e071c82682b1282a1c5ca0885ad000f01ac00383c48c4f083c82281d7207a071c82682b1034e070c81f8071024a41540df904101b2017c7b683d908de5054a0886270e6216b4381905a8e630f14127825306f2410c82590591be6413a381c0c90f7d0d96107904503ae40f40e3904d0562069c0e1903f00e2049482a81bf2082036402f8f6d07b211bca0a941101920d92313c12520aa075c81e81bf2082152c82b856307aa138467a4365878e21f439841d789ce049482a81d7208211bc06c80051ed9075e092905508de083c82281bd03823db481f904d01ae139c42f41259eda0494826904b1c964122092c36520b2083c82281a7019202f41588125207a070c0df903f208201c406a90490c4e1c0c3ac81d68e07083c822805f034e1bd423d90508c4f0d2c72341d783ae15142a484b70802415a092c20f208a0b9c0d38627024a139c8284627841e411417381a701921d149c18703049e410c824904b1c9e4dac1439041208e035403981ff07f2189c398c5a30c5e416a2ddc2871c9d0d9610782532089084e1098276841f02f482482c1209641241b18355041e4102108c4011d9d083e39890591eda035482681a7019202f402d8df91bee52449fa8a390496412c821801d0066084410790470b4616ec2dc867320a2416c824847d15ce3a2438b904f1e1a0f2c1ec90551c8e54bc1d98365057a4d4c25b47318e623db262cc28705791cc63988255040a410a62bc4e720792f660e3812897af524482141278dce416a007c1b700ba0b9c0059415285e50d400782448017002400581269483139c5204b1582ea05aa573c073055a5052310c2ab209218848234a0b836a282a568c20f041a081414f831b061e388c106820506360a9c30686db041e0c5414f90470b4600cc0178065034a05b42898ad120aa03947ee8f0f20a6120c094905b207a17f4273944695a30834017904104f2411c17a81f508de0364573905b055e2b42573c20520861c7c82c82551ed92b4e1aa904a95a30184039948d283e529c0d58a41825240f2518c3632095282e81e93e5207d16de1498ad88b6b16dc2da49fd8646024c0d249ab869a4edc4f8499b9336408c1ec931e93370f341e99034931b26345f5833918ad2636197832b17ad25f662c832f06562f624bbcad115a60ce4573496b8a8e452a4abcbe9067231523a4c31b0e91254e6588a95021e2db21c1c681070521167018844929b015c1dc494b819e525a49fc04d02392396028868111c9249e02a811c91cb0e1c83548e38cfe239447184ed09ea2e72471c8e50cfe238c84648e58d0219fc472908d09e2088c6cc48e58d0219fc27684f51f85238e2788bba918f19fc1798f269093035c78688491d61004600883c2917b22f49189269049e403a45ec8bd04a609447e748bda42609547ec48858a1a1ad23a4c315038a0c3a382d0b91ef2094c84c463991ca3efa023c047045d149e195832f17a9099e7c2852704ce3f32318c32f1629149e7c2825504a23f5a274c3b7006628c2220c01d00660eda1abc32b26c90ae608790ca80431784010426d8cf226aa0a5c60d26c50206043844080430204010814a829b51ac87040c1a106466c0bd90ea8043008406080c301723c3c0a6801900560d1c1368fdf057213a2136c2530042030406180b91e1e053403e802b00f2172413685270a464d1c294863106ae52ec92d85a524a10d5e4638a0a84db053401080c1018602e47878253068e01f403d807904da469c92492470a2e25ac4c68329127d09b60a680210182030c05c8f0f04a6532403c83471d2e016c03e807700da09b48d791ad20e244e48d5847707be033c27382ad0e0a210a136d4c9029a03041a382530042030c05c8f0f00fa249c937915b24da145c27389fc829b17240a68357060205420a6c0210182030c05c85c91e1e006403d802b00f240bc136866505a60d540a684e9845a099e12982552421053603b801900f600ac14f84e90465052e06180c1004202e403d80790b92052c133890f029a25f401383151e1e123431c414d8102095445a8922829702041298255029625f40a682678186030401080b90b923c3c17982658582258a0a6c923205e254c19382c70d2236c20a5ca530102094c01593f505ea22f4040805b018201dc0368079110a05343a4847506fa238c132826712a60d5c1a0899b065242748d580cf0072052a471c07700f601e48d3909702f205ec8eb813521f51d2603e807700f2428c3a491ae829b01dc03c90a1235a05e40bd91df026a44020a5c14b029a4f6a442c05b00fa01dc036807b00f2498c84d91a924c2491406780390296053423a837d04ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160a43ec8150b61160e33e88470d86205c3c590df0b05217e3318f90908b13d4891400588de00123fac1ab03a5149616485248f9b0ea42d047bf805e00cc86e8ef5076d14065bc83c396de0e745b840b38dde2572056c5010fde1f3437e875d078602cc05681d28ee31f0438a83c3015a01aa213c481084d1d361f4853d2862189a08ac0eb02291d1623b94028e630684026819e8e1b014c02781a28e0716642ba8fb282db03d40de816c8df701340504395935e2f92093c395024d1616111858505c515562ed8619119a155234ac4950c6918ae33e93648bbb1a542ee84f10e191886191819e8b0b53442c245ff80a6050a2ddc4890ac516d62408449085516ce36786dd06d916ae6b685391b09135e1e085b288f31bbc1908f0487fb266c1f2902a87f3172c2b488ac86cb173c5e1433d8c16167a146c32302c24e2c146819a85db138c17643258722103c3bd430389e20c0a182c11924310c0e25e839d09ad0ba630680268557119c121c0df013d084630689de841f11c40dd86f483ff113c8d141c981ea22a20d9c32106e1069e3688d4082d703647224127860a0ba2092c0d50fe903be06e8289057902be22794588017412400580af01ca11c482a400b801640f405780cd1eda412407280e120aa41048288c570009002e0058125025102c624081a6815f41240ff81c920b237e46fb905102d603bc058905b0582049c1fe904f06f23db41fe904f007e0f2c23e83c529621c6c05740e78966039c25b860d12b1069e1fe833c81df05ac82881ff024a41541079053034e411c03d87a31e5a41141088063207a3db40d980ef05620d920d9c1ab036e06ca0d3d05103fe3db482a820f20a60b0412190450556069c50580ee848705ac09280651e1d083e82a820f0581084609291b10f45083e0b5812500fa3cb48229051041e18b482d41a788de3db40d3805b20960d54826832505ce2b9ca1a83f8841f11bc7b683d9034e07fc02d82b3049e410c825836306aa410482681ad18b2411c2dd8ae72822001a0b5d05102d60b0415e846b03fe07247b68211208a28c482080d506064154107905b090a090c829941100ea236c1b2cad32099083e7b6824f20860a1c107904686073db4518904101aa11ac063805b0016049405884810c42416c82981af00ea5054a088a4108f1090e7b680b1090a16ac82a4211857a1b7c36d81f994725244153416ba0a20af42358f6d00b6002c092827904221b74160828b052a411c821807303f2093c822904b26d60d5482081a5209a03540d682ad28c2092c9fa877715a221940b54211858237e46fb8e37209506ce0d9904c815f189c05741ff83ee41142d190510b5a18a482d41f78b46092a0e4cf6d04a609545eb904483670d6c820416b82d640fa0b9c46f079a3732058c0b12091056e0718483042102c682c84831bf237dc0728e750162049e25980e7209603fe0728e471c6e183415e40b18b7241147b683cb07fa413c01f904b26d6410406a862703fe02c2073c4b30a5e12da057ca31208100a60d79432801f0394a24400ba0a211ec00581732089002e07f903d00160b9c007904c80174144093905b0b5a03fc81e81b909ce02bc0738303001650ba007c00f208241248288029207e03fc81e80af01ce412c1aa93dd208e01cc0ad80d51ed9056e0dc8242801f4124828812720b616b407f903d001e069c181905505ce06cc826400fa0a2049c82d85ad209203fc81e84e7015e003c1b2904c824f03fc81e81b920a2139c05780e70df64eec014903f006200bc0398075208e414c242827702d23cf2014d049024e416c07f903d00e2414405780230052049437d815b0196039482a846f16a1056e093905b01fe40f40d8807120a20174057846b090a120c0e4905320aa52c41be84e703ee0f0a093d05102e641142d680ff207a039c0118029024a049c06681a70606032c82a904905ce1204826904b20a60d546e985fe824f412407f903d02e64114093904b05ce4134828847d036202bc038805d039252c4a5393e30b5a039c018812506aa0d0417a815b0a263db41608e47017e415479e85ab9c1a414a093d05108fa049a181d05101fe40f407380230052049406681a70196415424088a320a5049e07f903d00e206c407380af1d1503fe0148023024a049c06580ff209a412c824835509b506ce725904a824f02fc07f904d20922b4c16040ff81f640fc07e80e7005e0c9c09381b30e9e03fc242830281ff049c0b9904501fe03f46fc8df70b5616d482c82531ed916ae31581268607414c44082f7060506ce09380fb207e06cc03880af02e6411402f86fb0b5600a4011812508d6032c238905501ca412237dc0230052049406681a70196120c82a4303a08e09dc5018270815f00bc9fa80ae83ef0f647b640af8062006c0118029208a0ac4155904d2092411c7b680af21ea0c2c181835f0163093c82140afa08a41240928029015e0ac4826802301960aac823802f04ea0adc1a040afa08a0ac4826812506920acc82d848520a641441be80230556411c82482b1209a02c405780e70062006c01482f521ea0c2c181903f11021d341af904303ee1bec01e8f6c8c430acc82d8125090618822ddc05f208e01cc38986f520960c9682681b7207a06b4098904083ff1c5472583fd209a414482782b106f216ec82381ff064a) (q (ReplayFast.packedGroup 6 0x17ac8d886ab0a1603c4a7d8d628d570994032806324ae45bc17393648283215420483910d56345c0a08a1290ab19ec132850f0a1603c4a7d90608ed3047409f40c7818e17561798094818f024468b89491272142c05d82c1018e018c30c862f0ed115e659c8095812a09942bc85d501e2275c422884d0f06018c42a813d020e240ca4c893490ab072c07889d728e221122bcc929012b15e404a891f10aa03c42eac5d50a1613f242ac855012a241a42ac4fb00c6448c25e884d0fc6136408394bf097a13ec891884d0fc613649cc8049020e21544068545012a031405d80630a9e25fc7f58715279204f40f9817510ee044c07480eb20c6061c89e40958baa253c04881070a1602524c1c1af03a525fe0318fa709ce401a27ec06309f9253e13285790baa253c0318f83028913f627e8144929f13ac7ac8a130a1603c49b487eb0f1652644a749298af227ca2eac9290baa041c2bc8fa500c623f452e814509d63d62494c1cb0af23e940098265125a13dca38934489fb079c6e944f7925213f427b89d69253268c278899e8eeb3f0c91445798eea15e483248f98d2e1ae22bcc5790bd6031c31780bb05821dd44a4861925651dd613280c5068e02ec160832f254d1da68b892cb09ca4b522bcc769018a0d1c13280130af2019449689ad065e10bc7bc8f4d136115e69258013125a26c42e58f7884cb25fc4c180bb00ca005c0128265133215e43b4c775012109961328993130602ec03282c10ed2230442682190f0624a484f88f884cb3f144c180bb00ca09927e2c0bb002e00942f482c10466260c03288c09f8716b49194f7980ca018c7d449a78c2618d24c1c9830121261e7bc917e9307260c4c38b391331261e4bf80c700c6345c28489930c5e18644c3933309ce465a4c1c97f018e018c4c389831332345c4c9862f09c2138c4d34983930e13c44c1461f80aa187a594c5d325ad2b36489855d0c6d05562f681550bda1ad4330859c824b4bcc23d92f323ea4bec8bd8125201d05365948acc818303040a64b89971205ec0bc90f29713002c0bb90888a0314045cb839717110306060817d02ee41ba7dfc77f04fd0d4e2ed83529f7b1b9c9874fb980de01d483e46478c2a191a7d6c47d078d3e4618d830e9f0b0e744734f7989ce138c9854f7389c245da4b5cf730a9225aa7b9d1930a9645327aec4cf1eb93db60f385310c413d762668034820b19b408241c1838207ca7add2ab09ca459a7a8c3bf124e167a22ec45d1d393cb602782329e5719f40878f449e2f12142144d3789c627f268cccdf1a320e6c69b4f0f817a032425b4f058866180277cc319061d3bb6993929f0bfa4c724afd30312be49a250ec19b143a33fa767c0e5096d3ac6039806f215d399e6a08e6710853a5e9df825a9c971384271917c8b7f199433785be9c8b02743068fb28a4b088c2ed852486bb05241ae48a38bb6228a1a7c8cd069d38b6a1d89d49c5319e48974e09892a18fa3b4c6870ed1380e2f494fe9bf315cc19e435d86ba0d3a6fbc6df0da6156a6f9c8751731378630a8e709ba7005c0118dd29b9b04c42af498f9b36263a59cc69b05e529b659c8a6d021e2f3a0a7cdcd029d374e08e81429b9b0cac6e64dcfa726249a6e6c33914dd0a5e197832b1671041608282969b9719ec33e8b5e9b630b24554c223155136a6a1d82e09ae3199432e866b0ce2084a6a8c0fd17b12e9e0d48ba6913f06a444f474d807e1d32247c0df091d1de6017877897af1b045eb41e98afa07a26a0c47529c134d60728a4097871bb45e14d3380ee4ed25e3c0cf1c59268624089a0910f1384443470f82ee1c3a016c02d178d05b60c2816c9a1b01bc6e54cff83864f0a679c0df204d317618e8d7098af19f486c477980361de25ebc6cb18b92f1e00c8d50894714bc2514bbf8a3a3ef25dcccf30a7233fa06dc0db1d392ec633b867d176507f606d81fc974f03447e949fd83623be24cdc30b017a322469a80f513f90ff61fe899b07ba0f541e7902087fb0ff45d383e907c240a25d3d31507de407a1fec3fd262d2e6ea6c92ee811b073c0464b8d804e2df630689e496d715f42f84b4d8c3239c21b2c3651a1a2ee24b9c69712e6376a573c19d0509215e2f5830090a7079c298850d1b8d1ccea03869e8bbf041c399436586ca1baca698bc686cb2e9c2ef8b6b06ca2f5c5d88853178e14342af81cb107d0d965738b8d10ae2f1c8e783650bae1e545df485795ce2e3471485e316f9214e2ef8b6b169a2e6c42b87b30779177e3478ae7171a2f5c5d881ef0abe128c275850d16fa2f1c2ef8f731ea2214a5cdc68f15ce2e345eb8b9b0ab6129c5be84f71ee52e6e275850b1ee62df2573cb9b18ae2dac5eb867b15ce157c0e586c30f663d6c1a74c5797ae07bc2af8ae717352f5e294946c97871a5c7ae4bb1978614bc5c68bb1174d2f0e244855b09d6142c2868b7d178e2e1485d4bb18912124c5be850b0ab614a429f8bb096a3183477145b18ad216c258ac681275d2b9e275850b0a1a2df45e38e09174d0ff61fe932c953f17ac54f4ad38c2a18646d34ad18a56182421183a708cd290624184b6926f021c9aa828485a318541688936946334cc31a4a0b8c320fe24efc5571b51244e2e98912905743a4415495d844643a431248db8cf63bb2466d3ab05d522b61978874915319dca3348a38446) (ReplayFast.packedGroup 6 0x2e6e5cd8cef29d6402a708cef525d135de5ff85cb17f934262f3830099df516c1e690049487290c67d8cef09da3422521ca431c2213bc6bb4a439486356277ad00d07a64bc2718c39b021638c2773d2fb20160fac97345818cf6211c40b839b0b0219348664ead86ea0dbc72483489d031afc2968b149cff129c7c04e738722239a735c07b00ee52f2516c52d02ca28b271fc07b00ee0a9a509cb9116e20f045cc44f594262e4427a8b949c3b15ac8434dff8c1253e42d04ded8baa0cf26f3c223213d374e2ca88509b5351e42f74d7984ee0a9a6b8c24116d133d64288733042131761118221158d314e24c89a6911718649804437819e10da0a0c88b02811efe01587be800b035400245dd936e1772011c1c50045063e296818e8ef300c43bc4bd78d922f5a4dbc575136d2ee60388fb886130c246b842ed8d1e0bb2442c6eb110910de0228436900306d440049738bce25ca381c6090e050a3616b828c8f7f00743df416b835e05aa37fc0750dfd21167ef88448fdb46043f64b39803e026c02a8fb28b7f50fc2df4ad783da14c46df80f51dd5203e407913e94bb1b3c36982a0949b0a4c9de4a07828a281c5ec4a418a161bbca394a3d8dde07bc2514a2983de051a509c4fb1ff5281e0a380f30289264e8c58992940b058401a49f9a11e43c22d5c5ab0a6e39fa4f9c2c7057124a634d892893d704e46df49e783da009a4ebc323162926de1d38f549367013c02981a4897314c437784b88027004c28f49b18c1625624d1c033134522263058888934700c400f93b30c16268a4d6d3e91481268e01085c90baa20f42cc41f3817e03240f9499f882a42524cec10f11b5266629486e0932744946c14275806609d24c7c7410ab125fe28f86d70ce525be15a92b692bb0a8479682a4929f38fc0a249498a52157a49ccc79276e521a49ac4bd021e36a426c492d8c2a1a52494c35313f1247e7998db6920f14bc2b24903977214dc29f8cf491ff0c8c47ec09d0a660682310c1cb0c4106ce37781ed036523ce437913e8c6318c45ef86310672312a408c6792981180e408881d0c050ca66328c970652300a468c2c915ad232e2b4895c91731e3c77548b1a932041c856921886070c8c181433b86760a82447c1c523b9029606e80a48027004c7ae410580260412444c013131d1efe00987be909b004c9e9400f8026003a422c0131af120f60098ee68fdf004c7b047ed8026482a3f1c0131cd51e8e0098de68edb004c4794769802631720f1c01303c51cce0098c528d43004c70e41538026054a250c01309411a1e00990f48bbb004c77a45d5802622222e7c01311fd171600987a28b77004ca0545858026505a0f5c01303d5032e00980ca895b004c2564035802600d22bcd11f09ce436a28dc827103d14560e7835089fb072c2dd44f7844e3caa217c013019237b44d943f98c1a3eba141c28322c90c0e306809d054d0a0e7df881a84cb0c7428d851483b30e741fc41d599e20a0c687418f863a3c720a0c0130fda3c041378f5c804b18249b94023861605ba009c02500260bc401140918b9628a2011c01300460242078c4bd11b5018e97892670b5a4c0200bc6ef06425072009c0171f4a018c00b84f7002629744d19123109a1f8c3c18013004a07bc377883d11fa24b48338db3111e232c1908531162a26b418185dd1f122672031c017004a018c078818f1d5a1444009884514ba213425e87e309b2041c0a0813e831f005c350414183ca4902091c46f1d11031e12085d3031d005e00b80908153076405481d4802f142c0128413002d008e28684fc802f00940118017023a25ba05dc5cf01750316087858481771a1c06340958c260d92032c8130f06437c3124025818a004c2bc89b7125a02ec0328095004a0b041334025802624b447e82c704ca005c01282190466427c217878113621e342e2409591fa004c00b80250b92268c04a82190466427c217878713621db499f4095812a1acc00982650176019403182c10246088c4d6842f116226c2091c06500c645446ff82e72421031e3098732818b031410c8141018e09948a28902818b025459c81410baa03140318023002e27cc2878768818b17540a080c704ca031405d81f30a8a025409d81cb06a21eb44278a3d13e622e409189ea8bab050403287ef2a42175445c890311a24a6c10f92108fdf15e40a080bb00ca240c4f987ef11720b044f3929b24e922e62f5924a8fdf20f429d80908bdf0c8c04e860d055114ee191860b01f105062f78141012a02ec16082f30a1e21fc03180f109da14ea355c4e722dd17be2bc80c704ca02ec0328a130582241c35582672496086450386190bdd1aae4838065002e00942f585ed24a628141199274828315e406380c50176018c011801702821aac287811d027e07cc2a28123802e008c08e80bb0582004c0328123048243f2091c8b900ca018c12091571fae495c074803b0a0a1fbc3f9873d0e32048c48bc0a900d522e6032806311611aae04a86ab0276284c05d806500c60b04458c24122ae494427292568d57099445c891f00c6008c00b8e81023a03c4285813e8283031c0a084eb0d56175242ad3cb13f91aae13280c50176018c0118017023a04fc0e581f31a2e22c47398916828302ec0118017028222c4526850f0582047448b810f2221050633d82650282))) (q (ReplayFast.packedGroup 6 0x6cc0f6853106420684377829305320c1c45c8fbf0bed0c1e6d18f110be240741118ebb09710b0e5e281ed0a620c840cf810728ba1e1c0ce81b30342037439886ef0586131458a809d1b460c1c29244c580fe2cd40518285204613146d1501785e22a7a7ebc4430761395e06a8de89ca71a042cf86c70ce5392e8198a7e930f392c4c34dd5971e087c5834d4d89c20f3c44387c50fe614123a2c039019e1d146a6808a99f7172c5b34ce18cf23f5a5dac00f0ac129865308ace936708bc0198eba90db26cc1164451937a33ea019c03308a11cce7248e5688a32b84599403384462ed200fc2f90d7e1b042288dd519c2007c333865f006200cc2ac87410e662afc2e38ef515020f441e787a510da2f4a6eac03327e9338601993f50d7e1b046708451a88250fc9f4845100cd3386333865f04e6171c1c046778cee338484240858dd6021267ec6971ba933ee304883d1ca61da267cc26f137a054c67a4cf78a7e1a2a62ec52f0abd2fde29c868a96e71a5c80b4b058ae6179c34b94910b851a2e3458b7295fb174c1208b051b651a2e67d868b19f2184c56fc67d0ba6530a345c68b19ee228c5b94a4ba6ca4f549ab468b8d162bf45fb848716e51a2e34585e729a633f2345cbf70ae63e346cd821916e61a2c5258cfc8d171784345480f8c9e1892175c691101e0baa13fc21f04fe1d9c56f4b6b89b60b023ddc3d900151c8611582290069002e005806a873f409c963437980c201d423a941482e710e41e687210f7650441bc8173073e168c5b54af798ba2d9c10f8af6a07b1b4c36782bb28fa171415350098bce3e32587cb0f043e2e5a232c07700fa11927dbd0090a2e3eda4c9cbdb07ce264a81dc67d0c8e2174a16851719c940e610f88b49f17178c7c550378686019a81ac6ef20471a048115033821e307a7a2c67d1e8920264898809293140ae236843310c1004639e86fd09ce11ec0088188a053302c1978ca0a04f138c270916a84c31b041a182c304c22afa7e4d20324120f4c7e443b780360eda811c60926a1408623d9260a03b17c478887a4a02f179c35b4ffb9c8e234a155c2ab095d3fc6a3c82a8860b26dc1828fee97132e248cf8b8928fe439a7f7cd9b006a08ac2ee4fed8d7e14ac1fc4fe78c2639c24cec4ef13393f8e25383a9080d225e2e888969fc315b4a5b4fdf8ba61864a614fdd8cf619f45b84fdb8a66182464e47a18a661e827ebc67b0cfa2e5a7eac0210ae13f4e3148ad325ad3f4678885f124453f3e561810f1acd2986589810f14c126ee111822115910c9616883251375180e30a8602843b088c10e4e31844638c27e6d0cd0c9a2042741ce83095d134e33c839b09a53f1e36786dd06e92e061cd8b809a330c840f28b1c8487013c12149c9977627245ce4ae78afa34641ce8ae6928b19e44a24fc58c2a0d927e1c26f1ee9384e2a883be883b14c40f3841c8f2f1e0c3cb82fc813314cc04c8e12875714cc04c83aa9f0b05849c54f33827604e490c4945908225147994eeb8a660c8411d8eeb0232322272cc34906dd35ee1ff840110a12c7608d8b1c8bbf00cc72c42fda8ba177c17e48999af622627a8d09f06c93a0633c8840926b0b1c49a4c338cf21fc23c6c10f1a890bb63c682ec95cf0e6467645b18b9a16c24cdc67b1f0925fe35f897e8047266c01148978c32225a4d7c321135d2b5e1918e8080271ccc00949ef81ee3d4245cc6810b36199c370469d9866019a324c1ed0a622b5c45c463185f24fac2ac45e9821e19244f7869c8993043c2648392898317a426042b395ce1e1a130c3950c620f044be41bf856609820a3c147028606fc0944fc187fe14427dfc41308021d2a4ccc6ef13313eee68e80871625362e6c592249f73094c92b4fb381be0a7a7d2ce470a3a0842301c60322c93e6e6428c6b09da31d27c4c5d31b393e0e2ed8d60949b013c5264f81882a146a082c66f0209146e46b851b12253b3e58f80871a4d391612582669a3709241334bcf8a6639122c0c5d90b0107565e781d4893b0e7424e49579f3e1482293c52712ad338e68d8cbe989b345467184151a052f866268be11d9d3136982901307ba4c1a5f0c3e9079e40525e6cbcd06720cbc6264bcd979a0cac5f04e9583e63cfa741cfbb08cd34e630a8e94935f1afc89b44d3908e3a0c866881709a50e561ca8339135e3142508ca1105412f3e7c08d391ac12246448832b065e2f3a69cc397073634e27c0c399073634727bcd33d1f013d662948fe293331afc4cc4f338cf23f02767d01b07a64c2a5fcc6c90d7e1b1c0338bf91eb12c5e2fc8b169a5739f476747d1835206ac24d82370fa12c5e1a987a487d714cc22b8f0f1a550f86043828487b70f841ed83ea91272c5c449954d1e650f861f58f7907d20f8481b4f79a04a0fbc99043b780620eda1f5cf7907d60f8c1f2903887d740d41f593369f03338c24a8d0a9c233e047ec48f98dda23e22d4cf9b1c2116962d285a70b524bd22d2d2610b4a49aa7c0d26107b249927bcd323263e0fc4811400589ce0012274c59509d13d86909909b04f649127aeca0706dd3d66234842a9eab3c3c1a44f4d850e4e32005c03b0072002a2fed0331fe217f481d4f33912654c278ed335265217f49514ef596462a041e68abe9dcf3b9c77a83f107c6401277ad00f07ca4baa677cd7d0a7e3632518c6151461) (q (ReplayFast.packedGroup 6 0x5d40bc8a232351188622b8443213611f4931461ba7da210a2c8c3b70c3603cc8ac92611d8e3b2431092670a223f6431280f70b1a164445e46258d5249a41ef83810c5249aa310c4e50c3b1a2c1ee8fd88c373b1c764857301ee1a5c50c8fe48bbb03342dec481096911fe848850288fb0f741f5446d93fa46a2232c3dd09ca0fae3fb8bc6864b186c93543058c6649aa141c595118108f60999158842b139c930420d8a9a3afc31341bf88da498a066c1bf24ca03342a591db01c24932066d261042a033484d41ad82564562066cfd9035a06fc9328471041a033411e87dd093e10c421a843924c6497c1c38f16835b49ac92680e100c218740d6423d841a1c5c5e341ada3b601bc0df9265041a05ac38981ac845306b484d421581ba4932109c3d524c108461f28fd8841b06fc70841ff8b2a381a0dfc0e5249906b65e38fd883470c2c922415fa7ca4562003c46f01ae127c3ee94110e2e001a0a2ce431c821b820a1c56b013a237c2448324820708842ed8282820318a498140ff8346097476a40e78d664b1a061c2232289019e34b86b480bf0cac81d40438cce182c02189b70b320ea435f86670cbe1e944c784431e7a2afc591848507ae16f41c082728087019c02182870ab1010e3608067145e008c36586bf0cd6199c32f86690862182c13c8e531dae282452d805f01860aa43e187410086110c4d28b2304e606d40df40c385121562033c6671bb21b2c35f80230c16019c15393e70eca07fc3a040b98fa2201a033c02300ce023ea10855880cf165436586c9004610c430582a508d2513413987c3157e2a0476b815900c211f402282af10ce1ca440340238d020c8c04e802300ce486447e80f5011e2df40a58ad71fb6322460380c917f209dc7fd408f80ce486419188fd01ea008c05c830311a608ac04740b981721b140339219064623f407a8079013a1a040618721074e2b443bd89cf061a3dec9fd40c380ce486419188fd01ea01e401185ef018626f441e833d074e00d413780e6818717bc191806711fa02e436280230d0205947d282128173019c90c832311fa03d403c80230cc2376405c80c30bba0cf435283a7006a09bc1068ea529a620841798d8a81cf51f43c740c38172019c90c832311fa03d403c809d0e420e9c568877b01863dec3c740c380ce486419188fd01ea01e439089b70d4a027456880b90046057467c86f0817319846ec806724320c8c47e80f500460c0c469808f8452391c67a40678046027429983230c16019c4288465074e023c0d18da90e4205847d0947911a5023e305806710a20e9c29984650232023a033c1e70186008c05c80e70172079c0618d9b00ce3fba061c5330479019e05c80ff03b6008c04e85330646182c3408119034603ec0b0810302c604046bc8345179e4d9c03385910f4219cc06186a7028503fe05c80ff0187079c299823d00460274191860b026a068c6d4872101860584723821511a503fe05c80ff03ce14cc11e809d06463fbc08c81a302c603ec5e781430752144207fc02303ce14cc11e80b901cf36a4061c09d0a660c8c2ca87211b1e2f3a05cc1e70046027429983230d0200c44db83a715a21dec24080c30f4202e40f386f081871b0451b813505f102e601185ed1e7e374c6d4408f80461c846d4402383ca057c05c9219064623f407a872101861654428877b090214cc3058681004617b47d782110ab1008e04e815f0172486419188fd01ea1c84568822b0452030c2ca877b177e052442884810b1e14cc340860b00461e546bd8629011e1f8c0e1814501fe09cc30a8706811f486419188fd01ea234c18286990ce60c347da40238ef60c8c47e921901ea21442408533013a05d421882790422234c6d683050972039c78780cd00460dac0948f3314323df485b92d500de023c4b7871d120611fc5f08fc9035a1bd2182c6c11ef61e4a108c2b7003e039a0afc0b90a661a0404e83230c160c0c2f781e5243223f407a8d19107a167c1d483a717ae00d425c83f91c6e09bc0af878f07d63dec85e415f82be144422640c3860a02e603e80b90186243c108877b075212da182c1e50609049e0938bc4894309bc0f441278942049c66b832f188d149620a86468943049c3158cd6858719f442e8db70d8650b40e582c286bb0d740838dfd28b90d76299809d064648640d181cb06b90eae083862086cf19ec7f442c38f160bf2093cbc5024e2b0462382c70a49049e16181270dde2262183c60d09420eac67a4127824e293c44c81ed095a2402161c3670c4a322c381815d0586367450186711e0222e2093cda706ce22640f68127060e486244cc7030c4a322c6ce853711323642093cd131a7a124c3128c8b0d820d9c18f86ef0a622c546d1812715ce0b42381c32715a61c0a45cc5371b211c0e6238691178a19f44354625978a19f43128c46856736cc10f82b28c4b1a4419c8ad310d50d9e59a8bc50cfa0d9c623452585723592262c67d296e193c86543079b4e041c0f686ef0a6202741838da31cfe275c56b85f717ae1c0a183cbc50ad6088c5e28625188e206c163906c858706cc5e281ed0dde14c419087310342037426282c319160c1c48580a2898b06cc0f685310642067c08381a101ba01fc39886ef060e2cd405184c51b46089c15982e2898b2adc8118c8b093652b417b8158860f) (ReplayFast.packedGroup 6 0x4d9a007c5450256476c0de848100fa4934007858524d61b9c92e412b800243fc06681af01a205f40e9875d109a4ff40e1915909ce3072079c00121fe0104037847b00c2151407581b502f6022c933855723b603445d389471bd21d6c13c93e302ae1dcc28982f504be109c13a92448117000487f80eb08f61384400851326ce497c44382250e6d01167f58dab205500fe9f291a8800300049304007807e189a000c04501e6426c000843722b100060958001000e499c045925f079e139434584a7080904ae06680450df6426c079c00724ce022c92f83cf1fb22f1c38986fd110d022e930800724ce3f641ee8007011649947ec804519e6426c930805524ce2f1c389873d023a03cc07a9159235213944fe408ba4c2001c9338045019a0f5404587dd0e2e04ac9318229089e1bea045d261000e499c1ea80010a8a3f64045909b178e1c643f9812fa9a61384282412b800e499c1ea941109c2210a045c04519e6499406686fb000e499c000854501ae0fbc0954007819a00040228fd90a8a3b24930818d01164994708846f01ae061492f812f0862001c24f85a30fba1c5c3198bc71e1a426c909919508be14bc2ca829b1f2617d2097c18524be035c02280010a8a033474e8e3921360e1c5e392630e3610d40eb408b831a498400080450aae476c0c9925f025e14348ac84e70116373a0c9c0010aae476c7ec80d524c20f4c01f806b0e2600440979158831b142c0004185808a00042a285911fd636ac430404d8cd21d72022c04d24be011484d819323b6062c8d481a9000205d42a28fd9007e03540e9875d0e2e233c035404d808a426c0c991db031646a40d48197009a05d400081851fb249842a28ec71d9203540e9875d0e2e06349098f0d07ba493493382a3057d06362db924c830b011484d819323b6062c8d481a902ea00042a2926501b2074c3ae87610e2e1f7c7ec8e111e1a04ac9098a4d249904ae218844f037e127a022c00102ea15147ec812b23b601147088179819e2f1c38c875f130501160bc91a9031a04ac8ed8fd9008a497c0008ec71d92061493383fb057e11541d885930b2e22f20c2c17524c20f745e387190ebe14f20bcc12b23b601fc00085310a8a05245d381a10eba1b4c9fe855f025e456493080ed031104ae022925f02ea00040c281df03da46a40d681b10256155c9338d370e7e4f8c77785130a2e4d9c931412b9fb2033c02d806f24ca05e4095846f24c105e67ec87131c222f1a095c1b10e7a091c37a8c7b27fe0cd417a834124b9011602280cf1fb10116000804524ce04ac8ac839102ea15147ec887724ca155c8ed87f50eba1c5c4678bc682571164022c04522b205e47ec91a9000215141f48bc70e321d7c5d3812b23b505e60af804589c601143e2816d910e4982022c175000215149c1875f13fa1fd48d4818523b500060bc83cb000205b492f81c9041a05d427a84310892426c0228fd90b7b2f1c0678e2a89eb00042ee81c888db13d44e4420d83920004066820d08921bea106cfd902f2426c00081c9090208340bc83cb0002072424080cd096a10c44a582791b8108361e5909b019a12d4218894b04f23d849268e490b8907260e4820d08b304bc933443781e624fa106cfd924c605e41e59261041a05b492f8fd9086e05d40c9874d23b510de0268e5b0393498c0b6925f000205e41e580cd22b21164200926724c23f64272803f086e0fac421909b0f8a52c437d93830e3610c44fe86271cce46a48ed8513037a072222cd15924c605e41e58fd924c208541f5884321361f144b188bd270611b4a10443782da497c01f8179079605d421b909b0326062c8ed91a910aa189a0b6c00102f20f2c1fd92671fb249840b6915909ca116493183eb1086426c3e28cf3270611b60c5846c88b33f64930926722b2139431085dc82db0004066816d088616f20b6d26302f200049308fd907f6499c1e5816d19e6083684d84e107d505b60bc80010256476c93092631fb20fec93383cb02ea138430d853c80031894933926502da05d47ec800123b608342709260800300040d6420d8a7a1d7c3e39260800349943129267000205e20b6d2650c4a499c0bc816d23b604ac8ac80019fb20f2c93080d703720004008845882db06bc93280d908e21894933854702da497c0bc83cb019a3f642a1849f08623a7484d8039041a0d2c30e454381b21f7438b8bc71e1a426c9099421249905b6312926724ca151c238816d23b63f647f5874d0e3605d43ef859110c105b693284710c4a499c2a3812b22b2138c33381b9235205b42898543100619a67ec87171fd5199e312926724ca04ac8ac8d3727061c647f58fd88c673f6438b8bc72136258ca3d88bc8b23033421884390df6426a0bcc59102f204bc8ac9261119e139c345461d858249322c8d26714321a6c933817924be18742c891da8c3b04ac7ec915907d2138c345459182f2497c2a48d4d24c105e6930817924ce138430e4179a4c205e4312844324c60df422b909b08aa114c218812f22b23f64288859100aa3b1c76484e70d160f7c93486af0dc204740ba818d0e8a46a2312c13723b604bc8ac80059fb2001493041799fb204dc8ed812f22b249842578005800a4992045cfd908ae426c221926307d60f7c934847506fa022c6f783c881173f640678039086201543e094270116)))) (q (q (ReplayFast.packedGroup 6 0x11f41ee909b108633cc3e2925f0fe61354a698502807f498401f84e124cd00fe00291db0266003a014c30b04ed003e8ac92610016498c00090ff1fb200ec01f800f0052210a007c03f000243fc7ec803b001e4564074800b24c649841be847500c200148ed80751c220f741ef926724d2056c93581b9031237d439f874703ea3954a58841b0792231431193bb019e493484d828904e100fe10a9158801f000487f915901d2002c931926108ea003c92f88cf011500a63e294b127061c6c48b8c1c801f4564007926508624984014909b1fb2002c931803f08ca499a01fc005007e476a014d159001e499400291db1d8e3b24014924c807f0fec726402999e601441518194801f10c40059263000a476c21a84332136497c02880db03fa05d400791a88023035c7ec400f8362000487f80e90016498c014873f27c6145c0ab4005800a456400780111c221c5c008926501b2004e00090ff16123f62007c011007e426c007925f00a201dc932854b01b206bc005800121fe03343ae81d302ea05dc04f845d23524934144829301f63dbc00982170a3d001600880048053000487f80e903124982007c00b24c60044932854b001d00460089261119e00a400090ff0022497c02481af0016498c02283790e2e01ac7ec40299fb2004492f92610156002c93184771d12168c73a8324802306bc00090ff01a600448ac82151d0a4ff43ae805b015600a202dc01122b2085400090ff01d2002c9318477035e01d402293ba802300441e580d30016498c23b81af00ea3b1c7ec805b01aa03cc8d48079038604ac934812f24ce03bc930851306fa3dbc67f815f1cae0de42a2853528220f242d185f70d5e2e34257415f80f20334065848324d60ad415781a324b904be06a80cd02f2032a077d26101e646a40e580ef0016498c0088fd901aa016c1e580d308ee06bc03a8e57294e151472a8d41086212ba077c0fb038601e400080cd0196120c93582b5055e493492e92451c8e0c2ca0d832101de2872095c3df24c103ce7ec80d5000243fc069800b24c606bc28b870f048e1d64014c1d10696391c926401181a603cc8d480790022070c7ec800b24c611dc0d7800121fe033402d803b01aa01ac38987190dfa1ed4014875f03a6032c241926b24c20df44218ec50a6a188c20f4011800243fc8ac8fd900760354035871300224982079c00b24c6000487f851702bd034e00090ff02ea05f4679909a809b1ef439d403f800243fc0be803e808b03547ec400f808a3f62005c04d2136034c8ed800121fe05f401f800b24be0124007812b08623f6446785bc809b034c8ed81af01e61124932804d02ea03cc224926501a6476c2a5847101b210c4097816d093d013606991db01b201342a581d282db150c7ec415f913e3f62079c0d323b603cc93280d90016497c00090ff035e152c02681d302ee46a47ec83e51fd61c4c0af9260809b002c026925e825f002c108925e81e7034c8ed812b001d034e00780cd01e6426c069848108920612079c00b119e000400590ff01e646a40bd8fd924be01242de8431031903ce3b680d3801e04cc8ac800121fe03a4005925f24ca4984056c3cd08de022e0c484e70e8e52c470d400b801e000487f808b213649840569265007e034c0be91db1fb238440058713026600448ac40ad801e12041fd81928117022c0078f4107fe0fec9329269090a0c12045c44f1da1003e05691a901e6426c933840f019a3f6400792650902112493083dd025e05d483a808a825f138400090ff19e6534c92f84d508fe221a056c40f015a4994007cfd901ae003a056c0f3213603342408449015a05d41fa40ad819a03cc84d844909020fd4079909b08921204933818723b610a42a4800121fe0ddc1c3925f24c213541e784e1015903ce2078fd9019e003e9319267001e49942a38fd907de000487f803b00d61c643f9812f24c1003e9338fd9019a120400784b5000243fc01d80cd1d8e3b242188449088a110c223909b24be0fa42de817502fa05ec8ed91a9142e0d84926400f8912499c00090ff1fb200ec2a2800f0862129c22484432136497c1f484d500d616f438a871902fa28a43dc87f3191e0e8c28385d7107d003e7ec80cd02da02c44b188bd149a498484d800f01e646a20b6d267000243fc01d925f07d201ac38986fd02d905e600090ff00761204931926107ba1384020c7f700d500fe00090ff008203a48ac80eb007d01060cb9265000243fc020817924ce06a41c382131fb216f442c843104f206b402b82350766165420541ad84f2033415e88c0835305e49339265000243fc0209263086a3f641f785bc82f33f6493280d3000201fc9308e110f761c4c39e817923b6062411e417982f249920cbd26524be21dc7ec4193888604ac4ef91da82f3000487f817d0a9605e20c6c00121fe46a40bd8fd9019e033492f8877022a49949338481030b155c25a412b9fb204ac930800121fe03540c287130e321d7c0c6817502fa426c67988cf02bf00440af418d8902033425a85451305061606a800121fe00ec24080cd00d60f2c259412b800243fc8d480eb02ee06a47ec803b01aa06143ae875b0e2e4f8c03581570256233a0c2d2611fb2035400090ff007646a40d48177090203340e9854509620f2c1fd806b113e497c38985350dfa408470d412b8a26) (q (ReplayFast.packedGroup 6 0xdf41bf8c2713e62a9a1bfc4bd022229ec4ce8bfe86fb044460d4379864a08f4376936d0b920de4111894486f30c9411e88f9022230fa192c8f9174a0d0437688f903de0c9219ac1ef0dda157c36f8f5c864b14fc2af8529175d08f6083823d066a0de211ec37d06f208f447c83250a7206221bec107145106260c48ab486f308f447c8d4711f208f45d2810f064a2a9a11ec23d06ef23e40c94361a6da1724a6143418a72074a11ec341064a0d840878a73047a14e453b423d864a0d041b0810f14e607bc11e85290a7e29d21b0c107182628a41824341820e2d0c19ac5391452074a192c3210392079450343058a72004a181cb49021e29e2168c21f16310afea88900a856b090460442a78c2a228c1b242a38d2e3402008c5d300210a6e1ca8be10d150a4629889d6834f1b3c7f881a684ef38b4a4c42758a66067c9f2813c84e319e470e426d8ba2314a12fc9a30bbd001e1f4800684b715cc80442478d82424a06dc65702e21b1c36586c90d8a301c4368293193a071435f94890466036c6c0423f80ae13a211ec6eb0a1a157a11ac50d0825072617881c884531afc00f8dae84370c746a78a0522e9085e18e830e82bf084c0af85c90cfa534c3f88c03106a179c2658bfe82bf085c5fa815f0452008c56a821f043619dc601421b8dda086a0afc21717ea057c114ca71021e3cac1b38219072216820afc21717be1824011853315aa0aec10f8939179608a42b994d302be0dfc7e94229863a008c5ef892f0c1226dc33e80ef0b361a1ca5491d9061d085e5f9821714e219f43f8883529a6300c11485d317fe1a5c4428bfb092a18ec30a8c0084531fc441a822910a612247ab422997e638245fd4217842e043c5fa42178cfa211c4128841273a1fc4437945d05c6432c1128bcb04320b1456a94d30c160c6c60182171801089633e8841043e3a4a10dc023156e2b545e5827f1801085e71d8a3f17fd085616a895c84272ff467589291a1e2de416382b9152e2fdc43f8d04842330e41978cca841b0904314928e84130bc45b941fb8c82365a0ebcbab06c9074e0fd8bbb03ae2d94104869703a6172443d41d39f8a074a104cbb70ba63f141b28acd168d075e7e281d683f717840fd88a883fb09b47388433102107ee3448ba083af004c899886f1f0e2d1a0e9c637106a44cc00941c98dda524a0e1c60b054d06fe4db8fee837b3adc71241af843e3a5c4f84195832a068c0d78c7f29a632142f68a24836b176c11190310b1106560da8195190a13fc62b8b54836b31842f18b55043206d40de8c810ae6087c574900929a632120decb55037a004c33d81b518c2087c574802318ce124c5a641bd96aa004c63081bd09de31ba0dec013150a043c10c81bf04322a140de8c85036a004c08781c3039228fc0e986b31902318463783c12255074e6408c6118de0f0488a41d1a22e1acc89841c9836a182c10f8ae88387086454281bd190a06d40e185730bce53fc2ce86091b9d070e0098a85021e3204641880917a906fe00981b518c206fc1c883970b42319a0dfc0130df243da0dec01309fe17842f48b5483733fcc3599000836b31fc0d7c19507ce32120d6c22304b601943b541a9aa8a379a0cac195034731542938013032f19ec9b2419598de065c2878c6105e2004c5aa81950dda2dcc1808c7f0b9238c20cacbd505e206520cbc2f117862f540cacc81032709040c6c24b000106260878012830b3b3c555417d9be205e67a983d31e8d05b6168836482bf1b0418e8f93004d019e2f3806682b71b0c7ab87b309120d440e58dc682af14bc5a841438c6a39c441b864310f904be2ae891282573eec0438f36822729b417140ff821e0d9a07dc3970d1503ce67b8d0281df08242cd40eb9c962d3a06dc29100862c5206cc5750b3d035619f913a81a716944af40cd849e1dd2055ca6b15862af45858a7e81171854299860d028501e633d867d1681016e28e8c5e80a31a044d8404984820002022c10f156501062998323013a03fc181403f8a5e3e4a01dca2b2021004e60b8b95058e00ec6ab8013047e3552009c013182d00ee01d8d58807b182c4b9403b807e33a42f1803d00762e5434b8c17161635542f3887b007500fe01e9017007500f660b803d1aaa004e0098b0d0c1600ec6ac8b950cfa1fc4420881f273a244c84f8d57043228fa01ecca9182e0cbc6548c1710622e5201dcd5b2342305a009cc17090e2e52008c6131599003e1108aca8017002c1f3800b001e004400982f3045e0aec90d91e715ee0d443d587ad0f06213c34f864b0d1200ec08382df174500ee117921b221200ec0a684fb161d00ee0f381fb161e043c5d14013802617e41e585f10022002c15d82f30b4608bc90d8ff3007a189c127871300021bf42dc92b3255600ec7d64013801e0aec009403b89e22c3a009c2f32561004600589cb001f1784005c2bb045e00cc179921a800b0af47e34001800a476c00792611fb200041ee813324cd000600090ff007600440208175007e002c931926106fa018400291db00ea3b1c76483eb0ee2426c9e48187235203ac37b8113249a086c0ca9213009e0a8a008ce1124ca00440059263007e498442194b10e36004a020c03f24c2002c931800121fe01149328fd91c2200ec06b8040808b00fc00291db001e002c9319261000243fc7ec813324ce) (ReplayFast.packedGroup 6 0x191c52a885d064e19ec4228dd913d102662958031070a0c6c02a860d1f2601d404c86e50c8e22cc51981cf22c63ad204cc52b0a3e01540188385063618347c98099013728cc29c8a0e8133108c295807500e63c1c7028615104e20741938835108a183404d809908d20ebc670885c8133122431d405594a201d4039872d0cfa2482018c055033a00c488189f480ab00c402a8ee511d10156018807100de026402a816514a202b45dc8dad0c2a4202056c09900aa025c0a040558062289c02a83f50ff50266018897b00620fec1ff4055806201c403a8246806303ec43f8031004e00c402a88dd0a72235202ac055032a14e44b2405580aa01c403982ff0f360674772406d8c0e190c36140558062112429c807100de01cc4c881a311ba0f9c78f4031846201bc03a805500622ee47cf90c1031e33fc834844909ce432202ac031031e08c402a8d0d00de01cc7cf90ab00e601bc6868cff20be3ac4273844880ab00c40c789a500aa0d14196823100e201bc21340558062063c7bd4031806201540ae81db11fd01561188031015a01c403780551b5a42041a386e720ed01561a38fc302c208c40c78031064619fc5c682e900da214467a809900aa069a036c06d02c20c1c36080ad0a6619fc5c6806f08860e1c469830d179e273c34b86a5180a1c12056c2e900ea01bc03990bd21622ee41378029289a430437390d0806300c403a806f046201cc858826f177200a4860818f088e264419789428063063c118800900e201bc24891a3085a10ac01880c90252078c83d907920fe02b482e41e3831e10cc21b418f84620c8c036807100de01cc296843502ca063c5dc81a120e609bc210877903c6046c2129380884314b41918165034210840f14435886a008c670872300e201cc4ba89b506c910d62968231064601c4037844f08b211146dd9077086a117a222c44f088a116603880730346004c78f867b1bd511264c4832b12c909964aa87cf11f508c6118809d04ca111e2238537138508c6224852d086e11642968097013a01c403a8141089e117423291cb23820d144ab80c90461119624a8539137d117604e845d092a117e195895a88bb01c403991b5051246e222cc9a10a45113e038807312aa26d447d4433888e10ca224c09d086e10cc222844787d61df2222c43302ca10d221bc07500e626445198f07104a21cc4a08942886b01c403a806f00e63b043ea942d07d625d478f8996886701c403a8073130227347838537105e270c3cf81651e3e256a196cf7b0659109e83b86e72101107e33d87a687cf1e6c0ce828081f703ec1f3841b8a1a06ba1c2c17107090f9e20d83e71175106e528841b064e01d403989510d22381220dc92101f614c4039841b12f61b0420f8051148a176c111860314a1107e07d81b303da1bbc727890088371f3c1fdc79b07eb209403980751e0e2942123cea913e903ee038807500de091c1fa80fb144e27d475487f90ffe4e743f287571242254477088bb1b6623a41fd810726d228521fdc24707ea03ec0f2807500e2289c4fa8ea90ff61f5c037921907f50ffe3e7892087f73b044e940fb81f614e44fd40fb835e1c2428784eb0dda19fc038807500de0fec3ff87570f3e106c3e783ff0a7e27643f08ee101f62794450441b8a6a24221ffc53512c90fee03880751d5214d44ec43f5848e099650d853f1401091e038806f04ca19fc37681af07f60fd40e9850f140226a40098709048e26bc29588ab138e3b849d0835887eb0fec376867f07ea1c244d7853911410fd638482470a560fd41ff853913b10ffe0d784eb00e201bc0878ee10ea21f9426f93690a1e03ee07d89be87f71bb433f83fb12c223d4038806f13b61c244d7888c87f70fec1fa81d287f701c403989b487eb14e4484426580ea01cc4908a5104ca25ec3e78a490f35099652883e7117628ec01389510d220594038807500de01cc30a83eb1c0a274c193809d04ca36b484043eb80ea01bc0398ec11dfa3c1a1f3c92113ea01c403789da87931b0481b43a38d2228c21c3c0e5095e1834741437fa9660aa21bec0350d0e3e52066c0cd00750de636190cb0f160b24171821f15d50dde7e1802686db38cc71a86e082e705cc72f41af85e206ba1b0c2051e590cd6619876a864b1a8418842d18672031a15ece4901a9003e11e800f174508f611182d0835f08f40d78b43047a14e419a81d2835f0ddc0d74269895618da11ec6ed035e186433e8360836b0c7c1b682871df106be376936d11f20df40d783790bda06d42d48d06836b06d4376936d06f217b45fb41b58dda4db447c81af06f2172435c86830cc2199424c8539184e06d45188d7e836b0c9c19c8c7106323be41b6836f01c20af462c833c835f09a4192823d0dda4db42e488f9035e17b41c8837f16622b8c16381b486ff0e440889547187d06be134837d064a1bb49b685c911f217cc2ca837f1872341c0d78b2a86ff1bb49b688f90be615f4192823d06fe04440af437f8dda4db42ca8269064a172447c8539184e2c6c0d7c2c7043e06bc91483dd245d09a618f837d11f20dfc1348387074627121c3c6ed10d207947ae426986fe0e1c1348146870f0df447c83a286ff1bb49b688f906fa17b41bf838707473fb42d54387a726051a1bfc5ab0dda2b5c7f68dce86fb104c192823d0dda4db447c83790bda))) (q (ReplayFast.packedGroup 6 0x2a6c11381650282046c7b642279606087c19f8a9b0692325c33e86c3116a4d949ab878b18ca0c9c12e804d05b9058619f8a9b0692325c33e89b906ba319436187b30efe089c0118b0326ca0d4419381cb02c2041c1124161863a14cc0d2819f242e01fc0b08281050a097410c8f7508a1089e1a4867d192e0cfc54d86c30efe1ecc1ae8c65063a084c1c08b03044e0d447a282850396041c03f823a870319f419f8a9b0692325c361878b0f6622c4601435d867e2a6c1a48c9706560d745928b0286ef20a443890a917250cfe678810f067d0d265bf867d0d861e2c6018b7f06922a6c1c98cf086930d245fb8d0a86932dfc1a48c650dde26e468a827f16060ddc56b8231189a01b414883270c8d0a4611886ef15ae0a440d98a4d031d0dde164821306a62aa21afc69106721e5c479434998060d2434883270d821bbc5bf835f16060a44109835304463eac68a435f9806121c5bf434988f207b437785310abe1184079433f8222300a196ca6f021e2cea186cf2b14e50ba60f78560859b163c110427d84822d3a0afc15f1679050e0a18cb9184e0cbc3158ba4838717b44b841438176049c07d81c2824f050c13e8127174a19f4a638b1a84fb35d405d827d1fda14dc6b6427d9a8e35fc69291030e1624b20a1c41b0175049e5d282c7184d02eea69812680870c747c9403f8286323c13e8cad017632c433f803f195615a417486eb061a18641668c990a5e2d442aa8aee807f09f46568be3048200fc64c827d195a050c6478897106e20545f186930c32174426b8ca4807f09f4656803f15de2f8c57e8b5e807f182405d8cb117c609f46568143191e010c186831b007e32bc0978012861b09f46568be305a2313a05dc27d017632b213ec27d29a632c217fc2270b0509f617f827c860f19c43db42ff85d20b4e2f386971109050ea698cb1194a050c37583048287534c6588be3194a0b4c1748d170a1232b42e9853f194e14a42ad848902850ba61828ca485a71854657427d9956228c5af40bb817632ba10ec5cd043909b619382fc84cb432c32888da848f35c459d40ad815a3ffa118c52f00860142110c68113dd085e19c8b528007000c6f4416b800605aa107c003041d078e0018804802b000c00a406f892a01ba0e1c5e30d1506de2f880fb0be5069e30a886a831f182c021869c83030f0c1cc8b8082a3087c1f0412f825e09b209bcb730d9e28fa099c393021e3d0a073c0e72591049610c8e02822f36342ed8c351616364a080c3770ed103ee28781ae81f306e47ff40e9863a03e206ac1cf1ac502b67dc92d28133176c109405d80ba0c0412580010c52289404c85e307010266129901080bb0b4c33281af06021bb418f805d02664f941ba836f0496071c72c835f11790176512937705a6198c18086ed063e01741b7813d015a02642d581011fda3c041c084af1b9e3b9a04cc30104960262056c3491e1e049204cc62901a50176001917b00ba4ddc51281af0602078409b9119201e03a41258001015a258c1ad92df01320ac473081b70fc64ff4235941501ae4bec69a80d2815b06bc8bd8137223203a480781e126ee289416983010b563fb443c84af015a035c97d40ad800645ec180824b015a00041ad87e325be3ea423582b1036e3a2a056c3010496258a04dc07b0b9e253a04cd02f02a101d6190833f02ba03540cf81a1121650a442d4073863e070a038c615158501bea2b88350c7501b6377842f0c91015604e8dbe809b0b1410b4041820e0102018c67b0d85003639391031e2a1c2c2614009971e29ac0438ace8007534c00480fb11f624ac00188c900de0aca004c003001a22fc0048003001a00c446e8eb50eaa1ec428a403180aa1bac00680030a1a230c006800300aa4514456822313da019c470400d80aa003410c821f11de088403a857b122a28fc4f6851b06c90036006806f00e609f40ce87af077a23ba006c67d0f4d002600180311106107c44d4003801a000c02680090026286c038807500de3aa43ff87571dc2074a001c00900e201d4039806d000620ec004807500e6295450f40038012013402a86eb013220b403687d9105e1e7c3ab882500620e1407d807100e6026c4c58f1f000625a44e1831b2045026e04c882d0ffa207403880750a32191442e4099801201d40398f0700db288429f8a0e809b002401888a50a7e2282006c0090062003429b88a4801b00240068537121a27740878e6f1279003600480fb0a6e262a004c009001a01d40398f07105e1e7c02680fb04c9013603a80731e0e2094439882f0f3e01c478f89411249003607d8009006201c40378073116625d44cb8f1f0f3a1d543a183648013015401883850636026404d806d001228cc29487091f25002618d805500620e1403a80731e0e1854417882d104a209c3ab87d910e620d44a08933000622ac3758529162a339c4574003801a0024001807100ea01bc039843f220610f41dd8a550302124c1d0804d022d01b605683eb00da2252056c8b3139a3ad47518ed280db01d40398eb50ea61d5c412806c8137026418d80fb132e260407d803100aa0e1403a806f00e63c1c1f5882d13221f643758529087a10fc58a848909261ce42ad409981f601d40398099132e3c1c41283bb11f5026602a852b00620e1418d860d1f26026433684cd013601d40398f07103a) (q (ReplayFast.packedGroup 6 0x35c340822f0056006436c86d5021a05141028a3912b9051608f813f0032196432a865d0db219fc36a865b0b8e0bcc4b381e10fde0a944d08212821b1a042a8822f00321b5c32c86550db21b3436a8f711d360efc09a85c706fe081c469848301be4e1c25a40d78056006406b812d1ca1035e00c8e2f005601ec200810d1cca035c72e410d8d02154409880190db21b3433f82f317b20dc206bc4e1021901ee04190a702d5016602b80190d021b6436a822f0bbe3a341dc845706fd00ae779801980f600ac00c86810cfe0d4c6f8402b8032020c340867f005601647a783f10bf23d4a02cc02b0032020c340867f07b20f7c2fc8f5e8057006404186d70d021b64366867f0daa429c0af83b108ae10c406b802b1ea63c9c1ee8f630a22155c2a281391d4201640a2415f82be05e20b5c17d02bf057c1018de282bf0f441ef8ddc81af388470b83df1b6901ee00c90a680570064340867f06a5006606b801900f600ac03b891b28e9035e0af81b7047207dc0ce85c9079619fc1258a3929221c7c2d194d303fa08ec135891d173a2ea41b2846d097a20641c8833504b230cc41a86370c7e11cc30b80d710923a24389816b1d3109ae32e867f04463aac12b8ebd06aa1dac77c878318f209c211dc15f03ee172436b8a41042f122433a8f5683fb534c0ce86d70d9a0a14340867f1a3d06de0fe81f702be1a040db41fd833a1b5c366828529a607f2109c97f042507f6340867f03fa347a104c5391b3107f632c86550b8e18440af85c91a7507de0fb867f0d021b6436a800b04d607e20fbc67f02be1a042f88eb70cb21954867419d833a51e20dad4d3104106761b18dd703ca0d6c1b183cb0dae1a0432e86d90d9a1b540ce8eab1a8608bc2a881b5077e383c13c88ed06da21640bd8e76833b07bc1b1815f0cfe06747928fc108023c6478d8f2308de035c1278e8903ee00020cec6810cfe11b4471822313f235f20afc3cb29a6057c07280dd0816101c275819d0d02196432a86d90cfe1b5446381fd03f2170c788419d8722037407280bf017a1a0433f82b7041200cc0ce8dc51c023acc75c8f831e222f1c23785a30e261bf41e283c7098e43320afc23b29a60ca40af82d1042d057ea6986d70cfe196c0af824b067e442a0afd4d30cb219542e1815e865308eca6986d70d0219fc32d8f1122160ca419fc483090a290428f8bda865319fc3408f1105a318b488542cf8a723512142c50b0abd09c630a8c8c842f1a0433f821684773adca3e80ca842f3c440af42138d0219fc4c942098d0252e43f1822e83fb51f433f82f30d0208bc7558af7158a0d1c1978f12833b1a0433f89b282bf19fc3148ad31ed103ce30a8da081330cac6db408381e6057c20d815f010603cc0fe821301322a240218c4a8133084c0fe80f3013206740af8083042e010c104914514e107f60fe8213813203cc34b819d02be1bac104850d110a019c2e48213127236c464a41fd83fa085e0ce80990412312c8a28bca83fb07f40ce80990412085c84f8bde842f4e740ce867d1081082604180f30432088c51f821283fb07f40ce867d22ba2fd20fec099033a19f4079815f0dd6020c33f81fd042613dc8ae80ff15aa0e74771852f17e507f60af82d301e5010e2988042813302645ff8099192633b40ce82091532043c0fe868a8413057c43f80f283fb0cbc16384bd05be1e043c482ed0fd213620cec68b16e2057c0ce852903f906760ce8b5b1d1e19ec079815f0dd6143448f419d81322dec0798697182a057e079819d02be0bc4684821311460d0434541fd8a7e2dd20afc15f17ee3242074c0e906a1057e0af819d065e03cc041834d17561eac3c18c33042628fc10c8f5082bf057c4518b3c833b02645fb8d068327168c0c940e998661eaa052c6c101d2009a04ccfdd1fbd021e33e8fde80871b040214083810e0d940438b3d01062eac5ad40878106021c45182130dba1b3c36386db162a2f7c2438aec810f228c0b0815e810b15ac0fe40838106182c04382128107020c36780f3010a021c1098c0116022bf41048d10810f228c042c3650107185407982f101061b7436d86cf0d8e03cc042821302be2c545b986291e52021c1688082810b020c2be8085167a029404c8ad51aee2342052cb3d010603cc02e85c91b61021604182f501e606bc052860d00ba17243548db1042e1a4451880850475029604186790afa026431480870b9617cc981409981e60c042e481031b622b22043c2cf114e2bfa041c083010e174c631819d014a182c04c419d8c120262052caff17fe2dec6d98787033a03cc0d78cdf02a22a642868026810f020c07985c91209020e041815f0d22084c30486dd0d9e1b1c36d8b150c2a03cc3718ac916a62dbc31b8837106620549a589130dd22dec19385e704e22994a6180871e12029470f42718dba1b3c36386db162a279c01385611c9e0dc2041c083167a3b7440b83ba8107020c30a860d13762aea041c0f3035e13ac1388651058e2dbc0418b7084e31a4436d8b0b04e218540c088d884e32dbc207841516ea147c25d818104e1021604280f28503357c919423ba3ee074a079d4d301e5089e30a837681e703cc5bf41618cfa4572079c349192e03cc194862a81e703cc19f8a9b044e19f4431880d02c214b40b2823b1a163de46018a1902220eac2a7423b867e) (ReplayFast.packedGroup 6 0x226a6981d480db007c10b8055076208d40f685310a8a09e40ba834b06a617e49028f49015205e43ad942700da431c068808900724092036c2992581007e10b80830dde243c298860b00a2008c56b80b300da0a440498097003e50e41d984b31de9085e2858412841313bc04140179afa33bc104821719a61bbc00b8abd0d7e07bc11d8b3304260964285894884b335840ea80ff178108ee6218e9f0476210200bc017042e334a10dc7b30061005e10d8d1f0a6207b43778259033a01d46d2861504c6310c5e082c7064e0bac348913f10e61c2c135801708261184677426b8dde291c1aa8295176a18dc128923284c71bbc0f68531036611e414c89eb0abd09666438da5064207b45e0853106be310a11dd39d1b662f0211cc67d10b9086e5e08b33090e310a10bc217065e310a10bc34d1b4a1ea49a5913f0d1e35f2109c60d0a5e05e2105c1bd035e17e2101d2e50a2e46ea0f1c58d026506ee1fe8405010502965b080a5114632da052ccbb014a326c01f81bb196a1254881870b0c2a18ea0ddc205014a326c01f8b610cfa32ec4c29103104a1c2c0dd82d3028502965b080a504062a2a052c6091976081401180a515e209fc62841bb8fe221bc30a91ed133e235c2e98b4d28320ab42088695092e06ec0f14203807e043c101404198f2517410c8040840b534c65e420382222f9200cc019133107f600c84b883ef00645c641e180322d42059c0190165072600c820a838700641c5414b8032052a0dbc01906d103de00c80f6835b00644f0419d80323b8a0bec0191c6d05e600c895882d700644fb415f80321b82099c0190ce5049e295801080ab006429881ed0dde0c7c306810d00aa052c04e88ff13322ce460382331af1022e9798253200d00460938133011600440af887f197d057e09381331b79049e0be81271d0e004a093c12702fa057a093c19d02f205ac04586ed01060bc40c98b730bc6049a0bcc17902d6020c1cb843101160ec417881ac833b05e40b5808306b21f9c385819c835b05f40bc843102d6020c257849325cd06760bc816b03173e2c041417d811608d400841798116004411a817d02f2022c00886ed0642079417881c904ea3bac756818b11fd063e5cd808282fb0064008808b0dda2e340bcc9e31a5105ae04580fb026632cc0bc8133011605ac00881c30cbe14ec5f38af30266121c5b1416b811605f428481af02662d8c68b8cc302d615bc5f3417d811603ec0998cb302f314e465f416b8266022c07d8cc0826705e40b5808b02662eb434b85e7110a0b920bcc16b175e05ac4568b44826705ac09941738bb6019447b416b82c2022c008887f02bf24c461641458ba2020a08bc2c7065e1e1206bc5db0359022ea698bb3022e006406b80110116182c360814509722e7a0a2ccc71b2618546a48c348117006463e8d9317662ec406b860b00220c8c0458d2d10ba210445a942d273a08641ab8cc70c2a01bc6c4853112b207b4136818e81af2c9c61a84871765022e0458d8d01ae0ea404185e31aa619ec2fd8d9281af364c30a8011011636344de8023164e035c2b3866f0aea15dc10d8d5318fa19ec13194b681af00640458d8d0c1216642e48d930c2a004401180d70d82009c25c8cc70c6e20cc9a589411869035e63e8011011636340118b271b2609fc5d9408b8bb600440458b2705fe2eca045c08b1b250046a69801101ad01ee24980828023004403d850d0dd6051433e88a30fe230bc41a806726f230c20abc32f0f061eac6b7407b80f605840a2c07b29a600445d986eb0a1a2d140a28bad00ce22b45d7414580f604ce5a2867922b9048e269808280f701ec5f38b63058e2a3415c803e823b0e6c04140118246047409981d300f632fc0088d8319c620c2008c1d3028a427c6d982191642096c6c380111b09051603d8cbf0f061eac671834c82670474172816100f636f208ec11d00f62d145f38c2d025f19f406a412380f62ec408e94d3186a331c6c481cf20c1047603d8a8d14ea2eac557410d8032055a032c22300c9035e5d98c35156227cc6a9407b80f6035c5d98ab1021a01ec06b8bb3022230d2086c10f1aa5035e2f0807b176236e203dc1af0a1a01ec06b8d6b01f6020c03d82f11a1214e46108143025e3a4206bc07b1d0e03ec04181af09d6160203dc0fb0106074c5568c2d002604cc6b44037811607a2015c303183100660a286d500321b643408037021a08bc4ae801d054a177c2a8807b0b4600ac33f8f031ba23b0c25480d71e1617e41e581231dee3bec472894d1dfe0274706811d296238bc38d8b088247168c00c81231df5051601580190d0205141178207295609e474680571e0637447058ef708720f944a54145806e043600c810d1ba101ee00c86810cfe17c47888f0a806f057c01580190db21b547858f031df600dc0a280190056057c7858efb1e0600dc75386810cfe00cea698032806f0064340867f00f60e0c1b0822f1dee00dc705827902e5057e00c8dd100563c0c1f880830b92101c00c815f00f7015c1c1402b80f600ac10b801902bf0954753414594720a82086cea70032093c761407b8032374202cc6151acd00ae02c80190d021b6436a807b0055035e00c810c805700ac00c80d7021b094c6e840d780323b0a015c01900563c2a03dc20514722574117402b80f61a0433f84010be2))))) (q (q (q (ReplayFast.packedGroup 6 0xca206fc6ef18b9023e051841b01d602240548b8500e2086404783b9043e037429786091bfe05f4a7f87bf1a3503761a98f56811f0104109805100323e341f3810f0ae60da47c080ba8113106c00b84110146106c00b85f9015201c40758077045e084c00c8089035101de05481ef020e47540bb80dd234901c603880a302e20c9432f8107182a07bc713853f04b101c6047807703de028c0b8849b00aa1b24377880702ee01c4139943f095a1582047c0a30d92197c36386ef011e30540f78b171f4633cc2b0408f811e028e08386ef0a6236fc0f68321121e007c0cf856101be0bdc0d987930036054c05141b3820e007c37781ed0a620c846df856101be104c0fe800508b6028c7b2801d03661acc72793f504cd06ce29881ed020e36fc2098321033e142c377853103da158406f801f03fa116c051801d1eca2b642448ed91c9e12cc0d98483064e4f643078041053216742e4868514610d4e03d835c85330d4c14c441f8652087c17242998c1e01042c58f1d0bfa0f4c77640dda7ca259a002c37502be037414c800486a705141a985730175106600b841184460064019440989b63ec425b44078ba6176c61f4183828a0f1c61f417f87b24bea090c32905d6121c172408186520064004835d07ee0d241358263108e1b0c3eb8757030607bc04081211cd2024a040c4890832020404984d50a16422a081cfc50205048637781ef0ac6158427583e702421f9c3f587d70eae212c28b817e866b21749a583350d223f1437443f7a6ca0cbc19a43cb8796127a035c3cb00d5020e1fb8082879b0f3404143d787ae020a1eac3d501050f4e1e9808287b30f6404143dd87ba020a1f2c3e501050fc61f8808287bf0f7c04143e987d2020a1f6c3ed01050f8e1f18082880b126404143cf879e020a1f7c3ef01050fce1f9808287830f04041440389e6020a200c4f901050ffe28984d082df144c0b740118a4200421fec5230021059e0b3801082d305a4008416582ca00421fdc4cd00210fd6267801087d714b400843e78a520042192c6bf0021077618c832480eb077403a4215863a0852095c27902550bde0e2873280333f1400c8e9f108e4e1441c41bf897a1a3c3f8910326be21bc41282c507a100660df83350636182c1bb83db003214fc0084019808200645d58348837f06fc35f833f170a0f6c294805107cd06fe1948b85037e0d74008833f2206218c41287fd05ed0f9e1ab834885ef01047e2852502ea0bdc9ae41bf9f8a0f6c0df8011046314fc1bb41bf84620d241c58b850fe220d41bb868f10d60cac19f8f5914be06fa1edc1d30a720dda1d7cb851ead040e1d78041067e2e141948103001a005c1ae860926ae530c7f082190b9253fc05d43d1970e4f5489f43c78bb2020a0c4c18903a50f1620183db0105068e0e981a3029a22d21e1c2c9058e0a520eac40903a90c0e25f849c842b0b5c7c2416386360852037c16300210106037804106ca058418140d1a9a603421ddd4d31f9501b6a69806c80b3534c02c4017a9a6005a13ed4d304f90026a69800881d7534c0754071a9a601c21bcd4d306f10616a6981848257534c09543b9a9a62982055d4d301550ecea698dd4875f534c56d43aba9a63e221d4d4d31f350e9ea698f788743534c569439da9a6254a1cdd4d315c10e66a698adc872f534c8c1438ba9a6248a1c3d4d3116d0e16a698d4a8707534c6154381a9a631d21bbd4d317510db6a698c5a86d3534c68e4363a9a630421afd4d3160d0d76a698b8e86b7534c6934359a9a627421aad4d315390d2ea698ab88693534c5b6433fa9a62d6219ad4d3169d0ca6a698b9c8607534c66c42ffa9a62fc2175d4d3183d0b96a698b1285a3534c59742b7a9a62bea157d4d311d50ab6a698c3c8543534c5754295a9a62f72148d4d318d50a16a69897884ff534c5724275a9a62a52138d4d3150d09b6a698b1e84d7534c5674263a9a629aa12cd4d315550936a698a7e8283534c5504041a9a601041268263003e39ea037d4d3189101061b294d304b2534c020824d14a601bc1318a2d0ef209ac19e822b028109ae2968165063e187c29084cd06f9098ea69836518923f3c088406fa9a609341b2806f0cfa21049ce8f2e80df534c0118fce8083534c02083651f9e3dfc6464041a9a6359c33d8c8d00de09341b2884110ba4e74a16804080df534c126801f1b3e14b46b3867b191a34fc24a81e506ca21049ce826300fe239c4cd8391002e024ca69860b06ca2274569806e84c7093418f8f9d03490966451801683d3534c0f48ab7002d09361b294d31892534c2438b368477534c30a8b36846f50fc5da40d98c120e9c06c42358aa60042079c61901e5085e3c68aa48227427c63c8112816714bc05941d59126020a0bac615082a4d3c326860082b30c743868dde81b7147c00840d1844629aa05cce7d287216ca054c5e30105024e1cb808280c30c8436086c70d8a1afc008809300c217bc15081e506e250e4752842b0e5d018604986bf00220c840ba81e50152027414480d1100e02e40ac872f085616d46d68abf08d62c8c126827300c2152c157800281a30c8404981e50152007c11b94510d7e04f417894d317b502a636486c70d8235e460381a081271b2419081e50ab20a4c06d81a080db31ac7bf8b9c80ab14240d7401f846a085c00f805500da) (q (ReplayFast.packedGroup 6 0x5c20b4c3c71f99059e243824c82bb092c46040db84d624dc13140d987520992065c60b0cda0fd44448388817f1acc5e985e70bd62afc1ea8b231fae0f2205ed4790279028e8de851725d9028605083df07ae402a050c17f201d016e028900507b24b8a028c3cd07ca401a014c08f02e900960ac8029017a03240b381dd0ce200941f38010806710a406d4029804a057405183e702b2036401980db02b20f9c377808f00520a7c24782e880530f9c1378029002100ce012815d02b21b041f3805100660c6c04786630cda02846d6805b1f324e2a050c159004a057405183e70dde0284316848305d1028606c86c107ce014401986ef0426028406581f107ce0ff42b0830b1f650286336866307ce023c05f83fd06160a7c050801d27ea171a051c1590d820f9c02880330dde028c3f1828b1df2388c2b08237094a12042fc885f01b505760ac86c107ce014401986710cca19bc0b580db1b5a171a06cc6ef03de44ea012c6c10032009406c80410cca19c40b5815d0de612320aec0170082087405d40d98cde057406c8dd90d0d0576020866f05aa0b5c6f683a71f1a172400c867d1bc1009600c8041011e18540ae80250cfa182ca7f8df91c0617240b48e7082eb0d2c0b8c53904b105a61c88405069603fc009415d8082023c18d80bb0ada1a340ae8171002e05d4305868d0c2a0c6c2e481451b361f3476d83ad0baa28440b4825d062237948f641758ae201020b8c0bb0ada1a34356822682bb20d4419882726960f420acc01902ba0c6c0ac415d807e05841754159811e19ec42e881d0fe221bc00c8125021e054e8658121008104ae0b28010824b09340b082748243193c162864b07a1047e20281d2820742fc8df817b222d03c610f827e81d74b9c80583d325dd02061948377097a0f9c5c28329010203960728348810310c4377800911b613ac2af841303960202072cb8507ed0306138810f052102ce298839707d502be03e804101be01d40478b85016605240b280af1f2e12fc09040b380fa1b6c04781590166030415d831d004e521406f80e500820bcc3db921b0cde0b5c16a841f07661754881859d09824aa4412870b0b92283405d40b3863a023c03e802701be1b6c36781ed01663ddc3988f4b083902ce0478027001201d40b28225046102be1b1848706b901f603e80af00821b04047802703fa19ec42e934b01d614fc05940eb8a7e0812060c0c101a1039605e81df02ba23c2060c0c101be023c30740c18d8207f406040df8d9e023c0f44075811e01d415b827f02c209aa03ac0d10e96010404782af04fe034429886ef00ea122406f8327095a02a41d140df8912023c06886ef03d20d7c02086c103fa07b418e837101ca23c411d814902ca18ec41a8799104e05d2057c07d0a7e0e1203ec165015e01f405340af811e0c74057866d0cde19840d640af814e0fac00880d101be0fac047831d0ce20fec9c5938f22ea10a4250939b03d6005c0d080af0b3d037e36081fd063a0fac06480dd860e0042068c08f004d0306005808f8032023c01240b392820e0a047c0b301820104011831d0c2a0064305808f082a19f4420885d273a2074300935d0c9e097416e821906750306059801f072d02ce1f58165063a029c11a801100fa19b41c6860b06fa1c8430f859e8157029c2078604814f05941f583fc81470c941f38178811f14fc1ad4033811e17c4788803304260e843148f6a806702ec00b800911963c4400b80bb00664dbc40d876f04fa095a047c017011e02ec00488cb0031023e05d808f0c260102047c009002e02ec788803326de17c44098835045e20ac31e8fd106a6142c727840a8113040c1354071841203c202ac3c305bd009645180168013028c0048055004a05040838329170a1bbc0f784a306d2142c07582c70112228c4208017273a01c430582dd024a02ea044c32905ca107c6d9876707c10096051800900aa03ac01283b9011e098c6d9939d0111023e004808f004a043c02a838b03de1bbc73482bd0959023e004808f00aa028c075810f067e19ec19c8334811f028c0048055004a0ee4131903904e10096004805500320094044c67b10810096087939d00120154051850b020e009410c80d105b6005c3058e03017603ac038c79104821a4c177811f12cd009684f80ea8013106c04480710012043c1b4852f03de1bbc04784890ac1002620d832900120ddc25e808906ba028c27580a7219a12241c8811d07ca0f3400b8dff004a50847fc40a78836023e05483ae8113106c5c2807780f602a47ab4071801213ac051841b0282096425e807101120d52038c41b0146098c0548071042601dc20d8319206a02aa044c09321990026051841b00120504044852f06aa024c03d83e70152010421d85e51c3102260f786ef0abd01de1389039077100260838a290146106c0548b8501d6002403b8019021e0da403d8de1008101de051841b01522e141dc812b05660372004c0090836022405181ef00e2041c3778609042637fc48380b3077204fc6798e6d0182087c081400980ee02240f786ef0b2a317410c80a30836023c087801906a60d7400480a70126431472790b2811f028c0758b851e760ca203bc0a3083603ac5c2808f00ee3cec00c4077811e01dc051841b01d602a40f783b92766037c09580a71c2a431c15990d709aa) (ReplayFast.packedGroup 6 0x7468484b7095e34ac240860900c231a4121945311da258c11f84670096049a030c0031a12057200ec003035e01742ab822f00c234ac460800300ba038c0d78557096e120469580051eaa4fd405c807d06e600741554061800606bc02e822f0aae17cc6958e4480bb000c20d80030dda3c3c72c8f55063e34ac1b5400583ca0012012c53707d604aa00fc68d0d1e050a002c02500e202ec2578003004a0014038801f0762165402e80c0803f01c40c740058006030419086ed06ea01841b7801f051200140c88199027a071c6a883151cb1007e0608071004a007c25780af00e60ec40c740af800603040d783210dda0dbc0578071004a007c257806114720c2445e86a9036e063a060c0030836009c00183210dda3ab2057c00300361bb4190836f02362f6409e402580061bb4190802506ea392420d81f71cb1003600180fb00060304057800d1722024c5c140c180060bc420d81d3001a47dc25780a91e4203044118b828183000c17880c11a12106c00684af03a647dc9778a131e4206bc2758f3527310306001841b03a60bc400683b1018247dc25792e681830034055c1810a0101c607d8002804b000c37680610295003600180fb000602ac00680250c1225ca012cce117462e5c0548071004a3d5a05dc41b000500f601e80028157000c05580af172102ae00180ab015f106c1a040ab8cf63f7c0a1400d800603ec001841b03a6003429c8b9081473e3c1ec9114811f000c125816b0cda3b32046c08d07e20f8c1eb901e811b023481283cd205902361f283d92631012e025820280b3028480380a100b24bca045c1650d450226407858681031a44163832f022e09441a7407f80061a5c2f38dda80fb000ca4893f5026e1102031c06309c63dca03ac539028500ee7d39007007601be272814280db01b4037901507d24c2a037c3cf07a6406a036d30720260f74982405fa0064b741ee92d880b30fc497740558002022c4b18e470141012e7db83d30145010661f8bbd02c2333a018c111186d00a60e988a315650066201808c802f403497483d325e1000e00b801900060222012c009023d000e00b832906ee00a41ae8003015e08240c580931e6220d2001c017065200a41ae801906ee12f41358b850006036c4209133004a3f7c10c839b0fca20d400480bb09ba062c1c884c08053005c1bb8329000600940048a3d00e1009600b83da8033006400bc01700b2015401280c10061009602a80170cfa1b0c3c5802500260d2c1c982ac804b010433e86c30f16211c41287f110de20d4001804b0632015401481210a723f541c2810f0a6e0b8410c80248097017c02a867d05a23cd4025405f80be121c175405f802e0894087816680ab000c02f831f001219f43f888470d8621bc412878b02a6015202fc00300123d1408880f080b319f416480590d861e2c16f8017000600241dd4059802e0b2402c85390572096202cc5390709012e00b82e507724da413640178096000c00b801f011e065429c83808097000c0258017003e22d420c802303ca0c8410c860b1c7e19f4361878b10ba50b4083805907d6067c0d282fd00de01fc04b8339107a0ab41b1833d092a39ca02cd45710de14dc1568691067244fc020404b8006005c00f808f00633dfc06c806c802f000c00b80d1015e01d400480a9043e0b8c134878b0062016200bc0170006002402582a1090e0a52025d03905a214e41364017970a0de200ac67b097a1a3c380400d8802002e08e816880070034001807d04ea0d241ce867b0d861e2c1128e63056e05641b6400380fa000c006800b002a19ec1fb40158cf60104361879f002e185433d86c30f16043c1718847104a1d5c02f832b06620a1415c80ff02120b2c262864f009618041bd86ff002a1d3c3bb93ef11023b8202fc67b10d6192c15c4017808209c41aa832b19ca017c3238149024e103c1fe400b80821854006867b00fa1fc441a80030c6e1724054800b002e09641aa85390f2a3f8c1d54017801a19ec3f88835001618ec31b80a90b921eac001801706b20d6c29c834d06a20cc40e680aa8017056400540179fc61f3410c8f2b07b50036001804100fa00fc0a083690c2a1f4c00b8b85298603542e480a91fc6004a001c04100061854006815905ca01f40a08b85083e24da006c03f05220e640fd83568007010406580df000619ec3f887ab0c2a20d41c08539032a062c1a8863b0a1613f2001c0df0cf64d9406f80410c2a19ec3f8886f1f0e21043f2939d06660cc400183db04620202001c159086201f40068149000612f40c289db04b1000e03e9103104a19ec3f887ab025e19eca5a849709160d44072810f070e000a072c4dd05be193c782400d80fa056413f83270cf6003412e8317024a0b1415c40df819601f41b6827502b20adc018877f02a20d22065c07d0cf621049ce835704ea398c1a440b381960042055c541041e1f6c1e5407d81660104072817100fa037c3428041063a01d433e861501562eac1b18383001a14fc435825d02ca45a2055c0410c2a0c7405291030a7e21ac41281650e6a02aa0b8c03f17560baa059c0e5078605c40da80b302ea05dc4d5827e82ef0f0c0da816102eb19f415b82fb008102ce0da80e50cfa02cc17f869110d6185402040b3836a05c4072832301660b0a0b8c0e506da058414a412f825e))) (q (ReplayFast.packedGroup 6 0x1a60018039261e1acc28780a926210066024806b003201a429c93e5000a136c1a18fb1038e171401c8131038e04a45338d5100362e2418a809e80d3001400c84db1f62071c2e2834300d60c7405d938b0ce2009200cc06b016e006400280bb06850066024806b0a7203040028a67014a00640348e78818300142a284db038213ac09f40b780d6030429c80050a8a136c0e0834305ea028453381cf233e452c29b80b6818301240358537000a0d0c18e83eb111e0372024c0050196030c060804900720d0c17a8135027204b403585390a9225ac8cf80b7836202da065c53700d5030e0028049068601ac05d803901ea04e449381ba81830014024803906860bd409a8139025a01ac29c8537232648340d580b7239a07141a340b793fa03b405b40b9800a37cc01f40a1800a0292024c00500d600e409c812d026a2c8c05c80490142464c29b80c116760b9c9448a39254a030c06583171f2203d46e08ac7127e48fc13d90d2819719c4332816a81870c740b2831281830014906832f039e4b34531831d02ca0fac18981a10512527a050c00300720124038806b080204d40968139081617ac2f680a12296030412591e281830014173824701d22d22050c54900d5012605c8039027201ac98780af2622012420080088093000c05085ed00a608bc2ef82332972012205dc53702c902e601c813500d604e4039910f261d02be80c83f304a60284a489270814340640019237049e095493893110bd6092a035c1d3000601ac34b88850b92002433d8f5680d70014004806b0cf602849b28b68814301ac0638074810714bc2ad4075800a2cec43a8b4a80d7000c004867b0a1a1bac035807505463f7c5a54075800619ec28686eb06ca01d45a5869700ce22145a485c9010304747144075828a3f9a035c003000a002428686eb065e01d4035869700ce22145b385c9023a05b2035c003000a01d4004850d16d20294104806a80eb000c28686eb0546002433d80051fbe2da2039c005052e118a038c005007e0cbc5a0406b87824cb2030c3e70ab500e6001800500c201c42f5803900e64bf201cc039245a01ac001806100e217b42f5807501e64bf203ac003000a018403885eb00e71cac9564071a5f600e49168255201500e60018061007217ac97d900b04a65244000403980724f94001806128a6143c97c800122f2138c314814325fa090466e4039a55a000c0028061153e143c01c807128a6000435d866525f60aec395828728fa4bf418a83450b4e25f496d40718006018401c92fb153e48b4128818c8073000c01c922d00c217b454f862925fa03cc035c2231f8900e600180610bda52e42ef8551045e01c41be803503ea081c94b800504f201848df900b255a51f41498345217e4b6c067803910ca3abc03540718006018428792f9237e015c027805320164b9c85f8103222e033c08a406180c201c497780eb0b2a0282038c0611c0e063a030c2bf0002000c030813704950186916900b04aa0afc97d80010be601f4075405d80061aa42c680f680931a1c1378f90803b01ec5c54019800a02948b08b4280130024182801916820074002867922ba00fa00ec003000a00fc1978019172e0b4c0638b988033002400c801d00920014001803f0a7e0f9c163832f0d1e1bac286855b02ae157c244909f0396105c1a780810f5a1ea4120824f0f221f241768d5d16ee345c27380828093000c1698005007e34e46a4401d800a00fc0618019800619f44518c1905a63f7c60d400d880a0062004c005007e304c0b08b90800b000c1788003083600240028c23003a1e1c385805c800b000c002841b001a06bc275853904ca004a004c00300c2001420d8009001a06bc2758049028614e486a801280c30024125405d800603ec0048143028a10144d38c28803b14e4002801d015e304a00ed4990019001600180050012007420d824b00022cb403a8003003a00241258005083600045968193009714e4539401d8006106c006810f002614e400481430326304a004c0031a12001400e805d009614e4004800d008b0114009405d9146003200ec00310ae017400e807100e61014057806080e7000c1808d09000a06bc275922d1c260742038c0031a120034111807100e602be001800d035e13ac132407381760b3c0094071800600341118d09000a00240258071021e0c12038c003000a00341118d09001201cc025405d80063424002800d00ba088c038800900960226182810f00e714e45594071800601740388061000600341118d0900e6106c61b4073800600341118d090d82215c0d784eb0dda0b1ca4c827721ee1e2404987e909b212f4044814d00e634ba044c003001a088c1f3823d07f2348a038c00310ae101418085c9001a19f47ab405d801a228c001807110ae0174684800d05c61e243f482cf000600340d784eb0dda4da44ea84df184a024c2438d23163201ce09381e080e3000c6848005001a06bc27580710836004c61b8d73126a2aca038c05d001a43a4001805d001a06bc275808900c3106c009405d80060c042e48d0910ae001400681af09d6002402e8013021e2acc551811d02164e6202ec0031a12001400685391146012e10b800c803b007417c8003035e01742ab80e3000a12dc2578f0f09020fe4229812702de012a00ec003035e01742ab80e3000a) (q (ReplayFast.packedGroup 6 0x146a2685c08077071c09b400d801e059c006402f892a2cfa006c011005e12bc01c800d031900be000824b05f2003c017814b013e0012017c00f09d603543e58963118217cc2ca80f900574aac1e992a8801b01ec20282b51a610006008800d003602a4000803b005606c4017803902de12bc304824b001e258c4608141059900be00d80a90076003c275840500a2016c0e9801318ee249c10c802f00ba092445e402b8036000401580a3007100ee09c81af0ae6039436786c504424462000c00d003600040d7857301ca01fc367807d0b31000608380110036092c000802b007210140e98013021e2cb2015c011003600ea006c01100360034004800f09d6099400784eb00be074a006c01b001a004412580010be60184004802b030604749758e07117901965a5810f14f5018612081430a72062200dc167001d00360078167001e004400d809f00c2074c004800d023a0f1c97583b7124e02f49584061802201841e3806480c3003c275800904ca022410b401b8272004400784eb0196006c0308265001101960328013080a05ca032c223023a4dfa030c0df001e13ac0e9800900bf003408e84df0fca3a02022c11d06cd006e00881390196037c00d81d30012003408e85c9001e13ac7e6400d94d203b40068ba28037004400d805f00721014022405f8022041c01d401b820e0044111801b007200ee0f4813c8037003c27584050246004a008c15d001f006c2e48011001e12247788f56803705a412589630023004406a400f807207ec00d816d01a200ec008822f01aa003c90d403b828a14fc030401b80720874008822f00ca03542a38017829a486a008c1b3002e00ec00880c9038204a4460896301a21542008c05f036605a4037809b02fe00440008d8b019a0612008c1690076005c04d81b50252006c01789c102fe4f940d9823301a2004204dc06f00be06cc0b4862f254e089c0c2406f80be00ec9f282f9002e06cc18d83110ce2199407e80c30252051c06881b50392230202fc03b27ca06a40be8d5101f6026c18a403b82d206cc01d81a90c5e01a495782271eb6050a01dc05f0075018e30a80f2807706cc000816900de00ec37392b2807706cc0b4801700c600040da81c101c217147c8866501820514032803b0186093c06882810526034a070c1b501c21132069c1c1036a17147c8866505aa03040e685ff0465018e000806f0342018c0c2406fa2e624ec96c806f25b900460ac80d30da2050c29f801080bf05a4314401782d207d40fd8039002e06cc10885f3028a165410181b5037a0744086805f02f20684104896c840705a400b81f50be616540d988c083eb05b4108416982d2037c10981f48367080c51c8235049604e40d980c106c2297211ac1b5038234ca101c24b0272030436786d303f103ce1b288a301e5005e10180168463101401c41f5827205a406f80c1028a07d2113c001256616b4955421180ca07cc0a186291486184c97a83dd202107d603292ab07ba3fca032d2af00ca05a406f816f03ea00e2032c2110c524abc109806502de00e2032c1430912019410ec0d10815019629c81d3025a36540328a7d1bf5084e0b781fb00710846314888a841f051462e4207880a077a102c4050259080e101900707d24b8a101c3cf07ba40120fdc1fb03eb40341ec92f083e70824201801281cf07cc0fa80e701f107f633d800883f70fbc1ea900681cf0f4c07341f5879e0fa47fc41f39fee4aec1ee92be83e305e408e818a80ab00fc08e80930215001600280548083001402041ef800a102205fc005067502f600280bc8007001405f8002834700140d1415b82b6000a021c043000507b6002832c81f303e40014137826e000a073c0e70005019e033800283d70a8c00141e9800a3a520f2c8850005077e0028210837b00140de41b98372000a0eec005053507460028346839f096c00141cd800a40f20e3cb05000507060028eb6836f001481441b5800a51f20d9ccfd000506c60028260835f2dcc00141ad800a372a0d5c0051cd506a60028fb0834b001429341a1800a0e520cfc0051799066600281f2832b214c00141938a76000a0aac1550005053e002814e832315fc001418b800a26320c2c00512f90606002897682ff0014395402d800a00b20bec00509b505ee405800282f300144484177800a3b2a0bac00528f105c643f800282df0014723416d8d7a000a0b4cc730005059e287800282bb14340014159a6da000a0a9c6b5000505463588002828b1bac00141418d52000a09cc697000504be0028a8e825b0014665412b800a3342093c005152504960028cd4823f00145f7411b800a265201fc005007d045e0028c9e822b00145ae4111800a328a085c005194104260028a908207001452c40fb800a0d0a07bc005199103d600282c081e300145b440ed800a2d9a075c005199903a60028cce81cb179c00140df8bd6000a06ec00517d9036e0028b3a81b300145f540d5800a0aea068c5ed0005033e359800281971adc00140c38d76000a060c6b9000502de0028af8815f001457a40a5800a2fa204fc6af000501ae0028bc880d300145b54019800a01ac00c8539014900660358019065e14e45a14049800a101c1978cfb16d10066001806b0032012488d8069146a027c2f685eb017214e426a8ba31416050a04fc0af2621) (ReplayFast.packedGroup 6 0xd66708fc50fe239c44378407009238f2016cce11f8a52d2014c0130aa20efc0b3822f000607ac006813f27ca2f6409485bf1405009e43a80c701b500869c8802100a6013c02b819b00520752010c02d006a1da408c828d042a05f40d485ce803f079432f81928037057410740138026176c01080130036009c2e9834d0f52007c9a58d97227e3f140b08c44804f006c0108027009733849b240278272004ca7f86cf02f602a200dc013004e016400d804a80b3009c09c81e500e9009e01080130096174c04280dc8043004c013805900ba023404b803f064e008405485d302ce05541d683a501ba061405083910d0e12f4264853f0116049a04bc5d301d10236009805900ba009c09c81e5003601d604780f6803704e40f281cf011e006a02ec5db0025016600985db065e004c013867d0152174c0b3805902f607ac3328661080e06147c6859b15c61b7410f8a4a80b3004c2e9832f004e19f436786d300b2101c0c28c1b0b3631140a18567037d01660a286cf29fe30dc29c8058804f012c19780a90bb6174c0b38b49004e2d2a025c0a90bb6174c0b380ed01e2009ea7f86cf03d500965a5832f01e100560f2813900ea031c02e80f08027004c0f2813902ba092c13383b501e9004e0258027002619f41638025039e3e34042832f007e159c42e80150141021633e8691018e05840d38124804b012c00981610dc6228c095401380260094670804b0d2200de7e2886a80270094670804b002601cc19780ed06ca185401b8085022900960e9802700961a4400981cf1f1a18a47e2866d1ece21ac0128072804f012c3488013011a009c1b280fb00e6185479c886a811b03540258013004e03ec24381812571012e025805100f2530a017c02f03a5012e03c80130096008c04688470e1617ec7048c0e809701e4013804b0bf6047a025c0fb01aa01e42fd8b112571004e02581d303fa02340098161025d02362fd8c3a8027004c4f981d28097012c004408991460362025c08903fa023404781610095023e29c80a0811b043c04680a109da0992046c10f0a7239bc2fd8c28811307f4041c5fb06c901fe2ef860d2432027458e8e9b020201a41bf407d8bb603b2037c00303963384078809916ad01b6594814280c32ef443a80ec80bf174c7848fde80bb0cbc456834d04362e6202dc537014d01664518c2480a318541538c40808b0514086403b89da3062018c3c1014100ae02b89fe8003373400040298276000200bc151000100160678000800700040018005002e037c07280cf076206ea001c017000600ac00b80df01ca072c670803b001200a402881d3021e01140184029805201462028401053900ee0008017000a0544067808280570004002801702a200ac0ca81f680570004015801702a2052c002819501be039420281a28057000400b815102960004002801701be03940a881cb032a33840fb80090fe2068c20080b4800b000400b80e50b92033c06f800504160ec407340058002005c06785c9039604c4002941300560e7c81386aa8057122441f80a0800b00040158453002e054406f800308aa057c0728441019e0edc07180b1072204c467085c90272072c19181e103d2070c47682d907fa03ec1ff81330ace00ec4c380090142001404c8a828077053c0398179018a062a015c001026a04c400b80df01ca0544067802b03d214bc01d81e101f601b40ee81f1029e01cc0bc810f0af100ee000801701be033c2e4941301cd00ae000801701be038c0728151019e079c25b81f7090606a403681dd03e207cc66240038002037c0678bd300062a041e78abe802f000409d813902a6051400b800d0056066448c403983a63cac014402b82ea04e40a98017001a000409a80170272054c36986cf035604c40158187012e04142e1402b8272054c36980170d9e0a9451c85c30ae604e40a986d3002e1b3c1528a3905520dfc0ed81ab0466015c1e287a30b81006e0528487015d005e00b840b00a204e40a986c5289a023a00bc13902a6051436280171e7e120c04785c0802f035400b801b259e0fcc7fe401b87de0fb480040179ffe4b341f892d2801f125408a400b82ba0752002c005001e19ec005820922ba2d0a007d105000b001407f809302ba051400783930f061eac00b852f02ad005e0db834c801f001407f80930cf605740548c0b0a5e056a002c10f008900060078167003600e400285f3002e0004141802a8003003c0b38039000a17cc00b8141000206c400d815d1e1e270409480fd0266163c4604005801e059c00d80048073006c007815d02ce000403f803b0b8250fc4d6812900720edc046403b801e00040ae8167007604a4787802b001e059c000803b025206d400d81ff118100ee007801b02ce01fc1db8551005605bc460402b801e059c0c7401b801e05740b38001049604e417c816b13823c3c03e818e802f003c0d88001036a05bc09489c101fa01640c7814103c5004608780088003003c0b38000801b1b4c3678a39292202fa000c01b001a0004008803b001e004c0e984eb002e00ac257803900f63484604805d1a5d00ae299800f0646183404e82f902be027c0fc8004802f035411780168037004400d8001001a016c118816f00fa00ac7f9405b80fe016c118405d823a24446f3405b801e12bc0b782f9118208bc4b1809f0295)))) (q (q (ReplayFast.packedGroup 5 0x1e0c1008244802b381c05492c1002a4b4c1f49000802b06e41e992c88023004c0e3800b0002003c0098219002200542439145018e00fc05b811b025a3cac09380bb004614dc1f580b2802b0044007867d002a4d9406e40158022003c33e87111b85004600886190ba6194c007401180220c9c005800f0cfa004c10c8c1b002a2b8c1129357066e019412e804c802b003c005867d0026086418d8c450fe208e419b886f103a0482008c32700160004007801304320cbc243803f0022077c05b811b0c1608ac795812702020e3c02d40118026514c2e986190419002e007867d0026086400586c3116a1ecc3c5909f069a01aa005c001001e06940058181090e40e429c8bd08017000400788a303160694005867d0046067c24a803d030a174c5a6400b801e19f4009821926f6044a000c00107ce14c400780130432004400580088023003c33e8dc90025002e29f830c800300440f286650cbe198c0a2800f002608640058001063604340ce8b15051e15442ef8029062a1d240d48edf006500060f2813902ba03ec00a80008017079432f8145003e052c2ef894d001500060a281130f024d2c6e181430002261a00ac179002a3cac0a7401583ca04e40c2861902f2197c0a2801f032a052c0c5848903b2067a008c01304320044007817102261e2c392401182ba051400880150a62079c2af40158026079409c8327001e08640048015213e0b8c0f6887500c9005634181390f021e0c9a587ab0dd244fc1a681768023004c01b94a9045a3dd400480131b8203540f2813928a6003c10c90ed00220054243805f00c90056081914514ad003e009800f03a6057400a832700e201cc33d8029006a00ba01bc057001500d6009800f03a6005419380730052079409c80250c32199432f81450c163e4418d815f0c523d341f3853f00d900a60f28665045e3e44015800a802b003c00a81d2801f003c0d681d700f1003e6368037001e004c03880730cf600a401a8167009100d6009800f00e600a4038867b005e00f41b286291f8a37842a3933a805f0c9c0178fdf004900be2b980670d9e1b4c02380ef29520c3a014c3270152174c0b3825f004a019c2b986cf0da603bc01e94a90fd9003e007807d00960cbc2ed8b48801f00d4670854500521fc43d5800f077a00ba014c013043200a407d80730096013c2028167262615348fe800300de0244030404f805201cc025803599c200d2025c04b00f900a667080290152012620280359bc20d92014c013045e0c6c2ef8551297200a401580570fda0df4343817d035207142dd4029802608bc0148851005b1224016402982ce00a401a84890819) (q (ReplayFast.packedGroup 4 0x440098007001a003c5de40078026001c0008005002e00840728015003e006400e8bd31bee408a00fc01f002b004c000802101ca12242e48b4b004a0052010c01100262ef40018b970002005c0028007005a00842b2890707ce02ac7744021805a007e0e98405003100561d18364802702542e9844b0011001e000801300222d240eb80068027172400980790105004e07280d1000e0cbc05c8209000e0cbc07280270285004600085c90cf2020a007c0df000100360688010800f001c00885c901a20394078861906ca15b431b8837102a00c42d7400781da00fc1b28007078e0202003c36501da036c00085c901be185407880070c6d002e0028000800f15742d84001800e0004008800f15be228c02040078002004403140018002003c0098219000e451401f800300160044117831b0bbe52e400680f70072008403f81650292045c18180ea801b003c0098219000e451404740078016004c008822f001e086400380691e9a3e441628336800f0044007800d114601440038cdb1b2d00360088089001d001e193801100a204e4009822f00160004007801502ce05ec367800d000e007c01581631f21007e960924f04a63fda003c0030b4618e405680070bb630dc01d8c24800f496415892d3072210348008489000e18f438988350ec6) (ReplayFast.packedGroup 3 0x7400c800101ca007c00a8009000e0cbc032822515c5007e0cb8008800b000400292b7256a0f747fa401d8036001c00c800101ca005402281850c55006e00c800101ca005400d81f30285006e00c800101ca001400e801b02de07bc73a92b70dce4b5200ec0190002039400a8007040a081c315401b8002039400292cd02fe01a47de93388033000c003867d02c200042e480512985004e00981ea8007004400a80e90006001c00c80010b92037c00d867d01ee10146f0812a803300fc08580d9058e000406f82b900aa0ec403d810902e203dc25784010321005e3188228802b021c0034013802e0002008c8a3000f))) (q (ReplayFast.packedGroup 2 0xb1c00b80050572049a002c01b0032182400080e5002a008c02180d50009005e00c800101ca005400d800901ba00fc00380170222024c24380ff016e064c09340098012058400340098012001c00c800101ca19f400a80771819002600c801b0002039400a8609003a03540048043000b061407d80048013) (q (ReplayFast.packedGroup 1 0x30fc8a282c70d220cbc1a6824f1199000e00580050006007c003801501ae00040028013065e30fa002c00d0003006400080e5000e0054004803f01ba) (ReplayFast.packedGroup 0 0x400780050006005400880e9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38281 : (runProg 6 (evenMask 217) (s38281,get4 s38281 0) p38281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h87 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R (R Z6837 u24 24) u68 68),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R Z4595 u107 107),Z7463,(R u1 Z825 1)⟩,⟨Z1861,(R (R Z5450 u91 91) u117 117),Z1861,Z1861⟩,⟨(R (R Z2740 u54 54) u61 61),Z6046,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z261,Z4054,Z6931,Z261⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z4966,(R Z7613 u99 99),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5567,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6268 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4272 u90 90),(R Z7100 u99 99),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5254 u117 117),(R Z7765 u28 28),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),(R Z5683 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3325,(R Z6512 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4427,(R Z7265 u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2581 u54 54),(R (R Z5812 u107 107) u117 117),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3563,(R Z6725 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3787,(R Z6858 u68 68),(R u65 Z24 65)⟩,⟨(R u20 Z877 20),(R Z4635 u117 117),(R Z7517 u24 24),(R u20 Z877 20)⟩,⟨Z1899,(R (R Z5473 u91 91) u107 107),Z1899,Z1899⟩,⟨Z2837,Z6094,Z2837,Z2837⟩⟩,⟨⟨Z295,(R Z4087 u107 107),(R Z6964 u99 99),Z295⟩,⟨Z1124,(R Z5019 u106 106),(R Z7668 u99 99),Z1124⟩,⟨Z2057,Z5602,Z2057,Z2057⟩,⟨(R (R Z3094 u28 28) u64 64),Z6342,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4307 u90 90),Z7147,(R Z514 u12 12)⟩,⟨(R u126 Z1542 126),Z5285,Z7810,(R u126 Z1542 126)⟩,⟨(R Z2344 u111 111),(R Z5718 u107 107),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3375,(R Z6549 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z702,(R Z4475 u106 106),Z7307,Z702⟩,⟨Z1736,(R (R Z5383 u90 90) u107 107),Z1736,Z1736⟩,⟨Z2612,(R Z5853 u117 117),Z2612,Z2612⟩,⟨Z3609,(R Z6748 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z6886,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),Z4676,Z7559,(R u20 Z926 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5495 u91 91) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z6162,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4192 u90 90),Z7003,(R u71 Z324 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5049,(R Z7710 u24 24),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2091 57),Z5626,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6404,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4342 u91 91),Z7183,(R u76 Z595 76)⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R (R Z5753 u106 106) u107 107),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3425,(R Z6604 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),(R Z4520 u107 107),Z7365,(R u71 Z739 71)⟩,⟨Z1773,(R Z5406 u90 90),Z1773,Z1773⟩,⟨(R Z2662 u99 99),(R Z5968 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3644,(R (R Z6783 u28 28) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R Z6906 u24 24),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,Z4935,(R (R Z7590 u28 28) u99 99),Z1027⟩,⟨Z1971,Z5525,Z1971,Z1971⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4231,Z7054,(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R Z5216 u91 91),(R Z7740 u28 28),(R Z1312 u28 28)⟩,⟨(R u47 Z2194 47),(R Z5659 u117 117),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u126 Z3210 126),(R Z6456 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z631,(R Z4383 u106 106),(R Z7228 u28 28),Z631⟩,⟨Z1646,(R (R Z5343 u90 90) u107 107),Z1646,Z1646⟩,⟨(R Z2504 u111 111),(R Z5777 u106 106),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3475,Z6688,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z790 76),(R Z4562 u106 106),Z7417,(R u76 Z790 76)⟩,⟨Z1829,(R Z5432 u91 91),Z1829,Z1829⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6001 u68 68) u99 99),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3707,(R Z6812 u68 68),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R (R Z6842 u28 28) u68 68),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4603 u107 107),(R Z7470 u99 99),(R u65 Z845 65)⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5457 u91 91),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u126 Z2815 126),Z6056,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4060 u90 90),Z6941,Z268⟩,⟨Z1105,Z4979,Z7623,Z1105⟩,⟨Z2030,(R Z5577 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6296,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z446,(R (R Z4279 u90 90) u107 107),(R (R Z7118 u24 24) u28 28),Z446⟩,⟨Z1484,(R (R Z5268 u106 106) u107 107),(R Z7777 u99 99),Z1484⟩,⟨Z2285,(R Z5689 u117 117),Z2285,Z2285⟩,⟨Z3333,(R Z6525 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z681,(R Z4435 u107 107),(R Z7273 u99 99),Z681⟩,⟨(R u65 Z1694 65),(R Z5367 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u54 54),Z5821,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3569,(R Z6734 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R (R Z6864 u68 68) u99 99),(R u65 Z28 65)⟩,⟨Z897,Z4644,(R (R Z7524 u28 28) u99 99),Z897⟩,⟨(R Z1920 u117 117),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6112,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4094,(R Z6972 u28 28),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z5025 u107 107) u117 117),(R (R Z7689 u24 24) u28 28),Z1128⟩,⟨Z2069,(R Z5610 u106 106),Z2069,Z2069⟩,⟨Z3105,(R Z6360 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4318 u91 91),(R Z7153 u99 99),(R (R Z545 u91 91) u107 107)⟩,⟨Z1554,Z5292,(R Z7821 u99 99),Z1554⟩,⟨(R u126 Z2377 126),Z5725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z6565 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4487,(R Z7322 u28 28),(R u7 Z707 7)⟩,⟨Z1750,(R (R Z5388 u90 90) u107 107),Z1750,Z1750⟩,⟨Z2623,(R Z5874 u68 68),Z2623,Z2623⟩,⟨Z3614,(R Z6756 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z6890 u24 24),(R u1 Z44 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4695 u117 117),Z7572,(R (R Z966 u84 84) u87 87)⟩,⟨Z1954,(R (R Z5504 u91 91) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6176,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4203,(R Z7016 u99 99),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5196 u90 90),(R (R Z7716 u24 24) u99 99),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z5632,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),(R Z6412 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,(R Z4350 u91 91),(R Z7195 u99 99),Z599⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R Z5321 u90 90) u91 91),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u47 Z2461 47),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3441,Z6624,Z3441,Z3441⟩⟩,⟨⟨(R Z754 u111 111),Z4528,(R Z7379 u99 99),(R Z754 u111 111)⟩,⟨Z1791,(R Z5418 u91 91),Z1791,Z1791⟩,⟨Z2666,(R Z5977 u68 68),Z2666,Z2666⟩,⟨Z3654,(R Z6789 u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3879,Z6911,(R u20 Z160 20)⟩,⟨Z1044,(R Z4946 u90 90),(R Z7595 u28 28),Z1044⟩,⟨Z1976,(R Z5544 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,Z7066,(R u1 Z389 1)⟩,⟨Z1361,Z5228,(R Z7744 u28 28),Z1361⟩,⟨Z2213,(R Z5665 u106 106),Z2213,Z2213⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6472,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z644,Z4391,(R Z7240 u24 24),Z644⟩,⟨Z1652,(R Z5347 u90 90),Z1652,Z1652⟩,⟨(R u57 Z2509 57),(R Z5789 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z6710,Z3505,Z3505⟩⟩,⟨⟨Z798,(R Z4567 u106 106),(R Z7435 u24 24),Z798⟩,⟨Z1833,(R Z5436 u91 91),Z1833,Z1833⟩,⟨Z2695,(R Z6008 u68 68),Z2695,Z2695⟩,⟨Z3713,(R (R Z6818 u24 24) u68 68),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R (R Z6847 u28 28) u68 68),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4608 u107 107) u117 117),(R Z7490 u24 24),(R u65 Z853 65)⟩,⟨Z1874,(R Z5462 u91 91),Z1874,Z1874⟩,⟨Z2825,(R Z6064 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z272,Z4076,(R Z6949 u28 28),Z272⟩,⟨Z1113,Z4985,(R (R Z7636 u24 24) u99 99),Z1113⟩,⟨Z2041,Z5591,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6312 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z460,(R Z4286 u90 90),(R Z7124 u24 24),Z460⟩,⟨Z1496,(R (R Z5273 u106 106) u117 117),Z7789,Z1496⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5698 u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3341,(R Z6532 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z687,Z4443,Z7278,Z687⟩,⟨Z1712,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1712,Z1712⟩,⟨Z2596,Z5830,Z2596,Z2596⟩,⟨Z3575,(R Z6739 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z6869 u68 68),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z4658 u117 117),(R Z7529 u28 28),(R Z913 u84 84)⟩,⟨Z1924,(R Z5483 u91 91),Z1924,Z1924⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6128 u24 24),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),Z4102,Z6976,(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),Z5034,(R (R Z7695 u24 24) u28 28),(R u7 Z1146 7)⟩,⟨Z2078,(R Z5615 u106 106),Z2078,Z2078⟩,⟨Z3115,Z6370,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z578 76),(R Z4325 u91 91),Z7163,(R u76 Z578 76)⟩,⟨(R u63 Z1562 63),Z5298,(R Z7828 u99 99),(R u63 Z1562 63)⟩,⟨(R u126 Z2390 126),Z5733,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z6576 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4494,Z7330,(R u7 Z716 7)⟩,⟨(R Z1759 u106 106),(R (R Z5393 u90 90) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2635,Z5934,Z2635,Z2635⟩,⟨Z3618,(R Z6760 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z6894 u99 99),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z4715 u117 117),(R (R Z7581 u24 24) u99 99),(R u20 Z974 20)⟩,⟨Z1960,(R Z5512 u107 107),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z6190 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4214 u106 106),Z7026,(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),(R Z5208 u91 91),(R Z7726 u24 24),(R u57 Z1253 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5639 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3202 126),(R Z6422 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,(R Z4363 u91 91),(R Z7204 u24 24),Z609⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5327 u90 90),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2491,(R (R Z5764 u106 106) u117 117),Z2491,Z2491⟩,⟨Z3454,(R Z6636 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R Z779 u12 12),Z4545,(R Z7404 u99 99),(R Z779 u12 12)⟩,⟨Z1821,(R (R Z5422 u91 91) u107 107),Z1821,Z1821⟩,⟨(R u56 Z2672 56),(R (R Z5986 u24 24) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3665,(R (R Z6799 u68 68) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z6919,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4954 u91 91),Z7600,(R (R Z1072 u87 87) u117 117)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5554 u107 107),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u121 Z2963 121),Z6245,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4256 u90 90) u91 91),(R Z7075 u99 99),(R u1 Z405 1)⟩,⟨(R u76 Z1439 76),(R Z5238 u107 107),(R (R Z7750 u28 28) u99 99),(R u76 Z1439 76)⟩,⟨Z2245,(R Z5670 u106 106),Z2245,Z2245⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6493 u24 24) u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z650,Z4400,(R Z7247 u24 24),Z650⟩,⟨Z1656,(R (R Z5353 u90 90) u106 106),Z1656,Z1656⟩,⟨(R u57 Z2525 57),(R Z5794 u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3517,(R Z6715 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z804,(R (R Z4576 u106 106) u117 117),(R Z7445 u28 28),Z804⟩,⟨Z1837,(R Z5441 u91 91),Z1837,Z1837⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6022 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3727,(R Z6827 u68 68),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z6851 u68 68),(R u65 Z20 65)⟩,⟨Z864,Z4622,Z7506,Z864⟩,⟨Z1893,(R (R Z5467 u91 91) u106 106),Z1893,Z1893⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6076 u99 99),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z291,(R Z4082 u106 106),(R Z6960 u24 24),Z291⟩,⟨Z1118,Z4997,(R Z7650 u28 28),Z1118⟩,⟨(R u56 Z2047 56),(R Z5598 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6322 u99 99),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4296 u90 90),(R Z7135 u28 28),(R u76 Z467 76)⟩,⟨(R u126 Z1530 126),(R Z5279 u107 107),(R Z7801 u99 99),(R u126 Z1530 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5712 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,(R Z6538 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z696,Z4462,Z7292,Z696⟩,⟨Z1724,(R (R Z5377 u90 90) u106 106),Z1724,Z1724⟩,⟨Z2607,Z5841,Z2607,Z2607⟩,⟨Z3593,(R Z6743 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z6879 u68 68),(R u1 Z36 1)⟩,⟨Z917,Z4666,(R Z7547 u99 99),Z917⟩,⟨Z1937,(R Z5489 u91 91),Z1937,Z1937⟩,⟨(R u56 (R (R Z2901 u24 24) u54 54) 56),Z6138,(R u56 (R (R Z2901 u24 24) u54 54) 56),(R u56 (R (R Z2901 u24 24) u54 54) 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R Z6990 u24 24),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5040,(R Z7703 u24 24),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2082 u120 120),(R Z5620 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3120,Z6382,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4334 u91 91) u107 107),Z7175,(R u76 Z588 76)⟩,⟨(R u63 Z1566 63),(R (R Z5313 u90 90) u91 91),Z7845,(R u63 Z1566 63)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z5741,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3415,Z6593,Z3415,Z3415⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z4508,(R Z7348 u24 24),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1763 u106 106),(R (R Z5399 u90 90) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2646,(R Z5958 u68 68),Z2646,Z2646⟩,⟨Z3633,(R (R Z6772 u68 68) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z6899,Z88⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z4924,(R Z7586 u24 24),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1965,Z5516,Z1965,Z1965⟩,⟨(R u121 Z2951 121),Z6202,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4224,(R Z7042 u24 24),(R u7 Z343 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5212 u91 91) u106 106),(R (R Z7734 u28 28) u99 99),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2159 u46 46),(R Z5648 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3206 126),Z6436,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z623,Z4376,(R Z7217 u28 28),Z623⟩,⟨Z1639,(R Z5338 u90 90),Z1639,Z1639⟩,⟨Z2500,(R (R Z5770 u106 106) u117 117),Z2500,Z2500⟩,⟨Z3469,Z6656,Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4555 u106 106) u107 107),(R Z7412 u24 24),(R Z784 u12 12)⟩,⟨Z1825,(R Z5426 u91 91),Z1825,Z1825⟩,⟨(R u56 Z2678 56),(R (R Z5992 u28 28) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,(R (R Z6808 u28 28) u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3914 u91 91),Z6924,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4960 u91 91),(R Z7605 u99 99),Z1076⟩,⟨(R u7 Z1993 7),Z5561,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4262 u90 90),(R Z7088 u99 99),(R u65 Z422 65)⟩,⟨Z1464,Z5242,(R Z7759 u28 28),Z1464⟩,⟨Z2253,(R Z5675 u107 107),Z2253,Z2253⟩,⟨Z3320,(R Z6504 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z654,Z4413,(R Z7252 u28 28),Z654⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5800 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R (R Z6720 u24 24) u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R Z4590 u107 107),Z7456,(R u1 Z817 1)⟩,⟨Z1844,(R Z5446 u91 91),Z1844,Z1844⟩,⟨(R (R Z2718 u84 84) u120 120),Z6032,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3737,(R (R (R Z6832 u24 24) u68 68) u99 99),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R (R Z6839 u28 28) u68 68),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z4596 u107 107),Z7464,(R u1 Z827 1)⟩,⟨(R Z1865 u99 99),(R Z5452 u91 91),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6048,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z263,Z4055,Z6932,Z263⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4970 u107 107),(R Z7614 u99 99),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z5568 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6272,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4274 u90 90) u106 106),Z7101,(R u65 Z431 65)⟩,⟨Z1475,Z5256,(R Z7768 u28 28),Z1475⟩,⟨(R Z2266 u12 12),Z5685,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3326,(R Z6514 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4430 u106 106),Z7267,(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R (R Z5364 u90 90) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u54 54),Z5817,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3564,(R Z6726 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R Z6859 u68 68),(R u65 Z25 65)⟩,⟨(R u20 Z879 20),(R Z4636 u117 117),(R Z7520 u24 24),(R u20 Z879 20)⟩,⟨Z1902,(R (R Z5474 u91 91) u107 107),Z1902,Z1902⟩,⟨Z2838,Z6100,Z2838,Z2838⟩⟩,⟨⟨Z296,(R Z4088 u107 107),Z6965,Z296⟩,⟨Z1125,(R Z5022 u107 107),(R Z7671 u99 99),Z1125⟩,⟨Z2058,Z5603,Z2058,Z2058⟩,⟨(R (R Z3097 u28 28) u64 64),Z6348,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4308 u90 90),Z7148,(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),Z5287,Z7813,(R u126 Z1546 126)⟩,⟨(R Z2345 u111 111),(R Z5719 u107 107),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3376,(R Z6550 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z703,(R Z4478 u107 107),(R Z7313 u99 99),Z703⟩,⟨Z1738,(R (R Z5384 u90 90) u107 107),Z1738,Z1738⟩,⟨Z2613,Z5855,Z2613,Z2613⟩,⟨Z3610,(R Z6749 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z6887,(R u1 Z41 1)⟩,⟨Z928,(R Z4679 u117 117),(R Z7567 u24 24),Z928⟩,⟨Z1951,(R Z5497 u91 91),Z1951,Z1951⟩,⟨(R u57 Z2935 57),Z6164,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4195 u91 91),(R Z7009 u99 99),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5052 u117 117),(R (R Z7712 u24 24) u99 99),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z5627,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6406 u24 24),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4343 u91 91),(R Z7191 u24 24),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u47 Z2423 47),(R (R Z5754 u106 106) u107 107),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3427,Z6610,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4523,(R Z7370 u99 99),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5408 u90 90) u117 117),Z1787,Z1787⟩,⟨(R Z2663 u99 99),(R Z5972 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3645,(R Z6785 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R Z6907 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z4937 u90 90) u91 91),(R Z7591 u28 28),Z1032⟩,⟨Z1972,Z5527,Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z6216,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4236,(R Z7058 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5217 u91 91),(R (R Z7741 u28 28) u99 99),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2196 47),Z5661,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6460,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨Z632,(R Z4386 u107 107),(R Z7231 u99 99),Z632⟩,⟨Z1649,(R Z5344 u90 90),Z1649,Z1649⟩,⟨(R Z2505 u111 111),(R (R Z5779 u106 106) u117 117),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3498,Z6694,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z795 76),(R Z4563 u106 106),Z7418,(R u76 Z795 76)⟩,⟨Z1830,(R (R Z5433 u91 91) u106 106),Z1830,Z1830⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6002 u68 68) u99 99),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3708,(R Z6813 u68 68),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R (R Z6843 u28 28) u68 68),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4604 u107 107),(R Z7472 u99 99),(R u65 Z847 65)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z5458 u91 91),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u126 Z2816 126),(R Z6058 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R Z4064 u91 91),Z6942,Z269⟩,⟨Z1106,(R Z4982 u107 107),Z7625,Z1106⟩,⟨(R u56 Z2033 56),Z5579,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3022 57),Z6300,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,(R Z4282 u90 90),(R Z7120 u24 24),Z450⟩,⟨Z1487,(R Z5269 u106 106),(R Z7778 u99 99),Z1487⟩,⟨(R u76 Z2286 76),Z5691,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3335,(R Z6526 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z683,Z4439,(R Z7274 u99 99),Z683⟩,⟨(R u65 Z1695 65),(R Z5368 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2587,(R Z5824 u117 117),Z2587,Z2587⟩,⟨Z3570,(R Z6735 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R (R Z6865 u68 68) u99 99),(R u65 Z29 65)⟩,⟨Z909,Z4650,(R Z7525 u28 28),Z909⟩,⟨(R Z1921 u117 117),(R (R Z5479 u91 91) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6120,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4095,Z6973,(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5027 u107 107),(R (R (R Z7690 u24 24) u28 28) u99 99),(R u7 Z1141 7)⟩,⟨Z2071,(R Z5611 u106 106),Z2071,Z2071⟩,⟨Z3106,(R Z6362 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z573 76),(R Z4319 u91 91),(R Z7154 u99 99),(R u76 Z573 76)⟩,⟨(R u63 Z1557 63),Z5293,(R Z7822 u99 99),(R u63 Z1557 63)⟩,⟨(R u126 Z2382 126),(R Z5728 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R Z6568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4488,Z7323,(R u7 Z710 7)⟩,⟨Z1751,(R Z5390 u90 90),Z1751,Z1751⟩,⟨Z2629,Z5886,Z2629,Z2629⟩,⟨Z3615,(R (R Z6757 u68 68) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z6891 u28 28),(R u1 Z45 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z4696 u117 117),Z7576,(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1955,Z5509,Z1955,Z1955⟩,⟨(R u57 Z2941 57),Z6180,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4206,(R Z7017 u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1244 57),(R (R Z5199 u90 90) u107 107),(R (R Z7717 u24 24) u99 99),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),Z5633,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3199 126),Z6416,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z602,(R Z4352 u91 91),Z7197,Z602⟩,⟨Z1606,(R (R Z5322 u90 90) u91 91),Z1606,Z1606⟩,⟨(R u47 Z2463 47),(R (R Z5759 u106 106) u107 107),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3443,Z6628,Z3443,Z3443⟩⟩,⟨⟨Z758,Z4530,Z7383,Z758⟩,⟨Z1818,(R Z5419 u91 91),Z1818,Z1818⟩,⟨(R u56 Z2667 56),(R Z5978 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3656,(R Z6791 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3880,Z6912,(R Z163 u12 12)⟩,⟨Z1046,(R Z4950 u90 90),(R Z7596 u28 28),Z1046⟩,⟨Z1977,(R Z5549 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6236,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,Z7068,(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5233,(R Z7746 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R Z5666 u106 106),Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z6476,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z646,Z4392,(R (R Z7241 u24 24) u99 99),Z646⟩,⟨Z1653,(R (R Z5348 u90 90) u117 117),Z1653,Z1653⟩,⟨(R u57 Z2512 57),(R Z5790 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,Z6712,Z3509,Z3509⟩⟩,⟨⟨Z799,(R Z4570 u106 106),(R Z7436 u24 24),Z799⟩,⟨Z1834,(R Z5437 u91 91),Z1834,Z1834⟩,⟨Z2700,(R Z6012 u68 68),Z2700,Z2700⟩,⟨Z3715,(R (R Z6819 u28 28) u68 68),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R Z6848 u68 68),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4614 u107 107),(R Z7491 u28 28),(R u65 Z854 65)⟩,⟨Z1877,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1877,Z1877⟩,⟨(R u56 Z2826 56),Z6068,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z287,Z4078,(R Z6952 u99 99),Z287⟩,⟨Z1114,Z4986,(R Z7643 u28 28),Z1114⟩,⟨(R u56 Z2042 56),Z5593,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3033 57),Z6316,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4288 u90 90),(R Z7126 u24 24),(R Z461 u12 12)⟩,⟨Z1497,(R Z5275 u106 106),Z7792,Z1497⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨Z3351,(R Z6534 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z689,Z4450,Z7283,Z689⟩,⟨Z1713,(R (R Z5374 u90 90) u106 106),Z1713,Z1713⟩,⟨Z2598,(R Z5833 u117 117),Z2598,Z2598⟩,⟨Z3579,(R Z6740 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R Z6872 u68 68),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4659 u117 117),(R Z7530 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5484 u91 91) u117 117),Z1925,Z1925⟩,⟨(R u56 Z2884 56),(R Z6130 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4107 u117 117),(R Z6984 u24 24),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5036,(R (R Z7696 u24 24) u28 28),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R Z5617 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3117,(R Z6374 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z579 76),(R Z4327 u91 91),Z7165,(R u76 Z579 76)⟩,⟨(R u63 Z1563 63),Z5301,(R Z7829 u99 99),(R u63 Z1563 63)⟩,⟨(R u126 Z2394 126),(R Z5734 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z6580,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4496,(R Z7333 u28 28),(R u7 Z719 7)⟩,⟨(R Z1760 u106 106),(R Z5395 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2638,Z5950,Z2638,Z2638⟩,⟨Z3619,(R Z6762 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z6895,(R u65 Z69 65)⟩,⟨(R u20 Z980 20),(R Z4716 u117 117),(R Z7582 u24 24),(R u20 Z980 20)⟩,⟨Z1961,Z5513,Z1961,Z1961⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6192 u24 24),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4216 u106 106),Z7027,(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R Z5209 u91 91),(R Z7728 u24 24),(R u57 Z1254 57)⟩,⟨Z2145,Z5641,Z2145,Z2145⟩,⟨(R u126 Z3203 126),(R Z6424 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z618,(R Z4364 u91 91),(R Z7205 u28 28),Z618⟩,⟨Z1633,(R Z5328 u90 90),Z1633,Z1633⟩,⟨Z2495,(R Z5766 u106 106),Z2495,Z2495⟩,⟨Z3455,(R Z6646 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R Z780 u12 12),Z4547,Z7406,(R Z780 u12 12)⟩,⟨Z1822,(R Z5423 u91 91),Z1822,Z1822⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z5988 u24 24) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3666,(R Z6801 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,Z6920,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z4957 u91 91) u107 107),Z7601,(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5555 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6248,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4258 u90 90),Z7077,(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5239,(R (R Z7752 u28 28) u99 99),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2247,(R Z5672 u107 107),Z2247,Z2247⟩,⟨Z3317,(R (R Z6494 u24 24) u28 28),Z3317,Z3317⟩⟩,⟨⟨Z651,Z4404,(R Z7248 u28 28),Z651⟩,⟨Z1657,(R (R Z5354 u90 90) u107 107),Z1657,Z1657⟩,⟨(R u121 Z2535 121),(R Z5796 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z6716 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z808,(R Z4582 u106 106),(R (R Z7446 u28 28) u99 99),Z808⟩,⟨Z1838,(R Z5443 u91 91),Z1838,Z1838⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6024 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3729,(R (R (R Z6829 u24 24) u28 28) u68 68),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R Z6852 u68 68),(R u65 Z21 65)⟩,⟨(R u20 Z866 20),Z4623,(R (R Z7512 u24 24) u28 28),(R u20 Z866 20)⟩,⟨Z1894,(R (R Z5468 u91 91) u106 106),Z1894,Z1894⟩,⟨(R u56 Z2832 56),Z6080,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z292,(R Z4083 u106 106),(R Z6961 u28 28),Z292⟩,⟨Z1119,Z5000,Z7654,Z1119⟩,⟨Z2048,(R Z5599 u107 107),Z2048,Z2048⟩,⟨Z3071,(R Z6324 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4299 u90 90) u117 117),Z7140,(R u76 Z477 76)⟩,⟨(R u126 Z1535 126),(R Z5280 u107 107),Z7803,(R u126 Z1535 126)⟩,⟨Z2330,(R (R Z5713 u106 106) u117 117),Z2330,Z2330⟩,⟨Z3359,(R (R Z6542 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z699,Z4464,Z7293,Z699⟩,⟨Z1726,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1726,Z1726⟩,⟨Z2608,(R Z5843 u117 117),Z2608,Z2608⟩,⟨Z3594,(R Z6744 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z6883 u68 68),(R u1 Z37 1)⟩,⟨(R u20 Z918 20),Z4667,(R Z7548 u99 99),(R u20 Z918 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5490 u91 91) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6142 u99 99),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R (R Z6994 u28 28) u99 99),(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5043 u117 117),(R (R Z7705 u24 24) u99 99),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2083,(R (R Z5621 u107 107) u117 117),Z2083,Z2083⟩,⟨Z3121,Z6394,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4336 u91 91) u107 107),Z7176,(R u76 Z591 76)⟩,⟨(R u63 Z1568 63),(R (R Z5314 u90 90) u91 91),Z7851,(R u63 Z1568 63)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z5743 u117 117),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3420,Z6596,Z3420,Z3420⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4514 u106 106),(R Z7354 u28 28),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1764 u106 106),(R Z5401 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,(R Z5960 u68 68),Z2648,Z2648⟩,⟨Z3635,(R Z6773 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,Z6900,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z4929,(R Z7587 u24 24),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1966,Z5519,Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z6204,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4226,Z7045,(R u71 Z362 71)⟩,⟨Z1296,(R (R Z5213 u91 91) u107 107),(R Z7736 u28 28),Z1296⟩,⟨Z2160,Z5655,Z2160,Z2160⟩,⟨(R u126 Z3207 126),Z6445,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,Z4379,Z7218,Z625⟩,⟨Z1640,(R Z5340 u90 90),Z1640,Z1640⟩,⟨(R Z2501 u111 111),(R Z5772 u106 106),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3470,Z6672,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4556 u106 106) u107 107),(R Z7413 u28 28),(R u76 Z785 76)⟩,⟨Z1826,(R (R Z5427 u91 91) u117 117),Z1826,Z1826⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z5996 u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3689,(R Z6809 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3931,(R Z6925 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4961 u91 91),Z7607,Z1082⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5562 u117 117),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6260,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u90 90),Z7095,(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5245,(R Z7761 u28 28),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,(R (R Z5676 u107 107) u117 117),Z2254,Z2254⟩,⟨Z3321,(R (R Z6506 u24 24) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z657,Z4415,(R Z7255 u28 28),Z657⟩,⟨(R u1 Z1666 1),(R Z5358 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R (R Z5803 u107 107) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R (R Z6721 u28 28) u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z819 1),(R Z4591 u107 107),Z7457,(R u1 Z819 1)⟩,⟨Z1855,(R Z5447 u91 91),Z1855,Z1855⟩,⟨Z2731,Z6036,Z2731,Z2731⟩,⟨Z3738,(R (R Z6833 u24 24) u68 68),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R (R Z6840 u28 28) u68 68),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4598 u107 107),Z7466,(R u65 Z840 65)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z5455 u91 91) u107 107),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6049,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z264,Z4056,Z6937,Z264⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z4972,(R Z7616 u99 99),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5570,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6276,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z436,(R (R Z4276 u90 90) u106 106),Z7102,Z436⟩,⟨Z1476,Z5261,(R Z7769 u99 99),Z1476⟩,⟨(R Z2267 u12 12),Z5687,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3328,(R Z6516 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z679,(R Z4433 u107 107),Z7268,Z679⟩,⟨(R u1 Z1678 1),(R Z5365 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2584,Z5818,Z2584,Z2584⟩,⟨Z3566,(R Z6731 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R Z6861 u68 68),(R u65 Z26 65)⟩,⟨Z881,Z4641,(R Z7522 u28 28),Z881⟩,⟨Z1908,(R (R Z5475 u91 91) u107 107),Z1908,Z1908⟩,⟨(R u63 Z2840 63),Z6104,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z297,Z4091,Z6966,Z297⟩,⟨Z1126,(R Z5023 u107 107),Z7678,Z1126⟩,⟨Z2061,(R (R Z5608 u106 106) u107 107),Z2061,Z2061⟩,⟨Z3102,Z6356,Z3102,Z3102⟩⟩,⟨⟨(R Z518 u12 12),(R Z4315 u91 91),Z7150,(R Z518 u12 12)⟩,⟨(R Z1547 u90 90),(R Z5288 u117 117),Z7814,(R Z1547 u90 90)⟩,⟨Z2346,(R Z5720 u107 107),Z2346,Z2346⟩,⟨Z3378,(R Z6554 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z704,(R Z4480 u107 107),Z7318,Z704⟩,⟨Z1741,(R (R Z5385 u90 90) u107 107),Z1741,Z1741⟩,⟨Z2619,(R Z5858 u117 117),Z2619,Z2619⟩,⟨Z3611,(R (R Z6753 u24 24) u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,Z6888,(R u1 Z42 1)⟩,⟨Z943,Z4687,(R Z7568 u28 28),Z943⟩,⟨Z1952,(R (R Z5499 u91 91) u117 117),Z1952,Z1952⟩,⟨(R u57 Z2936 57),Z6168,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4196 u91 91),Z7011,(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5193 u90 90) u91 91),(R (R Z7713 u24 24) u99 99),Z1235⟩,⟨(R u57 Z2095 57),(R Z5628 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),(R Z6408 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4344 u91 91),Z7193,(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5319 u90 90) u91 91),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2454,(R (R Z5755 u106 106) u107 107),Z2454,Z2454⟩,⟨Z3428,Z6614,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4524,Z7372,(R u71 Z745 71)⟩,⟨Z1788,(R Z5410 u90 90),Z1788,Z1788⟩,⟨(R Z2664 u99 99),(R Z5974 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3647,(R (R Z6786 u68 68) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,Z6909,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z4940 u90 90),(R Z7592 u28 28),Z1038⟩,⟨Z1974,Z5530,Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6218,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4239 u117 117),(R Z7061 u99 99),(R u71 Z370 71)⟩,⟨Z1355,(R Z5220 u91 91),(R Z7742 u28 28),Z1355⟩,⟨Z2198,(R (R Z5663 u106 106) u107 107),Z2198,Z2198⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6464,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨Z635,(R Z4387 u107 107),Z7232,Z635⟩,⟨Z1650,(R Z5345 u90 90),Z1650,Z1650⟩,⟨Z2506,(R Z5781 u106 106),Z2506,Z2506⟩,⟨Z3501,Z6700,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z796 76),(R Z4564 u106 106),(R Z7427 u99 99),(R u76 Z796 76)⟩,⟨Z1831,(R (R Z5434 u91 91) u107 107),Z1831,Z1831⟩,⟨(R u20 Z2686 20),(R (R Z6004 u68 68) u99 99),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3710,(R Z6816 u68 68),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R (R Z6844 u28 28) u68 68),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4606 u107 107) u117 117),Z7479,(R u65 Z849 65)⟩,⟨(R Z1870 u68 68),(R Z5459 u91 91),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u126 Z2818 126),(R Z6060 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,Z4067,Z6946,Z270⟩,⟨Z1108,Z4983,Z7626,Z1108⟩,⟨Z2035,(R Z5582 u117 117),Z2035,Z2035⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6304,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z458,(R Z4283 u90 90),(R (R Z7121 u24 24) u99 99),Z458⟩,⟨Z1490,(R Z5270 u106 106),(R Z7780 u99 99),Z1490⟩,⟨(R u76 Z2287 76),Z5693,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3337,(R Z6528 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z684,Z4440,(R Z7276 u99 99),Z684⟩,⟨(R u65 Z1703 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,Z5826,Z2589,Z2589⟩,⟨Z3572,(R (R Z6737 u24 24) u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R (R Z6867 u68 68) u99 99),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4654,(R Z7526 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5481 u91 91),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6124,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4096,Z6974,(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5029,(R (R Z7692 u24 24) u28 28),(R u7 Z1143 7)⟩,⟨Z2074,(R Z5612 u106 106),Z2074,Z2074⟩,⟨Z3107,(R Z6364 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z575 76),(R Z4322 u91 91),(R Z7156 u99 99),(R u76 Z575 76)⟩,⟨Z1558,(R Z5294 u117 117),(R Z7823 u99 99),Z1558⟩,⟨(R u126 Z2384 126),Z5730,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z6572,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R Z7325 u99 99),(R u7 Z713 7)⟩,⟨Z1754,(R Z5391 u90 90),Z1754,Z1754⟩,⟨Z2632,Z5918,Z2632,Z2632⟩,⟨Z3616,(R Z6758 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z6892,(R u65 Z66 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4702,(R (R Z7578 u24 24) u28 28),(R (R Z969 u87 87) u91 91)⟩,⟨Z1956,Z5510,Z1956,Z1956⟩,⟨(R u57 Z2945 57),Z6184,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4208,(R Z7018 u99 99),Z334⟩,⟨(R u57 Z1245 57),(R Z5201 u90 90),(R Z7723 u24 24),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R Z5634 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6418,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z605,(R (R Z4356 u91 91) u117 117),Z7198,Z605⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5323 u90 90) u91 91) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z5761 u106 106),Z2472,Z2472⟩,⟨Z3445,(R Z6632 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z772,(R Z4539 u117 117),Z7388,Z772⟩,⟨Z1819,(R Z5420 u91 91),Z1819,Z1819⟩,⟨(R u20 Z2670 20),(R Z5980 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3661,(R (R Z6795 u24 24) u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z6915,Z194⟩,⟨Z1049,(R Z4952 u91 91),(R Z7598 u99 99),Z1049⟩,⟨(R u7 Z1981 7),(R Z5551 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6240,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4254 u90 90) u91 91),(R Z7072 u28 28),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5235,(R (R Z7748 u28 28) u99 99),(R Z1364 u28 28)⟩,⟨Z2243,(R Z5667 u106 106),Z2243,Z2243⟩,⟨(R u126 Z3303 126),Z6488,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z647,Z4394,(R Z7243 u24 24),Z647⟩,⟨Z1654,(R Z5350 u90 90),Z1654,Z1654⟩,⟨(R u57 Z2518 57),(R Z5791 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z6713 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z800,(R Z4571 u106 106),(R (R Z7437 u24 24) u99 99),Z800⟩,⟨Z1835,(R Z5438 u91 91),Z1835,Z1835⟩,⟨Z2706,(R Z6014 u68 68),Z2706,Z2706⟩,⟨Z3716,(R Z6820 u68 68),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R (R Z6849 u68 68) u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4615 u107 107),Z7496,(R u65 Z856 65)⟩,⟨Z1879,(R (R Z5465 u91 91) u106 106),Z1879,Z1879⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6072,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z288,Z4079,Z6954,Z288⟩,⟨Z1115,Z4989,(R Z7646 u28 28),Z1115⟩,⟨(R u56 Z2044 56),(R Z5594 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3034 57),Z6318,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4291 u90 90),(R (R Z7130 u28 28) u99 99),(R Z462 u12 12)⟩,⟨Z1498,(R Z5277 u107 107),(R Z7798 u99 99),Z1498⟩,⟨(R u47 Z2306 47),(R Z5703 u117 117),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3352,(R Z6536 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z693,Z4452,Z7285,Z693⟩,⟨Z1714,(R (R Z5375 u90 90) u106 106),Z1714,Z1714⟩,⟨Z2602,Z5838,Z2602,Z2602⟩,⟨Z3589,(R (R Z6741 u68 68) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R Z6874 u68 68),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4660 u117 117),(R Z7532 u99 99),(R Z915 u90 90)⟩,⟨Z1928,(R Z5486 u91 91),Z1928,Z1928⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6132 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4108 u117 117),(R (R Z6985 u24 24) u99 99),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5037,(R (R Z7698 u24 24) u99 99),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R Z5618 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,(R Z6376 u99 99),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4330 u91 91) u106 106),Z7173,(R u76 Z584 76)⟩,⟨Z1564,Z5305,(R Z7832 u99 99),Z1564⟩,⟨(R u47 Z2402 47),Z5736,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3412,Z6584,Z3412,Z3412⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z4500 u117 117),Z7338,(R u47 (R u7 Z720 7) 47)⟩,⟨Z1761,(R Z5397 u90 90),Z1761,Z1761⟩,⟨Z2640,(R Z5954 u68 68),Z2640,Z2640⟩,⟨Z3620,(R Z6764 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z6896,(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R Z4921 u90 90),(R Z7583 u24 24),(R u20 Z986 20)⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R u121 Z2949 121),(R Z6196 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4219 u107 107),Z7029,(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5210 u91 91),(R Z7729 u24 24),(R u121 Z1279 121)⟩,⟨Z2151,(R Z5643 u117 117),Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z6428,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,Z4371,Z7210,Z620⟩,⟨Z1637,(R Z5333 u90 90),Z1637,Z1637⟩,⟨Z2497,(R Z5768 u106 106),Z2497,Z2497⟩,⟨Z3456,(R Z6648 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R Z781 u12 12),Z4548,Z7409,(R Z781 u12 12)⟩,⟨Z1823,(R Z5424 u91 91),Z1823,Z1823⟩,⟨(R u20 Z2676 20),(R (R Z5989 u28 28) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3671,(R Z6806 u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R Z6922 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R Z4958 u91 91),Z7603,(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5557 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,(R Z6252 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z418 65),(R Z4259 u90 90),Z7080,(R u65 Z418 65)⟩,⟨Z1447,Z5240,(R (R Z7753 u28 28) u99 99),Z1447⟩,⟨Z2248,(R Z5673 u107 107),Z2248,Z2248⟩,⟨Z3318,(R Z6500 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4407 u117 117),(R Z7249 u28 28),Z652⟩,⟨Z1658,(R Z5355 u90 90),Z1658,Z1658⟩,⟨(R u121 Z2541 121),(R Z5797 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z6718 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4583 u106 106),(R Z7451 u28 28),Z811⟩,⟨Z1839,(R (R Z5444 u91 91) u106 106),Z1839,Z1839⟩,⟨(R Z2716 u84 84),(R Z6028 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3733,(R (R Z6830 u24 24) u68 68),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R Z6855 u68 68),(R u65 Z22 65)⟩,⟨Z869,Z4624,(R Z7514 u24 24),Z869⟩,⟨Z1895,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1895,Z1895⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6084,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z293,(R Z4084 u106 106),Z6962,Z293⟩,⟨Z1121,Z5010,Z7659,Z1121⟩,⟨(R u56 Z2049 56),Z5600,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3092 u64 64),Z6328,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4305 u90 90),Z7143,(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R (R Z5281 u107 107) u117 117),Z7806,(R u126 Z1536 126)⟩,⟨Z2339,(R Z5715 u106 106),Z2339,Z2339⟩,⟨Z3372,(R (R Z6544 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z700,Z4470,(R Z7300 u99 99),Z700⟩,⟨Z1729,(R (R Z5380 u90 90) u106 106),Z1729,Z1729⟩,⟨Z2610,Z5845,Z2610,Z2610⟩,⟨Z3595,(R Z6746 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,Z6884,(R u1 Z38 1)⟩,⟨(R u20 Z919 20),Z4668,(R Z7550 u99 99),(R u20 Z919 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5492 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z6144 u99 99),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R Z6995 u28 28),(R u71 Z320 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5045,(R Z7707 u24 24),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5623 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3123,Z6398,Z3123,Z3123⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4339 u91 91),(R Z7178 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1574,(R (R Z5315 u90 90) u91 91),Z1574,Z1574⟩,⟨(R u63 (R u47 Z2411 47) 63),Z5745,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3422,Z6600,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),(R Z4516 u106 106),(R (R Z7355 u28 28) u99 99),(R u71 Z733 71)⟩,⟨Z1767,(R Z5403 u90 90),Z1767,Z1767⟩,⟨(R Z2660 u99 99),(R Z5962 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3641,(R Z6780 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,Z6901,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4931,(R Z7588 u28 28),Z1023⟩,⟨Z1968,(R Z5522 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z6206 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R Z7046 u99 99),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5214 u91 91),(R Z7737 u28 28),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z5656,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3208 126),Z6448,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z628,Z4380,(R Z7220 u99 99),Z628⟩,⟨Z1643,(R Z5341 u90 90),Z1643,Z1643⟩,⟨(R Z2502 u111 111),(R Z5774 u106 106),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3471,Z6676,Z3471,Z3471⟩⟩,⟨⟨Z787,(R Z4559 u106 106),Z7415,Z787⟩,⟨Z1827,(R Z5429 u91 91),Z1827,Z1827⟩,⟨(R u20 Z2681 20),(R Z5998 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3691,(R Z6810 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3935 u106 106),Z6926,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4962 u91 91) u117 117),Z7610,(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1996 7),Z5564,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6264,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4266 u90 90),(R Z7096 u24 24),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5249 u107 107),(R Z7762 u28 28),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,(R Z5678 u107 107),Z2256,Z2256⟩,⟨Z3322,(R (R Z6508 u24 24) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z663,Z4416,(R Z7258 u99 99),Z663⟩,⟨(R u1 Z1672 1),(R (R Z5359 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5805 u107 107),Z2560,Z2560⟩,⟨Z3531,(R Z6723 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z821 1),(R Z4592 u107 107),Z7459,(R u1 Z821 1)⟩,⟨Z1856,(R Z5448 u91 91),Z1856,Z1856⟩,⟨Z2735,Z6040,Z2735,Z2735⟩,⟨Z3739,(R (R Z6834 u24 24) u68 68),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R (R Z6841 u28 28) u68 68) u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4602 u107 107),(R Z7469 u99 99),(R u65 Z843 65)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z5456 u91 91),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6052,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z4058 u90 90),(R Z6939 u99 99),Z267⟩,⟨Z1103,Z4977,Z7622,Z1103⟩,⟨(R (R Z2024 u99 99) u111 111),Z5575,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R (R Z4278 u90 90) u107 107),Z7105,Z440⟩,⟨Z1481,Z5266,Z7772,Z1481⟩,⟨(R Z2268 u12 12),Z5688,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3331,(R Z6520 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z680,(R Z4434 u107 107),Z7270,Z680⟩,⟨(R u65 Z1692 65),(R Z5366 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u54 54),(R Z5819 u117 117),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3568,(R Z6733 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R (R Z6863 u68 68) u99 99),(R u65 Z27 65)⟩,⟨Z882,Z4643,(R Z7523 u28 28),Z882⟩,⟨Z1919,(R (R Z5476 u91 91) u107 107),Z1919,Z1919⟩,⟨(R u63 Z2842 63),Z6108,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z298,Z4092,Z6969,Z298⟩,⟨Z1127,(R Z5024 u107 107),(R (R Z7688 u24 24) u28 28),Z1127⟩,⟨Z2067,(R Z5609 u106 106),Z2067,Z2067⟩,⟨Z3103,(R Z6358 u24 24),Z3103,Z3103⟩⟩,⟨⟨Z519,(R Z4316 u91 91),(R Z7152 u99 99),Z519⟩,⟨Z1553,Z5290,Z7817,Z1553⟩,⟨(R Z2347 u111 111),(R Z5723 u107 107),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3380,(R Z6562 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z705,Z4486,Z7320,Z705⟩,⟨Z1744,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1744,Z1744⟩,⟨Z2620,(R Z5864 u117 117),Z2620,Z2620⟩,⟨Z3613,(R (R Z6754 u28 28) u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,Z6889,(R u1 Z43 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z4688,Z7569,(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1953,(R Z5501 u91 91),Z1953,Z1953⟩,⟨(R u57 Z2939 57),Z6172,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4200,Z7014,(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z5195 u90 90),(R (R Z7714 u24 24) u99 99),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z5630,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3197 126),(R Z6410 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4346 u91 91),Z7194,(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R Z5320 u90 90) u91 91),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u47 Z2459 47),(R (R Z5756 u106 106) u107 107),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3430,Z6622,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),Z4527,(R Z7378 u99 99),(R u71 Z748 71)⟩,⟨Z1790,(R (R Z5413 u90 90) u117 117),Z1790,Z1790⟩,⟨(R Z2665 u99 99),(R Z5976 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3651,(R Z6788 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3878,(R Z6910 u99 99),(R u20 Z157 20)⟩,⟨Z1041,(R (R Z4943 u90 90) u107 107),(R Z7593 u28 28),Z1041⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6228,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R Z4240 u117 117),Z7063,Z387⟩,⟨Z1358,Z5222,(R Z7743 u28 28),Z1358⟩,⟨(R u47 Z2207 47),(R Z5664 u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6468 u99 99),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z641,(R Z4388 u107 107),(R (R Z7238 u24 24) u28 28),Z641⟩,⟨Z1651,(R Z5346 u90 90),Z1651,Z1651⟩,⟨Z2507,(R (R Z5784 u106 106) u117 117),Z2507,Z2507⟩,⟨Z3503,Z6709,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z797 76),(R Z4566 u106 106),(R (R Z7434 u24 24) u28 28),(R u76 Z797 76)⟩,⟨Z1832,(R Z5435 u91 91),Z1832,Z1832⟩,⟨Z2694,(R Z6006 u68 68),Z2694,Z2694⟩,⟨Z3712,(R Z6817 u68 68),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R (R Z6846 u28 28) u68 68),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4607 u107 107) u117 117),Z7481,(R u65 Z851 65)⟩,⟨Z1871,(R (R Z5460 u91 91) u117 117),Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6062 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z271,Z4074,(R Z6948 u24 24),Z271⟩,⟨Z1109,Z4984,Z7632,Z1109⟩,⟨(R u56 Z2036 56),(R Z5588 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6308 u24 24),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z459,(R Z4284 u90 90),(R Z7123 u24 24),Z459⟩,⟨Z1495,(R Z5271 u106 106),Z7787,Z1495⟩,⟨(R u76 Z2288 76),Z5696,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3339,(R Z6529 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z686,Z4442,(R Z7277 u99 99),Z686⟩,⟨(R u65 Z1704 65),(R Z5371 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,(R Z5828 u117 117),Z2590,Z2590⟩,⟨Z3574,(R (R Z6738 u28 28) u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R (R Z6868 u68 68) u99 99),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4656,(R Z7527 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5482 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6126 u24 24),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4099,(R Z6975 u99 99),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5032 u117 117),(R (R Z7693 u24 24) u28 28),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),(R (R Z5613 u106 106) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3114,Z6368,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z576 76),(R Z4324 u91 91),Z7161,(R u76 Z576 76)⟩,⟨(R u63 Z1560 63),Z5296,(R Z7825 u99 99),(R u63 Z1560 63)⟩,⟨(R u126 Z2388 126),Z5732,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z6574 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4491,Z7326,(R u47 (R u7 Z714 7) 47)⟩,⟨Z1757,(R Z5392 u90 90),Z1757,Z1757⟩,⟨Z2634,(R Z5926 u99 99),Z2634,Z2634⟩,⟨Z3617,(R Z6759 u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z6893,(R u65 Z67 65)⟩,⟨(R u20 Z973 20),Z4704,(R Z7580 u24 24),(R u20 Z973 20)⟩,⟨Z1957,(R Z5511 u106 106),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6188,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4212,(R Z7020 u99 99),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5206 u90 90),(R Z7725 u24 24),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z6420,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z606,(R Z4362 u91 91),Z7200,Z606⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5325 u90 90) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5763 u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3446,(R Z6634 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z774,(R Z4540 u117 117),(R Z7400 u24 24),Z774⟩,⟨Z1820,(R (R Z5421 u91 91) u106 106),Z1820,Z1820⟩,⟨(R u56 Z2671 56),(R Z5984 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3663,(R (R Z6796 u28 28) u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,Z6918,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z4953 u91 91),Z7599,Z1054⟩,⟨(R u7 Z1984 7),(R Z5552 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6244,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4255 u90 90) u91 91),Z7073,(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R Z5237 u106 106),(R (R Z7749 u28 28) u99 99),(R Z1365 u28 28)⟩,⟨Z2244,(R (R Z5668 u106 106) u117 117),Z2244,Z2244⟩,⟨(R u126 Z3306 126),Z6492,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z649,Z4396,(R Z7244 u24 24),Z649⟩,⟨Z1655,(R Z5352 u90 90),Z1655,Z1655⟩,⟨(R u57 Z2524 57),(R (R Z5792 u107 107) u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3515,(R Z6714 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4575 u106 106) u117 117),(R Z7442 u24 24),(R u76 Z803 76)⟩,⟨Z1836,(R (R Z5439 u91 91) u117 117),Z1836,Z1836⟩,⟨(R Z2713 u120 120),(R Z6016 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3725,(R (R Z6822 u68 68) u99 99),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z6850 u68 68),(R u65 Z19 65)⟩,⟨Z859,(R Z4616 u107 107),(R Z7502 u28 28),Z859⟩,⟨Z1888,(R (R Z5466 u91 91) u106 106),Z1888,Z1888⟩,⟨(R u56 Z2829 56),(R Z6074 u99 99),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z290,Z4080,Z6959,Z290⟩,⟨Z1116,Z4996,(R Z7647 u28 28),Z1116⟩,⟨(R u56 Z2046 56),Z5596,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z3046 121),Z6320,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4294 u90 90),(R Z7132 u28 28),(R Z464 u12 12)⟩,⟨Z1499,(R Z5278 u107 107),(R Z7799 u99 99),Z1499⟩,⟨(R u47 Z2310 47),(R Z5710 u106 106),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3353,(R Z6537 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4455 u117 117),Z7289,Z695⟩,⟨Z1723,(R (R Z5376 u90 90) u106 106),Z1723,Z1723⟩,⟨Z2605,(R Z5839 u117 117),Z2605,Z2605⟩,⟨Z3591,(R Z6742 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z6876 u68 68),Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z4665,Z7534,(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5488 u91 91),Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z6136,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4113,(R Z6988 u24 24),(R u7 Z317 7)⟩,⟨Z1222,(R Z5038 u117 117),(R Z7701 u24 24),Z1222⟩,⟨(R Z2081 u120 120),(R Z5619 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3119,Z6380,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4332 u91 91) u106 106),Z7174,(R u76 Z585 76)⟩,⟨Z1565,(R Z5308 u117 117),Z7844,Z1565⟩,⟨(R u63 (R u47 Z2404 47) 63),Z5738,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3413,Z6588,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R (R Z7346 u24 24) u99 99),(R u7 Z722 7)⟩,⟨(R Z1762 u106 106),(R Z5398 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2644,(R Z5956 u68 68),Z2644,Z2644⟩,⟨Z3632,(R (R Z6769 u28 28) u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,Z6897,(R u65 Z71 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z4922 u91 91),(R Z7584 u24 24),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨(R u121 Z2950 121),Z6200,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4220 u107 107),Z7032,(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5211 u91 91),(R Z7732 u24 24),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),Z5645,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3205 126),Z6432,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,Z4372,(R Z7216 u24 24),Z621⟩,⟨Z1638,(R Z5335 u90 90),Z1638,Z1638⟩,⟨Z2498,(R Z5769 u106 106),Z2498,Z2498⟩,⟨Z3458,(R Z6652 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4554 u106 106) u107 107),Z7411,(R Z783 u12 12)⟩,⟨Z1824,(R Z5425 u91 91),Z1824,Z1824⟩,⟨(R u56 Z2677 56),(R (R Z5990 u28 28) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,(R (R Z6807 u24 24) u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3899,Z6923,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z4959 u91 91),Z7604,(R (R Z1075 u87 87) u117 117)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5559,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6254 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4260 u90 90),(R Z7084 u24 24),(R u65 Z421 65)⟩,⟨Z1461,Z5241,(R Z7757 u28 28),Z1461⟩,⟨Z2250,(R Z5674 u107 107),Z2250,Z2250⟩,⟨Z3319,(R Z6502 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4408 u117 117),(R (R Z7250 u28 28) u99 99),Z653⟩,⟨Z1659,(R Z5356 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R (R Z5798 u107 107) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z6719 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z4584 u106 106),(R Z7454 u99 99),(R u1 Z814 1)⟩,⟨Z1843,(R (R Z5445 u91 91) u107 107),Z1843,Z1843⟩,⟨(R (R Z2717 u84 84) u120 120),Z6030,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,(R (R Z6831 u24 24) u68 68),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R (R Z6856 u68 68) u99 99),(R u65 Z23 65)⟩,⟨(R u20 Z875 20),Z4627,(R (R Z7515 u24 24) u99 99),(R u20 Z875 20)⟩,⟨Z1897,(R (R Z5471 u91 91) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2836 63),Z6093,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z294,(R Z4086 u107 107),Z6963,Z294⟩,⟨Z1123,(R (R Z5017 u106 106) u117 117),Z7665,Z1123⟩,⟨Z2052,Z5601,Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),Z6332,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R Z4306 u90 90),(R Z7145 u99 99),Z493⟩,⟨(R u126 Z1541 126),(R Z5283 u107 107),Z7808,(R u126 Z1541 126)⟩,⟨(R Z2342 u111 111),(R Z5717 u107 107),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3373,(R Z6548 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z701,(R Z4474 u106 106),Z7302,Z701⟩,⟨Z1735,(R (R Z5382 u90 90) u107 107),Z1735,Z1735⟩,⟨Z2611,(R Z5848 u117 117),Z2611,Z2611⟩,⟨Z3596,(R Z6747 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z6885,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),Z4674,Z7557,(R u20 Z922 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5494 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z6148,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R Z6996 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5047 u117 117),(R Z7708 u24 24),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z5625,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6400,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4340 u91 91),Z7179,(R u76 (R Z594 u68 68) 76)⟩,⟨Z1582,(R (R Z5316 u90 90) u91 91),Z1582,Z1582⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z5748 u117 117),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3424,(R Z6602 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),(R Z4519 u107 107),(R Z7357 u28 28),(R u71 Z736 71)⟩,⟨Z1770,(R (R Z5404 u90 90) u117 117),Z1770,Z1770⟩,⟨Z2661,(R Z5964 u68 68),Z2661,Z2661⟩,⟨Z3642,(R (R Z6782 u24 24) u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,Z6905,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z4933 u117 117),(R Z7589 u28 28),Z1025⟩,⟨Z1969,Z5524,Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R Z6208 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4228,Z7048,(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5215 u91 91),(R Z7739 u28 28),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2162 u46 46),Z5658,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3209 126),(R Z6452 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z629,(R Z4382 u106 106),Z7222,Z629⟩,⟨Z1644,(R (R Z5342 u90 90) u106 106),Z1644,Z1644⟩,⟨(R Z2503 u111 111),(R (R Z5775 u106 106) u117 117),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3472,Z6682,Z3472,Z3472⟩⟩,⟨⟨Z788,(R Z4561 u106 106),(R Z7416 u99 99),Z788⟩,⟨Z1828,(R Z5431 u91 91),Z1828,Z1828⟩,⟨(R u56 Z2683 56),(R Z6000 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3696,(R (R Z6811 u68 68) u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z247,(R Z3939 u107 107),Z6927,Z247⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z4964 u91 91),(R Z7612 u99 99),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5566,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6266 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4268 u90 90),(R Z7097 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5253,(R Z7764 u28 28),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨Z3323,(R Z6510 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4422,Z7261,(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R Z5361 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,(R (R Z5807 u107 107) u117 117),Z2576,Z2576⟩,⟨Z3534,(R (R Z6724 u68 68) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R Z4594 u107 107),(R Z7461 u99 99),(R u1 Z823 1)⟩,⟨Z1858,(R Z5449 u91 91),Z1858,Z1858⟩,⟨Z2738,Z6044,Z2738,Z2738⟩,⟨Z3741,(R (R Z6835 u24 24) u68 68),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38281 ok38281)
