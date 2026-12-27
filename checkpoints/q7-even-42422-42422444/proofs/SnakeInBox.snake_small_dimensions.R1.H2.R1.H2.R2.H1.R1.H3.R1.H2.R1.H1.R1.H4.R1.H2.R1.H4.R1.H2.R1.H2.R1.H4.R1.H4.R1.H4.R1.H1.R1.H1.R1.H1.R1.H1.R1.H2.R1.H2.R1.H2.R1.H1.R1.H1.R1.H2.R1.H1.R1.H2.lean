import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436144742) (lf 57349) (lf 57349)) (node (lf 94569074278532) (lf 8412724189696705167388) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 134705744871444) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958118) (lf 999900282278887444) (lf 1958118) (lf 1958118))) (node (node (lf 1155085) (lf 1026926274868150283) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1008908577555300404) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 855765297221763080) (lf 16040714439) (lf 16040714439)) (node (lf 140753864851644) (lf 1044949472826228758) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12013756563) (lf 112161729380396) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1008906379203444790) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966939803) (lf 882809985133166600) (lf 14966939803) (lf 14966939803)) (node (lf 3522857) (lf 7231979450987862016036) (lf 3522857) (lf 3522857))) (node (node (lf 846764701413179532) (lf 15301640276) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5570617411) (lf 112157300260940) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132901) (lf 8191120057635816423436) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408231) (lf 1071971072335528016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138823) (lf 1116978477548142603) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 7084369473998944649260) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175328513094792527882) (lf 134701986922534) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023651) (lf 1044949472692011028) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 112157300195339) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 123151745450036) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 936831191234035720) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 101166882177050) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 15435874356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 8265060181606887161914) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321423) (lf 127558247759880) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 127555161341990) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 16643981418) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1035951066443415636) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 8191246158425383026700) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391859) (lf 127556503666756) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1409392645) (lf 1409392645)) (node (lf 837764100167843978) (lf 9150449846254446313516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 134703463465030) (lf 130306155323595) (lf 130306155323595)) (node (lf 974903) (lf 828753600967917590) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 136348502523990) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 8264979114614571089974) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 101166075904008) (lf 5704818709) (lf 5704818709)) (node (lf 3211535) (lf 7453250305681208459296) (lf 3211535) (lf 3211535))) (node (node (lf 10671595675) (lf 112162668904506) (lf 10671595675) (lf 10671595675)) (node (lf 105565935550622) (lf 9150485886046581620800) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490641) (lf 8191020978444014092300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 7969930279830390702118) (lf 3227973) (lf 3227973))) (node (node (lf 123705863938193) (lf 7379517370382741323804) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 1035951066711900256) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 828750302298767380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3383707) (lf 130857454469230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 900819990092513334) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 94565114232876) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 693631310173929480) (lf 6376005711) (lf 6376005711)) (node (lf 136905775325369) (lf 936849887629803542) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 936845490254913676) (lf 100066027552796) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 136902151184567) (lf 900819988146356278) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 972870983906312200) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315))) (node (node (lf 2214830093) (lf 13422461000) (lf 2214830093) (lf 2214830093)) (node (lf 106115557171361) (lf 918844280784126024) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 7969687071156861091852) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 122058140155998) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 9150449837458353291292) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 134704670638088) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 7969741118750436147220) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 12214919222) (lf 7969930296323065118788) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 155655) (lf 774704900767711243) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1103500666028621846) (lf 128107132035269) (lf 128107132035269)) (node (lf 24696963152) (lf 7305793440084505690132) (lf 24696963152) (lf 24696963152))) (node (node (lf 81000834017446539126980612) (lf 918844280247222283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 105558888153140) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465225) (lf 936830091722391560) (lf 5436465225) (lf 5436465225)) (node (lf 210014640521278) (lf 7231844337501482516506) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801187861) (lf 125355869110316) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844155546) (lf 7379562422871689527354) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14899822746) (lf 891820483057057800) (lf 14899822746) (lf 14899822746)) (node (lf 3260715) (lf 1044942876695887908) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 15033172054) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8412724216084984234060) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 909823891147931660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391851) (lf 130857454403694) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 837764092583575563) (lf 1204363) (lf 1204363)) (node (lf 19864535076) (lf 819749695953223724) (lf 19864535076) (lf 19864535076)) (node (lf 927853687049044106) (lf 134701986955306) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 6272586621870053474326) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 123154631229524) (lf 385035) (lf 385035)) (node (lf 837769598262853778) (lf 136347495596084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322190992) (lf 720660604922314760) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 8781541976481743814682) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576148527) (lf 102260353433658) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338137) (lf 5903624713299868942348) (lf 6510338137) (lf 6510338137)) (node (lf 3440955) (lf 909828290939273254) (lf 3440955) (lf 3440955))) (node (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 125351439925332) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 8781650055176219508748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3252619) (lf 972886383511928902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 105557411659787) (lf 4630683653) (lf 4630683653)) (node (lf 1351104630041640972) (lf 9150485875051465343020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 134705745215550) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130791) (lf 1044926383081701398) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 7379562420672666271798) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 936838887815544840) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 972874287273410592) (lf 3326223) (lf 3326223))) (node (node (lf 12550660251) (lf 12483117114) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028256) (lf 105558888316992) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709622460577) (lf 6272568601973985820684) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227975) (lf 891809494651682858) (lf 3227975) (lf 3227975))) (node (node (lf 1008894837821505680) (lf 8412535038512355262492) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98530627489893313900199942) (lf 134699569741832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 1044923084412551188) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506559) (lf 1044942878440718398) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4899020805) (lf 102260219002891) (lf 4899020805) (lf 4899020805)) (node (lf 103915728511117) (lf 9150593961442522431532) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 882782497342062600) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 7969849206241004863510) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422724115) (lf 112160655638556) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 8265060179407863906358) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 114361021104136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 101166882258980) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638235) (lf 126457259802696) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695649) (lf 1008916274136907848) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 7231844329804901122060) (lf 15504007363) (lf 15504007363)) (node (lf 3178841) (lf 891820490170613828) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 918820091528314908) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 134701986709516) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 7453250299084138692628) (lf 15906480301) (lf 15906480301)) (node (lf 13422878792) (lf 1044957172494745668) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 286739) (lf 864776894657298443) (lf 286739) (lf 286739)) (node (lf 3691307043) (lf 819749693805723692) (lf 3691307043) (lf 3691307043)) (node (lf 1044949476249747652) (lf 134702523744288) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974947) (lf 1044942875622146068) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 109960491614280) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 1116998268757737524) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 1071938082556772360) (lf 5436416017) (lf 5436416017)) (node (lf 17248821441) (lf 7231862351899992031258) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 12214255668) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107373) (lf 8265006138411358617658) (lf 12685107373) (lf 12685107373)) (node (lf 794653) (lf 127556502716424) (lf 794653) (lf 794653)) (node (lf 3440941) (lf 1044946175230820388) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 16643981398) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1026932872340865100) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 891813890684928012) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 972881985465417790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 94563637493771) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 7379535393577343860780) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 134703463399494) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 1044923084546768918) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 9329000532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347742228) (lf 123152416636980) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167571) (lf 96767760924680) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 7453223284083444187168) (lf 3326217) (lf 3326217))) (node (node (lf 100066162565254) (lf 12214517814) (lf 100066162565254) (lf 100066162565254)) (node (lf 96111964126363120197550110) (lf 1116994970223018042) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 792714907673067532) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 127555698212902) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571875973) (lf 1026943867054456918) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608413863) (lf 7231799298206673846292) (lf 128108608413863) (lf 128108608413863)) (node (lf 3449251) (lf 127556906319946) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 123154362794036) (lf 11074183301) (lf 11074183301)) (node (lf 164929764360204) (lf 9150503889449974857772) (lf 164929764360204) (lf 164929764360204)) (node (lf 1062963875027697860) (lf 1103500669249847366) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 206716307161176) (lf 891809493309505558) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 1117018060974129252) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 882796790993436680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 891813892027105312) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 12885590080) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 1116998268757901376) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976446263456) (lf 8781325796003048243212) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457353) (lf 891813892698193962) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453062800) (lf 837755298369716252) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113812943986883) (lf 134700912082952) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355080093924) (lf 7674584206371291693076) (lf 136355080093924) (lf 136355080093924)) (node (lf 9060401163) (lf 1044943977952362558) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 106507) (lf 102261695397899) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 1116987273641803820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 127552744161288) (lf 14027448523) (lf 14027448523)) (node (lf 9187586568371679461560) (lf 7969876227838769135638) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570224147) (lf 125354795368476) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814629418) (lf 1008906378532257846) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 107764488110088) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162407) (lf 972874287541846052) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 13690912844) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 1035937872303800392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 195719848542276) (lf 7305649320498383061004) (lf 195719848542276) (lf 195719848542276)) (node (lf 3318163) (lf 127556503601220) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 918820093004709916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1103472078591655956) (lf 44535120437257) (lf 44535120437257)) (node (lf 909419) (lf 972874286468104212) (lf 909419) (lf 909419)) (node (lf 13690830859) (lf 1044953874094030918) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 1138821) (lf 1035913683047514123) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 94563771777068) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 134702523777060) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1044943975133790228) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 112155958018059) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 112155823800372) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 101165136265224) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 688180) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 900822185693216826) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 127556636950536) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 828755801064947750) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 15301689444) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181763) (lf 125351037157460) (lf 42336097181763) (lf 42336097181763)) (node (lf 65427854647335) (lf 7305766414088694906892) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457393) (lf 891820490707484740) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 7527136367765052981292) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 134705074012254) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 7674584207470803320854) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 125353386082390) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 7379535399074901999670) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385299) (lf 936836688792256520) (lf 5973385299) (lf 5973385299)) (node (lf 3260685) (lf 828753601639006240) (lf 3260685) (lf 3260685))) (node (node (lf 10404098780955983101962) (lf 12214681654) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911309471) (lf 1026922976736215098) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510223393) (lf 7305577262904345001996) (lf 6510223393) (lf 6510223393)) (node (lf 3473729) (lf 8191237165519779430438) (lf 3473729) (lf 3473729))) (node (node (lf 106113677910173) (lf 85767544537116) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 1035953265466703958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 7231817312605183361044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3187075) (lf 999917876880851032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 9329000500) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 1035922479140995116) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963875027648652) (lf 134705745428568) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303956300009) (lf 1071953478404653078) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 136348502524010) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 101166478606344) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 7305793446681575456800) (lf 3293463) (lf 3293463))) (node (node (lf 1946378261) (lf 126456722931776) (lf 1946378261) (lf 1946378261)) (node (lf 106115691323553) (lf 8486529200181396406336) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 107764488994884) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 7527136358968959959068) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 16443113480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080077512) (lf 792724803814735892) (lf 136355080077512) (lf 136355080077512)) (node (lf 11543830572) (lf 7453376426261984362564) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1155211) (lf 105562176651328) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 1008906378532012084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 738671705165299720) (lf 13893198023) (lf 13893198023)) (node (lf 2105533) (lf 8191246163922941165590) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 11543150636) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 1116992771199762486) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644776136) (lf 118759604551688) (lf 16644776136) (lf 16644776136)) (node (lf 3309863) (lf 891813892295540772) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 13691076684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 1117002666804592712) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 8191102043237306908684) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 999907980739330118) (lf 3424613) (lf 3424613))) (node (node (lf 6778429477) (lf 1035913683047972892) (lf 6778429477) (lf 6778429477)) (node (lf 12101460473106039078920) (lf 1103489670777962516) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 909359) (lf 891813891221798932) (lf 909359) (lf 909359)) (node (lf 1106006) (lf 1044953874765119568) (lf 1106006) (lf 1106006)))))) (node (node (node (node (node (lf 90117) (lf 868363) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 8486511165991677591580) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035271) (lf 134701986791446) (lf 128107132035271) (lf 128107132035271)) (node (lf 1958094) (lf 127555698065428) (lf 1958094) (lf 1958094))) (node (node (lf 42334217805837) (lf 1035933476472012864) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 102261695397940) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 882786895388639240) (lf 16040845519) (lf 16040845519)) (node (lf 7449862207) (lf 8781623039076013375510) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 14161633435) (lf 891817184522125320) (lf 14161633435) (lf 14161633435)) (node (lf 3162411) (lf 7305766427282834440228) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 15435874388) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 1117004865827668044) (lf 6644359235) (lf 6644359235)) (node (lf 128108474179749) (lf 101166882062348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424615) (lf 999917876343980120) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 94561490010123) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 7379517379178834346028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 134702523793446) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 8781587009179482718228) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 1117004865827602443) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 125351037141044) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 972859988789870600) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3482023) (lf 891813891624452122) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 868404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 8412634134196832010298) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 130857453862920) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 855785095410728998) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 774704901304713244) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 123152416637012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 8781541968785162420236) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424627) (lf 1071964475802632260) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 102258474123275) (lf 2483134469) (lf 2483134469)) (node (lf 102266058326154) (lf 900814489111822380) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912724082829) (lf 134704134553680) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 7231871356900223533078) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 1035951066443415563) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 8412553067204515938358) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544182333624451366932) (lf 855774093314916360) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244303) (lf 101166882226208) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 12482936890) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192414) (lf 918839882737614912) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025113761) (lf 1044916486805815308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 1044953871946547238) (lf 3342661) (lf 3342661))) (node (node (lf 123708011454621) (lf 7527091322972686172188) (lf 123708011454621) (lf 123708011454621)) (node (lf 56629748359235) (lf 9150621011627589025888) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076843046387410583718) (lf 7231844334202947633172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408255) (lf 7305793463174249873470) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 1116992771199516683) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 720652908340805640) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185305) (lf 972878684648833046) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 9150485880549023481910) (lf 12886417590) (lf 12886417590)) (node (lf 53332287332425) (lf 12349472776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 7305658340891777351716) (lf 3277083) (lf 3277083))) (node (node (lf 1946329101) (lf 13422477384) (lf 1946329101) (lf 1946329101)) (node (lf 106115557105825) (lf 918844280918343752) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 8781343810401557757964) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 15570763952) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 900805693018800156) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 16443572232) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 8191102047635353419796) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 12483354682) (lf 1044949475913236548) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 155659) (lf 85770967089180) (lf 155659) (lf 155659)) (node (lf 125355869642884) (lf 1026906484061798428) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906181) (lf 134705744887830) (lf 128107668906181) (lf 128107668906181)) (node (lf 3014766) (lf 7674728321559367811092) (lf 3014766) (lf 3014766))) (node (node (lf 95118293082253) (lf 109956800512011) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 1008911876090232884) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 972858889278226440) (lf 5436448841) (lf 5436448841)) (node (lf 210014103650366) (lf 7305631313796454940698) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46732801122309) (lf 126455380754476) (lf 46732801122309) (lf 46732801122309)) (node (lf 846779546229620890) (lf 7527136375461634375738) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14094516378) (lf 909834881834975240) (lf 14094516378) (lf 14094516378)) (node (lf 3309867) (lf 7674737337554715590692) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 15301640278) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8486511192379956658252) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 972874285931233292) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3441003) (lf 882809992917844030) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 1335435) (lf 1335435)) (node (lf 19864535048) (lf 8412535047308448284716) (lf 19864535048) (lf 19864535048)) (node (lf 1679437) (lf 16443179184) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7305604289999667413014) (lf 1728691) (lf 1728691))) (node (node (lf 385031) (lf 125351037141003) (lf 385031) (lf 385031)) (node (lf 169328347856932) (lf 126450683002932) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322158224) (lf 101165404733448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 792723705108398112) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148511) (lf 1008908577555513402) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338129) (lf 6051198665889813790732) (lf 6510338129) (lf 6510338129)) (node (lf 3473723) (lf 936849888703545382) (lf 3473723) (lf 3473723))) (node (node (lf 14966841503) (lf 774704903452196892) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 1117018059967332436) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 6051207677487115059220) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375481) (lf 999907981276201030) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 9060384820) (lf 10000375941) (lf 10000375941)) (node (lf 164929764409380) (lf 918828887621337132) (lf 164929764409380) (lf 164929764409380)) (node (lf 114912724033677) (lf 1103496271069052996) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 7305676347593705472022) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 1117015862219309152) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 7527136373262611120182) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 972867685371379720) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 127555161292832) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 136351925076026) (lf 12550627475) (lf 12550627475)) (node (lf 21475368992) (lf 1008911876090396736) (lf 21475368992) (lf 21475368992)) (node (lf 141302345441441) (lf 792716007184711692) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260743) (lf 972874287944499242) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453079196) (lf 8486322014807327686684) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217785703672605851654) (lf 134700106678280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 792723704303091732) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539327) (lf 7674737351848366751806) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4899086345) (lf 102263910203450) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577741) (lf 1026915280154820652) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 891789696731021320) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360920) (lf 8191210135125922136086) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570207763) (lf 10469670940) (lf 5570207763) (lf 5570207763)) (node (lf 16644571321) (lf 8412634131997808754742) (lf 16644571321) (lf 16644571321)) (node (lf 12691792317210438565960) (lf 118759067680776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244321) (lf 882802294994272292) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 13422641224) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 109958277005384) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331)) (node (lf 3227993) (lf 936856486444400708) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 8265060165114212745244) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1103500665357533196) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307430383788) (lf 101166882127892) (lf 130307430383788) (lf 130307430383788)) (node (lf 13422362635) (lf 1071984267817238596) (lf 13422362635) (lf 13422362635))))) (node (node (node (node (lf 548883) (lf 918820090991050763) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 837764092583641132) (lf 6912532515) (lf 6912532515)) (node (lf 1044953874296258756) (lf 1103490771094913056) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974899) (lf 7674737328758622568468) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 109960223342664) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886352016) (lf 109956800512052) (lf 12886352016) (lf 12886352016)) (node (lf 101553310987325458780586000) (lf 693636807732150280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303889002688) (lf 828753601236353050) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85771907383428) (lf 12482723892) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 8412580091001303466042) (lf 12685107357) (lf 12685107357)) (node (lf 696397) (lf 936857579513495560) (lf 696397) (lf 696397)) (node (lf 3457325) (lf 7969930278730879074340) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1035940071595622476) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 936849886958714892) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375473) (lf 999903583229689918) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597603) (lf 94567328809004) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 837764094328520748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 134703731834954) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 136348502523988) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1117015860944044084) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 101165807435784) (lf 5839151123) (lf 5839151123)) (node (lf 3178765) (lf 7969732118148251156512) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 123157516910646) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 8412724206189379584058) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332689952801) (lf 828743704692031500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 1071957877524906022) (lf 3375425) (lf 3375425))) (node (node (lf 87046201075363972919820304) (lf 774704904928591900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 1035951066443415638) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 7305586274501646270484) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473785) (lf 972891881070067792) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 123154631229492) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 94563772039212) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 1103503967784779846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 25233924214) (lf 936845489583292438) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436088337) (lf 1117018059967332363) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 8412580088802280210486) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 891803990382395400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 936849888300892192) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 12885606464) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 8412724209487914467392) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909216) (lf 6125012663782550487052) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162443) (lf 127555698245674) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 8264979100320919928860) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 134701180551176) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541542600) (lf 7969732111551181389844) (lf 128108541542600) (lf 128108541542600)) (node (lf 10470088732) (lf 1044949475510583358) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 221195) (lf 1116994970222805003) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 900819985864507444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 675621309442588680) (lf 14027448519) (lf 14027448519)) (node (lf 9445854496202495295672) (lf 1044942875756363798) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629402) (lf 1026920777310175286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007624) (lf 108863999754248) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211559) (lf 127555161325604) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 123158993305676) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595480224) (lf 109958277021768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 195719848542244) (lf 1044925282898968588) (lf 195719848542244) (lf 195719848542244)) (node (lf 3514795) (lf 1071964475265761348) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 134701986775060) (lf 48933166948361) (lf 48933166948361)) (node (lf 909415) (lf 127555161194516) (lf 909415) (lf 909415)) (node (lf 1106004) (lf 8781623065464292442182) (lf 1106004) (lf 1106004))))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1008900880973856812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 1103486373316771876) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007267) (lf 7674755343157132083220) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 1008918476045942860) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 1008918473160097844) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 882787994900283400) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260675) (lf 7674611231267590848538) (lf 3260675) (lf 3260675))) (node (node (lf 10470203524) (lf 704564) (lf 10470203524) (lf 10470203524)) (node (lf 1564735) (lf 900822185827434554) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 972891874627551240) (lf 6510338135) (lf 6510338135)) (node (lf 3424565) (lf 101166882275366) (lf 3424565) (lf 3424565))) (node (node (lf 10805829783) (lf 136354743648356) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 7114244180) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 7305793435686459179020) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3482023) (lf 936856486981271620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1035922479140667403) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 864785692092792876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448781) (lf 16443572400) (lf 5436448781) (lf 5436448781)) (node (lf 8121147447) (lf 7969732112650693017622) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 125351037157387) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 7527109351664846848054) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385285) (lf 972865486348091400) (lf 5973385285) (lf 5973385285)) (node (lf 3293453) (lf 7305658338692754096160) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845061103626) (lf 136351656640566) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144299327646) (lf 900825484228100160) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522881) (lf 7674737338654227218470) (lf 3522881) (lf 3522881))) (node (node (lf 123705863954589) (lf 1008892084880834588) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026930679425286276) (lf 126450951569494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 7305604288900155785236) (lf 135805189808295) (lf 135805189808295)) (node (lf 3219847) (lf 127557845844056) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 136348502523956) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 94565114216492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 134705745477726) (lf 1695823) (lf 1695823)) (node (lf 141303956299961) (lf 855785094336987158) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879587985) (lf 136347495776267) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 900819986669961270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 882798990016725000) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 1044942876427452448) (lf 3326231) (lf 3326231))) (node (node (lf 1946378253) (lf 12885770304) (lf 1946378253) (lf 1946378253)) (node (lf 141300197744817) (lf 1026926275271098432) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 7231817308207136849932) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 108864000622662) (lf 3178833) (lf 3178833))) (node (node (lf 3422871587) (lf 864776895999770652) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 16443179016) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459)) (node (lf 11543085067) (lf 7674737355146901635140) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1269899) (lf 105558753935371) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 1026920777309929524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 747678904554258440) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 1044943975268007958) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 1026920777310191670) (lf 105016045559963) (lf 105016045559963)) (node (lf 136354476007624) (lf 122058139484168) (lf 136354476007624) (lf 136354476007624)) (node (lf 3408169) (lf 936849888569327652) (lf 3408169) (lf 3408169))) (node (node (lf 846764701413228692) (lf 136353133035596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4765294659) (lf 1008918473160163404) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 1044926382410612748) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457381) (lf 127556637818950) (lf 3457381) (lf 3457381))) (node (node (lf 55528894341157) (lf 85769021194268) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 1103490770289606676) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960551) (lf 909828289731313684) (lf 7449960551) (lf 7449960551)) (node (lf 15033491552) (lf 1071984269159415896) (lf 15033491552) (lf 15033491552)))))) (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1008892085552283676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 1103489670912180246) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040902862) (lf 1071957876316946452) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 105560230330379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 900825483422728244) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 891794094777597960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 210014640652382) (lf 1044957169407737878) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7748434236364146507923) (lf 11543429164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 1026920777712959542) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14899888330) (lf 972881979022753800) (lf 14899888330) (lf 14899888330)) (node (lf 3195179) (lf 7969849213937586257956) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 868436) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1008918473160179788) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 882802293383659532) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457383) (lf 127557845778520) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 819749693805658123) (lf 1335431) (lf 1335431)) (node (lf 126456052375686) (lf 7527091331768779194412) (lf 126456052375686) (lf 126456052375686)) (node (lf 13758980291) (lf 1103490771497566246) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 1044953870738587668) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 9060401236) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 126450682986548) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 999881586956746760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3514795) (lf 127555698114586) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044239291965446) (lf 16643981364) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592303) (lf 8486421110491804434490) (lf 4362592303) (lf 4362592303)) (node (lf 123160269275294) (lf 5534689831825006821388) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 6862963500321660567580) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1117015860944044116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 7674755338759085572108) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506547) (lf 909835988728627270) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 102263909990452) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 900814489246040108) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 134704671424600) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 927828394321723526) (lf 123154362876000) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107859607) (lf 8486340043499488362550) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 882795691481792520) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 882802294725836832) (lf 3260687) (lf 3260687))) (node (node (lf 10537361555) (lf 125356808634426) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 8781316788803793485836) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162439) (lf 1071984265803972646) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454609) (lf 819740899725983772) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 1117015860944126048) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 7305631310497920057364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441023) (lf 7969876249829001691198) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 864793387331960843) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8486511174787770613804) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 96766418583560) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 127555698081814) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 918834385179476022) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 107763951239176) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 7969741127546529169444) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 8265060189303468556360) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 6051252709085342334988) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 130854233178222) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1103463281961631756) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 1044926382947483668) (lf 15906676941) (lf 15906676941)) (node (lf 12482723851) (lf 8191327254005001420868) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 286731) (lf 85765396856843) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1035913683316555804) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 1103472079396962336) (lf 128107668971721) (lf 128107668971721)) (node (lf 24696963152) (lf 7969876226739257507860) (lf 24696963152) (lf 24696963152))) (node (node (lf 112710479126669) (lf 109956934729735) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886352044) (lf 1026926274868150324) (lf 12886352044) (lf 12886352044)) (node (lf 6510223437) (lf 999880487445102600) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 7969714100451206758426) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981046450943836164) (lf 11543593004) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855786745484361882) (lf 864793388674187322) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794709) (lf 936856480001851400) (lf 794709) (lf 794709)) (node (lf 3375405) (lf 7969885242734605287460) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 15435874390) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1008918473831350348) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 127555161128972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 891817192172601406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 864785695783780396) (lf 1597579) (lf 1597579)) (node (lf 19864518664) (lf 9150404810258172526636) (lf 19864518664) (lf 19864518664)) (node (lf 44535388921925) (lf 134702926528574) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108019663920054450) (lf 792721505414021142) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647199) (lf 126450682986507) (lf 647199) (lf 647199)) (node (lf 169328347856916) (lf 136347495612468) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229187940496) (lf 891797393312530440) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 7231862355198526914592) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 112162400469046) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341815) (lf 1026922976333430842) (lf 4228341815) (lf 4228341815)) (node (lf 6510338081) (lf 6124985642184786214924) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 972878685722574886) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 126450951569492) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 792716007721582612) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408249) (lf 127556637884486) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 5637570571) (lf 11074117765) (lf 11074117765)) (node (lf 164929764409356) (lf 8265060173910305767468) (lf 164929764409356) (lf 164929764409356)) (node (lf 130306155323533) (lf 1103500669115629636) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781943) (lf 101166882144278) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1035953265466703883) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 864791189650931766) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 127554354970632) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 855785095008075808) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 109964048269376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421881) (lf 1026926274868314176) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345375905) (lf 7305586270103599759372) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293511) (lf 127555161374762) (lf 3293511) (lf 3293511))) (node (node (lf 8265006124671624773776) (lf 7527109337371195686940) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 134700240912392) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 828752501322055700) (lf 136904835915977) (lf 136904835915977)) (node (lf 1105931) (lf 7969885257028256448574) (lf 1105931) (lf 1105931)))) (node (node (node (lf 9740205138888510980100) (lf 102260353220619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 9150611975841031946284) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 909804095508938760) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 7305793441184017317910) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127763) (lf 10469687324) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 918834386655871030) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457864) (lf 15570698248) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277089) (lf 891809494249029668) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 136352864600136) (lf 103914386186389) (lf 103914386186389)) (node (lf 7121298999747529801888) (lf 1008916274136924232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 7453205258689818394636) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277145) (lf 972885283463430212) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 8412634117704157593628) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103464382010146836) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 891809493175287828) (lf 1957999) (lf 1957999)) (node (lf 13422911560) (lf 7969930297422576746566) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087498440732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 864785690750517292) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874766045382) (lf 134705744969760) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 811059) (lf 7969885233938512265236) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 112155823800331) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 109956934729780) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 720658405899026440) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 7231889373497756303386) (lf 3162371) (lf 3162371))) (node (node (lf 10470203538) (lf 13422362676) (lf 10470203538) (lf 10470203538)) (node (lf 12953559213) (lf 8486367067296275890234) (lf 12953559213) (lf 12953559213)) (node (lf 696349) (lf 972886377069330440) (lf 696349) (lf 696349)) (node (lf 3522861) (lf 1044949473765752868) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 136354475212896) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 972878683977744396) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408241) (lf 127556101013566) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 94567060389932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8264979109117012951084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 134704134488144) (lf 5167996941) (lf 5167996941)) (node (lf 991351) (lf 792723704437309462) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 136347495596043) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 1117018059967332404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 882793492458504200) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 1044925284241145888) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 1008908578226700346) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288977) (lf 7010429357724455305228) (lf 6510288977) (lf 6510288977)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516225552) (lf 819740897712701468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026932878649893058) (lf 123152416637014) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 127008828350631) (lf 7674521155976508391444) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506553) (lf 127557308973136) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 126450682724363) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 1008900880974118956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697804) (lf 134705745281094) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 206716307161176) (lf 972874286602321942) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 126450951569419) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8486367065097252634678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 972868784883023880) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 127555698163744) (lf 3227927) (lf 3227927))) (node (node (lf 2214830107) (lf 123158187999296) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389089) (lf 1008911876761583680) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 6272586616372495335436) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195211) (lf 7674737340853250474026) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 8412553052910864777244) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 134701314785288) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 8191093040436098662420) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 10469212171) (lf 8191327250706466537534) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 352267) (lf 900825487650652224) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 100061195714612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 693635708220506120) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 7674737329858134196246) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 10469851164) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814563866) (lf 1035927976699134006) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15034163400) (lf 111063023042568) (lf 15034163400) (lf 15034163400)) (node (lf 3227943) (lf 855785095276511268) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 125358016593996) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933327044768) (lf 1117002666804428872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1603336999258325028) (lf 828753600296828940) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 936857585956028486) (lf 3375461) (lf 3375461))) (node (node (lf 3557138469) (lf 1008892084881096732) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852041) (lf 134702523645972) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927727) (lf 855785094202769428) (lf 7449927727) (lf 7449927727)) (node (lf 688139) (lf 1071984267951456326) (lf 688139) (lf 688139))))) (node (node (node (node (lf 1335429) (lf 85771235967004) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 1116987273641361452) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1103490771363348516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 1044946174157078548) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 1026932871938015243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1117004865827602484) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 891795194289242120) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 7969759136447480545306) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 15033172020) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 900822187169611834) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 127557308121096) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473717) (lf 891809494383247398) (lf 3473717) (lf 3473717))) (node (node (lf 12819112095) (lf 15435907174) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 136347495612500) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 7453367388276404027404) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539313) (lf 972885284000301124) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 94565113888779) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 8265006130714777223212) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167947789) (lf 134706147754094) (lf 5167947789) (lf 5167947789)) (node (lf 974951) (lf 1044925283570057238) (lf 974951) (lf 974951))) (node (node (lf 1695883) (lf 126450683002891) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 837769591886659638) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385237) (lf 127554086502408) (lf 5973385237) (lf 5973385237)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 105565599039546) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935583414) (lf 900825484362317888) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025179345) (lf 7674512144379207122956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 7969885243834116915238) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 1026906483658752028) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 1026943867457142880) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 7969687075554907602964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3416479) (lf 1071975470918910040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 136347495333899) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 1116987273641623596) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 666609712007053320) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456473) (lf 882806692101259286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027071633) (lf 94568469331996) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 900819986804178998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 891806189405683720) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 7674737335355692335136) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 136352327729216) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 1035933474525855808) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 114361558761552) (lf 3211601) (lf 3211601))) (node (node (lf 6644097059) (lf 8265006121918684200988) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 134702925594632) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630363545429098570) (lf 7305658332095684329492) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1105972) (lf 7969885260326791331908) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1400971) (lf 105562176667712) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1116992771199516724) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 96766955520008) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 8781541974282720559126) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 1035927976699150390) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967005387) (lf 15570763784) (lf 14967005387) (lf 14967005387)) (node (lf 3424553) (lf 972878685588357156) (lf 3424553) (lf 3424553))) (node (node (lf 846764701413228684) (lf 704596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033730115) (lf 1026932871938080844) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 7305676342096147333132) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539301) (lf 1071965574777389126) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565667) (lf 1116978477548601372) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 1103500665894404116) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833839) (lf 936849887495585812) (lf 61030076833839) (lf 61030076833839)) (lf 15301927012))))) (node (node (node (node (node (lf 548869) (lf 774704906874748956) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 9150593952646429409308) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 1103490770423824406) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040902862) (lf 1044939577087213588) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000833945388945089052676) (lf 1116998269764829248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 105558753935412) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 909808493555515400) (lf 1712209) (lf 1712209)) (node (lf 210014640652350) (lf 828750302701420570) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 1116992771199942710) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14899888282) (lf 127556100014088) (lf 14899888282) (lf 14899888282)) (node (lf 3244331) (lf 7969876235535350530084) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 16643981396) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1035940071327055948) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 891809492638416908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359083) (lf 1071975470382039128) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 837764092583575559) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 819749695819005996) (lf 2617548809) (lf 2617548809)) (node (lf 13893198019) (lf 134705745018918) (lf 13893198019) (lf 13893198019)) (node (lf 1859795) (lf 1044957169273520148) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 5772050443) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 7114227764) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 127553415331848) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 7674737332057157451802) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 102266795671606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592287) (lf 918836585679126586) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 891813892429758502) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 1035953265466703956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726957799) (lf 7969903243938975268876) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539315) (lf 936857586492899398) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 105562176487476) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 900814490588217388) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 16443572408) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 123152416636939) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 9150422830154240180278) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 891802890870751240) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 891809493980594208) (lf 3293455) (lf 3293455))) (node (node (lf 12550643867) (lf 126456320278586) (lf 12550643867) (lf 12550643867)) (node (lf 21475369022) (lf 8486421113790339317824) (lf 21475369022) (lf 21475369022)) (node (lf 141302345441489) (lf 6124994649384040972300) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211591) (lf 101166882308138) (lf 3211591) (lf 3211591))) (node (node (lf 864779649745649808) (lf 8264961085922410414108) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 1035953265735155812) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 7969714097152671875092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473791) (lf 8191237178713918963774) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1630343) (lf 918836587893719098) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 1008900881645305900) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 101164465094664) (lf 6375989323) (lf 6375989323)) (node (lf 141303956054201) (lf 7305766419586253045782) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 918834385313693750) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865737) (lf 108863462883336) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 792727003911766052) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 125357748158536) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 109956934828104) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 828750301761896460) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 127556100948030) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1103466580496564236) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 828755799856988180) (lf 15906676909) (lf 15906676909)) (node (lf 12886007872) (lf 1044953873959813188) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548875) (lf 837755301926486044) (lf 548875) (lf 548875)) (node (lf 3154436131) (lf 1116978477548781596) (lf 3154436131) (lf 3154436131)) (node (lf 972891882211819716) (lf 134701986873376) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 3014736) (lf 8191237155624174780436) (lf 3014736) (lf 3014736))) (node (node (lf 112711552868493) (lf 109956934729739) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879678096) (lf 1035933474257109044) (lf 11879678096) (lf 11879678096)) (node (lf 6510223433) (lf 127553281097736) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 792723704705744922) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981059645083369476) (lf 136350985551916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559227) (lf 864793388808405050) (lf 12953559227) (lf 12953559227)) (node (lf 794701) (lf 972885277557686280) (lf 794701) (lf 794701)) (node (lf 3391789) (lf 1044943976207532068) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 868438) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 9150593979034708475980) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 882806691430170636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539307) (lf 936853188446388286) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7084387488397454164012) (lf 1400875) (lf 1400875)) (node (lf 5436448843) (lf 134703329181764) (lf 5436448843) (lf 5436448843)) (node (lf 2040053) (lf 7305631311597431685142) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 7114227723) (lf 647215) (lf 647215)) (node (lf 1387137825643986964) (lf 1026943867054456884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 738678302235164680) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7305649331493499338784) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 12214501430) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228309039) (lf 102261695610938) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 6272559594774731063308) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 999900283486847014) (lf 3309887) (lf 3309887))) (node (node (lf 10625612834976808796176) (lf 8412490002516081475612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840344261) (lf 136347495776340) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288167) (lf 828744804740546580) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424633) (lf 1071965575314260038) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 9060401204) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 918828889097732140) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 134705745264708) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 882802294054748182) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 125351439925259) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 864791189785149494) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 101166210138120) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 882806692772347936) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 112163071557696) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 105560230494272) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564909264) (lf 1044917586317459468) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342663) (lf 882806693443436586) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079184) (lf 837755298235498524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 134700509380616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 7305649324896429572116) (lf 136904835899593) (lf 136904835899593)) (node (lf 112159246352395) (lf 8191246185913173721150) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1138699) (lf 1035930175722176523) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1035922479409578028) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 972854491231649800) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 7674728322658879438870) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (node (lf 34638576050203) (lf 100061330178102) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481672) (lf 104465953177608) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326241) (lf 936845490522816548) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186381) (lf 13690896460) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545776) (lf 1026930672914841672) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 7969714092754625363980) (lf 1876069) (lf 1876069)) (node (lf 3211615) (lf 999906881227702340) (lf 3211615) (lf 3211615))) (node (node (lf 15235113123) (lf 8486421093999130017820) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1103469879568367636) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 936845489449074708) (lf 7449960551) (lf 7449960551)) (node (lf 13691314252) (lf 1044949476047454278) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 1106053) (lf 1026906486007955484) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 94563637559340) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766045380) (lf 134701986906148) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1666396739890462770) (lf 8191246162823429537812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 112159246434380) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1117002666804314164) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 96767089754120) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7305676349792728727578) (lf 3195139) (lf 3195139))) (node (node (lf 10000416900) (lf 13690830900) (lf 10000416900) (lf 10000416900)) (node (lf 12953559197) (lf 9150449853951027707962) (lf 12953559197) (lf 12953559197)) (node (lf 630813) (lf 999907975236206600) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 1071984265669754916) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 126459138850916) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 123151745466452) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 127555697999884) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441009) (lf 1071961177267748926) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1089541) (lf 1008900883591462956) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8412553061706957799468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448837) (lf 134704671359064) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 7231862349700968775702) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 136348770959444) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 136347495776308) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 891800691847462920) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 792724804620042272) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 126456051843126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 9150593969139103825978) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288929) (lf 7231790286609372577804) (lf 6510288929) (lf 6510288929)) (node (lf 3440961) (lf 7969876236634862157862) (lf 3440961) (lf 3440961))) (node (node (lf 10625756967207516209168) (lf 918820090991247388) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 918844288368394372) (lf 1117015860944044118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941383) (lf 828747003763834900) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539321) (lf 1071971072872398928) (lf 3539321) (lf 3539321)))) (node (node (node (lf 882795696851353733) (lf 7113965579) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130304007577771) (lf 1026915279752036396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 1103503968992739416) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25233924184) (lf 999895884366594070) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 96768432095240) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 7305766425083811184672) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 125357211287616) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 9150593972437638709312) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214162190496) (lf 792718206208000012) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244363) (lf 104465954111550) (lf 3244363) (lf 3244363))) (node (node (lf 2885984291) (lf 837755299711893532) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 134701583253512) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093896) (lf 1044925283435839508) (lf 136355080093896) (lf 136355080093896)) (node (lf 10470121500) (lf 1071984267414585406) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 614411) (lf 918839882200645643) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 100061329932340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 720657306387382280) (lf 16040730831) (lf 16040730831)) (node (lf 2105581) (lf 7969885235038023893014) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 100062672355382) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644833497) (lf 114361557975048) (lf 16644833497) (lf 16644833497)) (node (lf 3260711) (lf 882806693040783396) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 126457528238156) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602263833815416992) (lf 1008916274808094792) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603336999258325028) (lf 7305658327697637818380) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 972886382975057990) (lf 3391845) (lf 3391845))) (node (node (lf 6778363941) (lf 1026906483659014172) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039095304) (lf 1103486372243030036) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 909391) (lf 882806691967041556) (lf 909391) (lf 909391)) (node (lf 1138772) (lf 8191327260602071187536) (lf 1138772) (lf 1138772))))) (node (node (node (node (lf 1597573) (lf 1116978478555529244) (lf 1597573) (lf 1597573)) (node (lf 100066766635142) (lf 6863008545114027376684) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175328513094859710474) (lf 134705745002532) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007219) (lf 7969930269934786052116) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980976582794) (lf 1035940071326973963) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 5772050484) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 909809593067159560) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 8781415875692177211418) (lf 3350935) (lf 3350935))) (node (node (lf 47830836371475) (lf 15301640244) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592315) (lf 918836584202731578) (lf 4362592315) (lf 4362592315)) (node (lf 12913153249393488019486) (lf 127557845057544) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522869) (lf 972874287676063782) (lf 3522869) (lf 3522869))) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 1026943867054456916) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 7674737324360576057356) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 999906881764573252) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 1116987273641295883) (lf 4630585349) (lf 4630585349)) (node (lf 102266125508746) (lf 8412580083304722071596) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912724082885) (lf 134703329247300) (lf 114912724082885) (lf 114912724082885)) (node (lf 974935) (lf 792724803948953622) (lf 974935) (lf 974935))) (node (node (lf 1302663) (lf 7114244107) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 837769592020877366) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 96768029392904) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 7305676353091263610912) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 109963645616186) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935583390) (lf 900825485704495168) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025179297) (lf 7969660049559096819724) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195205) (lf 1044943976341749798) (lf 3195205) (lf 3195205))) (node (node (lf 106113677893777) (lf 1035913683047710748) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878649892996) (lf 9150612004428334268512) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 1044919785877618708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359103) (lf 1071978769453793374) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 864791193073483830) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 1035922479141011500) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 675616911396012040) (lf 5436465223) (lf 5436465223)) (node (lf 136905775456441) (lf 891813891356016662) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 10469408796) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 909820588183601160) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 1044943975939096608) (lf 3195163) (lf 3195163))) (node (node (lf 2214830101) (lf 112163608428616) (lf 2214830101) (lf 2214830101)) (node (lf 106115557171377) (lf 1116998268758081600) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806339) (lf 7453178237092054122508) (lf 6778806339) (lf 6778806339)) (node (lf 3244369) (lf 118759605272664) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 8486367050803601473564) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 134703462531080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 7674593213570546450452) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1138740) (lf 1044943978355015748) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1663115) (lf 105558888153099) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 102260219002932) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 101165002031112) (lf 14966972615) (lf 14966972615)) (node (lf 1941693) (lf 7969930271034297679894) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 8412724203990356328502) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967005339) (lf 130854232637448) (lf 14967005339) (lf 14967005339)) (node (lf 3457321) (lf 127555698196516) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 15033172052) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1035940071327039564) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 7453250294686092181516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359079) (lf 972891880533196880) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565637) (lf 1035913683047989276) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 1103503964429336596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927759) (lf 972878684514615316) (lf 7449927759) (lf 7449927759)) (lf 15301640203))))))
set_option maxRecDepth 524288 in
private def p31666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4a8b7c44d20392a0e86d8a82a2db066c098412b80c6066c095516b8d220c5480551698bd2114287cc18f00be0adc87c5019833e406418a81c68773160c1dc5167809604428b2c1710096046a1efc06707bd1dc629f872f833e14921bac7710e5d0db61ba867906d91b763dc86dca2c70394090516180f606948aa515f83f2403a8aec19b0189456e01983bca2b3077c103511b8902446a362c47f0b8d02c636280b0a2af037c23980c4a2ab037c8a9c475018942ae8558088a2a31d14354469f80b601dc34f9132a29f1e7439e873b0695453636f8746a29710ac253514986fe449a089c0530225451e3a387558f761d528a2c07d018944ae02d912b0791427e058909f0245450e06b9140964b2c9c2fd8b24a2830194062513f87e2124a89dc18f00e644ea89ec0b9051d44ee07682b7217d44e601c8088a26f02e4149513388ba016c1bf9132a26b016c899c3eb079544c623e8602a25f0354062512d8a9212aa895c00700d91b2636480b0a253016c09151278bb61082892c6ad0ebd1afe35f80b08f431ef43d08616a24710042554abf86462afa890c385076d447e0288110a23b1644303511b8b72181a88cc3450525445e06185ab0c0d4456122828aa2271b54370470b8ee21c2a097c063025d444603181a902591b960c780730dc9442e03180f322151d063d48740a21f078413b510d80c6442e0cd812c8e9f1cc43a7510986a60a4a372c331026e1cbc3b886e4a0e3435c83890cea15742ac0585107809a096c882c1e104011b0636080b0a1270bbc0589093026d407e058901f0925440e1b282eaa03f407c35f5101a1be0d2a87fc2c106e5426e0ef909aa1fb016c064808500da43ee35686b6a1f303b4090423385de08ca841c065210543de0d1833ea1eb01d411950f384521bfc3d947198f7a1c62878c31f068d43be39d86570e7a1eda393c7bd0e4d43b602d80cf030e06bc09090eb8daa1baa874c0b7052541ce14c9072a1cf0a64156871f0e7a1edc86b43d780ce11cc1c283d6a1cb014408b50e381ae099414550e181b60a4a392c299063e1c92858c07901ae099485850df8f5e1cda86ec92321b7261408488f4a1b31c7437fc79b0dfd1d8e03180f3025d1a963528762a17b0a640fa90bca1af18d432950d58b9216fa869c403094d1ebe3d887ae8d8f1b1c058473385320ab2392c2f3068e1ccc39250d18c7e146c34450cf85320aaa866c1a30685432e14e832d05e5432623b86028f7f1f043df90748d9b1b343dd86aaa18f120c30150c588ee0312843c063034e421a848c0c30c051bde14c90bc8bff017c36286f7016217fc10d4705846a02c484887048e071ee438150c383b2165c10d46f58f521bd2860c6eb0d5b1ea4356413180c604c285fc05d0162427c09350bd8556418417950bb8f821c9285cc0c3068542de15590b5a0e2194a38cc71905551ad63dd86b4a16740043ba50b1809a0262857c7bb0e0942b60e18376a1571afc3dc86b2936326c44df81fb14111a7e3a780b10d3e1b22361c6c3016142a605883cb0d861d263d48748a14f0dfc26683cea14b01fc851c4710189428684f80b0a13b427405846d58f521b5284fc6d50f521b0a84ec6c5207a0482368c7b90da1421605890850d51426e03282c1043d1b8e3c886e294df17cc5375099831a0482378c7b90de11b7e3dd86dea12f01f40f082428e8b1ee43a25095827202c4849c6df21231eec36047598dc61e443ac508f8dce06c236bc6d70f221bda846c6d10f721aa2845c6e90df31eec366423f80fa08fa34ec69d0df142263e187898f7a1e22843c2c30255082e06b828e8407080c00e820aa10b1ee435f508383be087a840c7c70f33182c351c6a30f3141fe31a86a70d0d41f6033838507b541ee00f80330401400e31a9002a0f3030c19f5061a0c21c92829c1e903d618b23dac31720a51a9635287b4a0ef4194353c6a70f7d41d631a8688a0bf417c3925073855a41c63d6906f8f7a1c62350c7af0d421cdc1a346a78d4e1eac32a506d8c9618bc34782e10cdd41ae81a80348e671a9c399506983c2419e0268204a0cb190434447218f821c8238dc71b06921a8439b50638f7e41863e0871694c7298c2868a568f471e8c30b505f8f821eaa82ec1c30aad1d963e08764a0b70c1c18482a5047941663d8871aa0af00bc018856ca0ab02340e0817ca0a706fc046817c895b1a1430487bf0f821e4a251c4a3017212b2828c64106460aea827c01b00620eda826c1e303c20c2a825c30b04b301f40f0823c8477078412c823a8ce71a343395049822200bc103504786220c2a822c3150d01410e1f48d18a083019c1eb503f8e9640f63c886d6a0770f6481cc5a30b5a18b281bc0bd018200d281ac1e303ca18b2819c06708f20f5a000c3e9000140c6033866b0c920f7a817c66909f540b624180c4a057192433841d1806204620e5c1d1016e072a814c4f10ce5409e3178672a04b150c811c4750955408606d83650525000622f80070002131429783c909261d1480fc7b90eb540762a68680a03715043405019833e071c0e490178d221a0280ac5e90c3a404e18c8680a0230c5c340500f8ca615cc3d687778f7a1dda806c61d201717a4340500981f2040c0bd50078932128406250058c6a171c2f690038ca61a1c3d590018f821efa7ffc63b0ca93ff632a86130555) (ReplayFast.packedGroup 6 0xccc14f8304919b0cb483b48c3812e060244fc89f06ed22b62f9860a913f474c2ab486f8ab615ca42ac5f31e6520ee3b0877482371a3c34041158236006c08a48198be21a1a1dfc819115a235c42a862f077e230c34043bf80e201d41df88cd0bce235441d878f0e2a09321dfc3bf0bd2227a1dfc83b077e48ec44f485580e601d4189885510de0a6417b872b0e2649121dfc78f0e2a0efa461c68d118549a62b892398ed61e2a1dfc07100ea48e21dac3b5003e0efa933c0d9013949960278445117b0e1c1db48ad917a1eb43c488d49033206428a88ac85eb0c7c17a526380e201d412648d580ee01d446a5261812e497e0a3817ea4bb1a442a7525b8a321a1292cc6270b12161c02a8389076d495e3bf870c917b492c45684db1179235646a92558be21782929c1c306e1494618d8306a49f051c283524d8ace00d2925c6350ca949263189178a47f159c2b28034918748fc461524786221a02921c1c10376031244fd243113d491603880750632093441d52438a2622b2920c31b069148fe28688aca47b0a6417b523b8bca2354466923580ee01d491a523983ee093a91bc7af0f1548d62ae85e2a19b0c0c866512f80f244ba919c01b040148c61c283fd208148be027809aa2a7067c06e9152a45b017426687bd207e049a915c04100ba032c91387a924531b44359522782ba0212912c631040d488e01f83e7079648868a8806ca43f48747bb83f31ed148761f383ed1ed9486e0d080fb029948662f48456a42f02e43015215810a47240d8521383260adc0905211819a011421c8088a41f05340818504a41b012c08b520b83360d640e752098a961a02903c359033a073a902c0df051d16de23a85248b6716cc2db862ca4070e441c7862ca12701d413f9092a403152425151ff86a647ca8fec38b076d47ee14991f986d60d8c34051f788e60f6213ac26b04e947d606d8359051547ce06f8292a3e30ffc1ec51ef80c6069c06251ed8b0617628f5c05122761e428f4c35f0d01479e01c83f10872479603691e3a1f6021a847c6d1211d475e19f83410626475a8aec06322b9478606f84a6a3bf0d6487051dd833a071a8edc2810d8547661358680a3af0a7c18551d5866a03128e9c1ab22a947460d5902ca39f0dec1e451cd825a00c482051cb8362021c8e4c6b50dd1471e1c583baa38b120c30251c385a20b2c31651c188fe0f7a8dfc47f07b946f636786b6a377449424951b9870a46de23f9040a36b00bc08b51278d5a1b3c36a912700d946ce14c82f0a36310e404351af8776179422a51ad8066081a8d5c473208146a615591a7a0de469639a8346a34714ec0d851a187fe41028cfc5a907bd46762c19162802b048c81e8014a33703540e342dd81aa0b728ccc5830cd21762137c26f04da1a021abc3570d01465e1c29040a32b19a427c5193899a049a8c8c6bf211d463e29e84aaa31b12fc086518ba09a08028c4c1232227444c09c5187870a0f7a8c2c0250401460e176833aa3030acc171517f86f60f2a8b7c47307bd09d6226809c84e309d433f8270a2c70e141ff83baa2af013406a826d02ea02628a4c58307751e7e3b3879ea27f069c098513b805e046289cc583040544d606c844b013944a61c283baa24f043426c8122a1fb1cec1a4438b87160e2431650c3809a09bc227809ca157037425242dd895645bc25342d585aa189416e41d1803e0742853c071215517fe14285fea077019c81d469f88ca1a7a119c07504654126068913ea08701dc893503180ee4522814c28322751f0603090c28f7b119c85347bb80e243f23dcc62f20611ec602890488f53061c8b147a780ce455a3d2c18722511e8e22f91348f3701c489c479180a208023c6c3f520851e0e317902880db016c036413780e604da044c071011108d603a8234827301cc09c413b80e604ea1e5c061079502160388084883b01dc20e43c980c20f221e7c061079d0f3603083cc8437017c10d412780ba049a091c05d0245049602e812482430174090441b80ee106a20fc077083d021e0388086846f01d411b442180ee10823bcc7b10f451dce3d887828e471ec439146fd8f621bf23b5c7b10ef11c3e3de870e8d331ea434c47538f521daa367c7a90d9d1afe3dc86be8d2b1ee434a473d8f721d4a39dc73d0e751cb639e872c8e3f1cf438f47158e7a1c52380c73d0e011d9e3b987668f0f1e6c3c647858f361e123a8c79b0ea11dee3cd877a8d371f0434d477f8f821e1a3b0c7c10efd1cc639887608e871cc43a1476d8f221db2376c7910dd91a5e3dd86968e7f1eec39f46178f4e185a3cfc7a50c2d1a6e3cf8616802b1a6c00a46998d32005234bc69700291a5634a8014a2fb03b484cc05d213145de0c291768ce718bc339502b8c5e40aa11dc07d0475409606e9024813b01e404e45898c62162210fc065043d10a603f842884470194111422180ca0882112c0650449090e03e8242847b01f411e424180fa0902335c62f0cd50f6603383d88267018c099409b80f2026a04cc0790131027e03c809e825b018c09645878c62161a2c7c6310b1d162e318858a8b1b18c42c6466d8c5e19b2338c62f0ce119be317866e829b01ec0a643db80ce0f6a1eec06707b940ce1c69032a2f714340d851798bca1a028bbc07301ce054409b51758896129a8b9c6930d0145c638e87138f36)) (q (ReplayFast.packedGroup 6 0xae603282271bbd0ad61f080ef07ce0fb41f58065056a0ae46ef93b51c150ae629e8e0d00ca45246e942b580ca378c7079149044e37520edc0c1016a129a078c153274903be64693912726019463d806318e631fc02c93c918ee061c9e58c8b0a7a32247048c8f08be0f8c069866901de0f1c26584cf01e207740ed807700e6321c2808c7483bb019463d80b5050632048848c7c83b7061c05886c70dda1a740ed40f1991631fc334806518f607540ee80f118f21dd43d585830aea194446841db830e086c15982e9068a06d2078c1dd03b61a6a077c06518f6018c63980590fa2230415a900305060adc36190bf0e92004c07780f1079e16642ca93cc856b165c14286c30e920f3c0098383070242fc15c82b5279b194434d87aaa79713243fc53c98a7e150c9e3cc8b07d232229e2c74b0e9240f4361800b02454f0e2b18588a78317642eb85630b194efe05a85d90bce0a3a9dec31705d54eee2ad8570a773089c78953b7895638822e2d06f056117062e286210b814ed68a493b3844e37429d8c027002e18c41dd8bf8a75f3eec1f68faca75b3e9c9d5c3e71f354526013801722914d6e9ac935aa753008c00b816d02314d3e2c1934ea74f160c1328204a74b01c401c80870d6e1acc36a86bf042a04828dec15d23793a2e9d28e8b02ae35aa9d2c15d02a235729d1c6350d094e86134828aa73f0adc14190a0a73b17a404b8458a5530dfc20d5073831a4aa2654c1f9219d318e839865698c3318463b8c5d02a631d2630cc6118c6055c6544c6182ba0544630539b83f615e28dec087237a04323e7c07100ee1f3c633844519e94e669c68cf2a72f02d403285cd05261b5c78d539580c6329a9b4c31326d14e4e3fd93918a1a1fca9c7c3c71bf13826033938f07d60fc4704538f80ce32141f18c82a71b0fac1f88f98a5fb192c17092fca7174b7c1034de186ca3bc26e9cde1044e374a9c4c48f0ff546a614b91a8a70f41bc39a834aa4470dec911538580ce019478e538380ce01941f483f519a54e060fc937ca6ff089c675537d90de4dee96c82aa9dcb1f740328017004a081c3fe81f91dc94de68f98f82a6cb1cfc1d146d7a6ca1f82093c21b0dae049a9bbc023002e045a7dfcfab0b2e3efa9bac5f30d094dce1a29362a6e30c8c832936f868e4db639d87caa6d7005c01285e50bd20822461c31911854da60a3817aa6cf41bc1565357a6ae0eea9b2c21910014d8e05a8292a6c30c3c1b9535f9bca089c647535d90021fa41e387f8a6b7019478d5359844e3ba29abc06700ca4d562b185c2a6a7019c67982271df14d460338f5aa69f005c0128206a69b030405a84aaa58f19f4963512b8d5e1d2c1f5912aa697189c31581f0a6930a7c9a3c311060d4d160d0812ca6870dec1f283c8a6831174216841b07464cfe3a08756a67b40dc1ec533b89020f6299cc0b90c0d4cde829821ea66b0264999c3130d014cc613e821aa65f014c1de532d826a1064284532ba4861552994c77f0e2d4c9e09682de91ab0c3c46a5325923e23c40848980a6471f4c990c7f302121f726d5cdcf1ba613246d5531f80ca088401580c4a63b0c3c34050458d2241128b7c41322de105a98dc39f263315742b85317833a451298ac7950c1d4c4e33f817d02f6012c04e52f98ac64be245ec5890b0e015445e52698be2157493485dca62315743ba877f0bb94c3e2f785610bb94c3618c85e9012e09da985c3ab076200d2984c32306914c1e7d18cff07ce3eba982cccf1e4a0f9c79353039e323ca42ed8f32a6031dac3cb52ff8c924bf6347866ca5f701fc03c802d003246be8d78452a5f3172c2c352f783ee15e297ac48b0c114bce03f807b0a114bc613e86bea5df00ac10f52ed8936155a975d0010d0d4ba66e08db702a634ca973d06f0e654b9638f87b70ca94b8e18a92e18c624b7e2f38680a5bb18ec80752db8ae64b663bd871ca5af0a5c15652cf862e01e403d92cea5ab07d485bc297216d4b4e1969002a5a315742b952cf838605f23fbc7f7062e4b3603c8029003201ec965c11702fd1fde3fb85150fad4b2600c802b040116862d0862ca58f489413c52c584620bdc2ef92c38f0e1caa960c0b305254afe00c802b040d4af6133828ea57712ac22a50fb807201b487d879a908b042442252b98ef21f1295bc0b3051d35be0ab8d6ea56b079c11052b3809e02720f6c1ed03de18b2958c1df04414abe933831901354ab6232837f079e451c21051f1870a47c2955c59707994aa6076909ea54f01dc23386bea54b0a0c0cb86c2a547012c950c0d704aa027294fc1a30606053294ec63d0d0d4a6e06d819d01894a661b2828ca52f036c94ac19f01894a4e6fe83f11bed4a462a484f4a51f12041ee528d88e6129a7fec3490e6a1cdc83787af1ff91efe3df87aa8aef15742bb528b80aa471a944d145018a01ec1855287886210b469b5237a46e177a942c60b25071a8c3d95221a4420f22940c2e30cdd49fe01c8431010d49f62cb8d4c826f06340768136a31b01248c6527b897e13aa366c3f3097e1b34036527981ca03b469346cd8d9a043293bc385009e113c04e85e70779427e02e909ea4eb160c103527380aa00d2938c56924df1934316526d834203ec09950a1830e4284092526b83460c0c19d52458bbe0c6c1178304a47709ac83bc0d70139235e82c873691ab) (ReplayFast.packedGroup 6 0x11ac060874f079e16442cb860519fd16562ba80670b2a4ddc64248b98a8e1a043c8c0c1016a1134253459581de14640d68c8b01e215d445c879107c2018c9bb8c73099a323c4278594917303bc64580f10aea1e4444b86810a8e4ec4452c06319360f8c65048978046005c08b8bca8b2b19dc2ca8554909f18bc334868d1a2222941cf839b117245e444b483587c2018c5e68c9b07c6328465385470cd236fa3c8c0630f2231cc6538e0f0cd24ef23c8c025106a213c647879119d9213e33e867f002e00943348201208a0baa41ac4cd0cfe0f846e4867f191e33342c78e09106a213c0fd88b89b6331e48f94c7b8aea01949bb8c7a8aeb019c03285751b624ddc6ee4dbf8b2a1a026d8c5751916019c6df8db11c3a151c71b8df918821a047078017004a0c6410093529c6f019c9bb8e3717f631e46f64e37a3e637b270ec2b51b6336c41f8857500ce4ddc7094de582e648226e4c669278136fe6df8db107e215d407883e1018202d403393ad094e17a41478f5a9b7f15d46df80b500ce089c7bd92bd1e1d36fe6458db107e215d41f080670cd24efc7ba8595818202d42ca4db58a924d326d8c57501e2322c1f080671f3246547ef4c918ac6161a3a8c751100a1ecc32b457581de0f8464580f107ce0fac2ba93b109aa030405a806500c6008c00b8e5d180a39bc6d88e431ce619a440284ab0cae151c3d6906f02221f7439987e306261a04113936b1c6d15d61f583e701e203bc1f080c1016a018c3fc84cd094e39ba1fcc5491d9d03c61f08027002e0edc0118017022e03c20eec0630316065464a40f1885603bc9e7846b1f4a0f846ea8c8b0a3202fc05a806500b207742ba8c91032a13341fc8c8f1c423794685843f089615242a38e1d1a8637243408077019203c49cf8dbf1be6381c17d8c790522230c90743f981de4f3c6458fa503ba15d464884cd072e13543348db507f21d443d98657118136d66458fa507c237543348c8707c217642c180651bb236b61138dca99230f846ea80631b6a342c2a386811c2e36b22bac1dd1f4a0f84645857507c237549a686691bde321e9df8c81a6c631e61b391e88aeb030405a93b683bb03bc9e7846b1f4a0fac64785751902160c63c849103b93206038807718ba111464341dd80ca31ec0ea81dd00c631cc0ca80590d861bd4648821b056e31f49a88c80992303042c885f30c0a32422bad3cf07d63e946478c8b0cd215d29e7cfa519164ddc0338e19275319a41f084f8a6a30d4c9b146a58d4a195a078c0cf01e13e961f08dd5191603bc06080b500ce018c013801726a2342c1db842b087e112c9e78df91cbe3e946c8819508ce12ac0338cf30192019479380631cbe01642a485471da21a049d480f11d454f3e9e7935107c2322c0778519269a009c00b83b7087e342c6ea85470d024ea428453cf81de018c6d793b1899a1fe29a8d35126ee37f29a8d351002e008c1f5811718fd4d4603393771bf1385631c865481e303b40784c8b81de322c70a935119d64ec426287f8a763019c0318d15279232729a8c06726a24ec41fa8f74a763019c7bb535187da0fac7bf4e159916018c70a93d507da39546458e1527aa0fb47c280ef27aa322c70a9351056a0fb46f884cd07c214649d893cf24394f56645806700c639440778c8b1c2a4d4415a851907c2019c6f6921f1eee4ec426393cf1ef54f4605f869106814d4670a8c8b1ebe0fb49a84e1580ce018c70a8cf319324f2c67c4e15856a322c67580ef1c2a322c9e88ceca7a7019c68c53d180ce339c1f08519276213141f28ce5279f121c6ea8d0b0d02199446093cd8c1e4f1e94190d6a76319e40b985529c2b322c63e4db38d221a041b0855299170f8406080b500ce4ddc9e38db3190a2f2c64583e5190647cc6858e0d9c2a12aa6d9d377278e0f8405a8db307ce0fb49d88e0d269a47cc6858e15a08a0a3a6d9c0ef00ce018c6d993c91c294f1e03393c7279a38541fa8e12a79b0fb41f58e1ea78f019c9e38c84a793131c3fc4fc780ce3f1c9dad3b507da3ece1f58fb2a76b3ea49c8c3f51f4d4e0e8c78d1f07d234727f8cfdf07e63fc29bcc3e707da3f9a8c7c3ed07d63fe2805cc4d018202d47ce91f32016129a704c023002e3822884d2d90af1076e1f081da989b3754626479184c61e42685c0c1016a342a805c35f20160a3a85ac69107d60fb47fb854126c63dfa7fbd3791fed3f2e3df90d682e7008c00b817302213f1e0338cf319f20fa467b4f6f995a3b4e188814c9c4f34641f28d109c2f0d7c8f94e0f8046005c0884e09863204626f1d0b525ad375601380170c620eea685c449094d336e22f80591baa336c03a827d0d7e1acc2ec80c1016a009c00b85e50bce160404e8429198a31a46858247086202226eac025047a179c2ec4dd3816a0a3a6e7c147053e0c1a077d37701dd3236972873298eb009c00b83bb0bca0eda3e8ced307d63b422cccfc723fe3dba2cac4a70bca17622bac3e10bb1133e3d6906f25ad132e15b8fca8707019c0328f3d27063cea174cfef07ea3fc2077c0ef00ce32141748e131c3238240328ddd07c245241138dce8703009c00b83b685d3019c0778e17056a14f470a87f9057313643f942b587c24d32077c3e1018202d407783eb07da0ad47128e21231e389a15ac0ef07c20ad49a683e707d6382c15c934f1ba1))) (q (q (ReplayFast.packedGroup 6 0x36d490f42b99fbe0fc47f742b5856a0fd41f98fda856b3f741f88fec84db0d949b1417582ea1a0212fc0ef0086019c12f8ed11d8e09b46e9826b00ce304c640426d80ce019475d803b1ad6032413682b50d6e02141228c73044e3aba15ac06700c638bc07280651d760f8436a822724263abc76b8edf229247fc76c83f11db909b60338d6b00c638bc07280651d7600ec05f80b50046053c745814d05da0ad476b819305060adc90986d9044e0dd47578331068a0a2c122825304da3afa15ac023017e053417680b500ce0d4c94f8ebf222a09b603280671d76076413e80c900e20f8402c8027002e43d4383870b0d321aec113879b1d5e10ac1cc8edf07723b6212fc2b504be019c7ba80ef07c20fc442780671ed245247bd425f84da03bc0218067020e02d403288970996097c6208f2705fa4e340c093532186405c871425f8996123c07783f504be010c06783e100b20ae40c382fb06a606c437586d523021ea217dc3e1008603bc12f84cb07e20ad417d83f5057203949b9875085f7019c1f0806505f60e0a15cc06700c6301c73b82b91cf51d4603390ed056e089c7e18fd122923c0a265c25f056a03bc021806700ca018c7d38f3b1cea03949b1834506a6132c87642fb984a3cfc15cc669190d09b615a80ef0086019c1f080b5002e19fc33c867d0572155417d8791029e054440383f10ea23a2c04c826d1d463204427480780ce367c0b78ea68f2303bc3e98317063202d43c847518cfe019c013801702de14046358d9a85f70ad433c82b90aaa19fc0778043020e0f840138017010205743e981790a02115460e83f1076e0574067806700ca018c02c8f351cda3f640728187086211749d242b9856a03bc021803b057202040ae8751106e123c033880718e6098c7ba42b9856a0bf417d8043020e019c15c81791d16367c2478814857319f433c867f01de0ae44278c791171201e03380651e76089c78542fb81de019c0b782fb1b0e01940338d770cfa19fc05a8c790516089c1318d7085fb0ad403393891f4d0bee021815d02de1d4433f80ef007602fc0338023106e123c60e814d06220bf440382fb1ea9307603380b506320c5c1458f74906f061c06780b5242a205412283170f230a2c639884e8ea3010c03380631cbe39d46a6848f0ea105be05f80b50046005c0b78ed301311d4633f806700c600940ae881506260c6412088371c960bee1238c1c856b02fc03380630ea2061c0c281891cbe38ac73382b5069a0bec19f42b58ea2061c0318067031639e46038043020e0f8415a901b04be1e440c087d28ea30f8406080b50ea212aa634c6d501ca1ea41088698983b19f40338c7318d23bb245cc0b52741213e0338c828ea303bc0218107016a005c42786eb0ea24c8445c92af0fa602d40338017004a230c1478201190522e699080cf0076019c1f0806500c630747228c2501ca449c45c8f3c983b4c8408383e1018202d41138c1d11721f4c25380b500ce230c225828f243d30760338017004a489460e47518086041c3a88181112f097c3e9475181de010c067803b0dd21ad41f080c1016a1d4444b914b010d320e9c28c7b844e3bb2639c017230931a605a8bdf98f20a2a44bc67d0cfe019c6c88db11b0d1d4605f80b500ce008c0a7815d1d16053418783110ea1213e29380ef019e097c0d847518516361a12fd321008503be07787f881e30574078417380ea076434b40f18196021a077c04300ce018c64e80e500ca334c6798bdf07c202fc05a80270046005c07780f11a2605cc68a878d098e138426c83ef1a2e34243a88557109e19fc44b8d0324261b4c37c8c6904be32b40a6850106224cd4635c455076d097e0338063193a03940328cd324261b4c37c8c69215e0a0c05a801718e631ac8ab809904be331c1228cdd03aa08ca639c04102ae0432634c06700c63274072814f02ea04340208c6a912f0d8403380bf112e32b419f867f00ce018c64e80e517be02d400b82ed06224cd4635804102ae04dc08686cf0dc1225e05f802302d20bec0a6484f80ce2f7c44b47518cca20120b9c75100ce05cc679475180ce03c468980ef0a4e33cc0218cb701a61d440338bdf07c213e4334868d109e225e63a86808ea3019c0318c9d030e03940328cd3017e01643a881b10dd61ba436a86df0f52484c1598d03069a0cec17682fb22ee32b23a8c06702ba31ac05f80b500ce008c00b814f02a23dbc04c457582ba472a15cc017004a09bc10040f1a7a6019c07882b91a290fde02080cb237903c6033848719e61354334875107ed03be03383e1269a4e24689404387c2030405a8043095615d4078806701de33cc67883e319ed03be078857501de213e0338d190b2b34441f18d1c81df322c02183e1205d010e2ba80f1191603bc0338c7b0b2a31cc0218cb702e740846734043912e0f840318ca71906326c65a8195099a15246f281731a1a45944278d1118d2033466d8043198a16042ec4ca7994e15249bb8c76994f0f8c65c902119d131ce2ca857501e2322c0338cf319e232cc1f1854919ed165663d857501e2322c07783e100ce062c2ca8bdb18fe33cc678846b07c60dec67b8c73194e319c45c81771c1d329e35e80c1016a0164011807101960114364828304fa129c6778cd90856021c0a78153190b4a7c6554c7380ce33cc0318c99099a) (ReplayFast.packedGroup 6 0xd2198c63509950bee1be842d08350b761a18341061e0c2a169c5a9267509b60f3823c841f31ec78e41dd831a423c8be41db8b5608920b7c16f134607e44d7416f83ea07dc4de40ef80fe018c16982cd20a618b41ca8034811317cc34387c50e461dcc15d86150b39010e0318043041e03bc04483ed07c20fac73f83e71ce20bec72a408980c60f8465183e907ca328464d82fb192d010e107808901de0f84021816f205e4e520b7c3e1018202d425583e107ce07741f580631d0219a46438e528087083c04480ef008609b40ed816e83bb018c6ea8c0483b714f42a483e100c6076c0ee818b1d0a0e0472b41dd80c607720edc54900c60f840ed81dd9c620e0471641db87ce0f8403181db03ba39cc1c08e4e83bb018c16e8d4f0702352a0edc0cf0076149c2ba842b03b505be136853d0a92018c107808901de010c1f08bcd192a32940ee8331070605bc1ba8c5e82df11ac03180b5002e0b74957816f193610ac2218c9306f6327c073815108361d6409c437580c6083c13680ef01120cc42a4853d194a077464a852700860104065815d06ea091490a4375841e018c5e68089016a2f7c64b433187c219fc685883484db018c107833107c20224077826d1baa4e543348c87192d0cc61f080ef041e09b4031806507d63a047239149044e38e2136c063114a0f9c1f58e6e841f083c04480ef0a9a0f9c1f5854106623f8c33483e104da321c7b54331841e0f846da93930086153407783e70a82083c072808907c2019429385470a7a166406786bb1e720dd419846bba76203ba2cccedb07023b122cac167013515369c98541041e0224077854d100a19a42ca87f90a7a1334690454d841e0f8432784f88a83083c04493a9041e022407783e1004e005c2a0866126ae4d722a0c3e109f2083a265c6a70d090fe60208574878b057c0d8423b85f208ea1ccc4ab0707151c3404381818202d433491f3277e12ac2ec828f0c624112198c18701ca0cc436a86eb036206d40ae834523e636121bac527030e033c05a801705ba0cc436a86eb036206d4113814f068a02641498c2f04de3baa198c25f24261662136cdd51895083e19880ef041e0fac1f6837501124ec41c0855704da3dfa1c0d0b501dd0dd6198820f01de4ec41ba854107ce0fb41f0838101de0cc4021820f07064ec41ba83e107da0f9c62682dd1a16406c1cc87e7078a47cc76443c5878a0fe43f1831326450fe609a80bf00460bb40a683190fba1f6418f90bc878b041c0bc87d3077305740a88d6087330c5c991437587c203bc1f683e7189a02247f28d0b1b660dd21c1c33107c203bc10783ed07ce313404485430706342c6d987f9099a0dd21c1c3310a9a083c07783e707da0f841c0d00b24390dd607783eb07da3fda198c3e1018202d425580ef041e0fac1f683e71fc201947a0938307c245249dc420f841e4f2c077420f81de083c1e287f8841f010c1078cbb00ca335404480ef06620acc15b8d0506ea346c24787fb27a2155a1bad1ff19d50cc63e6818700ca335407283e1016a01643d486d30662427406980cb1a3631bc67582dd1a1e0dec024817319c20d8e12a828e8663019466a828319d64d44682420f81124084675408981de010c00b8025041e0cc467b83e319fa33c467180890082011c63393a7198102261c0842b0706083c1f0804300c63264072833119ee03bc1f18cf119c60dd436986b506c633f40328ccf17b602d402c8c75229233040ea869706fe33d422291f918ce033488a80888703083c1f0833119ee03bc1f1838119e10e0e10780ef066233dc1f18cf107c21f3c215838086eb0d8c10780ef06623f1c02180631932039412f8cfb0a7e4e4a1b1c20f066233dc077845f0086018c64c80e500ca333c05f805919661f340c380d3091e0d8c36a92130f5233bc159837501621bb40da834506810dd60328215199d0d8e0318c99030e0194667805900461bac36181b1050609f40a7815119de321466c433187c2030405a84ab00c6083c64c80ef27961fe467c84cd0a7a33ea16ec0c1016a45d2107c20f019e032407783eb07ce0f841988f5d1eb2360c16e8ec28663083c06780c901de0f9c1f683e1018202d419884a709560d8c22583f91f390d8e6b385491b290cc603380ef07d6083c0648d93019e1f4462180b505260a3c1b5836323b1083e07783eb00ce019410793ad1e563ed4113934f1df5083e07783e707c2030405a8065041e30fc79282271dee3d6414791f304ce4114255420f87c2083c17d934f26b50bee6858dd5018202d470691f2841f0f8406080b5041e3ec415ac43f094d083e077804300ca3cc47b182271dfe018c73280e500ce4ebc01d83e100b201dc232837f041e1b4c6da8ed50f52061c63482150d85083e0318e6500ca3cc405a80590d2e05cc108820f1ea64274129818703260a2c76a83591f29097e0ca84cd024503be1f080c1016a019c077825f056a0bec198938d06e90cc603382b506623eb21bad12d1f4d0cc603382b501de01947938017004a089c93a8ef885f703bc0318067056a397c12f83e1276a3ea49a6854327923eaa16ecdd5018202d400b82dd08964aba15ac2b501de097c13682fb269e213a17ec19502410bee13680671ef50ad612f80ef00ce0f8415a8ff11b6a0ae215ac0ef00ce097c17d93a905690bee136806707c2)) (q (ReplayFast.packedGroup 6 0x159c82152ab83ea29528f4c11723d14a9657884e715bd4a4e18981471d4643f42f28525017a0304211847f09064a4c28583ad075e0ecc31186270c5612dc01a830b04da07bc2e385d6a1fb02ec87e529388ea108c2284ea38bca3a8c5e6528d80f201fc05980bd25754a0e02187e8804301ec0109226a4eb4824182520b804a0312652cca5241532ae03d802b208532966558ca4a417482c4ca52618ac217bc2ef524d88f61492920c5f10c8212b291cc313208605ec0bf801d037e02728f4c31323d20c1c0ce817aa45b082c1b95227860e0c2403e9208a43f01ec03e8308a43b0c4c9048035242b050c821520b92ca13844c45209854a0a9c01a51e982f605fc06a81cea3cf115c06c84aaa3b318c415285670c5946f62f893a2a36715842fd9245253946c62e48670a31f06fc1b951858be612b28c0d36f0d0d45d6199829f264d45260fa82aa9dbb161c76e858ea25740047d251158b8616fc880c481208143f60d5905a9c5f179471750ef8c62179499950ed9ca60c8c9b750e38be242f694290d68e331c643e150b584961c4c39c8346a14f041c0d6817aa14307d45ef50938a262e32502ca050a1a14444fd4a0597461454502508f937a22e42f28ea29daf23541998ed6a0ff18d483f508d83f646a283fd0d7201e1eb430a8718a0cf184c9bd50618c9a15ac316505f84da0c12818c6270c4640c2821c23d061540c610e85c6a05f4b6c158500b8c5e0a7c325862c9fff07d412546a18d42194a7fbc29f06193fc60fd8fe5864646a27ecd30f21123e927e3c05507753e962fd863d0d093dfe0fb900e9eeb186430d85bc9edf34e42668d409eab0a7c46a83330c960b8413682d69e830ce48a249c78a1a271a79dc1ad2481366e18386550636366c3d54f398b1e16241d9924c9e3b4b641584f03a6de394a751c3131d46108c0a389bd0a0e189c315904b060e163422283b3047a05f40468025262d3b76314904a9db30a7c32682da811b02349654ed784da20da76ac1ad06953b4e31b86529d8b07ec5efc297055526f618989bc9763136c2728bb091733b145ef88b90626051c9654ec98e3e0aba763c30f053e0ccc1834ec5805e08f24f5c04310c127a64f58ec513d2143c4fa4ec58a22145c5bd49eb8a26143428a89ea9d8727f428b8b829d7f2d0c28b89da9d774b641574eaf88e2153a5e1c5fb17851c6e191871a8adb0e542b64ea7890e153a751c4b70296141a746c47108513a1614f92709d030e3423c84289abb41d487e87ca9aa701c40398d631aba38ac0398071077e4ad42cb8d529cff19242e345c58b8a195273dc0c3068139e618a811a8ed71e2c3b5931890eb010c43a4e77a782163a73ac031003e045a739c297055d127624e80c49ce318bc34686809cdf440432a4e6d89be2e6272ac77f0f25394e32083230d0d393e083813502fd1f263e486849c97121c3044e47863e435c82f91b29c8b0e541c3858683df07bc0f085889c87379471ccce10f8938de26d84e716e538c627284e716ed38be1d792f89c5b0374255471b8e364b5a715c5c90ac6374a70ec109056132462e48c909c1f1e24706c7950c11382624786089bcb18f49ba4ddd8aba20d26eac33905b1374e32485bc9b9317cc5ae4dbfa52631fa6dac5f3175936c682c82b09b3f43bc1a545c58b8a1eb22f1c55d0bc64c6a6cdd00121a1365618d8fca9b2704244724d85803e081a6bbc6190d0135c601282429adf0a2413d411b8c5e046a6b5d23d20c2433a2f1d2390bc51efe3df8654866317c41984d618b8e16fc2e690409a9f126c278854e9a9b0ebc2c64d4b8be241fa690c05508b11a9e35390d0899f133c7ff4d17a4aa17c4685c7870f8e1a1a674c3b303fe1632670c7af21ad33762f9929c99b706640624cbb8766116265cc05d214123be08488ee996f37f46e085331c0132d6247860e995b079c1214cab89c6139426b8b74994f138c26b8962994b261c651c4df12f907360cc81cc919b19044664ca1831e424a087c049021d077606781dc87f3032c1fc4c9f8cf64b1a64dc0d1225532561be93409927017c9524c8b819e06c2643c19524591a7e068869e8573121c15c4c8581b6482a0b9c05f02e5320e9bc8ff098f7064409d4c7588da4aaa639c0cd236131be06f928c98d701049134c698626498262fc0cd23cd08ce13f8232989b11a48214c4b88ca40c23e0c2810f811ef603087bc8f7700e43dd47cf83d21f3a102c05504090bee22e82fa81e301040784c4381f64d12620c32320c930fe0d58340984b0364957427581b209d23d4c05d0f511e6e064879a8f071a343c14c1d888e098445cc8b917be0272609d04d20cd2f7e00e823c979b051c28449bd828e141c315830a934701cc03a923c917302e411e80330851229623f9230912f07ec1274857907a179c467484f8386155241bc29f05ad20d60fc8572902b215c403c7e70f121fee3ca85f10c151f9e03b807524a9043e25f810e8fa300bc00d82068f9f0afc111479183be088a3c6c6290b851d6630792830cad1d4631582da8e0f423403646bb81b2027a303c47d0c0d16660ec93308aeb3ec47e085db1ea515361d0857687730ee46b78e8c85730fac15c45478c9a158c2de45418616094c82542e985d234743c68d1e85d3463c17444cba602182a102c2530b0607841024381819a118c85343758ad6) (q (ReplayFast.packedGroup 6 0x1c5c34d8519095e493a906cbbf0a1a2eaa781c73d0d652ed63b5934c93130a5c15748c9845e092a45ec4db13111de697587928e331de438c88bc918b0c8c2f88f02917b0a944c94779917a1de4347862f054a17ac98e47798e321de45d187790e3222f47aa8b010626051c32087b515620a5c46288c9176a483425886270c560c1c185831b066a09b48a28423179a14648e8847f20ca39fc3e193571781417e14f905f106d4d4e26592d0855f1574258869b0eea1c5c2bb84c1055d4856189802f24291de60a3862f054a0c4c45e868f263a4b642f5862b0f6a32ac183830b20860c6c19a822f26f11c663bc88bd1eaa1a3c31782a50626051c96c931d0c4e18ac2f58cab060e0c2c82187b506360cd4136920b08462f3428c848308fe39fc9a9850d0d122a8c5d48af3174e1f1414b87188ef34dd445e8f550d1e18bc1528313028e4b6498e84af0c4e18ac65583070616410c18d833504da14342f593830f6a2e6c57b920b0c7e434414b84230f8a1de45e6855b090611fc73f8baca707051c189830b045e0c1c19a831b208632ac317868f263a17ac3da9379a416108c5e693738a324dca9bbc2970c8e1de29bac8bd054a0c4c0a392d90c560c1c1859043004a08bc19a831b0c5e1a3c98e81470bd61ed48a28423179a14642868aa726e717c4345536b826a05ea9aec5f10d0a4d6e85992d0a6af156c3d0468ba69a422434553538c7e190457d53519882418e8318bdea69f17c4685cd0b269b15742ef53418be2177a895c1f922554c8692292d0917b22f496c48b9828e22e428452d9828e0c4c927850b21fa4932949c1fb2736093c922c7150ef948360a383130a16493c21190fd0a49453e223817ca2572f7c96c92d0a11f0a5c7b9c1fb1d474dec9684e09a29e183a549c60f12cb4c5c1a348a9a602183a322c5610c8a17bc10c859c893b0c4c7519042892b125424e4853a4060f7a428c01d005e4912425c17b241a05f2152c851028e0a94949884b154e423c45485191c1217c42e485cf15262a94895879289bb13744b04851828e0a94189850d25262ac44288853211e22a428c90ef1c1217c43478f728cab19544b24fd98be23ef2454c313028e423c87e932111523f62990d08f25260c4c08d868f028e43f429280bd017211ec82d93130a160d54311866d0cde173c27a53178d461ce2963c0ff025d4abe2f990bca5571064228523988320e5c228465589b2262226ec4dd12f90a961898655054a1a3c8778147211e4aac8219239236b00748da52ab828e0c4c31582a70a1611ec214801f248b045c95e48bd828e0c4c45e5237a57a226e027817e854b0c4c1528147211e4abc87e93931c1222a47c0862b054e142c23d8429003e0e1c44d92bc9153051c1899293255e0a7c454900aa3d34c2c2c3509384da3b761608304854b0c4c1528147211e3b7487e8fd99f0218ac7d2d24d0a153e061a0830696f718f45b842a5a52643bc33282a50b92180414685f11ec90a961528b7b0a1e14345c04edd8626051c9579293053e402c82184b7003a045c9634ea3803a00bc8f44b7b854a4a4c2e490ef0cca1434300828d175a17cc7b24b698762162a45ec62b115312dc821801d23d1226e872858a8e3315847ec87790832226a152d293054a1a3c8778edd1eaa423c28c87190a2625ca38ccaf125560a5c38c87ae913712bc28542a59d46051c8498b690626423c87e93931152144c44d82a491534e4c18990fd11520a9615293412642073a152d2af054a22f25b4d2930b9e172430085f116d2423c28c8513171642047d24b6989460a345bd8b6909163e02849cea31dbb424c5d14ea3a526051c91b934d1d46146418993931c1243bc2f892449c1317941898edd075e0ecc9468e08a48b17949c985cf251a3dce2e48601051a491498b862b0976142c7b98425076648229a6d23706262d2c7518519248a0a7c9b88af0a48b17c4922860aa46f4a4c18985e521de051c5d18b551d46146491b9371160148de957829f0c96410c91b934d0b9e4c5c5da84d916ed4d362f685f31782172410e85bea68b18047b253178b92198c14686011f0d49163ca87930f124004342868b0c224912949d3172526195498dc50d26354d0618990fd26264c8605c8524a637143c54c5317a526195454dcaa10a262a6a32ad2930caa494699093168f5f17c432086848cab4a4c32a850d0a1e25ba32ad31b028e494476392930a262e3457482970c76423c28c85f127461f0c3e2906f0f5e0ab425e8654a6372e8c84785190be238e671c93a2a4a3494498d92932643143499053318682416a990c50f17054c6e9289293262f2e942898b8ea4b311ec2145251a526423c28c92510a1a143c5c086350be24e8c3e287c70f5e1a8c32a85350c194946189814724b2144c5c68b450be24e8c9b887cb24a22ba292cc31317462d2c2f893a326e21f2c57892518e760a7c9288346a11f051c8478508917b22f492c850a854b48dc76e82a5054e4c2a96dc6770b1d4b2e2b1858aa58f0c4c9634b8589b62e12963d043003a4af60bd817f01aa027295dc5f10c1149be00e8033076d48de957904b0b114876318856324dd2d865b0850f16d1382618992af0bca161c2c483ad209a4872549caa11c122a4a65dd2370ca51a962f2809319750226320808889c72c0c2718ae289871a9426152af8c52) (ReplayFast.packedGroup 6 0x235c867515f884a11427dccf911f721a0c7de514f896e05148a792590a15453e28285070852051481b51358282141a56fcadb15be139457151098c46445256bc64d162e18b2563cac715ad43f618f8ab8a14f00ec036508983ea08a283ac1f5219d418e16d900f81fe18b27f8c0b7067d2c5e1508b1694e701945394f41809e44d258bc2a300692b5e58b832d15ad3bf67968efd044e33e22bbc57712b93a9e28c8e389cdb025c22a4abf863e2afa271c4e315f138de2738b1a89bb329c26e4cab9e364d646714bb185520e2a5cdc053022d2b36586832d15992b1e191831f158d1f160a0850a8e471c8c3e24b4981ee03e43164aad85c619b2553c0b90186073a544c2a305ad2a160ce833e94fb418c7294a77863e3372539c063017e0cfc16a4a61811605f2529c4b70a0d290e18f900290a30c748d4457792a2136c4a942afa49e2f3425a8428854f0abc153808d09aa1a440e18557093e0c4c0a3885102fa187c049844d26690a9e15784d50aee0a9a520c47f08291efe4c284db131d15de14f808d0626051c2bb90550616410c1838497004a3d022bbc1470aee1efa516d08913091c666558986854f0a9c38c82ae8f43139c4be47198e32240c26d89048e331e8438c855d13091c6638c8a9f15de07ec96e47a189b6263c48d908f12611c6631c891903f6403a34dc69b09ce136c522469b94a6138452144bb9c6e2dac2708b9a89732cec2708b48854f0abc5308aad0aba0a9c5208a1d145a0c8c14b864110321f0c3d084b914b90a9e26a808d062612ec33b8675054e406c38c862b249d12ee18984bb176218ac30f8b0708821a02153c08d0626051c2bb8f810c56493c2a282a68aef023418990fd0376154225dc4d5011a153c7368aad0626051c7c0829514fa1a6c0fd84bb0aed298653982af14ee296c5308ff109b2291a53bc08d0e3218945429075214d29ce1578aa714e63fc48444a73954e023434684d51fe22ec414a8f7314e6136453b8ea71511434626c891a9fe30234542862517612a9e046868d09aa2a9c5d882951ee63fc2853ca172256289a844c98f09b225aa83ac90509b223fa655c96d09b226425afd10905552c1e0a3850a955b2c1c5af832315592ade05b8340955b29c455b8b07211a2d7a45cc5d90b7922de2ae85dc855f0234157869103860c4c428862b0c3e1a0484485ea8dcb0a7c90a808d0d22070c18988d5066608f4916801d0dc921460a388b710a10abe5568313011a0abc0a3830706360c2c8218025242a32ac92587ab200241d428c8bcd1172108c921884aa0cf17c4942924a855f0abc8338aaca1130c4c0a3914f0a15419e04681c3054f0a9c1898ffd828e212a556c29f0c5602341898147249e142c291807f26611a6e52e8baf15f22d442ae869a94fb2a445548ab7155a29f42ae85f1096218fc7fe4ff1950e3a9c53a4aa7969e296c5538ff115ed2a1634684f1250129ce5398ea715093ff695c8e529c1b1ddc7064f7f8bde182a753c32326e22a4c28c8ea69d8b17c49a94d5d8be207dc9a948518626214482142af9aba0abc7628f7f0a262e527bfc313028e0c2c117830706364dcc45c4ec5975e2e7431f8313028e0c1c185831b045e4d3a736c313027e43f26cdd24504a1357645b8bb097871e543054bb7a6da1a1a5c1c64917052ec618981470e320c1c5c7c3390f7d2e0e34684f11563173433548cb8d1a13c497648b78626051c18383350f7f0c4c655808d028e410c82a8025018a108c2908bcc8e3348540468313028e3e040dd884a8dcb045c0c046c5873e4bda157c313011a17ac73842a5893e125c062408d811a0a9415789928d4f14345d442af916e0abc286808d054a0c4c3538b99028e18d46cd46a7976239b2345c0e70dc9023645b808c8a53419c2b943758ad20dd2046c529011a1a2c53381fb20fe0aba345c55d055e14a431a915e8a530234558808d14361a2c31a85288d17023438c8ab28a5315747bf449d8c6a1efa046c08d055e0c4c0a383070616127418d86350a1a1b145cd851b1f9512760a38ec7045e143453a8a9f154e146c24e408d811a0abc1898147060e0c6c294850d0d1618d43538a528d17137c2728a528a53051c31a831303f6143434584df0a6e14a46ae8b488d171a2c5a786c58aba457a345cffd214e1712046c8cb0626051c96c83070c46189c19c8313028e0c2c136822f2086009400e830706364854286931b154e2a7c046851b25121a2c21185ed0bf614243628aa491971c64189814725b20c1c1858f810c3a43f40ce8509117205f422391728aef4dec2bb47af8c1e14e41a5449d8aba1eba157c719054a483438c849d17062f145348ab3119607ec14f82ae9197232c38c8b831566127438c8a6903f62f140a38ec7055f2c0c14b8641055e2eda465cb830e322d5c90a8bc50aba2acc53488cb093a0c4c0a3869b060e0c2c8218b0306360ce4117801d0a262e3c046920b0846142c5e6851908fe120c345903117852e0e286849c916f18ac96c47b58e1e1cd224ec719174a127455487b515f222ce0a38ec68f6b2ebc2ae8313028e1ed418383090c5608bc92785190f5d1ed60a388b3116e0c6c19a850f17061ed406284230a162e7425793770f8a43423d7c5f10f5e42242ef449d8e322aa45a88baf0aba29740a3869b15f20a7c24e469b83f63b1414b864126a2))))) (q (q (q (ReplayFast.packedGroup 6 0x513618f83231581512e080814ca1fb0c8c87e4b7b8c7e2deaa24c31702294f4e1f583e31a2146be1dd803327a5370e00e8033077521ae28a851716fd219e435851310cd36ee03d807f0a1201e40168019204a46ba1dcc3b91b7531066e18c40a46702f405d807f00f648caa23c07900fa19dc33c8278a88b09fc84e50138bd2404aa21c02d07bd5106318943f8bce4112745c5e5251a0ebc99a4d5980fa01ec14f904699af3a2c6ac4c6599ae31941238cbe8f1b18943c6543d82a606c2a1dc07d00f60c44184514d861e0c223dec7bd229a31eaa1cc29304e13ce62f28f38855300cc01882a8a86f17942c3543584f235c48a249d3a86a274c28689cea86b144428a8b2aa86700c425a94318a164fa4282542f8d26192c1a04a07969614444ed49fd93fa143450352758a2214344fb526988b211541cb841924d1489e1889227047249d2913c0350296489aa16c4230a421412905c27901ae026a5dbc31f176e482aa15c31f274f4e9c9054b9d8c622e728b1c631185e458c6184911922224bca13c10911c146b60688c34975707e45d550b78c7642da83fc055235a0eea54fc4bd153d2e7613282029733185415541b780da43040db4a9fa84e2a7c3188b990c5e41fc5ce54298c6218bc2ec54278c622e640fc8a9ea84b1d143b454238c622e7c0fc8aa0a2a345449dc53f5888603649fa54218386154aa0fc5270951507622283bca837112c917541981a24882a0bc91b11da04244be4c538992131c62954158c9a0b7a17bc29904620bda9add35b103139167228428a8273cc473282b71f2932ee2b085ef1975504686c9088a81f1d8438b5321a6424a92a06c1f725a13c2e16b82db034e418c0964cc999920fb4785540b85824cdaa04c1f920fd501e2f38588a80b122c30754038a2a25faa00c483252d22a645485789e9706947a54f2199da3c841138ef2993b016c02e806119394db622f84631ef94cfe33f817ca6130df420e933f074928de0269266942728dc0fc8a129b8f0cb414e82f0956b18ec3294a7b9b8e29ec55a4e898bca163a743c5f30c7a12b26e3c15d15692b5658a832d15a9371623983dc9b874db49844dbd8a9e03742a94d699b7a055c0a88d689b7b356c0ae8e889ab3356469c4845908a21aa6ddcd3f1b7a054c6e34db99b72054c6e14d599b8a054c6dd4ab59ace05446ac4a7b82ae3a1a515c1f503ee2ad2508ca1114f607d45154a1183f207dc50851c98196057407891c9036d4bbe97780c4a7ff00f403641b38dda06ca091c0ed02454ff60768138a7f70c5c0be53f9830e4e8a9fbc58327a54fd623884a6a7e70fec1eb53f186fe11941e553ef807201b29f6c0b70186129a9f5c083121d4fa60d2814ca7cf06a40984bb180ea01cc6aa4743806600c45d846bd8e861af29f2c5e70b0d4f8e3468556a347034c8d153e18ac617242c453df83ce087a9eec479071a0f7a9edc43b04a14dbe9b78cdca7b344dc30253d78ede142c283858b27ab0e1c92c4eaf8a423abc282515b861e141c285847b070e475491345298c2214a2104c05522b608229e9c05504114f4610e82008edf189c283850b072a496228fc51f02721b7c3b753cf8be2383496853018be6132c43745718c124c042b853cb866e0db29e4ccdd216621ba707ce0f0bb94f1634684f10cd5416e18983070c3e0c2403e93330bd2416a851c19900f6037485153bfa3f2071a97bc5e90519214e01d80e702a2033c09c92f700d91f3e3e783df10a600cc1638222a77b06542638f4ea68711ac9a153b988ca0dfc1e453b787f646e29dac0e7030a04e28f2c3f308664792914c5310316322a366c03b0d990d461ae83510d01464e0ca91928f5303c491487a8a74f4e9c39a4c8d8c7232329d8c0cf0f5200ec38353af85660b9a9d6c1470c560c1a259c0e50966134a7cbcf970b2e3e329d4c14706260c1a9d3c72705e54e9608492d685e70a6417953a3819e06bc9d0d0c100d94e7e1f38fe2a737394c3919050a72b019c0328f27099a3cba9c4c06500c64e1e314862105b539f62f98e7ca70b19342e35383812e4862427c691109d33a62f48ce898df100c6374c6b819631aa975c5e725d54dee02f939ea13b017484e51fb81b247ea9bcc05d27894dde0c38f4ea4430fc401f806c9937326c1f5903d0f4a004c0029220a6eb4e1c3995373851203129acc05323f915a62b49040a6af413c5cd4aed95da144c57b535182121cca718c053076d13a67188b6b09d22e8a9a7c24304f135be0458d6ea66b01e403f8456a66301ec03f850aa653320c68f51d788ce4aa2082c6230c4a0412010c31300f601f405d91d700414bde36f86aa96cb0c5c0e1818096c30c7c4934adf96c214342898b648b8719342e144e395be138a975c56703fa162207cc0f902fd07be0f78242a5bb06040be92d981ea439295ccf23044e33ba0a1c0350286489a7c0c19d1f014a96118824a897312e426d84e716794a2699485de886b10d42ee517383ea45ca940c31f22e53d4603f8f509e9706ac1834d8b9e96362c1238ef0943f0c8c18f8a1e947b28ec2868a3ca48b14342878b4294a7051452952338a4a1422916c0550b0d31ce0228c72a42b00bc9194f51870e00d27a7c0e5024508d62ed823499b33d3c66c83e71ea12b7e95284e915bd1a2e13f82ef0d1541ce2669072a4170c7c1a45173868e) (ReplayFast.packedGroup 6 0x16a48f88d37024a34f4237800f1a5a017c0c190f98d861ab49105029824a34f423782d31a72003c696805f0306030c14286c30d5a488469b8e17870a46822ffc1251a7a11bc0078d2d0306066c0cc819d0bfe3492237c0d118b90f362028d4285a7049469e800f1a5a017c0c180c308be0b4c69281a7034206a40cd8d351a4e3504694828300e6034c361874918ba0fac1e6846f098a34fc70b8d45223a0f2c1bd8d43081634da70bc1251a7a31741f5800f1a5a017c1698d25033634a4069845f0342349c0398183034e34d414186c30d5a1d242cb8c7580da001c1e5446f801e34b41698d25034e34d414181830342349c03981251a7a066c69480d300be31741f5845f0d861d242378e170b2e31d46a24e178796089c1bd8d2b1a66350c8cc8d3698eb030c88e43cd801e34b41698d25034e34d414181830342349c03981251a7a066c69480d300be31741f5845f0d861d2406183cc8db30f8c8e7446f824a34f41698d25033634a40d48d410a6634fc2a883e9098a2db21e6c3cd18ea515a169c1251a7a117c0078d2d03060b4c69480d308de13346a081ab034a17fe69a8d2724f20a0c15b947888df049469e82d31a52117c069839999363172169c1251a7a117c0078d2d0332067c0ce8c5d1a4e350469a80d1099a40a2092cc5d024a34d469991ff1a6104966a1800f1a5a060c06180b70506049469281a10352066c6938d411a5201cc0678d310bfe0b4c373839885a7003c696805f03064a9c35f8d3b08de11ac6a28d3908060e3416945ff868a47ca1ccc1b50a4e14c4255840d1a7d04960078d2d056e060c06180b717ca17fc87c81251a4e06946a082271a62131c2668d331a56481470b8d3f1a72099c20083988bff003c69682b70306030c36c903d0d3a089c6958d311a66481481082531a5234bc067807503b216642ff94578b22515aa3ec253240951969188d3683db07b4121511788023712166d4231a6904a62d88220801f060c62e812925624ad41128d2b222e34bc159945b1a8a01d41408d311a4a34cca3e82c123e6003c69e8d2928ca03440cc9279213904a66a18c5d00b6060c05b85910b5616c42d78d451a7211b4a3f8d25034e06840cd8d351a4e34a41438073019e488c3608d37215e04a410f93df03a634bc1198245051e34c2094c0bf01762f9410e945b059a04a49398d2aa8ff02dc698829328fb34cc698836506a6003c694503fa07e049288bd1171a851f3e200903286cf13341e641eb881a44b2007cd4318ba033c69a8183016e016c5f2800f0566420c10f93df044a34cc695801d006607ac0f48d2f0b2216c42d785ab0c5a34e46a28d3108da517491186ad1a6e4ffc1f083eb1a7a47cc70b83b706ce4034147400f9a8631740678d3501862f9469991171a8a003c69c85b10f9d003e0c1828708da003c2668d41034a349c93c947980e64272007d379197201d40078d2f079e164495a547784a60a3a34bc2b3043d047e0f38d2f00ea077c6958d2528ee13346a081ab03a6164434b94791a76047ca3dcd3d01be34c2a3cc21d03ce07a40d5850105b91a5e6958d25099a35040e9802b004a031423a847b1a7a34ec62e811f86fe018401e91330d3e1d1c08f8696a8ef079c69781df1a5600cc015802505023514a3b91d11a82133469c85b928a951de1408d451a6251aca335475834e04caa39c2871a62351406f8477228151c6958822528b634aaa37c0db22b951b61be841c824f064c02e82b7001a1b0c85f86f50022086a006c00b001a049a167c187031234941678d34a8d716ac6a1500f81fa403aa33c0df1a7a519462e82271a5a51ac69c9467044151ae06d8d2918ba061c03a805b01be34f406383eb193613349ff8d410d521afc1409469a38a3512a33c03301720f7aa32c45d08be34ec9ee8d38987f0d4c61f54639a7a100c6a1546184a60a32a2fc14f0299517603a827f0d85516e1138d33058a34b2939c38b24e5446688c81b4a8af18146a252ef9a4a4ab66218d2683b707a40f381df04e20c4418291df03ce077c18882790bd209c4697821d0b2200cc017802b00ca076c69e80df22aa3a349778d411a7611dc0998d451a4a176c26692ac83b7079c0178d29048a34bc10e82ed03a6117c06981db1a8a0a04a2b41db843a076c6a1545986a634caa2bc06100ea43d485786c1030e04cc692545386ca34caa22c2c51a65508e1608d32a5d30acc697926b1a4d3f868198d3a9a374ad46974d0f830604c22d3c2651e8116862d385a096270ffc16948d7868e235c8a44ad595aa343c1f58fe095ab0f8c1f38d1a94f729ec9744ad3969a0c7c5964ac395862b4c1968b1295870c8c18f8ac2958b2b54191831f15894c2650f8a21065a28ba568cad1065a2c4270dc90311ba042447c48b19162386c2198d3c916310e42168d3a90b310b4984481d903a22c40848858a2b318c48ac541d80ea5112622c4f7188943ee2648a9e98a701541de4c51819243ea5dfc04f0c622efa603c75d0eaa10723e0c2b30f812efe1c3941c975718bc1758bf489bf2a7c3178bab177e135c26f8aa8977f2eac317945328452eae318862f1756508c26d81f9177d2eae318862f09ae137c5d54bfb980e31445fd8c53153d515624083dea8a7136c5595451a56a4ac413c544f870e0eea77fc01307912d8677f8f31044e33f2494cb611251)) (q (ReplayFast.packedGroup 6 0xa400782f90b66031c2378105018a34f469882b708ea11c469a8d331a8234ec1a991830f7916ce698813b1a4a03bc69686071a660adc69a82f9001e16ca303c3cd1a7211b409d8d25031a02a403985b581c6427217cc3cd1a7211b40778d2d0b2e04ec692818d00e602a407182b3213a04161e68d390276349407180230052003c063846f018a34f423a84711a82321c69d40ef85f200bc0779423043d03be09d8135020a00bc077846f1a7a34c410f91f305460b6462e8365019e34a2077c5911a8616ac16683cd1a723514236813b026a0414692818d00e6017405480e3004600a4017800f0d9242fc3a784cd0992350469f8d3122aa087c69e82a305b23174334913309f234ec20580ee8b4311cc69e41018202040c2da43cd827634941e685a11a5a16ee69982b71a6a0acc0078d310b670d4c1a045a18b4216c46a145a180620f7c09d8d250152038c22d847f08f211cc6a08d3b1a7a065403b846f213e11cc69e846f0276349402e845b08fe35040ca80a908f234ec03b86bf0d5200c426383db1a7e0ff469b922118b90f3609d8d250152038c01885a108b611fc23c84731a8234ec69e819500ee11bc85f84c71a7e16cc1e683da8b67168423f8d410276349422d819508e634f423780e3015211e469d8077217e131c69f83d51a6646546a145a18062410462e85b3207a1abc2dd8d31014a16822ddcd4308060ffc3038d3c8b6716cc05685a11a6116ce09d8d2501c604822d0c13b1a4a02a40718031004600a40078be5018a031c06d8c5d1a52061c090909d207a01cc00186af1a4e01b4080810307c240ec6a142cd805e1a5a161c2ed18f504ee0148023001e0b34062813b1a6a34c469982c306a62ada166c0b9027634d46989459052504ee07d8d2701fa038c017831b02760b3437185a10906350463d82ef0b75168609d80ff01fa2f942d985a11a8516ce302813a859b04ec38480fb1a4e063c1668d2d00be01cc07f80fd01522f9405891a108be117469c8d3b0b664f728d0c03101fa03fc09d80fb1a4e063c03980a9059a34b402f8709016200a4011800f2342350469e91bba2aa34c28d0cbe508c211ac69c85b328c64cea384c0230052003c063846f018a11dc69e413b804600a40078d450276031c23780c51a7a11d48dd45bb8b7634ba09dcd4501f6349c0c7831b059a34b402f807301fa02a4071802f0b7634bc0ec82ef0e1208dc2ed8d3b234204ec05851bb8d0635028d0c031004600a4007845b08c611b42148d3d1a7212548d5470981c61c2409dc6e3027516ee121934704790b36a2282cc8b6b16d42dd862c85f300bc11042cd805e087a054c0a9005e087c05482f91a8a0a1c166469987d6317217cc0a9005e51ac1104241a68e09b418640a98062006c01180291a5a0a0c13e8d351a6234bc62e80a924120c0c17c85410157089c69540a99a5a34c4007802901520a0c69a8023018a09f4697802f04820a2419f40a99a5a09f4697802f04860a146a2847d1a76120469c837f09063504011827d1a5e34c41418d35015602a40718031003600a4176920906060be46938c7b0dc2150469581d50d3200f462e5199832e343c1618d34a23706540c892eea1f3016c230846f21f1301e01983df27ba51541ed845b08fe34ec6a28d41223634b40f38d2f0bb6350c20283ff1a7e317469b92870a5e0df46039048a23711fc6a0845b1a8610141ff8d3f18ba34dc943852f06fa41243ae82270eaa34ac20e81e10bb634ba830c403235540c62e88d429a370a8481890608b73118c23684691a7a34e469d807f0f4d004e0c9805d08de16e48c986a90d5a1d1436881210016004c88e8d45223634e422f87a328ba164468d519388de2f949108d37071601b41f083eb1a72350c2d883da8b73064c02e846f0006001c002803d024234ac36d86d525621d3c2c887a31a7216e46a2911d88c60a1c361502980be34bc03a86a90d7e22c669a81931a4a063c95647c1801e04b20b9c6ab23fe100c2048d351a7234dc141837b28fa34bc0ec817301c651f469791ff1a6a1abc37686a90e06003c8f9920520420d141228d2921ea08cc0c482ed1a4e517c0d740ef80fe11ec3e08d451a7234dc0078be518ba22c42c885971a5a4ac48a08d2b00ae4ad411282211a5e00bca3384fd01de3492458c45f08de488a3e0cd391a6e317422f846f238a16449114707819e01b2169c2d3032e062c69a8d290bff516487042d387d611bc2368061050201d405886c9207a1d3c16985ff0b2e34b411282b328e234942668eff232517fe03a828108da0b4c030846f0d8e1a74364874f07d6003c1b38d2528e234b43e0813085a7018423786c90e9e0fac007859106ce34940968131054603fca2d921d0fa234aa11ac281046904962c881251a5a0894149828f062a51442f385d105c234ca092c5910b2e51a2007cc5d001e049469e82d31a72030c1fa83f128ca34fa007c1251a7a11bc1698d39001e34b42ff846308c211746a28d411a7606a40d581a5071a349469a8d27056e31748be903d1a861abc5898607a44234da2ffcc5d024a34f4237800f1a5a17fc03980030016349c0d081a31a4a34d438392128bff350c2ff8d29024a34f423782d31a72003c69680c3205235142d491f11a6e44741418d350356181c6a09221116214cc8dd511d81860b4c69c90291a8a) (ReplayFast.packedGroup 6 0x34fc9188d388023049c692800d018e02e462e805b1a6a064c69880df1a7a049469682b7044e350c0088d2a824b34c40928d35029b31748418d2b007a00341cc81271a4a037c69e8193018e016c10f93df1a8607a469785af28ba1ab48c94125824a34b40a68205a8f600320edc1df24e505361638c5c824b0acc0938d251a6a064c00680c70172317402d82271a56350c69880df1a7a004600586bf0d86427435486f5000a0044910806d043634dc1f5859123e234e2005c00d01be34f40938d25018e317403a800b1a5e0484102903d1a6e1abc91040ab87c240ca02ec47103b5015e29e9022801b34c46a1800d00ae34f40558d2d0b620172055c0ab1a620034033800f05261fdc06240ab815634bc0ec827d18ba34cc02b8d3d08de34c4006805b08b611fc23c84811a8234ec6a2812523320654692412580ea1b1c38582ce8157317411383cc80af34c40078d43001a11cc0a68d2d024a019c8a28d2f03b2100c25580ab1a8a31bc02b828d25ee091416686f3215e08d47f042cd851a317411385991a560acc1318d331ce20b920a6c5b1263d04966a1800d08e6100c5f28233051d003602b8d4317ca34e4006814d0156351414982cd081234dc1bd8c5d081234dc01f83e108da0f2c3a786b1024908ce253916b0955076e20482b4829b003469c8057001e34f40ed8d3b046634bc03e9145228234b41e880631a4a3174169869f05060532169c18703260b4a119cd3900ae317469e81db1a7644cc3a6869d05260be4696827d0b3208cc34f82b31a1e349217ccd3900ae317469e81db1a7644cc3a38755001a350c00782f9189635120edcd3d03b60a4a1e8c00f26c645120edc00d001e01fc8a08d2d1a72076c3018d448467117c62e846f00b634cc1a98d3511620adca2e86f50b31076e22f8c5d07d611bc02b805b050a089c6958d3306ca0d4c6948d35031251dc697902928ba1d2463a414da8b234d2009d3df210609e2006cd39051e116c62e805b001a003c12283d10cfe0a4c12b82671a5e34ac03a81d7044e34b4699902106a634a40c08d35019e0624009827f0d8e089410f870b03b608cc0a643d185262f9463c8d3285a716cc69a413b8ade174a02bc29300ae0a3a092c7070275015e0928d2d0b22350c00785a11a7a0b4c2dc8d3900ce015c697807504fa0f446a0847f288603121e8c3ff1a6e317488d90f880af350c1ff8067001a003c129914500ae0f4460390368b73049469685910b710b4e0928d2d0b220b4c69c85b98b2e18046a242d38b22003c169847f0b7212046a245b99a8251643418d3485a7019c16980c48b4316446a1800f015635142cb8d3908e61e9c20182d3805a0f62092c5911a864ac495a8225024a34f48f9828f062a09e42f385d32062103483641258b22350c95a8d2f001e18046a2931f0b4234e462e82d3024a35022d0c05d0b4116d682982208b670d6469443cd9a6251dc69542cf851e091411a414d829a349a094c45f07c645fa02ecd43180e04a2009cd331a6209fc03a82cf019e0acc032800f058a004c6928d3d00ba32e4a0e927900f645843d38f6e80bb037c007845b0b72450402e8d448733089406f8d3d058f34cc009c2b3058a0b0416382bf1a4a004c69a40ab815634c217cc5ab263d07ae06e847703d508461c28b128157350c23b8be501be084405582cd894e34cc06f91f318f205ce2f4828e815716ac6968c5d07c2102469b803f1a66408469480cf0e0e05cc055421188ee181209dd4531a51049e00687c0820b062c95340ef81be4312054cc5d015234c40328d2d1a6602d45f282271a560a3c1338c808153017400791ba80bb00340158019005a01fc69d8d4308ca34e42d48403267900361e68d3901de349c006846b08ca16cc6a0400d81de349c011800d1a82017469e91611a6101760548d45001a3504011802900ba34a4a008d3080bb00346a0810500ba0f3469c813b07323492054c00d1a82041402e80ef1a4e0f3469c813b1a4a008c69891611a7a02a41cc8d28815300346a08d3100ba04ec69282cd1a5a041405483cd1a72165c093405d801a350408283cd1a7204ec69284c91a7e00346a08023005201740c381931a5234d429f8d31252e0d64553405d8b7604ec69282cd1a5a0be469982b30bfe34d40778d2700ba02a400786c1215e0844698835324d60cec69782ed21ea091414642f985f216d22ffc13b1a4a0b3469680a901c60adc17c909c8b6b04ec69280a90b6916ee0068d4101de349c03b85b38a0234ea166c0ef1a4e040c018801b004600a40178be5043e088456b85a51a8504160118029001e031c23780c508ea34f2006c00d1a5a00bc16685b3020a164411045b3879a34e4071813b1a4a0b340ca84cd01520be485f42cd801a0b34696400d827634942dd83cd1a7216cc6a28597027634940ca84cd0152038c082800d217d049e09385ff1a6916ce2d982f981de349c017807505f234ba2d9c709027634940ca83cd1a72133405480e3213d0be60a5824281df34c417c8d4501de34b409d8d25031a01cc1e68d390152038c0118029001e1c242d980c501be34f422f8d3320e642746a082b3056e30fc69a45b385f2351409d8d25031a01cc1e68d3900ba02a422d847d090611dc3648d3b1a8234f43a7837f099a1a641e442f9879a34e40778d2d0b2e04ec69280e30046))) (q (q (ReplayFast.packedGroup 6 0x380a005cc7f01a211841f08dff0a5e124c3af86ad18fe380c1ff94191bed00066fe83e11bf231fc0008deb01a211841f080db0eb6124c29381c9226a1d240058c93240e37d2005c07500e2002c6f341c98a4e036c02f84cd0a3a36bc886819b190a038c07d81c91bea36dc0a7828300e642523adc05f0ebe1d743ad87490eaa44d42668daf221a00a407d8db700e6064435f828528de381423e91d71bf544d61f091cf1bee102c701400198fe03442308dff0a5e0004249875f0d5a01b265bccb704fa379c6f591271b9a089c63f512783c2094c11e511b898e048a65bcdfd196e380423083e11b82034c249875b0ebe1ab40c5805f0d7e000c1f0870718fd0c060d1830128954426187830493c7145c28989e29d87145c4b749f39d86145428989f2a1f324bc49d84db126117562ea8fbaa1bf0a347ae4d7d80ea01c46be50d99e2e451c9dc50c7a1b208b2363c1f70d8d399e26284c71ccd431631286290b7d43060fc8b5ea17f2ba42e350ab826a4e9a845c61326cd41ce2e593c29883153c2ab8519035a3102835c07904e141a61a490df21ad418e9738734a0774bac8f4503780aa4672818cdbd038e154a817c98711ee042449249bb8a1a26ea814c9dd063e274a62ec62918b9408e14c8fed83f23a8a503c2991d45277650385150a1a27727f0c629054647a27eec31f26dd3f6e3b7858c84ff0a0c13f8f189f4f0af419e4f4d8c4a187c7a64f6f81fa51d27a6c62b03d91d4e0c2875290a706144294973807e25ca1b3c46b06cd3d2e21294329e8b0c5c8c74d13805e344a6b7c3171add34363138d0c854f15bc1534f1788ca4aa26a2c61b1a893c4634894208db3117c36c425b84b641a2145c0df05153ade03c91429d6b03249f74e6d898a4d0a725c1512769008601680209a9f1a346a74bb180e22ec271ec0d92835385e072912682870c4c0a14e0d8546418a6eac315269d35863248d609a27006c8a74d0d896a4422010c01900411c6632a871887af40cc1eb84549a130354917459581aa165256ac05120d51d4e065943c824706340914215899a085410c8752842b08549bc42b588e20ad21adc1a322890d3e1a7835b0d011d46311875087330e6456a83ed07d20f946864399873234241f983ef1a2534267ed83f51a110e661cc8fdc9b374e647d34d458c4218a43d14d438bca126c1d784509a8302342f493329a7f15bc2e84d3d84424ac42b385889a7719249aa9083278534e6389825081c3022c0704d37882e461c20a4d358b9a4bfa699d2b5060934c62b190c70b7907c610e81f09a5f0b841e64d2d8be634ae8408de4913f1a4418b889f079934a694286529a4f041c9b54d25841a08aa691d2dd04f51f262f492468ecf18fc25884d10ece1f221ccc3991fd934562e492fc9a1f07ec9be4cb98be62672658c5e5084a0eb422b4ca388ee12aa4bfc18b031212724b1c313028e4af23d0c5f11c1a4c623bcc7790c110b3e2f982ce8cab195427087a08cab258426d896289bb137432a897e8e0b01d43824c9b8a9242aa643c2a924053206317868f263931ee1898147208531d63cc871c98df07e48174c5d8b6a0b6a625c511135530fe30786a30e391af602283a30d7a021a603c1fb17331ddc8378b990ae51ea66eb8eb51ae638f47888f1508621ea21a1c14706852f9622f8c9a974b061c0d846178ab6190c30b4b5f85322d7a5b4c0db277d2c4e0298e7507752ba69019040959f007489d49fd91e6260c0848920813f035404f49958d224c723b4c5f126991d4e23584cd079d029627587690ea61d1437583c9015a02940d8497387e648a4860870692cb468c845918c9253039c36648bd88ce106a458c17d009605ea3e0c051009a05fa3dec23124c11e9e2ef92c305e11e8e90183da8e172afc56747098a4644d237ac61922d51b8e6718f5d07e23d62364ceab1962089c75b46c79b3615ca34ccf451e2e089c6914697853e3752303c5630b962da22ffc31902f516ee4b2860a8b734c5c30545b380fe11ec94a400d801a36322d0c6770cfe0dba2b8c49b08b1135e1878370890312044ca898709ae2642240c481117a25fa240c4e5194511be4b7897309ca25ea1e8c6230c560b621e6c691062e494a1cccad507e234521b1c64b05f3310c16c42d38bd2129a167c55b0ae1076e03281da849309248b882aa859b179c2c642c78a262c82092c3130249086e2f88e4a840b03b48c441e9872e10649c1414d8462371a093cae90a262bc2092d24f160e3d2c926411f83561492057c9fd0a2a14445d240a98bd239b2008c92906460cb449e400f862e0dca006cf4d048e3bca005c005000f035c1b14005800a31740038d2d050609f41138d311a6a34bc6958d3306a65182003c005015e00340598c5d001e001c69a94731a6234f4163814c800f00140578006800b00140058d39001a02e4102846308ba351469d838d233e350a005c45f08da11ac69e8d4501523502002c011000a34b4003d423024e349400680c718ba087c1128d311a86037c06d85b11a7a34a469c811f1935001600881271a4a003406380b918ba016c1138d311a8634ac69980df01b60d4c69e8d29030e002c35f86c30d521d2491081251a6e001c002909d04321e8c70b8d388017049c692800d01b634a40c3807500e64ba40054125801a031c05c8c5d244201b469b83f507d6) (ReplayFast.packedGroup 6 0x4292468c00124e503be00080ee919b000491348c180022b5a449c001247d221e0009372910700048ad487d8002428a0a1c001028521860008f5090b700048ea42a580020a9242ac001162d12560008494903f0004904481780023ce2405c001261520160009296900300048a247fd80024a6a3fcc001225d1fce00092428fdf00048a947e9800247423f1c00123a51f860009160818b000406247dd8002401a01ac00100691e063c487808fb3042448a47d38742257a3e6c7c9054d1b5e28a89e48d93000442780ef004d16e600080c327da4caa26bc4f91e210e4e2f48e7885b717a404b8278840f036425341dd86264eb458340f98626497a060c5b90695019e11c809700ce0e241c9921880cf00041898143006a0c0c07c4065800226f492782391909018e0cc8165038d010e16093de8047037c8a04017a01e04b2000d393002e008c000806500c6030417087dd0ff24a0c5c186d700ce010c2648e3303f21ff42e78e488087000401180c105c24e4c9418b830dae010c0328ee50b9e3d0a033c0170046019c0328ee303f21ff42e78f3e8183010c01180010d1e19bc32480c10c0a41b403288010dae2152021c043004621843f440178002008c3478016822349f46a340bf8a32365205acfa91e5a165c7de40278d220c5c856402380464a0a012c2190111005e00b802505b60802011d39300021a4429380b500ca018c00b802509ae04443e68023051e08043ec87dd0fa607d40e1800f1c6a32fc364831b0666077437b87e280471f3400082070d22019c032806305b6008c822861f0c32186c31882df06360d4c79085d1200a2012011c0010222008c00b85e7004e09ac05f811716c902fe40f88172812202a013c0270bd2030421485e700021a443e682db00ce019479085d10c9a02fc0e1800f0636180c2e386270a0a14647e5885b11a2230446c81f90c7e4d6a05fc5e700ca3c842e8864d0bd2000405f80b50046005c04d827122ea35c216dc001062a005c01292252715081e3e680010d22019400b802505b61fbc18a86810bce1f8410347ef816a019400b8025051e080465542db80ca018c30f861905b51f869c480c100ce0194133860316c24e142e847cd89ae1f82088c1110f9a1ff440294090fb91f36a2080008223053c991814f016a0a3c0328023002e009410081110d1337646d68c7c89af4ebc26b87f300021a240e185150fa51a263f980010d22155424d85130fdd135e344880509aa000434885190a7e3f2c466831b09ae1f8a344c805156a1eac800863b00ce019403187f90f9a398c7968fa9056e1334344487989e241b2423c23117691f363fc84db0fe5197e1138e3e80b33b2c0ae8d8c8003211c94193930cbe4f140009283108e1fe433485cd26c60164400465f80024a0c4238b831002192c32f87cc90bf0c4c6e743c988be0f22423c2eb00011f3605f83410b22030430288470fc217cc1918fd68ecb193c175475182f630940bc44d39bce39aa190c319012e17a413d410b8632179c73840a1814201b202cc0c100ce018c2f9860510bd00063f987dd25061d4442380012726042c08483e100ca018c293887909aa20143fc86391c2a12c43db873b00b21464190876509a64e5472044d380da1abc37687cd00ce018c26980ad08d606c472f887d06911d960678e6e89a701b435786ad0dda324c1a484d1831606c2190c06700c632642668cf280b3135470a87b70e761eac3b2863909a2134c1a387cd0a4e019403180590636064c43e82d5199e4e543f0853f0a7a0c8475c8f2b019e117c8c848798a4e0f8440288790ff121f6032806306360adc16a87e090f3018c31c84db1cc633e473781870f07033c9d081b080034a0c3a88023002e00043c187f9022e136c6ff47838ea22012000c4d500ca008c00b88050a2a144c9c987f9022e1f4c3f78c8d1bb6126c3f180010a7e4da23a8c06500c61e0c3a89389201629ca3c1c8790f06211c02190ed0be2224a43cc78313d521d6324866e90c313c49c94783a72e1e0a42fce591efa13247c347838f0602fc1a0804310fa2182423c87510f202d40328017004a211c44387830b9e0a4c103c20719551e0e3c19392908f39f44418879016a019403182931da632ac3d687ab03e641bc800884710be0b5418d8cdc908f2f7c4234e7d9cfa21e405a82931ec539f605a8017004a172c149820710f20194655487d80ca018ca094879a72621e443e82ea9cd3379c734487d90ea03040338063170613c444186050be621f47f98e83099a34b243cc8750182019c031887d10f2221c5c190951106181426284c71cf921e643e84db10f1425643a8b831a5a220a530c1bf14c1226e029889aa07f486c07d926d034245d215cc2b91a3a4e7c7f742b985724f4c68c502d9dd219a47784fd582064af22c5c5cf25b6173c33586210b153f3e2b381df0b111e6e218879a99b701ec66d4f7987760edc2f293c286cf0654266903f06cd357e03880771abd3b2618883049aff01d403880771afd36de1bd8db69bf713242638f789bcf379c26684c71f99379e7e784c91fa936de030846d215132ee2628e5e996f18b4642c4b7096a00d23aecf5b099239323adc557033e153a089d11f0226163230bc1f91d92185a31bd1c1081d147631b8cba83930134103400b80fa40b2000ccb71c0237f4000800b080a)) (q (ReplayFast.packedGroup 6 0x22da588c50d16652c36588850d16192cae2898b2a95a351345684fd38be621aa384c7090189068e1828341060a068c1854d079a0e3f241f88fd2a27717c45ca4fa58be226823e9c9610fa6259a768c4090aad2b2e3ad81c70aad2aee55d832d06462c2a55dcabb063e2b2a659ccb31da23b3a496c92f0a2624b26dacb7f0bf62c6241dc55b0b3620ec2b94b0f957e14342f88fa4957f17c46da470b8e160cb455f8b0ea26b482c1394acd959a0c7c1918abca25f1a343374ed187ce3b427d2c5f317813e3e7d285069cc30dac9fd42b79cc23e3c15b8f2aa1fb155c2a980df08ea129a641cc832651016602c8df2a1f30fcc6304ff9843223ca68fcd1f1ff20fcc1f78d1c9ff334441fa8fe29fcf00c41dd40bb835602ea68fcfe71ff20fc468f50a589161d627d9d0a51f65334e87c8cce90eb1a3c43a4cd199a60f946684fb39f523ecc67c50f99e4e0fac7954f1f9e3e4dfc7784f1399963c4c1f58f0ca18b0ed467b50ad9b8a42b48304d678192033c6b34f378b0646ba66acf3719a942fe7ad8f5907ce338a79ec5ad15d13cde79b83e71e7942b62d69202a1534c449684e27807600e40024c839906389a802c4750aa5366e7da8cfd07e23e823bcc5f10ef133de6cd9005275633da852d0a519ee0fa467950a587da4e42851c5c925fd40169c683e319e13a264d58517149537663ad919a916f1ddc3c49319247222da5c6c34b03ea37625a5d27106ea23025a2c1ed05b50e865a283a11695293e527851314b52c66802851316312ca64d9851514b52c662868b8c949b29345a1850f1695293628685131689138658c84e1165126fe28a89be943714342898a4c942f285c2868a1a9503143c58f4a7f94fe14345404b9f973e114a47ac5e527823a222bbc8f50c9e15dc87c4c938c764b5249cc511280515de47a863b0ca61eac800857691eb419c49c90670c7619443d6906f11ea428c48648f5a0ce256c64988f50c7619443d6906f130a4e944914c939246261431d86510f6e1cec3d6906f1926144c4bc50a3a142248a84ac1f917bd41de2438758a0bb160c9ce50519186410e870832091bf237c28a89189ffb344c7fe503b963e12345954d939b262542807d39d10c202a2803c919122f144c48b4a1583f207dc50a50059702143c5d148e98a2a23a27f0c15f06953f5e0648fd680cb4bcc0324a61862a29825f2c0cf17c9205e79d88169edf1a4482e4d138062344a79dc5651e75357e0398d5e85ff0bfc7a642cb85963dba10ac46b04290d8e170836291074cc44414aad8d1a2ab27ebc04523c9147e0c8851e9c2f00ec70b4d3b8b9234ea7e8c1ab285d354e6a98bb0919b50ec4664f519fa2341c1f38fc88aef18d432790f90f7e3d442bb4fd5873e0e744b74e8388ee129a70acaf30a1a2bfa6a5c31f1a952e8657989c98a2a27225c4c1c316ca03d49fd4b538c5a2d247ea4ae5828e4da4425802f01ee410a391c72310312a664c0851511e1139628984e4940719dc33c827293f703d408b49f984ca41da474c51311d127be4f7850d0a2a280a4f7cba10a2227e2435cae510d627ba4dbc9fb1372144c4db49fb8a2a145c54c49f196a627ec28989f096a7145428b8b8095d72bac28b89c88e0b18ac31293372189176e2ed8704969b2d4c2868b4c96033f5c5804b7d9c2a3a0c5c44b0196fa27da572c86b13f12a6e98d8a9a824f2b940934af79602143457b4ae58a1e14345724ebf9d7e145428989d895e324bc28a88e0938f271c578851113893f5e28a851313d92e7e00f80989387270c57285171389270e28a85131385280693a8a01173d3e1e0fa8a449efb18d43434f5186462062390c7170e4241424e3c515138d139e27389809e870c649704f3f81ea4cfa79dc3ad286d0b6607f82d880a3013402881809543158c9aa8385222926ee4dd89b90a222a822f0c23105ee4cb42f04f39853e31ea772c69120212e2e56b850496ff2dfc5c5851317410d5e9658ee5080e4f0c33b92cb0aae0d5c2aa4ee5a78619dc96585570aa60fec6984a738bce29ca1abc8a51a610d361a683569947485c6514b85a3f21552272c4e5170934ce33c8d329dc7492c769c7b71d971cec8784e559caa262a4f7c51313dd2dfe286850f16fd397e72f885e9327264c272898096fb145c5be45b587a216d2741c513173d0dc60dc837086730ce40624e7d870a44022e0c525034a142a2b4c5c10b7e11fc2b44e6f84e6072413b4e6b82be1cca731c47315d126ee28a89ba9cbf3cec9b44e598aae154c29187dc9cab136c4c044278a421414a16884f084e3a32724cc4305bd38fe10e85c29c670c6c42f4e158a1e14345be4dff866e0312500d2750a2a28026f3c0a9273a0154a274dd982c209426e7d0e32812248a4e0c9c10a2a2b6a6d6c3191b2b025c0be4d718d22070c007489f83864b3c44f8f10961343f456490fd065a2c226a3c7750efe4d3266ec0b90186071a66dc2991ee532de2ad8c6e99330b9c0134c93a5ae32160838c84991b39543054c859daa230a16dc31905b530961548ae8833b189c31590be817702ec06181a3033a16e44af844d267d1f663ec88e68017026422940018002002a5dac00119b52c5e0008cb695af00046424ad580022b52539c001207527ae0008fe086b700041ad489f8002227a2d9c0010b65257e000932a86eb00041ba48d98002) (q (ReplayFast.packedGroup 6 0x205a047c31527960db40478e76a00b179c2b381fd0b1912b628c84ac85b30b643164fd58a3646127e9c64b0d1a19b27a4d1bf27ba0f6c5e2c38f0a0917869ee8dc520fa1142198d24b0f5a1e243938330884b10945e24331866217c428c85e09c1f091c7a44d459a8a41f42c342f9853e0be41834c4b875a0ecc42a4bc5896a457c2db85048f432ebc2868bc483d31e840f48e0e94ab17c46a3408f811e03124d6cc4b14aa14544d64f3983ee07e450b4ee38b4a4e1a2dac64b0c5e16d416a4ed183ee07e447c4ec3802e415c0964363853e0ccc1b18ec696f317c45bc4e7784ee09ec0f089c48b430c5c16a85a106da32b40b3827696af19dc33f837686e3310c7c74337862e0cdc1b84ab38c4e18ac7854aa9956614345544b5196a214345ab4e49a0660f5c22b4e37a1664eea48ec50d1239241e481850d120d312e2868c4a9be32d3c2868b549bc717c44914d85a79227f213cc07b00fa01e499f82788777006401683bb2669348619f83d0997301f48354b1fa0de1c9c58f4c7b812634825c2c0970632230c5c2817c98bb032c8e54beb812e2f8618c92dc916f171c20285be8ef317c440c8779116e1f0a5c8d041235611fc4274b8b83022e1607a8b9a96a74244077913101512d0e205840d27392cee5f087bb17d52c9e079884a964b00cc6c2446f8c9e11ba58fc7331a4e0bca58ec26f25b916e60d285b895db080c27d49eb812a0eea4e6d06f212923a64748ec311d51f4e4ba89810736259a384cfd50fa507c62b581f0842b065410a46c98d222e1205dc6770175019e03e80668d7b4b3c36442a1854227aa32ac08116c913ee4db9409013e13ec28984e0884f4b3c21387088c77373c04f8b0089f7438c5c844e1a1c62ea226bccc107ce3be225dc43701a21af21abcb7d28122a6a163c22717c5027e32a83570ac62bb416685e720e6027c163863109c20c6427d84b909b6135c25d44e1a4de4d3c027863b226a09cc045829289b7138426d8e36905b2c7c28a89cc8cab0d5c2b18aed059a179c83982c70c9a027c318829f062247f49ac804f04f64384326829f23fa1954027818109f520ae415831f10592bb61ab8aed0b96027c327828d05d63d8a576c09f06ae193c32a86570f661a8c16386310ac60bac5928aed16392c9632a864d053e3c2c27d821d1e712c7658e8b3b214a2d0a58ec513129d067605c921703392bb68338ee30c1e2c9c2458b1c951321845c54a43853e392418344d78be2290a1abc7bf013e0d5c8c1851316490d5e1ab82c7053e027c01084d7053e344c63d801d022e258a26bc319028e1dbc82382cd0472135c44d8ad694cf40142ab4a5b85d63eea1abcfd32179027e163809f22fe0c5c65c8563230e172c303864d280e0d5c046823f03e24b341d5863110aa2d4c40543578c9a172c0e183569107189c62e47bfa1c61efa04fc64f0e3213ec04f8883149f179c3188ee4813f220c04f864f09f6481434881c309f2155a441d067163113ee83389f089af142c9ea8506813f0b1c31888830ac6027c18b84d70bce09cc13d82cd012218ea26bc09f0c9e0b1c4418a4f09ae128c96584fb1e3e16c41cc8ade89af0c5c01381c31ae20af490e9009109613fc26b4a4f9106027c163864d0c62193c5278a5b09f63d7a52dc09f0c620b1c441864d149e193c82783170ac613ec5cd8a5b03020da4340857f1f09296e32692b3009e485c1db91fd070a0afc2e34a4fa09e0c5c01381c31ae20af45cd8181009e47f204fc2c71106158c318809f0bce0c54139827b059a013c31dd26f076e090c1c48e84813f27a416381151106293c3278691047e13e404f863a83e30a840f84a4f8c9a0a7c19988d51d8e09b481f9414949718c434049c58666090a4d4ca8922220b52441c64f0bae13e47c2463b9b16386c6f84609a09e2e6c0c0436b88163b42163c2c721c62bb216ec4090816153a163c9b71352271418c92e11496179c2bb864f05ba0dac31d86530f5a1c9c6f181070bfe04d486586530f5640043d986a3163246f42f88609207614ac163436b86320dac1398cad149d0b762f38d6f06324b84a23814705ba39dc937889b15ae220a527c36b06d232aa525c5e70c6241142bb4a1b9436453a4e2c9b70c764b548718a4e8763296c2868a6685bb344c91981470ede0b341d883ab10160194466881f047206ac16e49b7a1c6248a4d4c9c30aee26dc31d82970ca61eb483789e90d2226a44e2851722924b8c52549c5935215dc4f486910c76194c3d6906f0c6227148a9c31525bd26a64f4863b0ca61eb483789b7052e15dc9d286310a264524a1f89a89d133a2428a9152a30f172c9654d399a721c726e4c63b25ca4282694c5e70c622652584c70b16120f1c56249c5937226ac85089c49973438c65c90bc964b195c3d986a3164a18d43db873b1a5243c48718dc8964b2c9430551838cae1ecc8a1c6a322853b7695a8edc9deb4ae477a49cf8a2e273a8bfd0e313e145d68f985030151458624a8458a2b7224c58b46bb80fa01e40599438813f027c35d8556a2ab13dc20a420f841e339a8a9c9ab0a2626a26a3cd4725a1453e52a850f149527e602689f88f034c3c3c0864494f71f742ab47d794f61f5a8a3c9ef0bde28126dcc2a508a934de00e80989483290469b4d699ad236e400251458cf215542068552a2872afc30548b7890e) (ReplayFast.packedGroup 6 0x8e40f385d7118243342bb8ac705ca3bd23f0c0a90fc21412352c14311860c646ca80f500f6025c2c7ccb11fd507be3108ce90286230c18c8d9501ea02f416d930d03fa47cc8074143812e32c40a183190bce18c480e80970bce11540a186a51f92108c0e081bb0632179c31886810a8a294c0328feb2869050e05e863102861a4c8094143817a2a9c2c78f3b1d16050c0f7458f817a173c716905d208507be05e8feb2085050e05e8aa70e5e294a05ec0bd028607bc2c19383273a11c42c781bf037203122c7cbeb03dd0d7646192d91b2907be19081ef0632365404b8b85200a051c80441ef8bce18c48fc4143817a025c18c85e725d63cec1b681ef003637542c78a4b02860d745c240bd80fe02cc05e92cf145507be79d831906da07bc46180f51b2907be31885e703de47e498641ef9e7607fc97585e703dd28ae0549383075e12aa0f7c63103de0d440a14a1d8e7632124fdc9fb020e469c39949fb812e0c64461817f035a42aa179c31f012e43c439a906f0e4e1ccc72782f2892b125405449e5a14207d469c49e3819e46424e6c935248226620dbc0cf036d22f658e8202911f4c946e7902e907738bc72247c78b564ac232fc65f1e3d134e2698e688f332a740fa8a508f2f0df421988bd1e06021a3b9c4f11a9e126c5204769a4ce27ec0c0472380ea476a2eacca509e61752380c0ef0906155236bc05104011b1e73a81808d0f001c0c046858d0a28ac0fc8a1c8d0b28ac53645fb8c9246c22cec2951d91166e33791b11a6514b632490568a3b158c2e4864921064452109c21315290aee0f984fa842f0864a0890a084271b5c8248213148a085c5b9808d0e45085e10b8b3d0386291418b82bb16e217cc5b985610a3a2c6c7aa8add26d2041c75e451d8532147469392c48427085c59e90490d1e084c5b78f430dad147611892890e650cbe3189246842f0aec5b885f3065e29f456e821716360a7c5b982bb16e215845bd87990f8e182c3ca87970f121dcc98791b30b360c4c4f190d8885f0a7c76e8a42865f0cbc10b8b1b04262dbc0fa8a450bce0c445b982bb16e22dec930851d0f1e1e1c5ba873b0f8e0d2c3428e710a5a2db2197c21716360aec5bd822f23020c6c1918add053e3b247c3421785762dec18f8f130d0e3b2c3e542138426273458d421385da0aec5bd8b710ab62dcc2fd81f90ae6351c854883b0eea1df49dc87610e021d1c3a7859d215e1ac410b821321ea1b1c75a822c8577279458d8769167a2a541978b6f209207e4347862f111e0aec2f687c916e62d8c854842f279d279654a832f16de27360fc82991d462dca3b4c32f16de1da458d8a95112307e494047698ed22b741978b6f057617b454a8e53139a1f0a3b4c76906360aec2f685ba8ed30a7c1978b6f111e0aec2f68ec916e608bc6468768911f291454a832f16de0aec2f68c0717850cbe19785c916ea4f1c15d888d8bda182a391d12f16350cbe54a832f0c9a158c31888910e4629142f3940725d6161c0f981ff111a2d8c6258b16911b0cbc215888f16ea345459e888d25022c6a446c64d0c622232447c32f0c9a18c48388b1b111b0a7c8fe4723865e0914391860d8c9a158c79d9437076644549e88f78865f0aec2f6888f111a2b744f28a45152a07d4850871d0e2e1c4c351900104a2190434386850c1a0cbc0cb8461087614ac066901e93cb2b7471585c916ea2ad43d6906f13ca07cc5ef8a9493cb2b7471585c916ea2ad43d6906f0bce0aec04f8a9516ce4e944f28097219244c422a4e2b8bce2b742b194070b0e4bac0f98a95216e2dd4324821f15411c8e5b1851316cd1b5e36b8b66857738ac59e8b73152a0aec2f890e30c162dd43ca8d150eee37745b742bb96e62a5415d85f121c6182c5ba87950c921ddc6ee8b6f0ac6435215dcadd1c562cf454a820d27be0a5c5b985f121c60aec3058b7506360cb43ca879716361ddc83786fd2212377485082290c522dbc52281f31fd10aee3208723057538ae5b990e316ea192431785f1152a0d1430587950f261e743bb90010e76377472990f116de2b7458d8e2b0b920a7c57491371f1144be0fa92a522e241d2859cab7052541265ba90d70f661a8c3058f138be22dca664c3eb1a7d331e7898cc907ea0fa46634feb83fe07f401a42fd81ca0bf2713c2e30c960baa69fce2700d929e653c850d14e90c3640f830c951b018403b84650d851d0621c83e30e8115f62be87d08e831adc3a0874906f604a41d285911a7d285650a8a8d03ea28fa007c68f001d3fa62e4940694af295c0fa8aa29f9301e403f84549f073fa47e486831fd5320e68f91f7190538de71b8de496072c0c2868af89a9b17946a64eff8d224922612cc2520813af6322940f25ad167e2ad859e84a7094c1014e678b524a3a72bc45d085a4122728c73d05f538d603a92f09bf71b443a284cd08d63bfc12f4c97807e01b4a0c80cf1d7925567c18dfb1cae1314728493392660c8c4aa465f841e132471a865f192d134e73384d2a14b099c146504f95d2398c8274ff99ff223827c0cf81268d3f9e00d8fe6a0e72a9c7164d918c9644ba633cd9118ce0f9c6c7437183360dc226bc4d71ded2ace3118ab29b0b3614992506b8be627f282bc5c90cd9413e23f8554a08f135444f8480a07708e40f84d238632348a804c5e7269d0db6975803503fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a21a4c067063a049428681e316a20e24554834904720a641c481f91d462eba18ec12500ce078c1c4850d07425024543412580ce078c1c481251b9e02bc5a88b03063a2c0c5a880af0632051c6348aa907ef365408381ad0e35049603381e3071204945a883f7166e0d2455443f796a202bc18c82f31551049603381e3024a0fdc8718b54824b02bc14f8693202a04921fbc06703c60e241fb940914fd0fde76990d6871302bc07a8b4d241a0e241fb8529166613845574529815e0c640a3885f1b2a0c6c0d6906889c302bc07a89930cae318c50e87b687ef02bc07a857724190e26286838887430e8429c85351b3d0e863ac85371c110e2605780f509c248321a4d251015e0c640a38c6910be3654083831b035a0d2439a906f03f20ac218ec23915520b3618e89fa84732cc42868b3683cb02bc352938283c7019c0f180af011a0c1c51e831f200617c41d841e394ba143453440898f8606b458f406780ce28f450b80af14360234183808903e63ce453185e527c23f741fb41cf8cd23dda044c0af011a4a0418340678c5e02bc18c808901ea48cc0e7814718d20b346ca864b053e410c1858b250fa21f040338ad4839f02bc04492330bd203d418c8389164a1f440f180350f8231ec028814101ba073a0f1c0af011203d49198389164a07cc11c862f03c207940ef81e3261a44dc874833f07f2358458783a10c963b0c16f43a19c2a4d4c57b4389812e17a418c8388847302bc0449233012e17a418c82b3059a08e41c4d051236a4d3a11cc0af24660acc166823903e60e2456885e901ea0e845a68b550c821de21d0c85112463b14557438994fe3f9458642cd81ea0c640a38d9520863e0459287c1103d0abe0fc8fe48473190428682af05662b342f482390ef22d3a11cc2b304710abe05780f506322d3459682f3154508e62868acd068e1ce4351860f0a564dc207cd12b1535022605782af16fa179c11c812701f232445bf821901120c6c39481dd163210643c040f98472049c1578b7d0e5e02bc7a192330c5e0b341d0880b01f2007c1c4838b070e2a2432c86490cb63f44285926d0446504a1d0c3a1015d0b3611c8127015e0b341d0ca530a32205a166c239055e2df439780af2466202c16680f9876e38c404880f907410b36312862b0c5e0e1c583874284730abc5be872f015e48cc317864b047223bc166862905460e8433185291535198e0578f430bce32442c38db50c02173c332866315be128c7db8fa307de3ef2294d2330e5e00d40578f431512202c1c2851915be128c29481f30b06433c38b90011bca34c45bf45298bce162433286631f650e8618c809103fe4022166c62f0c9608e439783190742051429482cd22b51cbe80292eb0b9e49ba294c1fd03fe456a1d0c64b063218bc1d081fd0f821dbc58b43a18c5e192c11c85e707423f6c8fe85cf25d62b5c9eb43a186320074166c091201108e618c8147053e0c2c689876f0472456c0ff889b05990abe39789390a322a6c29483a1055e2c321d0c1f9219e430438e83a10d461f62157c0af14a60c640a382af109514a605781f90a522244477885f06364d6c58c4939953607e4294935d163123be4778b2b164123be2868a808a5307e4294472f824e1cbc54d4817a6e229323ecc52b0c1d1cbe0fc90951fca1c743bd8579248a0e82394c32d06462c32352c0af012e0c640a08d9502fe1cbc5298b9a855f2a9c157459b8aba342c30987a687f32d4c190909726190fde532850d14b1024e04983b308ad0c1e519850d146902be3ec80af14020fdc50240af8b3627a42f2863107f202bc347931d13a6046c3528393135a0c1c4e38a05029a1ca482c90a08fb317c4502459b860e166c2bb80ae8b37277418389c713760c8c4f485e51fca4dbc0f993e113dd0c1e18380af07f3438c5024307860e280450285f107ef4d4c0fc89ba860f0fe44f485e502362774745859b1e761ebc4f7936f063640a44dd829f060e0fdc0a5836d13591ebe2f2864b0c5e324471785630766312c3168b171f9e34322cdc62f07f227a42f286810236277432585c90cc619944f7936f063640a414f859b106d0fe64dd83f9135a0c444e987d91d961ebc3ce91470c150fe63d789ef07ee1f6214dc1f505350fde0fa89e90856205c14dc7950f3a1c3c837873b04a24524158834706960a6c0c483f70a1a0fe240bcf7f14091f663d789dd062a0c3c35289d3053226b44f791490e3a1e1c3de8a048f5f1ebc4ee8315061e1a944e989ad0fb2280468a80af03ea41c23ecc9d3053226b47b98a048f5f28143ec86790cfe1ebc4d689bb0622274c14c89e91e96193433e8fed140238bc2b1852d27c217246749115057e07f47458b168fb31ebc4d689bb0622274c4f480af281228045028e2f194a352a3d7c2450fb2080c3d7850d137607d41228345022a23bc1468dca8f5f26ec3ec8a01127227d460387350f2a1eba3ecc24513d238bc3068a050b92329483380ae8d4b0c5c4dd458f950e143454542db8c9213e20f7c6490cd507b63ec896083cf1a649ec8f2082874d7c6eb40f58c62404c0a188c30632365407a81e721ca0b6a0f3c14311860c646ca80f500f6025c2c783210632050c6ca81e7017a18c40a3917503d9079e0a188c30632365407a807b017a18c4311862119d207bc3528817059a19641d783ad006a) (ReplayFast.packedGroup 6 0x8441848f2705e202e414e87711d710a766ba8ccf037e3cac22f81e3018e0a74375875f0616124c3a9843106433a4c18ec5011e510c2e0df85391e550c2617880b918463cc42028f3d237d0bc61788f2f037e3cac299830885e33cbc10882f11ae90c2675c80db1e350c1e8858e4085e3333c0df8f2b08c2078c063829d0ebe10ec249429d83c608e63568eb48463078c0df8f2b018e124c21882299aea084606b8f1a83d3016c66741e3837e3cac05c83e103c63cb41f783e91e4a465c79341e5828a3ca20f1c1e3017207949188f2483cb06fc79583f1199d078e0df8cd2824b049436041dd8b0641fa0dfc0df1e35054e1f08e671e6105361f983ed1e4a3cc41088f26828b054c093c5011d2504960c28187017b3a4c057cc431c81024e6008680811f157404b9269090e07a2033c29b0c150146057808f00a2091404680670856024c58680bd0be2182c14d8a7e8127049c09281dd0125049e0288127063e45cc491412780a208c42f8831f028a184c8c0412580ce37c2054c5c90f5d024e033858e811f014404781f51535023e54d805100ce2934057808f024e024c94088ee81270c4c14f814710be0c2c18d822f2169023e0288067149a02bc850885123521c74477831b0e260c4c0a388c90611019e047805100ce193c12280af011a0d2447787ad20de41d454d408f811e019c0578051048a023486b87ad20de04944db408f80ce435c3d986a3029a02a404780af1c5e024c2118051048a18c418b9033111a346c10086d70f8206fc5da409380a20914057907b0ac638bc2f286310c9a48cc0498855040223040ef8d0d1e6e11446518e631a35053605780a90ac61794318808f0c9a48cc0288245011a16341d98c4b01f32c5c11f81f0811f019c6e780f9011e053470a408f80ce02a40578051048a02343278e2f03ca078c0478a7909c60cc20f1c05100ce324c0f141e581f2019c05e92d315ed03e60338dcf0152014407c8e2f0be2248c57b84e91b9103e62f880f883c702bc0288245011a29fc196829d124608c40a2414d815e0144122808d063a0cb40338f7d0f8603e4393814c824b0144a049075063902a658790bd00cf02a455480a9153602bc18b811b0bca049405480511246078c2868067155d078e0338aa2824b02a40578051048a023453f40a9815e0c5c0288245015218c409281e30d1e45e404688ee83c7014412280af011a08e2092c0a9024a1e840eed12f00a104960578631062e01443479179225e2c62054c0a9024905162f882f10f4e1cb43088306824b02bc07c8051048a0234897831c81f31a9c5de40a980a207ec12280af0152023411c8a070f4102a60578051048a023405480f9024a01440fd912b2642023a092c05103f602f457b81250a1a2f0432490a10e3a2d7c3bd86ff0d460e5c1cf85730452182c3078b770ab208342f684870b9a22dc20b4125817a01440fd80af029e2e8c85089e50e3a2d7c3bd86ff0d4615cc116860f0abe123c25d40f980a207ec1708c070f2a03e438e877b25a215e40928bad174634d465a8b6a824b14341cf8bc11a6a2dda05ec0af00a2091404680bc81f302bc0288245011a433c3fd80bd965e143459a40a980a207ec980408f957a1434560406783ee4c82028c0af0152019c45980f9120e025c2f480bd062e48cc028861d0cea187c30c808f024a4c341908e771a4632b43e881b9264d049604b85e9062e0a241b28d9525ba05043f084232869023e04b85e9062e0cdc047888708461f847c7408f9cee0dba028d233015e02a403388b301f2241c04b85e9017a0c5c340808f0c4e18a43108b45206a090c9868e6123f21f840a28051169615b2047c0af00ce241c07c85e9012e02a418b868103ca48cc45983f9017a049404780c3084612542ea8e490c9a22e2047c0af00ce241c07c85e9012e02a418b868103ca07740f1808e83cb31e41b48d22811f48cc2f4831703ca36540478141110d079645981b906a247e41b885a11f1d078e2f483170d02025c2818d9502fe0d441b4910b07a10776919890701f2019c05781dd0c4618ac25b81e30642079444341e381f2241c057938300ce23440f081e5110e4c320eec5050f8a1492054d233024a07746e78b030c821e840f18239065a02a409a90cb0e5a0c1e3e5881883c702bc0a380a9a46602bc07c890700ce0c5c6ca8a61060e16cc3f780a883bb019c05780f9120e02f40928317241a385431a89930ca21eb43d587272002078c18e81471b2a02bc0a38067037e0c1c28c9065063616cc0ee431d96222cb2183c067015e06e40df80f90a120b3621180c483c717a418b832d093a14646e390cb045e04d49868d950a0e18748fc4125824a03e4033868f0c5e02bc18b917914c6350418383b1142e0a6479c8ea2824b03e41c9806681f3019c50d81e3024e02bc18b81250d1e4b845be80f91631078e0578317024a1a3c9708b7d16320d8c47790231535049692883490f5a41bc09282cd11dd049605788b31b9e049c5be809f03e642dc54d4067815e019c092925103c60d243d59001063a217c18d8b190c6a206218ec12511de019c0928349063a1eb21a4d2510ca6195c31c846f09ca143c5cb431da0de4944166ca9b219e07cc04f835683c70494033857724a1049603381e3015e0c64092850d063a2d441a48af915520b34598814707ee)) (q (ReplayFast.packedGroup 6 0x35d21adc0b311b10c760c280391bb6039c7208ccf019e385c37081388617149c1858eb903320c72190c7fd1e350c76238807f1e3603bc3fe8f330d063c8a185c0391bb602cc0c580cb02ba06c437588d90daa068472084cd1e9d0c1e01c8ddb0a4e039c0c8815702ee3cb42a48eb90ea61ba436f813882ef00e46ed80e708d6131428f40af899a02ba0b9c44f0769012e798804b206e3cac1c2833120663ca40bb91011e6641f4820847f0166308c78d830702e60ed404f85c9227505ce0b98e48860f49dc364829282ef10ac21883b7009e35d20b8c0391bb606a40cf81a51c823ae474981511749012e0258f250a4e3cac66781651e5205b6114903282cb50648928e56809700e46ed804b1c8203947928f2b1e5a0fbc25f8527199e50641b886ab0d5e1ac420b86f90eda1cc408784ef1cae3ca49ee85cb28122602025c04b03363c9479585271846333ca0c83710d62105c3988e571e524f742d685a3002d012e7928f2b1e5a0fbc01c8ddb097e01242a8804b0aae19e40bd8501192a3ca2025ceb91e4a3cb401c8ddb097e00e46ed8c4311d605447494045807e1c1a01cc11500a2149c0a780391aea05c40b58eb91d2606140228f2500963cac06981b102471bac3569419199d012e0228f25007235d40b88eb902d63a4c0c2817700a2053c29380b31846333c01f80cf03621bac356806d07c20fcc9828f2d08e6129c2268382808b00e46ba81711d7205ac749818502ee012c0a78051008a4fcc6678f270a4e308c06781b10dd61ab40918ee127fe0fb478d8f2d04ea0e0a091c5a71e35011601c8d7502e23ae40b58e93030a053c02885271e56034c0d886eb0dde1ab43988045199e334c9ff80ed1dc227e478d4045999e00e46ba81711d7205ac749818500a2149c0a78f2b01a606c437787310dd61ab40bb80b3008a4ffc77090c31ce203b44fc8f6307fe47b2076c42b088a0c2c2494045870a00e46ba817102d605dc1f08e311b2a0e2201cc051029e149c04080451e4a333c0768eb900723cac0a283e10246334c33b838507ae38c20a2c0c91d6a0c843578f2f0dda134201cc0391d2605b40768eb9199e01147928051184605147968407070611241da857f0b0a2d820a2c07b0192053c29393f31e4e0fb475a86af0dda06c491481891e5e3c8c09bc7e31e3500e60768eb9199e00e406480451e4a01440a785270ea61bac37486ad0d6a3ad404383e108564d5a091c5570aaa229466940ed808a3c940a7805102ca06ec0e18e93060e063407685430a923cbc796911b0da61b7c9fe40ed999e032402d80711e563cc407680ad08be11747938f2907fe40ca076cf2b199e032435986a924fe3ad479483e12066334a056c18d0da21b7435f917d026e0ca415982ed06763c8a022c0450192333a022c051015a3cb40768e41008a0e5c0a785270166333c62f8f2b0a923ae45d286eb0dd21ab435a8eb5010e4c14798842b01e711cc86940ed815a3cb4028814f0a4e03cc8888f2f199e317c79585491d72062c0d886eb0d5a051475a40ad81da39040568ccf1d26014429383f31d6a1abc376875322163ae2056c14f02ca3ae40568f2707ca048c2198f29199e25cc102c5011e5d048e02283d1199d02b60b28eb900f601140a780510a4e02cc09180870d661ae439e86ed036202b40c581891e5e3c8c23f850106b61fa4794930328d9048e21983f71e5103b6022814f00a2149c09184c71e5e03b40b28eb9174a1ba435a808708660c72076ce9301da0634022814f087a021c35986dd0271048e022814f02461ae404384331e520fdc749818d04090fde0a7850102ca3cbc75c8973199d048e0a780510a4e40f43768123174a3a4c0b28eb887a33ad406491e28643034c75a86ab0d5e1ad4376927f0ea60c821d8c0d30ebe1ab475a93ff1aea3b848588f1a87430a5c39092d6871302cc1478f1a86e3506435887311cae40cc794436fa83210b41be93650d550da623a84a886af5094276435187da13248a88eb486934fcc7934337881a3cc2184d1f91e35096e66780d118460c241a891f91e46328478c8f631956160c12d4309809e02cc861844f247632aa178c47d059717d47994229880a3cc2108d0391e6107962058f3083c711f48ae41bfa21a39020a2c0f317363c9401c83e1260a0fc48198f2b23563ca40e8814f0f2d02ce05982f081ef03f488640b383c606fc79580b304223c946678c970d561ad407b8c73045103de0a28d7501663ae41848e9302a2376c0f280f70596459a184c2111e4a078c0df80b3199e325c354873d1e5614041ab414584223c940f181bf0166333c64b86a90e7a3ae4795814506ad0b2e0a782111e4a06fc7958ccf18be08a2108c211199d08c60c481871e460b2c720421181663ae40df8f2b01720c24720818704223cb429d83691e4e0e1482083ff06921abc35886ed0e62322c1188f29028a0cda118c1bf1e561174118436989922f9214ec8531d2508460598eb9114a3c9c108829c8613079407e9110816702cc05c830886af0bec7944349999e078c75a83379aea035c7b141e583ca08a2198c3ff1e610c2e22e8f2883cb0bc405980b903ca3ae4184c8051e350796667803906123cb417881e3037e3cac29d87070d561abc35886b50dda1cc43a98e9303ca10c418e41e583c606fc79580c7010e124c22e81e48613) (ReplayFast.packedGroup 6 0x110c79580ab1d7201fc797853308c2034c215810f09260ec4667407f80fe3c9c0558eb90072376c819850107c204e474940af81563ae40698f2f024614cc0d8407f81563ae407384431e5600e46ed81571d2601cc0c2815102da05dc057812b00fe02cc06281ab1e4609fc78d82551a6e08f20bbc0391bb602ac75c81571d2605440c28073015e04ac07384431e56026c03f80b3273a05ec189816d018a06ac791823f04fd05b622f806101a614e48c841578a0202be07384431e56026c79283e308be02ac75c80d3085600e46ed8f2f0246062c29981b1092605443af8e930e9202bc36c412b8846039e0558eb901363c940738f2b01a604ac22d847908fa3c9c7998ccf0be6488a09cc853199d04ae66780e71e5602ac75c853901ce3cac04d8f2528321abc376812b01563ae4069807f016605c4062412b81563ae40738f2b01a600e46ed8f2f031614cc1e281238136048c792410f81363c941f083e320663c9a073c0ab1d720dc402e40ab80ba02cc0738d75015611c422183d68157017479580ab02da3c9a055c09b1e4a333ca0c86a90e8a1ab4068805b00ba04a40878e410156066c749807302560644797847b0ee104ae22f807f01661b0c17880c4821f043404d8f25199e506435486d10166097c2d98f2e821b00e46ed80e301ca06fa073c09b01ce0f84819930481cf00e404d8ddb01ce3a4c0ab8ccf1e4a01241e8842b07f1039e43e80ab1c82140479780391bb6039404d8f2501663cac0738f2708f22ed2073c3e308be029612f84cd0db61d3c8e7409b80ba00e46ed809b1aea105c79380a51e560024066815d02ae3ae47498ccf19a634fc35480ab1c8237ec10240ab81f64432052c05d08e2101c202409b80ba0794932405d81363cbc0528e93015635d479684190166333c02e8f2b1e3611c4221810d13f23c9c1f680e7029e507c0bb40e7898a00e46ed8e3d0c763c9425f83571cd9026e01c8ddb014a3a4c07380ab1aea3cb40598c230136110c22284471e563c940878097199e0344366815120323ae2087c039015635d404d84451e4a02cc6ed80a51d26039c21584431e56043c04c814f039a3ae42238c2302ea1514028410f8072376c79684bf00920fbc0268ccf1dc25064355873f0df20e9c0fc810e8137026c00f925881374f5479284fd0072376c0528e9301ce02ac6ba8f2d0166308c04d814f231a1b2c36e81cd1d72344c3b78139031a063c7208f23238604aa0e6c0391bb63cb40528e9301ce06144b281cd1e55049e2a184a8814b081420c80a51e56017666780d100b902960558d75016611c422180a5029e0fda052c0b3015635d4221847107ee02ac6ba85011e5e110c2388f2d02ce3ae421485310072376c1bc8387071a3c9479384bf07ca131405240ab83c63cbc09380ab1d72078c79780391bb605740048f2d039b0c740d4835a81573cb403f8ccf01563c9c1f68eb5064210640e68204815710640e68f2f199e02ac21e4209a04a3cba0f1c419039b333c064805c832f100c798405d9e5a3ca401c8ddb199e00ec02e8f2b07ea01b4357876d032e14bc79480391bb611e479384c5097a13aa0cbcf2d00ba3cac66783f50072376c01d806d0d521b449de8e4100fe02cc06280391bb6066c0d0829d1d7101767968ccf016611c402e84a90072376c01d80b3184610ac221843f088235d479283f307a2053c0ae81571d723a4c18481cc80bb3cb401c8ddb199e017424d843f1e4a05161f984bf12c1017666780b3028a017415a8f6316c20fec4fc8f271aea0c2c1838e92828b3cb401c8ddb00763c941f9806d0d521d147368f27021b0e348308f30817b454403640099e3602f4104824500120f846698385227a4102004c209048a333c05e83b700aa00e46ed810d01ce3a4c03d80e51c8200240718f2b019a010405983d11d6a10c43568f2910c214040f08f2f1e3211840a28eb903c647d47998f23032e1c8a1dbccab092a082666780391bb604340728e4101ce3a4c07180bd01021eec1f08cd3070a0f6c820926d221a193489e9137207e0c640c0410d817a3cac01c8ddb00820434796843b070e11bc66783d10f7610ac122849d092a015410483b70b06105224ec0391bb60104795810d1e5a10ec2378ccf07a210ac7404495848a02cc1478caa88df0fa40558f26887704347968f2b0072376c0208f290862333c1fa83d0821b02f479580391bb60104667810d1e5210c41e883e119a60e14798804b206e0f6c82084f31956172489e913707260ed2086cccf017a3cac06680390102105c7938cd319921aa436886dd021a3ae421d8f2f04be39048868c4301fe141a21dc039019a020420b8f27199201fc21d410d9e5600e46ed81451e5e14047258e92817b3cac01c8ddb00823c9463986b70d9e02f4260810c817b00e46ed80e501ce02f221ec07f1d6a10ee280832186423a4a20bc3fd20650e262a483891d71101621f837119363ae20a2c0391bb605742998144864300e46ed815701ce1aa436e832102710fe601c8ddb1d26055c66780c901663c9462f89291e563cb423883d78a9212a2190c191031e3cbc791847b06410dc666784710072376c05980cf06e21abc37683d7029e05746ba83f78136007c21443d788e202cc25483898a4e14f40d8818b1e5d0dc606780391bb600ec23880b300da0f8425340f181e2))) (q (q (ReplayFast.packedGroup 6 0x1bac0d8814f02a202647498f1b04aa099407d8a8926961412057c04500963cac29980d3031602cc78d80eb1e6602bc36a86eb223102be01c8ddb01ca015c79280a3015e012a075c045001235d402b8f25009e02cc611828705023c8c78c92a104aa113c1a78290815f097c73e8f268147012c0228f2b0a66017479480a3015e3c92051c0a306623c9a051c3e1008a00246ba804b1e5614cc069818b00ba3ca4059837f00ae3c940f28f2d098a0f243a587490dda1d7c07691a280af0174794804b008a3cac29980ae808b012c0c5805d1e5200e46ed80571e4a0124051804501d60f842008ccf1e4e033c03686ad151903c622682d324cd03ae08780a30072376c02b8f2500920174794804b08ce062c28c8077199e016c36186ad00da141498284b523550116796805d1e5201dc02b8f250096119c0c580a3008902f6239914a8147333c05e804b0146065c79384c5066e3cb2051c0571846028c9828f3108e60f742d485ad1e662ba414382811e460bfc78c40a380ae041405180391bb63c94024806d0d5e1bb427a8389029e07b205ec0a30072376c02b8f250092017479480eb1c82333c07881211e4e4c1405e4121816611cc8d583dd005a47bc7988f230b520a1c7994105999e3c9401c8ddb028a3cb2078c0391bb6015c792804900ba3ca4025846707c201b435486af0e8a1db48e78f2708023cb4298927a81d700e46ed9377199e40f435786d50dd6028c01c8ddb00ae3c94024804b031602cc036930507c211cc255852701e206d202bc04b031600e46ed805701d6390409093770daa1bac09180a30209048e02580eb1c82048401c8ddb01ca01747948467031601dc087909e824313341a440eba7e63c9c0908e93035a048c02e8f2901d6333c067805b07c2015c0258467031601dc4f186c10a4e1d5478b842b0945048e07d81a100f600e405980c508ee3ccc14382811e363c8c78c91f3253e0c5c3434121999e033c01c8ddb00ae012c0c58e4b0dba1b9c082c1af01e30d148f98f1a81d703ac749807b01e20684667805d1e52012c23380391bb602cc02d803b019e01b435487450e7a0414062847708e63ccc793837f27e217f421040f1809600e46ed8e41199e00ec067806d0d5237ec1a440eb807204e46ed40e780761e0a02bc0391bb6053c0ae8e3d1ae9012e02e8f291e5e015c232845d1e4e3cac02593b71e49012e797804b00ba3ca402b84651e4e11a479981531e5a00e46ed8ccf00761c1c355873f08b602cc25f837d074610cc6ba885300f23a4c0d280c480af015c799804b1e5a039c0a68cce81cf015c79980eb1e4606240258f2d1e5e017479480770072376c0598ccf0076033c38380f10d561abc13f86b50dda3c6c00080e702e206946ba853b1d260954795815112523d0479240e7831200e46ed815d001231ac0d782451e360d14145405781d63c8c0c4805d1e5201dc01c8ddb050e039c6ba80410196015c66780f180b6048a02bc0f11e4a012c7968f2f07c2333c1f6805681cf03c4792804b1e5e02cc611812507c2039c79584751e8238f42258120824b03ac79182870312017479480770072376c667805b0076033c091d0850e0d048618c82d320361292076c14f01da48ba078c0eb1e460a1c0c4804b1e5a01747948077008b333c02d83f3019e421402240eb80963cb4797805d1e5200e46ed80b3035603ac23a88011e3203c47928049097e0df466783f3008a1aa4355873d0e7e0e8c2198d7500f21fa46268f3281e3333c075804b1e5a03c41f6834881e3033c01c8ddb00763cbc07587070d561ad40788d7502ba021412292051e3503c603c813681d7012c7968f2f00ba3ca401c8ddb01663cac00480d30a7635d403c87e91e66333c01d816507ea1c1c79286a90d62013c38187311e3603b404e92a113f2091478c8ee101d3075c11a40e79e5a0f841f783e91e4a015e8dc8f2680973cbc02580e719a63cbc05580b300ad039e79780ab0072376c05980e7199e00ec067806d0d561ad407484750a7a1294215844b01e103a601c8ddb1e5e333c01d80cf00da1aa436e86d100ba3ca40258f2708ca018403b80091aea03a472080e5030e048435f8123034a06ac7498f23065245da074cf2f01ce00246ba804f00f202ac109804b1e4e0174794846506fe00e46ed8ccf0076033c03686a90e8a0f2c321806109aa01dc0598c230352048c0c2823103123a4c79180fb24da1fa41688f330716164c01a81d30d2a03a4075879f0965048e03c805d1e5211941bf87450796018403b80b30d7e031424182ca801300e46ed815d0011043e0678cce81cf02cc08784750156039c255410f80ba3ca40258f2708ca0dfc0558f2501ce043c09183cb00c201dc79580d3024a16442fa91c51e65048e055805d1e52012c793837f08ca1d1c3a4875f021e149c29e8f2b01a610b4249410f8eaa017479480b3021e3cac23a84a50856106a087c75505f502ae0f280aa81cf3c9402e8f290a4e14f479580af82ca333a055c3371e4a01747948f2b0137333c03fd4191ca21aa2025c229016601fc025847f20820e3c02e85c080ff11fc29e912280bb00e46ed805d01563ae403f8d7502ba00243e7807f1aea02ac75c80391bb60574004809b1e4a012402e83710856333c98283d080ff02ac75c807f1e5e062c07384431e5601fc057814f01ce) (ReplayFast.packedGroup 6 0x239a076c1e30bce063201ac94d006a25a42b085ef0c161e543bb906f0f12177c11780a91bba16ec4b3831b01da07cc86782ab0b3a24fa076c5e71a7a079a01ac94d006a17b40f5894d02020b8c05481e3033e07cc2f3856301da4bac3f69281127e2b5c805410183c6192433686710d1a13d201ac1e30c9218bc3f685f103da16fc6e981e912ce179c975819f192203b40f980a9070a00d453e9281020224ac49f829f26920c442a0909b1ec907a62f881e883db17c42b181eb92ce07a69a981e583f202a20f1d0e312d906fe2e781be83af123c31f8fd4839b06643fc41bf97061dca066c0cd24fd06c602f8e34832b18840ca41af8ad638fa0cfc5631fd1066e18c8278832f18c48ad41958c36220a0c8d2f31511063e02a8f3682ef1724965405d8b92147479d805d20f505c60b88967138203d451181f50bca05dc564928115720c4c2bb8ae3031b39c4028417781ea288c0fa85e50c6205dc571907100a2265455c41778d1e05da0c2c1151c0505de07a90ef14462ae48978ae082e32b642898ada82db0894003416587564be20aec15d03f609440b2816305610596837873502c20d2a0aec1fb02af1c4438990590e723f841584153a126290a0a6ce2107e238420a5d13723c1052686390ce828b07e475d8578827337f43348e1e826f338c3348cec825707e41168b990df5049e5f18c5507ce313a092cedf1db60f9c65e4123885618ea086cf6f1e22121c25640a99232245c05489b7124902a602889190c5e1a3409189150152247c1cf88df0f9a244c809810d11f102a648c805102462454868891b015224842f983c7024a3d2409386690c023fca093c91512363d2449083c70be618047d741259236048c48a80a912420f1c2f985e51a8a18047fa41239706353c49081218a3234b2054c919123a246448b85c917061f7c2f28f3b27c202a428e410f8b9207ba086c9230be2211a082c4f100a103ee5c1805081ef07b44fe83c7282d03c6422880e81db48b42c440eb9ae635ec1138c7081a743ac5d240bd89720c7c26d40b384c64b82057c63d230102b62b2858c815725ec9f588f6814b0cd49b040a386723fda024ced10091023e2f885e9011d02860be88b101370364078409583560d0a046c6310bca265476383330296052404688cd075a1092046c5e5003e0ecc04a8ce906da45842b185d680ff179431880f5011a3b942bb829f171e217a02ec5e719224f8469d80552241015e18f85f10c7e4602025c3ff20f901160228ed104060a341758ee9009324240fa891e808b080c14682eb1dd100e60c7945c802b01e403e92b7001a2102004c28f16ad001e003801500120cc4792400980123cb400383e10072376c667803b002a017479484bf06de065c79540098156001e0048eb900923cac003804b0411001e0248f2b008a001c7928ccf00123ae405983f3225a3cb2025c0491e5600540229041003e333c0048eb90166308c0258eb51aea3c6c07891fa8097017479484670096001c792837d0d521cf420d404b80923cac00a80b30179012602e8f29000e026c7924045800e3c94667801500ba3ca4239807f1e55001e00a83852082440483e80091d72308c086800701ee45b45598210800f005423f8f2f27e63cac22d8e41008a001c78d4045832a333c0688f3300b6017479480770072376c78c93030e460a0435686c1214e1d54245841e800f005423f8f2f1c82065466780d11e66030c02d80091d72017479480770072376c00386a90d5a1b4436e911d05fa3c8c1598359219a0cec1618e92800f005423f8f2f1c82065466780d10072376c01d805b00123ae485391df1e460a1c245913d000e09141c08d74802b002475c80150336308c0988ab300ba310c28540159c823c9c02e8f290072376c667803b0092005402b93b8802b012401c8ddb199e00ec0228e4101ca01747948f2706fe119403080091d7201dc1f08cd307da3cb479881eb1e66012c797819504be005436986db03a61d543a7841d079e4c0c2fe909f01923c6c6ba82550479012e00490251d7101260248ccf008a390479380091d7213342648f2f1e5a012c1f0902519a5012e01c8ddb007601747948f2700963cac068806d0d521cf478b404b9e4e0174794804b08963c5c6ba82390ead012601c8ddb199e3904072805d1e523c9c23280091d723c9498280a500923cbc264819f1e5a14fc05085b71e55028602e807f1e51012e0048eb90a7e02cc1b440458072376c72080e500ba3ca4793846500123ae4059842b008a3cac0258f25260a02947978475024d012602491cf00af1d2c3a7903d0d6202847a7404b9c820114795842b1e4e012c6ba8ccf00ba3ca402b83511e59015e00480571d71012e72080451e56002475c8c2300963c6a02bc4072401012e027827523f50116215805d1e52002475c8431085a35d4792804f1a1216540a78e93008a03446674045831a00e46ed80e52226121c01c8ddb01ca01747948f2708ca01840048eb900ee097c797819f199e334c01d806d04b602b4354400983d2012c0228f2b0a66034c02e8f2908ce062c03b80391bb600240af91908013015c79280a3015e390400480ed1cfa3ccc0758f1a81db011466986ad008a3cac06980391bb6429c6674009808a00246ba80571e4a013c03c804b1e5614cc069818b0a32017401c8ddb0166)) (q (ReplayFast.packedGroup 6 0x41ec790419f8d1e04ec08085cf06ca0d54836808f03da2e0c20a854309a6255430085cf0d063e22080d06d17060894836813b011e1a3c0f683650202067c32f41018276075c05481c306ca2e0c047906d078208940df8b250d1224444fe93250c8e08640fc810110dd06fe5c1868f037d075e0e1813b06ca41b4347808f03da2e0c0e88acf0f62088c32f8f2104b6418492e41bf84b60f7c24c925c833f1fdc0de800b164a314c3ee840e8017002c05440a19c3607dc992400b872641b4347808f00a207b40eb81bf0142067c5c18d4f1196126c0e2825f045a4f748e0801f0752002a116c11504ca36aa0cfc051045a02840df81d720da1a3c04781ed022a097c6d58911264a0a5c0cf427f96be078a12fc1f902de145452b422d814201443479033045a49742ab847f236e07148cb8b9e845b02840df80510c5e37148d5864924060a540248a99033f0aac38e877b006a067c75186c513090286028862f01423dbc1168b911cea3b942268b64845b1a3c836805103ae06fc0508f111ede18bc24385191dca012401a89cd04be1f340cf8a2d0427336c0f141bfa0da1a3c02881bf03db45b410941bf827601440eb85e50d1e06fc047810f0bc241b43178c79044a197a0ebc62f040648542f28ee50276447c836827f0b06179464081bf0d1e043c2f087910c5e3bfc6d9836127d2155c0f6803503ae08b213fc13b037e1794347810f0bc218bc11a8ee518f23dec07b8df284f33a1c4fe4265a64a2444131d12b21b9097e6658cc71e1a11241f38f0684b711fc8e085cd0f7108d608a90e520264852118cf07027641b43b18e3b029e0d14665803f27f237847594213a7ce154a047c08f0d1e192433585cd20da084c054823103f224c414b82ab0e3a1dec2bc839f12f908c6047868f0c9219ac2e4898a845302a40fc897483db03640268e790131075e01a8ff91ad243e41dc410d865a2382047c0a920da24c404792d70e3a1e144c68645131d023e04794168143070c465408f83ae1a3c050808f03da2aaa047c0a103ae08a411885cf0b9a2ee40fc810d170e023c5dd410da0da2bf4320810c846308a40eb868f0c5e19ac319864920262e1c1188bb903f204365dd85f1279e04342468bb28463042c028422983ae1a3c83682290cd6192457e8a5f21421c74351860f090e3dbc02842298142075c83685cf0b9a2ee457e8a5f052e3dcc5dd40a180a20c5c73880a120da17a42f280a9126224144c5908f131d028618b868f20da01440e18f111ede299c007ce7121fa028404a800e84230ba483e8d1e8413070c02842059cea45bc9978b9b1e7e16220ebc5f30c7a0434028413b827602a20b8c7d121c904ee11482050be604ec347902720da05c42e7823503ae34ac28c851b05ba2bfa0b8c13b072e081402881711c6e08441674171a0da1a3c3378209040a04ec43a907d00a205c444f85f3022a24b437a938f145207d411c41d7840a082465b413b84520814104868f0cde188443a902720da08c42b785cf02e2096c09d83c703ae19fc18b858d23d641ec1ed8df884b71a3c81382310b9e08142f98229041219bc43a906d15de15bc0b8825b15ce122c1cd8fa31f364ce4741425b8c4217942c681f3047108c610285f3041208c411ccc75056108c683682290462284211acafb03f24c02118d06d0726014444f89c283af41b4028889f1dfe270a09dd06d0d1e08a410281d702764b8c57f889f174104ee1f0813a845b335466883f307da3cd2114d06d10ea05b4102c051113e0814104868f204e21d483682290b9e08b457a92d722861c72116c22d0a2a27fa116c51513ce180450684d91fb108a644f82050d1e19bc319887520da08b4114886b0a2a1bd44e589ff141a26c44c4422d90ea2e9c102887520da2bd414b889f0d1e19bc43586f5175a3dcc52c422990ea14545044205840a21d4552420590ea08144df4209841221d410289fc84231464243925c8413082443a906d02db08640b6413b90ea1a3c09d9026841341b41028209284e41b44974209a0da29d428a906d136a081644f805083df05ec3a886790aad07360e6816719b907b63248ab083c70144076c1e901da078c43c89271706251c31780a9052e085c9c088fb287e25120f1c1e901da2e0c4a381e3128a07ae2ad80a90be6132c41a41e383d213c434685cf0cd6389c81340ed83d21a3431780a903c610ac4a481eb0bca03b4808893d03da3d0c47d41ed8be2019a0f5c0a903c625244a28d5d025607a64a581e7a1c625220f1c9410a26250a095c19f0c5e1a343e48035202604ac07690c119520fc461f419f9da200d40cf8579073e240a0cfced1006a1df43bb871f0f2a433c47d819f0be224320cfc68d0c5e4bd448087cd11ba145448141018eea1d842cf40ed92861454471403592d603b449585f1006a23fc305879520de428405440ed8be200d447f81e30c161e543bb870f20de1e24a06896701da25a468a894d015207d48a4829b04a2185421a40ed806a23fc305879d0e761e543c4870f03c61ef4930893f045e0d8c14f894d068e0c6c18280a906262e34473403583c600d4347831525c203b202ec05d033d03b605481e312ce37740fc877d0e3e433c49f8363212a24aa01ac03503d2259a01ac035129a078c2e489690bde182c3ca879d20de1cec054834b01da0c4418c893f1cd6) (q (ReplayFast.packedGroup 6 0xbd40f140918002206c032c515115d018e0008063100e206c28b88a080c7018c18885e90319018e0db800180c61c343bf800103ad018e000806324c620fa031c00100e601c4031814711b601946af91310be2358a032c06300a201bc048808b00ca148429180c4814f025c037814720aa36b46af81bb0599018e000887303921cac3c38063114603d4469923511b5018e0008513116900060008050800721944d18848800318bc0a781df014e01cc03b80750a4e1a340008319202639c4031826102223a640b581671bd23b04087800307c2039c66f41118c5e1a348098e81063239c4130807300ea344c088850127aa148c0968e291d2e01d40398e9502822e0c27886011d3a3a7c2648abf0a2622620a0c07300ea4fd474d83e30fd50446346862f202607b40b38141022107b634685530aaa13c49fa40638c5e1a34809810b00e201d40318bb11afe3a046be81470a0236046218d49099a21fc45d886d117e0c7c2f8859a80c701c403b8063063239c412b8d8880c70c64738825700e601c40318d5682833a3425a8506821f1a340874063828e018a088c10f0a9d018e0a085030a020cfc621862f0d1a404c8988cad00c63abc087c4f1049d018e740807108520e5473f83bf00c6043c0f681111aa107b603884cd1b461a0c6cc410f9132144c45340639af236a42cb8da08003077c00040038d1a059c9f18a67040d0006346810f09e20004102800327c6153c0e081ed00c645946af8e7524b107b627893e303821a342a7867f170607b411692bd003e18da116c071039a0014280807700e2369c6d28d9d097a10dc44a41ed8cfe13c403b8071246e4acc28080051b4e12f43fa4003840a043c0008003102a06b412485130a8619fc03981ed10f650ac4344003894213c43468527029e154c989822d02d60f842808003014e01dc0388d6d0f0631b2116c4f10cfe06047a08a370b1617aa102ce710626097c0544001902a10ac34680010cfe08b2000c68d021e13c497681c109361d6c6a78b83077e18bc039807100ea39c40ba81691aaa00042f98d62821f205411882650d1a18bc03b807100ea096c087827504f21f344678839049a0814386427980e201d444e8895105e22241cf929284eb01cc038842b0a260ed441888ab111607ec1ce81471d22304c6ad410f8d1a01cc924810f077e09d428988a7111622bc0a38f49078e17bc3008ea884eb01c403a882f1142093492b926084b70994346825a846308c4132c31304be2124411884300e601c403a824d0e1a42ec17a425f80e201d43ed87e513461cac389824c84631a3440a823104b7096c289822d845a1f6a12dc07300ea20c443481f51ad508c6346862f00e201d457281ad0a7e07b4289824924921f34440823110710926038807510ee20bc118c24d0f6a0d2a0f6ce71102a1a3441881ed028e2f344de85eb1d0244c460e8d5283bf014434881df001613c411882490fb6093e317810b2026093c44588af1156225491a839d0ed5093e03b80750a26222444e85e31141092602881df0fea08c412783930a260922127c5151011092628a8812846308c43fa41eda49222bc0f688aa8463205428a86910faa0c5c289822d8fe2492440181ed0ffd077e45a81df0a2a20820efc8db10ba077c18d807700ea08b446992350f1e1cb44d188730666218c3208d16845b08b45278050845b20fc46d885d00e201d40fa822d0e1a093a116c07700ea08163bf925483db01c403a923524ae225a0efc85d00a201d40ef944111a607e452a88da83bf077c439807100ea20fc0fa8249052a4ea20efc9a30e561e1c0ebc07500ee495446d41c9934621720dfc4f5001506de41085151169069640685151099067e054873303c5050e887827a8277221c5ab4101a1fe0dda047cbf50d0101663a09210801f077c0e4400b80a20164047868f0386299c83683171ede3c44005800e811f002c47440599706002c047868f20da18bc080855714ce154c24384a10a32075c02c813b03e6080c3e892bf062a39e492c826706e60c6c42d88bd2862361425780a903c60a640db89cc827701640a1868f0202154c2ab808f14ce41b40f68b8307c2149c0cf836b040a08b432f87f7037e04ec44381a527f604520dbc6171d46267209dc13b06be002c1a28115029e05f40a387690a0200dc11880490152078c0db8148846301240a78d6504623ab46578fd71d6108b68368224840b2e0c8368225027601640a1868f011e41b40f6800b0c5e197c63c826b0bd5067e02c81d7028604045c1916f0d1e154c28c8557090e41b40f6800b077a4cbc027819e80b31a3c08094410b9e075c2ab84a120da04ec5c1800b0c5e45bc9598205242a43942c28b6519020d3463c81e31ece0164086420580161a3c0808557094251042e781d7170645bc959866b0c4208b41028114845b002c5b288e883af050c0eb85cf0756104a0ebc01f0d1e04042ab813b011e41b40f68143170600cc1118b250cbe18bc63c82751cea06fe34785530a32155c243906d03da067e5b2808f20da067c13c8daa833f02a40fc89cc82871a3c08085570942299c836813b1706002c31781bf044a03cc018801f022e067c5928f2118f2181413a869916ca41ac0a1419f8d1e04042ab93f3037e510483d858a82032e0c09d868f20da0d941b081010b9e4b840cf81bf044a) (ReplayFast.packedGroup 6 0x7cc86780150c62230453981030c9e0bac76381e881c700541a28764819b07fc674809e81630d2c1a3825103123172000c0012321021e0008db6810700049bd407b80024272039c0010161018600086c08083000436140398906047a00ac5cb0ac618c40208073035e00e40a091870c0e501c1d58015101612dc46040398b9601cc030803908ee158c0c640398ac6172c03985c31f5a06bc030841500721042039c06107aa180a030c0410b96158c326854700c20fec9f292051ec501862e58fb50ac616fc7178e8100e60ff403040738b963ec4717856327ca161c7d0826d0cee10b42ba852d172901862e5902b00dd00e62e58cfd080e16147da80391f6211f441d403981a2117c2e5806107c216449f8837f0e8e1d2c3a487550d6a40f4039829f05423d34164807b1ea63e5401c8ea480e7172c90e8073101601e46cb841b0f36020c06640738566038c07f81031cca42647524041808217b485e40418ac6172c71783e10ade19347e085bf0a8e0f541e9804119fa3ed423187bf1f760ff49f28fa104da10a401f857510b23ec2020c4010f7e3eea014c64d0ac60a7c3188f0a8043193476b829f285216c42ec828d034a01cc2ec864d1dae01042d2809f0bca021c0148021022601e403d8dbb0fad021e2ec8041013e23d41d985a5053e1934a14821d162d01ce9648086808317640cd864d1dae0a340ab864d1dae16c47ad820d00e60c6c0208a91068e2a4c39b83eb0dfa08aa039c5d9053e16ac3268c2b0ac60b647b285b1043a0a7c2ec8c2b0482417c03d867f0626021c0398ee92782065c28b83b30f31055e1468157053e0a34022863102b6160c37190ad217d056e1468caa82af3d8c2d58f650be229c2043d21503b642fa020c28d008207d410e85b11dd24fdc85f4041851a021c02085910bae3d8a020c007053e267c326804105ad021e0038045051a0a7c15982ed03ea3ba47b185830bae164432682d7010e09f42cc81d90de642bc11b85f11eca43240ab40879dd23d1c883910504760c0c6c187c11d42056c4f04041863607d41a3873520de1ce4351870f0566092c12882b10b32058c02086f30d6a50143078491010d06960d2819b952e29243268ed7051a07d4774819b0b922d045bc85bb1eca0c6c3e38836834b26dc3268ed721ae438c3d987b70dfe1cec0d2831b068e2cfa0d2c64d106e08348448a4683370a347b1418d8c9a180c2de416ba57e066a0abc5a919ed0506296867727c104fe3348cf6826f073c7bd41118bce0cba087c22f1ffd0416082800a815704dc67540a7862639c2052cc17048e30a2048cf47048e3ba2044cd4d013d01de18b8335027e02940bd817d20b64a8c8a640738be2283a037c05100cb019403b806f12ba268405480730112243c048899b054e084a048c06f12ba01cc18b8efe81130c5c34885e9201a35bc213407780de25740448091020e01dc817809716c901de0f980a900ee1df438f8075012240bc048810700de25740e19368812307cc05480911e3a01da048c06f12ba02244c380910a2a23da048c31503860d7203bc077133626840f9897b0a9a261a044c20300ef07cc037895d00ee041c053871d20b21c4c05581e9061e024477f890f13e6195404440ab8c6201bc4ae869122a62684952890e814f07cc05480750152043c03b863103e601bc4ae830f1dfe029c2c08bdf12760ccc46a91271ae2441c0558d8c814f01bc053895c821f01dc318806f12ba179c053cee5205d01de0f980a91b6201bc4ae8077062a179c318806f202e2572048c06f1a52257203bc63103e601bc4ae890f00ee07a41878eff13e63b940e18089010202360a3933e81131c441284077921e1c444d081f3254901d686781e280df01cc037807503d10196032897a80eb26847d28991118a18fc49d8e33230101ce47b8515130d01c60448bb680df0c7c054829911ae243c032897b13f623dc1a3873520de4d444c340658a26261a001c67f089e2e2c99f40018002201c4508513115d000603780010006023491a40038002000c1a2864f00e601c403a90d70f5a1c3c393824d05ea20f443885e900ca231c34985111036051c04b8be726650196000800300e601d486b87ad0e4e0bd443880710e1e093441e831100ca029c40d406f8002201c46790d70f5a01dc03783bf255e0002037c001100e233c04f8003068a15dc039807521ae1eb439382f510e20a7c387863100de19342b19263107a07fc0fe8b16811b33843c54063857e424a001c0010006194c31a80008007000c03187ad012200046e788cf011a510402840918f121f9a03bc8af0e4e000403b851500fe206a046c0011b9e1eb4393810f10722094046809f104620c44d18515105201fc404408d8f5a41bc0f98bdf1045018e001808d11661eb40318789246a1c9c03b408d8006018c0d29409000101de03b892280c7201c40a87ad00c618c4048830f021e215c41e808d202e231a046c0010c9e01bc287808d1141043e3d6870f24c502463938077934621c2031c807119d000e03b807500061eb43c492551109000e00086530c7221fa000c0630122000400185151061024600080e7012202a2073c1f501510246038807502ae0932000c0010fa9018e00081df1022145443d400380c6024403b807524aa1e3c39680e703be000a073c07700ea49543c7872d00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x396401c4093823a2fec049836717fd024e1b390fb18ad023e3188171011e00ec5f9408f8c5e18c402387d100ee103401d867d0cea0bac0479087221a0dca047c62f1812301425f87bf130d01de01a9429024e18c42398b252081017e02a803b0c6219f433d8203164a48941de844b0285011e615803b808e00ec317871909f23162023d429007700ec00c807d005601e464f92b6807700ec02390e106ca043a023c03b21c218bc1b280928077011c02f814f07c2186430f862f011e0bac173834506a601dc6068bd31836062409f93a3041a00ec16f80a317e101de03b804700be053c1f086310c5e01bc054804909f607e40fa8b43012e395459d408f8c6218bc6088bdb019e01bc0548c1927fe07e43578e5513021bb44bf917a80bf19f45ce92dc808f023c0a081150c62186430f862f027a2f6c15982eb068a0d4c16f8c43179640bc86b87b30d462f445ee8bd5179e0624141805f02a21a2c5eb811f02462f4c0b78047048a09545e490bd0702183a0a0c1150c5e05048178bca8283083486b87b30dfe08aa09ec62f05ce043a047c11507c218c4317813d041a02a4047932503f204fa047c0a90c5e0834318867d0cea19ec5f7808f17560b9c1628345027e2fb40fc803d27f214544c0413d822a01dc1f0867d0cea18bc33d806f027a149c1b5814117de023c5fc80cf007e01b417586af068a0d4c37681b503122fda0a0c61b0c3219d486b87b30d4642f430785ed20d6121c45b8556827b18bc08a863109ee12044478bfc814719f46218b2680ef18bc03b9103188d024e0e19047188901de623807702a6050431783e10c32187c33e82eb05ce0d4c86b8c150f5a1ecc83786ff01260b7c0519141033e056c21740938c5e0b9c31882c5025a309c3e882c7183d01de0a983e10cfa19d433d90e902ca311c1a990d7189230543d986ff0d4601dc08a8093014606a462d86830c15028e31782e70566186430f8c0b05be4ec469240778c5e0b9c86b87b30dfe1eb48378c15056643a41a986190c3e19f433a80770146212c0d08c0b05be08340cf93b10455028e31880a30fa204f46d6815682cb0d940dc810e82b719d431783d51eea11dc380915482a718bc0374141816e02e40a98289028218c40abc049183d054e31782eb188d050631892bf110e080a09fc06f21e6435a087c6310cfa19d4317867b022a043a08fc63104a5044e2f88bc6821f223c0474103852e0ab48378323234901c62f9863d063e01c453b40ff86320bca07cc2a512be155423e817508a903c627c8a5a81c70eec24d8fc8819b04fc15c40918122360a05ec1c5037a0a946dc85b324b9028e3e884fa813305ac443407f8002175a014c0511ce227ca010c5f321024a7200ac5c90c922ab2000d0d70f5a41bc4db80010052091400a809f03e60ac4083917f0626051c3e08962802b19340008029048a02f400a828d0bca1efc3188563053e18b4010858d076601fc0f884b7162e4a347e4819100f214f46c5407f936e00a486b87ad0e1e043a010c015000200a4122860d0042179431885630c9a0a7c31692c90b0601fc04c8b17009a115c211850304b219340518ff705820672014c089019a00a204cc64d003a08740f0819d0132116422b84710a06028a066c0150c1a193400080bd0c9e0bac0104029811226dc3268001017a435c3db873b0f5a41bc04f81f300520ac40838e5f1d1100a651c8513147500863278021005102f608f8ed6811319342b180cd00023564318829f162e07f481d40018f7e02f400a800120ee4bea000c0bd0bca158c4db90d70f5a41bc00090cf03e61634625808901ea03e2000c0bd0bca005404480f5029e18c486b87b70e76014429380e31462209c7728a2f0eb20d1c1a5849109120c9c192800081c7038c0fa89b681c726dc86b87ad20de01d205ec9b721ae1eb48378103013d02264db90d70f5a41bc044809f03e6433c4168513139d022600a89b721ae1edc39d864f0112038c65281f50d36510425c80bd068d038e4db80890bca038c07885e50ac607cc2c68c4b076618c486b87b70e76014408980ff03ea26ac82290f113b5044e8718b2e81ff193486b87ad0e4e41bc3998159247a08bc0f88b1681e307cc31881f51066014482286ba81c726dc86b87ad20de03c439985e50f661a8c071881d04363f22071c08903e603c407f85e50ac602240f9858d189601441d986312882038a07fc5e50ac616341d98631189626dc86b87ad20de1ccc3268b1703e208bc7238d9281e317942b1808903e616341cb851513a212c426190e3150502264db90d70f5a41bc867864d0ac6022406682ab052a18c407f81fd056203c458b40ff8112158c06689b70c62435c3d6906f219e19343c482ab0562185414a80f1162e07c4541822f268102264db90d70f5a41bc86782ab05620a5404480f10bca158c2c680f9876618c4071c64d01f102264db90d70f5a41bc867801505620aac30a860d0bca1ecc35187890b062a0c95d85f1090e4aac2ee401581fe038c2b18089002a38bc4db864d02260a7c08f81412096051c75f4141936e03fc2b18089002a193471780e30226047c1898ebe823f0a7c199830f02a5044e86b87ad20de040e0f990cf03cd03fe4db90d70f5a41bc2b1808903e6433c71780ff1ab2219a07fc5cb0bce158c0b28089019a26dc86b87ad20de) (ReplayFast.packedGroup 6 0x35c401392cf109e128424c80659bfe0b9a02cc03701a2099c01e808f00c900f6278800a806f0c5c01b8059007a09ac08d403d9ae2016400581c3062e00d404783b5014200dc01e82e1011604fc7fe90b880b30c5c01b803d03861a441738059020202942ec8f2080b300dc135815a807b009c13580d0806f4b3c047869103860c5c0be85b916ca2e2401a8527029e0d141da81171cea00740bb800b014214f45c8812d193a00dc10f81011a5e2714170809901de33646338cb3007a4c1c22d82810196062c0d98072806f023c18b8b651cea05dc0058b91259e1a440e1817d0b722e240968c9d006a0ed40508e8d0a7a066c0518245006e009c26b8c6702761af4659803d260e001c12b80cb08b6062c113828503aa33642ed8cf4806f023c18b8b651cea05dc0058b91259e1a440e1817d0b722e240968c9d006a0ed40508117006e066c122814f0cd2049479080eb013203bc1a980cb08b61a647a88085050e062402c4177811e0c5c0e186910336019627d806482a3136401a414d8b4a16bc04b40cd8296002c2ec40a18d1a15541f0868d019a366c15c8661237e40cc8db847f071e39d4019802d003e05340548151032e0644583891102ee341c1918d9326c2028410f8887212215a20bbc3010a1505461f080cd1b360ae48db801f005a00cc1c8838f237e0f04330851909aa1a3497e811903c605446838197057e15a42f6831f12a61d9c4a841519f4e0542066c66907c205dc06691bf236e17240e88dbf164a02a499281f91dee33041f88efa82ef197433483e10d1a03348df9033236e11fc2e485b1005a0e3c0cb8b07055226a4592831b035602a40f1850b195604d419f86f7110e0122050c0a1040205da050c203022a05340508f15199a0fc478441b59206144c48041b18732103c01a41a981520d2c6c9414d829a323a0d2c0a909e204ac99241a19bb2155a07cc12b121100e601c80f8833f00e411a419d8072321a0cdc0391179065e01c904e832300e4612418780722aca0c1c039251505d601c87a282df00e481c416b80721c120b2c0390699056e01c8ee482af00e436440178072005a0a9c0390f99054601c8b16828300e4574413f807208ca09ec03903b504ce01c940a825300e480941278072471a091c03916d1047e01c8e0c823b00e45a4411980723a12087c039266503a601c838281a300e482240c98072414a05ec0392405029601c826e814700e43404097807218b2049c2bf0f1902060fc8a5680ef422c2e240558aee00d405480811b9e139c92587ad20de01dc18b89351212133c083805103864da44cc8055128901de992807725ae2722001c0391dca070c001408180a2020404780a921ae1eb4837809721c6041c6e780931609025e01c808f03861a4418a818104de13ea049c2bb1ce5023e01c86912025020601c80a9062a02046e7863b03e642dc5754087807245aa040c5e9202d01de55192d715e501b6a02803480c333dc01a405f890e016e01f931480b31ad40304055a1ae1eb439390e71a4e0bda023c48b006901161cf80348087173c32593c4808300e43e4403f83f22e6201ecf9f19f60f9c7d5403b87de00d201cc0430cf600ec33e8631007a01041018e6f03a6007413b8b250fa2011c2c880390c5e30d45ec8c29184230ac8d68c3b0bb20f8401f8c2f22c62efc6298c33012e44cc08c874f17e61ac4853403f8b2200ec317803f008a30c4094874d0d3a0b9c1598598808b0f8413e8631040609143e88591007618bc2d48c3d08c601b435487030de206c487a859903060cac1598133185a0b946018355030e303a021c039007618c4021820303c2441c122922500aa30d45ec8be9185e10e41f88c50808700f4020c03b011e2f6201ec03b0c6218bc01e85d1187500f62c88039007619f433d8c3b186a2f642d885ab01a230c461e83eb00b201145f4803d04e64f7c6158043058a30b460182870326021c34f8077185d00f601d80390b222f6461d85b1186216ac61e8c35008a2fa402c8c1726da18c4317868509f630ac215803d008230bc5df8c33226609b43a38c29215e03a2020c05b01a200ec31781290e920b9c16082c50bf230b46018193008100f601d8bd9007a00e461a8c3107d600d42c8805f081630bc1bd81290e8e1cfc0fb83a480bf00e401d8c3517b230c41f580350b22103c5df8c3322660dfc3a3875521c61072022c03b187630d402c8c1707d600d4318867d0cea18bc33d808104f6011434284fb08563f2422c840b18a202949ef8051017a040202cc03b0c6218bc02f9159001e080c617803717d2091402c4077977e30ca02fc05522b100e602f8039081a01da047cc170076089c610405f807618c431785d9187500e601c803b182e00ec5ec808f007630c4049803b00be102461d405f808e023c04980a30076104c617803d07c2164401d837b044e30842d58c3d08da0f2c3a786b10e0e303c064805f22ca2fcc26f8a9f0a86131461c40c988da488a051c03b186d024e04786310c5e024c2ec8c58812700ec5ec803500760fb4618408f80ee18c431784030bb101de01d8c3a80bf00ec0648be8808f00ec61d86310c5e174201cc05f00ee00ec01c8403187500e601d8c3b00ee0f84023803b0c62186c30c867d0cea18bc20692bf0fa217442c8808f05ce0bac87282b301261fbc08083730b8e)) (q (ReplayFast.packedGroup 6 0x1bc004800b000619a418a80270bce04540748e2080bb01bc01e808701a2017403780a100060b84054892f1206085c4c140d180de002c0018669010e10ac00480a1040602046eb8115029e0342040c081015102860a385130a2a0284068c06f00a200f400580030cd2034410180491bae045473a8b13199a2e440b140d180de014400182e101520e4c01389ed138644ac4f840a180a21454289944101421794054890112f207d42f88238814301bc00580030cd20b840b28e711902056ca24810d03c5000e0a381b300a201bc0a28003022a0284005803d030a31fc0cd8df901a2145447941b380de051400181150142002c4c18051007a06140688c7f1bf2066e02591171bee03bc6fe414592fa000c28a88ec814301bc05480a103f2428c4c080a903ea07e428a806f2146000c4d7819b16010286050806f028e4bfc8518d35000604546e6907f009a16a470285f1133102860378147214634d400180a918de18542ae8115028a373405080450406066c5c041ab8a9201420c2c003001206120c4cd6919ae044c630408f9df23bdc0898cc0806f01148604003841200dc037808f000606241da83170d1e0ddc902913d041601843639040831301bc347831706ee000c047820b0c1201bc851806f062e1a3c1bb913d011e48140c4410581323e6a001c06f020a01bc0df806f062e000c738408f820a01ba02ec05d00de179468a93e1011e147202ec06f1a2a01720cdc39300dd064663f81011bf1014e0298f78821b0434703413fa0fa04fa0c5d1e70945049609281911fc504960c58d11024a34620c8cfef022634720c5c0ef02023f7a0c4c3dd00c104fe09f8fac816b001c05a8fbf098e32ea0bec4c9131905ee0bd817d1a0603b47e6417d81d6044c682417b9f8a34040788fc282ef33bc7c880f101da3e3483e8f8a82d73bd47ab85b1043e47cc6e1806082c73c3c0898f0882af33e47ce81131f51051e004805080e70ed481993f3070a01ca09fc13f19f904ce0998cf102023e62099c12501de33ca026c04d1bed039e0708cbe81af038467940ad9b16319407880ac8147215404b408fa0f6023a04eccff1f46044c7d74099817e1f4a026cc7f022637e2004c04d0012027470d90dd0be2182c3ca870f20de039c04c92a503c60d8c05490a1122102760048099010e510499290dd017e401c86081e306c644ac4884095a0d60f7430280f71f5d013601e80990013041c02680270d22070c18b8b650aaa0364788815b0012113404e8a37003a01bc1708669240a087c790404d820e070c18b817b16ca1a4402680d71e8a0ddc03782e101290136083814700de0c5c0e18b650d22002401e80a303864b3c3f4802716ca1a441a982e10cd219840ad804d1e420894099816b0c4e065c6e9404d840601342f2809c828f070c18b80270d220a3c1b940a3801601ba004c3770146035c1358008827f04047da413b89f20b6c3364035878600d2092c3e30069046e1f4803482270f9c01a410187d600d2078c3ed006903be1f8803480d301a401a406b80d600d2076c3f3006903ae1f2803481c30fd401a40d1878e00d2065c42f05f102fe2b787088177158c3268088815b3bb47078d86814b2a3c5ac8b1520462d72050c39d0069027e10880348053431401a4001800200a2037c00100dd0266000902e811f17941d680ac811717cc0894089853e025a03fc10726d10006000805080ef320c01a400180ee435c3d6906f136e000487181f521b60ac2000c0770002438c594405583ea0ac40b1825080030154a20805500ee15dc000807f0a2a438c9578a0c80ff2afc85e407780ee121c9e6407780aa01dc03f80270aee0224047805500fe009c2bb80890f7e180428c808b00aa01fc03b8f430a96015418c809f03e6193c80390711ffa07a2047d0d70f56400471c91bd1c862afc2898b928117193c2a882eb1f72477c7af407f80aa01dc04f81f321ae1ecc351808b0c1e121c03f85770002435c3d986a30c1e4abc87187ad0e1e4f6c5c9407f909e14647e5831b1ae227e45c4807e8117438c4864077829e015407a807680ff43945b2407780aa435c3d6906f0bca01dc2bb8eff02b60c3c87189b3124641d44eb407780fe126c02a83af1c5e350c9ee841100aa01fc04587bf1c5e023c14681f30c02435c3d6864f05d63d946f1807720e241ac04280ec811f17941d785711c5e3bfc0ad830f22ae023c7539144811701fc02a85e5075e126c71786010b1a022c77f815b061e1a440478e390a3215540ab83611ec9023e86b87ad20de378c83582b121ce07d44d2408b80aa159c327828d05d60884655407f80aa193c03f80550bca193c3df80f11dfe056ca2480550c9e000427c85d70c023fec8358e2480ab01548718dcf1416373c28a8ba880ab023c02a805121ae1eb483780270dca022c8718dcf124641d45354055811e193c02a8051004e2bb424d82e7109e02fc1e6408f811e18d42bb90d70f6e1cec35090f10636217c045408f9b9e438c5ad408b9b9e438c59c4085828e0c4c3e0918a80e717a422a89eb08a1019695f86ba8007002c01a81c3259e000c1e680bb054a028202cc39b006900de0288027a88201646b88073006e00f401392cf010a11d4032408580e61484042406589420192042c1c300b203846b892cf1bfe016401b803d193101ce01b8059007a) (ReplayFast.packedGroup 6 0x7444980c90362036406a858d011a032400e802b005e224c06a858d015a01dc0b588e881ab02b402c8077019202e401983d90362035401580b70b02043c02882a511d1035600e802b005e224c05c86770cf207a40f0858d0316413428191d8819349bc064849f00a1032605181c080ef01dc9758165019207c414481fc819307a426e8f8480ef02b40198dc300ed01660568059006601dc11680b7005e04b46e180c9006600ac00e81df10aa07c416f86771f9d016602880330172007402c802f022e09bc0f4802b10aa077c05683d9014608cc6de80d501b249bc2e990051126025c054813709fe07d40f7818911b904de0b280a903c608040a4824f01bf044c09b40d5893e08ca02cc05103d2028c2ab80b7038a02e401980ad07b2037c24f926f02f6084c12d805904010326088801102ed02b606a80ad03b619dc06440ad815a035610e8033017200ac017801d06ea485c10640ad817200cc82080d50352370c0ed81b101be036405681430cf20326088815e815b06c406c80df019203540d4821f02f6068c126824703ee02b4101820f1e3e03c40758cc4815b4f7c84180ac8347087c315802b005e00741ba80b90066485c10593df03460c3433c850309fe36f40c5424f81d603b4673420199ca3da40788f6c819300ac017801d06ea076c05c80330192180c10641c18466014206ac0b90066035482081ae81ab044410040a3806602e482080dd0146027c0518201035e0442051c051053a03740d88dc30afe160c00e802b005e224c93780d501b602dc0f481c108aa093c019802b003a13f415081df01450a86112811119550a7606e829d0361014e73a9357033e014a14ec1a91b8505ae2f285d2823b047487240f980923bba001c00302d501be07c806e814b000c0524043808601ba0d2c1a500dd019600180648343000c0d0429380062c22053c0a700dd00560378003002902ae055806e8523000c83c428f80064772146c003258104de09b806e839b000c0e6412b825601ba0a5c00302950a2e00183408513000c7134285800641ca141c00321490a06001913684fb000c499427b800643a213cc0031a4109de2fd806e84eb000c82842739fa601ba137cd9100dd09b6296806e84d316d40374267800620aa132c0031cf50986001870a8347000c0d1425f80062b2a12dc003157509660018d9284af000c66e425580062a12129d02d00dd042e085806e849f000c818424d80062b0a125c003158909260018aad00dd00460018010848f000c984424180062b4a11dc003142908de00193d8846b4f840374233a7c601ba118d3c500dd08be00192f6845b000c7f8422b800643da10fc003156d086e0018aa68427000c5664211970601ba106cd6100dd082e73f806e841339c40374207800647ca102c67300dd0806815806e83ff13c403741fda04e01ba0f8c66b00dd07b6332806e83d31a3403741e78cba01ba0f0c65900dd077e325806e83b7192403741d98006277a0ebc00316150756001895083a7000c4ec41d180062d1a0e7c003134d072e001833e8393000c19e41c780060a4a0e2c0030675070e00181ca837f000c4a741bd8006255a0dcc00311c906de001895a8367000c4ac41a98b9201ba0cbc5cd00dd06160018a2082cb000c14641638b9e01ba0b0c66900dd057e337806e82bb000c51f415b800623f20acc00314710556333806e828f000c517414580062c5209cc003216503ee07d806e811737446f7806f000604e40a285cd0b9e02a49ec81f90116388a0a2c06f000604e404380511c4e4f1209cc06f1c4204e40a28e1301e232220a2c14520fa01bc71085b11bbe17240a28c89070a3f1c9d9414580de388409c8e0b01da3222091c00321c1044600182e2821b01544fb410580aa23aa074c00312a50346037868d188102ce02a89b8810f021c02840a197362c4c037865d0af60472043c06f0d1a02cc0508dfd010e19bc6c886491eba000c87493d9044a04c41a08fb7056e17cc49b40b38006437a050c06f022a39d43468f4302524cbc7cd809909e22e0c2a791c10361021e037800309e21a347ae828d21d2028404380db0252071a050c00300de041c27a868d051a44dc1228087118617a40d2809501664f82043c06f0d1a23a47a183b502090206037824509ea230c0d285c90129019e1018ef280bb000c037828d1eb219a47b6405580a2009e0548005004e01544c0800300de00540018951157e43b202ac02700060abc4a8402780de000c0028951004e2bcc00a8af526de17cc566803d144e145c033403d80de1a34088402780de000c00289510d1a05744488a27157a01044e1400ba0662f14820400581520014001806f00a21a344a88a9911d205744488903001301040f1400580de000c028868d12a223a4002815f0352056439a942b00150016037800312a20144346811511d21794924800500120d2c9ba87350017078c387906f00820154481400980de000c02880430d1a254428b864b035a055439281e3053e01040cb8903051a37b414d81010c1d00160018c7d051a43a41348123000a058463b400380a201bc0018081004e045401e805d010e0ed4004800b0cd20264708408180de00f402e8087076a0284001800b0cd2080c04080991e11021e037805d007a002405080a912de011c043890303ea08e42f88984810f))) (q (q (ReplayFast.packedGroup 6 0x9e404b802f0b560b2401a8031051a0594011812300c202041da4035802607fc95f820320fe003c122806125220a9404c806a80633d947ab8e4d006201f403c8cb90122099a018c0c5018e001c0728193050e000c15985f700f500be00181cb05a9006e009805103fe000c13980170ba6077c2d885a30b52020c044801b041a2c94655827b0396023200dc00303be020c04480c30522023200bc0030022014400981ff03d2077c136801b005e0f740ba80c3053e005c026402f80a207a41368007002607fc0178f4320d64d141408094805f000c0288273005e160c0f4826d02ca18047b2816501523ba40fa85f114dd00be02881e904da000c139801303fe1354017810b02ca338c01d805c805f004c028800703fe41ac07b809d046e3d6a00dc1e904da000c3138195188644442834011800e041c001805104e6004c0ff81e9003600c4008826d07b600bc0ca8059006a310c043906b0a7a4a440bc850908861d42017c02f0006077c110811e806b00c4009805103fe07a4003801104da0f6c00182730af6180404e40118006004c0ff82a304e6174c3e88fe70022020c655816f040e0182008c003002607fc7f387d104e6174c08385b100c2023c1038f5900ee0262003c051016a0284032800702e2000c0288013016a028403280071cea07fc13985d3002216c48208281195500460098051016a0284032800703fe2c4c03082070021001e00981ff000609cc2e9803500063734139801303fe31fc6f58227050209ec00385b10046064404340b58142000c0288273002607fc0f4826d1e86045463f819b0322021c1038dea8143028402840ad82a607ec13f40a1800609cc00981ff02ca37ac0508e7519c63d640778113010e46ac7ad409f82023d6a04dc165003d023600b82d48107061c001407783ca012413a932480d7000c1598e5d1bee363c9158ece809b000c14882688007000c963812f005e03f4026806b029a088a035c003026204bc026801300064b1c07e81e7012e09ec2be8caa80b3174c2bd8132809b000c098827b1ec500ee0898f5a805b379c101401f84060124774400380a2004c0f481ff0006045400f826d027600b40548af1006a37340fc8103037900d659281dd009a31fc6fb91ab01de021a016c01f03d209b40018911264a098c054401f8006007c488816d13f9007e0098003022a007c6fa821f051e37040ff826507ba37e46d7819118fe021c06780a90a7a380426680e9131a24c41d080350429007e0098003022a07fc00f8e0318fe066c0098003003e04540ff8daf18fe37e40268191010e14f42a48e3d1c0237046b384cd08d602a4074893101060e8200fc9110646005612c80a88007000c00a801f00ee081c7b1401f814e004c0ff81e909aa07742bf83b5008208bc0248252802b000c00a808700764da40918ce30026021c0ff80ef1eb100560018313014e004c0ff8549040e00548d58473003e39d404d8180802b004c0ff801199c63d6c0898f588007053c00180150022072400981ff19de3e2c0898f8d1f2a46ac0f3819c802b004c2a4853d039207fc29393f3005a00446778e5b1f2637d47c68ecd00d6039426680d30f49000e0e4801303fe021c02c807703ba023400a8011000502360e4801303fe41f40468cf3052633ba046c1c9002607fc08080111f1901de00981ff03d204ec09f4059810e004c0ff81e90266016409d91bf0aaa048c7b14059802607fc0438133039207a40f3819d236e155409180111ead00ee00981ff03d239d4016813307b641040ed813b0b6202e40e385a3023a32aa016c013236a07fc0f49357162602840cf826d04462d82009c02d00a208140098163040609bc01d80d5044a32aa01dc01302c900b60098165005a02b47af402d802600b40b280d51b8a3d6a016c0d5010e00ec02c8051040a058c01681e90a32153a016c013040605947748a1126e208ea009c059005a004c0618130802701dc016926d002603540978131006203f413d83df268e18147ab809f049501de89f802d811a0354009802d04ca181409c8f5f01ae0f7c04f875d131900b601680d50c0100b604680d5002602d403b83df005a01441028163164a3bd400880c91955035e7b18cab02c62c9203bc0b5050211cc23f80871f7201dc7b08f570a5e09f203bc47f08e601da05ac0d70026035405a831100a207a40af86251d92082412e8caa81af004c06a808d016a0c4490f80c984f60a04064827b01b601440f48a7a819320047648625019102d600380d704c2092c09080b481af396c7cb8f8d02fa3e42051c5e908b1023606a80a30076021c6e2808d002601442e981e90b06035c13d814b051601040bb821304c2054477e40d781aa00ec0438dc5011a028c2e98583002632aa01dc4870075004e009805927be035c06c81db04ee057c0078a0281b3016411240d784f60a0475b401380b208940ed815f0cee19e4009408d811a055a06ac1db019300cc0af40ad81e2338a055c1ad0465028e1028050813f001c7b285971eb500ee01d809e809707a42a9403b8076028c02580d71f5100ee055803b01c233c2055cf9d01de33e2051c11b020233e2046c08d19e603b47cc408d81d603c4678407783d2153a02cc26f00a100ce0f480508057080412780df0155007603b80ad0ba6016405c8033015a0f64051802f0056) (ReplayFast.packedGroup 6 0x1c0158165004602a2010c0130056001c0b280a90092008a009c01306360082009c025005617cc054802f000e059401480130472130425e805d0b06094a014c5f30152056c0fa860b0f2a217c8378028805f07ac0de40258be607ac054829704324e6c012821702b900960548217006602a401285f3052e08649cd82b30056091c877851302b100ae003800d00560752016c5d3000d00ae028863d0be622b40608793035a012c800925a804f058c0034023801a005415884bd09823bc489c8f6c802b0144006871d20de1a8c39a860f0696121c05540098a260742003c01f000e002402881e9002a009c0b2802d120600ac0f9890d0a2a015c46e802303c500ae05492811de6078c90a90e51be60214015402d815200440fa92811de602140f14027815225f4482801103ea4a040f190ef0a2625c200ac00700a200544be8515021623b200ac00700a2002400a810b21ba015c01e81e2802b001c0288009021604546f9827b007a078c0e5831f1c0d0026004800703aa01440858014801301440f481d50a2a06e40038513037e43bc01780a8800f01440038027015200240f481d5037a054c0f18299005a056c68781b304220114056402d83d2091418c85e9025635dc118400983d2001c01380a9005a03fc004402d82ca0124033400780a2007c1598003004e08c41da80991ee20a0413d816502960c640038fe304120f74820838d239a011c141826b001639d411487a8804f041428a88e9015206e44788051005a23841918103211a0694013812a805b02a40ef8231002204aa015c0111c35009e24d80d0803b144c512401983d2010200bc3110195000e1448002801b0584001400b8006005c006800b032e06a41da8019003a408467280e11ed500760018019001605840cb81a9002e0ed40918f6c8033002c0d481970132005e0548051002e002c0cb81a9002201bc001800b02c2065c00b805103da003412f801d0342048c00c81a9014641fc1218270803701544d540198006002c0cb800d035207b402082030031005e001800b032e06a400b81ed0252063c006801982ca012407c80e704a5005e001800b02c2065c00681b103da04a40d49033005a114c0b381110006002c0cb8161001a06c40b281a903b600641c780bd02320af411f804903c63a3c77382ef002d0066001800d0016065c0f68161236e41042a7821a801b000c00581a9032e00340b080dd01e603341da802a801f02cc02d810c801b0064007800c8033000c0059299032e121c0d48161035a0064101801b1de203b465f40198006002c0d48203032e4a6400c8473090e06b400d91971dd5006e704823a8033000c0058197001a003c94c81610056002c0cb8285092e00340d4844901c61fca007c003001607b4094400d8006002c0888487035202a400d851500b623c2005c00f0356002a003c411000d002e028800b001e076c118853f003240cc006807322d2000c0ed8231206609242828627096a445488082c1046202647c1400d83b608c400c800b0406009c1da8dc322520594027823d001a00c2011c0231e4100c603780a8804f003c0ed8231003240cc29f800b0a1206640e68453004e483c0b485eb0411009e1188249053e050412b85eb014d0066001800f02aa002c0ed8231000e00d40188249035e08f400181db001e08c40058155000e00d401881650376014c12480930306049c02780190a7e06b4006803b0bda076c11883b504923c840118039004e04d40f1815b28562edc31f8a188077000c0ed82310016003c00382490126049c1da8035003214fc3f98423090900d600181db0462003c0aa800700a6002c1248093030600d4093804f076a06bc0088e1b0082090c0918270806b022c64781011c3100c609483b4804f19fc0b9817e80170144001800b0ac6003c0aa81db035a092411885491e86009c18980630176170c1c79114804f000c0aa81db04623d0c12480a9005e078c1a580270e6a41bc83a81b4805f078c0ad912f036d009e2b181db0bca3f24a1b8c4b046a009c550402980ea02a2005c563001e076c0e18257049208c429f800b0319003e0ed800e804f485409e402380060c4c031401f8222000a00bccc31e0203b4782401383ea0612002c00302221454002401180a2000c05481f50022091408a81110026005a00dc00511d5005e29380a9048a004400b811502ca31f4034801b0a2a009a00dc1f5056241bc39a871d0d461c4c03680b0802f075400ac5150371004e02181650406372a008c015015243742f8860b053610ac474400f806607c2003c0030362058409240038022001c001805104e6004c0ff80170ba6006c00f8023001e0a040148497010e027c67140239dc6000a00fcc43221a04b40d3809b020e000c12293490bfe078c009932503fe00c2007c017000e041c028801303fe008c05b827b005e007c122800f045609542ff932503c600c605481a503ca02fc5af400f848a006c00b80070006014400981ff05aa00c483f800f00c24a442538be1034900c60288013002e09140038107005209d40d2401f84f6007a017c00303be1a5a011c01b002601440ff800304e6005c2e981e9005e3b6401180290082007a014c01303fe0ed404c8f588047004c0ff81e9051a05940118041005100be00d801300a207fc0018273002e174c003810703be)) (q (ReplayFast.packedGroup 4 0x1441198487020e4da4307879d0e7643c40f1400f93020026003800d015200b4005805100be08ca002c009000a23c2004c0050a2a0432002c02d00660144003800d0152002c2ab8487001e07e402288a8800700cc00381bd000607540008005008a065c00481530149002600381bd03aa00140228197000214540ec4005806602a40de81f9000e000c0ea8001218215e43be871f000a065c0a281531c3a0762002c0a9037a000c0fc85790efa1c7c016800b000a07e4158810711860962002c033005a002c0de80a903f215e43be871f0e2a4304001842b03aa059410182b1021200140a38153039d001600381d504a2094c7558ca72391000e0de81d500060114054800903f200dc005800503ae14540e985790efa1c7c03f82b0801300b4001c00703aa00040cb800880030004001802e800b144c0ea4003806600447a1800103aa14540dc80018002007c0018005015200440f580130b224dbc18d831f002e2752009c3190026006e01981288027004c289936f00e20c6c42f8b2280274dbc18d885f0481000600880510066179c085936f063e078c1888041000100160a780048023004c008801311ba004c28a801a802717cc009801d015e0c6c18f885f03c500760198021002602a4012802b0be602bc01481f5143e43bc00e40298026) (q (ReplayFast.packedGroup 2 0x40d98009001a25dc00c80f503c627f4005400d8002001400381a90a26260a004c001015206cc4c1800702ca242c0fa8022800b0024002400ba0c643c2002c02d000e0034007800b000a000c02885130466121c00880a900062a4c00a860f06361ccc15682b105360a549d48a1300362c8a008c007001a) (ReplayFast.packedGroup 1 0xa03ec003800100a2265c002800703fe02a4001805b007e121c39a8ed50465001e013800580a2001400381a90152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31666 : (runProg 6 (evenMask 217) (s31666,get4 s31666 0) p31666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h84 h87 h90 h106 h107 h109 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4030 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5036,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1849,(R Z6162 u52 52),Z1849,Z1849⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7134 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5333 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6739 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7285 u52 52),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4773 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z5490 u117 117),Z1485,Z1485⟩,⟨(R u109 Z2336 109),(R Z6848 u68 68),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3515,Z7531,Z3515,Z3515⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4862 u12 12) u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5713 u106 106) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2599,Z6979,Z2599,Z2599⟩,⟨Z3786,(R Z7726 u24 24),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5209,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1897 u45 45),(R Z6406 u24 24),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2955 121),(R Z7165 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4539 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z5375 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R Z6759 u68 68),Z2074,Z2074⟩,⟨Z3333,(R (R Z7343 u24 24) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,Z5535,Z1558,Z1558⟩,⟨(R u109 Z2429 109),(R (R Z6881 u52 52) u68 68),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3572,(R (R Z7586 u24 24) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5769 u106 106),Z1729,Z1729⟩,⟨Z2640,Z7019,Z2640,Z2640⟩,⟨Z3835,(R (R Z7746 u28 28) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),Z5245,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R Z6542 u28 28),Z1953,Z1953⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7217 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4614 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z5424,Z1372,Z1372⟩,⟨(R u46 Z2154 46),(R (R Z6796 u28 28) u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3384,Z7428,Z3384,Z3384⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4815 u12 12) u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5596,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2488,Z6898,Z2488,Z2488⟩,⟨Z3635,Z7623,Z3635,Z3635⟩⟩,⟨⟨Z799,Z4954,Z799,Z799⟩,⟨Z1765,(R Z5843 u117 117),Z1765,Z1765⟩,⟨Z2662,(R Z7072 u28 28),Z2662,Z2662⟩,⟨Z3881,(R (R Z7768 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R (R Z5281 u107 107) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z6715 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3107,(R Z7252 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4736 u12 12) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1427,(R Z5450 u117 117),Z1427,Z1427⟩,⟨Z2250,(R Z6825 u68 68),Z2250,Z2250⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4839 u12 12) u76 76) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1644,(R Z5653 u106 106),Z1644,Z1644⟩,⟨(R u57 Z2518 57),Z6928,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R (R Z7694 u24 24) u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),Z4989,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6014 u68 68),Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z7103,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z3990 u12 12) u76 76),Z7808,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z915 u90 90),Z5042,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1856,Z6218,Z1856,Z1856⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7145,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z270,Z4471,Z270,Z270⟩,⟨Z1222,(R (R Z5343 u90 90) u107 107),Z1222,Z1222⟩,⟨(R u56 Z2036 56),(R Z6743 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7299,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4778 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1497 u125 125),Z5509,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6856 u68 68),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3522,(R Z7544 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5732,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z6986 u24 24),Z2608,Z2608⟩,⟨Z3803,(R (R Z7732 u24 24) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4199,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5213 u107 107),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z6450 u24 24),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z7176,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4564 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1282 u90 90),(R (R Z5380 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2080 u120 120),(R Z6764 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,Z7382,Z3351,Z3351⟩⟩,⟨⟨Z531,(R (R Z4800 u12 12) u76 76),Z531,Z531⟩,⟨Z1564,(R (R Z5542 u106 106) u107 107),Z1564,Z1564⟩,⟨(R u46 Z2455 46),Z6886,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3593,(R Z7591 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R (R Z5775 u106 106) u117 117),Z1739,Z1739⟩,⟨Z2645,Z7035,Z2645,Z2645⟩,⟨Z3854,(R Z7750 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4263 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5256,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1962,(R Z6594 u52 52),Z1962,Z1962⟩,⟨(R u121 Z3046 121),(R Z7225 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z5431,Z1378,Z1378⟩,⟨Z2198,(R Z6801 u68 68),Z2198,Z2198⟩,⟨Z3390,(R Z7440 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5608 u106 106) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z6905,Z2498,Z2498⟩,⟨Z3645,(R Z7636 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R Z806 u76 76),Z4960,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1787,(R Z5954 u68 68),Z1787,Z1787⟩,⟨Z2694,(R Z7080 u52 52),Z2694,Z2694⟩,⟨Z3885,(R Z7774 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4383 u106 106),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1116,Z5296,Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6723 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,Z7261,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4740 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5457,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2259,(R (R Z6834 u24 24) u68 68),Z2259,Z2259⟩,⟨Z3470,(R (R Z7512 u24 24) u28 28),Z3470,Z3470⟩⟩,⟨⟨Z681,(R (R Z4844 u12 12) u76 76),Z681,Z681⟩,⟨Z1651,(R Z5665 u106 106),Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z6938,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3725,(R Z7705 u24 24),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R Z5002 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z6058 u24 24),Z1823,Z1823⟩,⟨(R u126 Z2818 126),Z7112,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7815 u52 52),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z919 20),(R Z5193 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1867 u68 68),(R Z6310 u28 28),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u57 Z2939 57),(R Z7150 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R Z4480 u107 107),Z290,Z290⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5350 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u56 Z2049 56),(R Z6747 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3306 126),Z7312,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4784 u12 12) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),Z5514,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6861 u52 52) u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3530,(R Z7555 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5739 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6994 u28 28),Z2613,Z2613⟩,⟨Z3823,(R Z7737 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4215 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5223,Z1032,Z1032⟩,⟨Z1928,(R Z6506 u24 24),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7200 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4576 u106 106) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5399 u90 90) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R (R Z6782 u24 24) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7405,Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1574,(R Z5549 u106 106),Z1574,Z1574⟩,⟨Z2461,(R Z6890 u24 24),Z2461,Z2461⟩,⟨Z3613,(R (R Z7595 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z780 u12 12),Z4932,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1754,(R Z5796 u107 107),Z1754,Z1754⟩,⟨Z2649,Z7045,Z2649,Z2649⟩,⟨Z3861,(R (R Z7757 u28 28) u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4286 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5266,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R Z1971 u110 110),Z6638,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7241 u24 24),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4686,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨Z2210,(R Z6810 u68 68),Z2210,Z2210⟩,⟨Z3422,(R Z7446 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R (R Z4828 u12 12) u76 76) u106 106),Z653,Z653⟩,⟨Z1635,(R Z5615 u106 106),Z1635,Z1635⟩,⟨(R Z2502 u110 110),Z6916,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3656,(R Z7645 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z810 u76 76),(R Z4970 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1792,(R Z5970 u68 68),Z1792,Z1792⟩,⟨(R (R Z2714 u84 84) u120 120),Z7090,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z3939 u107 107),(R Z7780 u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5308 u117 117),Z1123,Z1123⟩,⟨(R u71 Z2007 71),(R (R Z6729 u52 52) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3121,Z7268,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4745 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5466 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,(R (R Z6840 u28 28) u68 68),Z2285,Z2285⟩,⟨Z3498,(R Z7518 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z689,(R (R (R Z4850 u12 12) u76 76) u107 107),Z689,Z689⟩,⟨Z1655,(R Z5675 u107 107),Z1655,Z1655⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6952,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R (R Z7710 u24 24) u52 52),Z3756,Z3756⟩⟩,⟨⟨Z859,(R Z5008 u117 117),Z859,Z859⟩,⟨Z1831,Z6114,Z1831,Z1831⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7124 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨(R (R Z4007 u12 12) u76 76),(R Z7828 u52 52),(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R (R Z5199 u90 90) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R Z6362 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z7156 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,(R Z4519 u107 107),Z294,Z294⟩,⟨(R u57 Z1242 57),(R (R Z5363 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R (R Z6754 u28 28) u68 68),Z2061,Z2061⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R Z5522 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R (R Z6867 u52 52) u68 68),Z2401,Z2401⟩,⟨Z3564,(R Z7568 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1713,(R (R Z5755 u106 106) u107 107),Z1713,Z1713⟩,⟨Z2633,Z7002,Z2633,Z2633⟩,⟨Z3829,(R Z7741 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5236,Z1054,Z1054⟩,⟨Z1937,(R Z6522 u24 24),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z7210,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4598 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,Z5419,Z1361,Z1361⟩,⟨(R u46 Z2137 46),(R Z6788 u68 68),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3376,(R Z7413 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1591,(R Z5573 u117 117),Z1591,Z1591⟩,⟨(R u46 Z2469 46),Z6894,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3617,Z7609,Z3617,Z3617⟩⟩,⟨⟨Z787,(R (R Z4942 u90 90) u106 106),Z787,Z787⟩,⟨Z1761,(R Z5802 u107 107),Z1761,Z1761⟩,⟨Z2658,Z7060,Z2658,Z2658⟩,⟨Z3866,(R Z7763 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4300 u90 90) u117 117),Z88,Z88⟩,⟨Z1107,(R Z5272 u106 106),Z1107,Z1107⟩,⟨(R Z1976 u110 110),(R Z6694 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3102,(R Z7247 u24 24),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z364 71),(R Z4714 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨Z2244,(R (R Z6819 u28 28) u68 68),Z2244,Z2244⟩,⟨Z3428,Z7461,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4833 u12 12) u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1640,Z5638,Z1640,Z1640⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,⟨Z3666,(R (R Z7689 u24 24) u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),Z4980,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R (R Z5986 u24 24) u68 68),Z1814,Z1814⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7096 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z3982 u12 12) u76 76),Z7797,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5320 u90 90),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R Z6734 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3203 126),Z7275,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,(R Z5471 u106 106),Z1475,Z1475⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6844 u28 28) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3505,(R Z7524 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1659,(R Z5703 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6968,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7715 u24 24),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z879 20),(R Z5016 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1844 u52 52),Z6138,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7130 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7844 u52 52),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5037,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1850,(R Z6190 u24 24),Z1850,Z1850⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z7135 u28 28) u52 52),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4450,Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6740 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z3231 63),Z7289,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4774 u12 12) u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5492,Z1487,Z1487⟩,⟨(R u109 Z2339 109),(R Z6849 u68 68),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3517,Z7532,Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R (R Z4863 u12 12) u76 76) u106 106),Z705,Z705⟩,⟨(R u1 Z1675 1),(R Z5715 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2602,(R (R Z6982 u24 24) u28 28),Z2602,Z2602⟩,⟨Z3787,(R Z7727 u24 24),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4191 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5210,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1899 109),(R Z6410 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 Z2956 121),Z7166,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4547,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z5376 u90 90) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),(R Z6760 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3335,(R Z7355 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1560 63),Z5536,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2431 109),(R (R Z6883 u52 52) u68 68),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3575,(R Z7588 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),(R Z4921 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R (R Z5770 u106 106) u117 117),Z1734,Z1734⟩,⟨Z2642,Z7021,Z2642,Z2642⟩,⟨Z3837,(R Z7747 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4259 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5248 u106 106),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1954,(R Z6550 u28 28),Z1954,Z1954⟩,⟨(R u57 Z3032 57),Z7219,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4655,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,Z5425,Z1373,Z1373⟩,⟨(R Z2160 u58 58),(R Z6797 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3385,(R (R Z7434 u24 24) u28 28),Z3385,Z3385⟩⟩,⟨⟨Z631,(R (R (R Z4816 u12 12) u76 76) u106 106),Z631,Z631⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5598 u106 106),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2489,(R Z6899 u52 52),Z2489,Z2489⟩,⟨Z3641,(R Z7628 u52 52),Z3641,Z3641⟩⟩,⟨⟨Z800,Z4955,Z800,Z800⟩,⟨Z1768,Z5845,Z1768,Z1768⟩,⟨Z2663,Z7074,Z2663,Z2663⟩,⟨Z3882,Z7769,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4363,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨(R u7 Z1987 7),(R Z6716 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3114,(R Z7253 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z387,(R (R Z4737 u12 12) u76 76),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5452,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R (R (R Z6829 u24 24) u28 28) u68 68),Z2253,Z2253⟩,⟨Z3446,Z7494,Z3446,Z3446⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1646,(R Z5654 u107 107),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z6931,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R Z4992 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z6022 u52 52) u68 68),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z7104,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z3994 u12 12) u76 76),(R Z7810 u52 52),(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4058 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5043 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1858,(R Z6226 u52 52),Z1858,Z1858⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z7147,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z287,(R Z4475 u106 106),Z287,Z287⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5345 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u56 Z2042 56),(R Z6744 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7300,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4779 u12 12) u76 76),Z460,Z460⟩,⟨(R Z1498 u125 125),Z5510,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6857 u68 68),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3524,Z7547,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,(R Z6988 u24 24),Z2610,Z2610⟩,⟨Z3805,(R Z7733 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z5216,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1924,(R (R Z6494 u24 24) u28 28),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7181,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4567 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5385 u90 90) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R (R Z6769 u28 28) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,(R Z7400 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4801 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1565,(R Z5544 u106 106),Z1565,Z1565⟩,⟨(R u46 Z2456 46),Z6887,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3594,(R Z7592 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z751 71),(R Z4927 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R Z5777 u106 106),Z1741,Z1741⟩,⟨Z2646,Z7039,Z2646,Z2646⟩,⟨Z3858,(R Z7751 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u90 90) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5258 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1963,Z6610,Z1963,Z1963⟩,⟨(R u121 Z3048 121),Z7231,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4668,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z5432,Z1379,Z1379⟩,⟨Z2204,(R Z6802 u68 68),Z2204,Z2204⟩,⟨Z3412,(R (R Z7442 u24 24) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4824 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5610 u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2499,(R Z6906 u24 24),Z2499,Z2499⟩,⟨Z3647,(R Z7639 u24 24),Z3647,Z3647⟩⟩,⟨⟨(R Z807 u76 76),Z4961,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1788,(R Z5958 u68 68),Z1788,Z1788⟩,⟨Z2695,(R Z7084 u24 24),Z2695,Z2695⟩,⟨Z3886,Z7777,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4384 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1118,(R Z5299 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z6724 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3118,Z7262,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5458,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u12 12),(R (R Z6835 u24 24) u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3471,(R Z7514 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z683,(R (R (R Z4845 u12 12) u76 76) u117 117),Z683,Z683⟩,⟨Z1652,(R (R Z5668 u106 106) u117 117),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3727,(R Z7707 u24 24),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),Z5005,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z6086,Z1825,Z1825⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7118 u24 24) u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z4003 u12 12) u76 76),(R Z7817 u52 52),(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4079,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z921 20),(R Z5194 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1868 u68 68),Z6322,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u57 Z2941 57),Z7153,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R Z4498 u117 117),Z291,Z291⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5353 u90 90) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2052,(R Z6748 u68 68),Z2052,Z2052⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7322 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4785 u12 12) u76 76) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1536 126),Z5515,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6864 u68 68),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3531,Z7557,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4883 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5743 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,(R Z6996 u28 28),Z2625,Z2625⟩,⟨Z3826,(R Z7738 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4216 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5225 u106 106),Z1044,Z1044⟩,⟨Z1931,(R Z6510 u24 24),Z1931,Z1931⟩,⟨Z3018,Z7202,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R Z4582 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5401 u90 90),Z1341,Z1341⟩,⟨(R u57 Z2099 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3372,Z7407,Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4806 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1580,Z5566,Z1580,Z1580⟩,⟨Z2463,(R Z6891 u28 28),Z2463,Z2463⟩,⟨Z3614,(R Z7596 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z782,(R Z4933 u117 117),Z782,Z782⟩,⟨Z1757,(R Z5797 u107 107),Z1757,Z1757⟩,⟨Z2651,Z7046,Z2651,Z2651⟩,⟨Z3862,(R Z7759 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4288 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R (R Z5268 u106 106) u107 107),Z1103,Z1103⟩,⟨(R Z1972 u110 110),Z6642,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7243 u24 24),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4687,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,Z5437,Z1387,Z1387⟩,⟨Z2212,(R Z6811 u68 68),Z2212,Z2212⟩,⟨Z3424,(R Z7448 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R (R Z4829 u12 12) u76 76) u107 107),Z654,Z654⟩,⟨Z1637,Z5632,Z1637,Z1637⟩,⟨(R Z2503 u110 110),Z6919,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3661,(R (R Z7650 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨Z811,Z4972,Z811,Z811⟩,⟨Z1794,(R Z5974 u68 68),Z1794,Z1794⟩,⟨(R (R Z2715 u84 84) u120 120),Z7091,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7789 u52 52),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4415,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5315 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2010 71),(R Z6731 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3123,(R Z7270 u52 52),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4746 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5467 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6841 u28 28) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3500,(R (R Z7520 u24 24) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z690,(R (R Z4852 u12 12) u76 76),Z690,Z690⟩,⟨Z1656,(R (R Z5676 u107 107) u117 117),Z1656,Z1656⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6957 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R Z7711 u24 24),Z3763,Z3763⟩⟩,⟨⟨Z864,Z5010,Z864,Z864⟩,⟨Z1833,(R Z6126 u24 24),Z1833,Z1833⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7126 u24 24) u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R (R (R Z4010 u12 12) u76 76) u106 106),Z7829,(R (R (R Z4010 u12 12) u76 76) u106 106),(R (R (R Z4010 u12 12) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5201 u90 90),Z943,Z943⟩,⟨(R Z1893 u45 45),Z6366,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2951 121),Z7158,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,Z4528,Z295,Z295⟩,⟨(R u57 Z1245 57),(R Z5366 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R Z6756 u68 68),Z2067,Z2067⟩,⟨Z3323,Z7338,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R Z5523 u107 107),Z1553,Z1553⟩,⟨(R u63 Z2407 63),(R Z6874 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3566,(R (R Z7578 u24 24) u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4892 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1723,Z1723⟩,⟨(R Z2634 u52 52),Z7009,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3830,(R Z7743 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u87 87),(R Z5237 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u46 Z1939 46),(R (R Z6526 u24 24) u52 52),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3022 57),Z7211,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4599 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),Z5420,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2147 46),(R Z6789 u68 68),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4811 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1600 u87 87),(R Z5588 u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,⟨Z3619,Z7613,Z3619,Z3619⟩⟩,⟨⟨Z788,(R Z4945 u90 90),Z788,Z788⟩,⟨(R Z1762 u106 106),(R (R Z5807 u107 107) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,Z7061,Z2659,Z2659⟩,⟨Z3868,(R (R Z7764 u28 28) u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5273 u106 106) u117 117),Z1108,Z1108⟩,⟨Z1977,(R Z6702 u52 52),Z1977,Z1977⟩,⟨Z3104,(R Z7248 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z368 71),(R Z4715 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R Z5444 u106 106),Z1391,Z1391⟩,⟨Z2245,(R Z6821 u68 68),Z2245,Z2245⟩,⟨Z3430,(R Z7466 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1641,(R Z5639 u117 117),Z1641,Z1641⟩,⟨(R u57 Z2509 57),Z6924,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R (R Z7690 u24 24) u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z825 1),(R Z4981 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),(R (R Z5990 u28 28) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩,⟨(R (R Z3983 u12 12) u76 76),Z7798,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4431 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z5321 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z6735 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R Z7276 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4770 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5475 u107 107),Z1476,Z1476⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6845 u28 28) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3509,(R Z7526 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4857 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5710 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,(R Z6969 u52 52),Z2589,Z2589⟩,⟨Z3780,(R (R Z7716 u24 24) u52 52),Z3780,Z3780⟩⟩,⟨⟨Z882,(R (R Z5017 u106 106) u117 117),Z882,Z882⟩,⟨Z1845,Z6142,Z1845,Z1845⟩,⟨(R u63 Z2836 63),(R Z7131 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7851 u52 52),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4042 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5038 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,Z6202,Z1852,Z1852⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7136 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4455 u117 117),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5340 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z6741 u68 68),Z2024,Z2024⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7290 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4775 u12 12) u76 76) u107 107),Z436,Z436⟩,⟨(R Z1495 u125 125),(R Z5495 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6852 u68 68),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3519,Z7535,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4864 u12 12) u76 76) u106 106) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z5718 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6984 u24 24),Z2605,Z2605⟩,⟨Z3789,(R (R Z7728 u24 24) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4195,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5211,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u109 Z1902 109),Z6422,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2957 121),(R Z7168 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4554 u106 106) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R (R Z5377 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z6761 u68 68),Z2078,Z2078⟩,⟨Z3337,(R (R Z7360 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1562 63),Z5537,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6884,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),Z4923,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5772 u106 106),Z1735,Z1735⟩,⟨Z2643,Z7022,Z2643,Z2643⟩,⟨Z3840,(R Z7748 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4260 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5249 u107 107),Z1076,Z1076⟩,⟨Z1957,(R Z6554 u28 28),Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z7220,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4658 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨Z2194,(R Z6798 u68 68),Z2194,Z2194⟩,⟨Z3386,(R Z7436 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4820 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨Z2490,Z6900,Z2490,Z2490⟩,⟨Z3642,(R Z7632 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z804,(R Z4956 u106 106),Z804,Z804⟩,⟨Z1770,(R Z5848 u117 117),Z1770,Z1770⟩,⟨Z2664,Z7075,Z2664,Z2664⟩,⟨Z3883,Z7772,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4371,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R Z6720 u24 24) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,(R (R Z7255 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4738 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5454 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2254,(R (R Z6831 u24 24) u68 68),Z2254,Z2254⟩,⟨Z3447,Z7497,Z3447,Z3447⟩⟩,⟨⟨Z679,(R (R Z4842 u12 12) u76 76),Z679,Z679⟩,⟨Z1649,Z5656,Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6932,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R (R Z7696 u24 24) u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z6030,Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R Z7105 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3995 u12 12) u76 76),Z7812,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5047 u117 117),Z917,Z917⟩,⟨Z1861,Z6294,Z1861,Z1861⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7148,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4477 u107 107),Z288,Z288⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5346 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2044 56),(R Z6745 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),Z7303,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1499 u125 125),(R Z5511 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6858 u68 68),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3527,Z7548,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5734 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z6990 u24 24) u52 52),Z2611,Z2611⟩,⟨Z3806,(R Z7734 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4204,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5220,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1925,(R Z6498 u24 24),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7191 u24 24),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4571 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5388 u90 90) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),(R Z6772 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,Z7403,Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4802 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),(R Z5545 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u46 Z2458 46),Z6888,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3596,(R Z7593 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z758,Z4930,Z758,Z758⟩,⟨Z1744,(R (R Z5779 u106 106) u117 117),Z1744,Z1744⟩,⟨Z2647,(R Z7042 u24 24),Z2647,Z2647⟩,⟨Z3859,(R (R Z7752 u28 28) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4275 u90 90) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5261,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1966,Z6614,Z1966,Z1966⟩,⟨(R u121 Z3059 121),(R (R Z7238 u24 24) u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R Z5433 u106 106),Z1381,Z1381⟩,⟨Z2207,(R (R Z6804 u52 52) u68 68),Z2207,Z2207⟩,⟨Z3413,(R Z7444 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z646,(R (R Z4826 u12 12) u76 76),Z646,Z646⟩,⟨Z1633,(R Z5611 u106 106),Z1633,Z1633⟩,⟨Z2500,Z6910,Z2500,Z2500⟩,⟨Z3649,(R (R Z7641 u24 24) u52 52),Z3649,Z3649⟩⟩,⟨⟨Z808,Z4968,Z808,Z808⟩,⟨Z1790,(R Z5962 u68 68),Z1790,Z1790⟩,⟨Z2700,(R Z7085 u28 28),Z2700,Z2700⟩,⟨(R (R Z3895 u12 12) u76 76),Z7778,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4387 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1119,Z5301,Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z6725 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,Z7265,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5460 u117 117),Z1447,Z1447⟩,⟨(R Z2266 u12 12),(R (R (R Z6837 u24 24) u52 52) u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3472,(R Z7515 u24 24),Z3472,Z3472⟩⟩,⟨⟨Z684,(R (R Z4847 u12 12) u76 76),Z684,Z684⟩,⟨Z1653,(R Z5673 u107 107),Z1653,Z1653⟩,⟨(R Z2556 u117 117),Z6940,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3729,(R Z7708 u24 24),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),Z5006,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6102,Z1827,Z1827⟩,⟨Z2825,(R Z7121 u24 24),Z2825,Z2825⟩,⟨(R (R Z4004 u12 12) u76 76),Z7823,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4094,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z922 20),(R Z5195 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1869 u68 68),(R Z6342 u52 52),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u57 Z2946 57),Z7154,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R Z4515 u106 106),Z292,Z292⟩,⟨Z1235,(R (R Z5354 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2057,(R Z6749 u68 68),Z2057,Z2057⟩,⟨Z3317,Z7335,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1541 126),Z5516,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6865 u68 68),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3534,(R Z7559 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4887 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z6997 u28 28),Z2629,Z2629⟩,⟨Z3827,(R (R Z7739 u28 28) u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4218 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5228,Z1046,Z1046⟩,⟨(R u46 Z1933 46),(R Z6514 u24 24),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7204 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4583 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R Z5406 u90 90),Z1355,Z1355⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6785 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3373,(R Z7409 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z4807 u12 12) u76 76),Z599,Z599⟩,⟨Z1582,(R Z5568 u117 117),Z1582,Z1582⟩,⟨(R u46 Z2465 46),Z6892,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3615,Z7605,Z3615,Z3615⟩⟩,⟨⟨(R Z783 u12 12),(R Z4937 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1759 u106 106),(R (R Z5798 u107 107) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2655,Z7048,Z2655,Z2655⟩,⟨Z3863,(R (R Z7761 u28 28) u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4295 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5270 u106 106),Z1105,Z1105⟩,⟨(R Z1974 u110 110),(R Z6646 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7244 u24 24),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4695 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨Z2242,(R Z6814 u68 68),Z2242,Z2242⟩,⟨Z3425,(R (R Z7451 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4831 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1638,(R Z5634 u117 117),Z1638,Z1638⟩,⟨(R Z2504 u110 110),Z6920,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3663,Z7668,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),Z4973,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5978 u68 68),Z1797,Z1797⟩,⟨(R Z2716 u84 84),Z7092,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R Z3975 u12 12) u76 76),Z7791,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4422,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R (R Z5317 u90 90) u106 106),Z1125,Z1125⟩,⟨(R u71 Z2012 71),(R Z6732 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),Z7273,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5468 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6842 u28 28) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3501,(R Z7522 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z692,(R (R Z4853 u12 12) u76 76),Z692,Z692⟩,⟨Z1657,(R Z5678 u107 107),Z1657,Z1657⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6961 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3775,(R Z7713 u24 24),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z875 20),(R Z5014 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1836,(R Z6130 u28 28),Z1836,Z1836⟩,⟨(R u56 Z2832 56),(R Z7128 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R (R (R Z4011 u12 12) u76 76) u106 106),(R Z7832 u52 52),(R (R (R Z4011 u12 12) u76 76) u106 106),(R (R (R Z4011 u12 12) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5206 u90 90),Z958,Z958⟩,⟨Z1894,Z6374,Z1894,Z1894⟩,⟨(R u121 Z2952 121),(R Z7161 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨(R u57 Z1248 57),(R Z5371 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z6757 u68 68),Z2069,Z2069⟩,⟨Z3326,Z7339,Z3326,Z3326⟩⟩,⟨⟨Z493,(R (R (R Z4792 u12 12) u76 76) u90 90),Z493,Z493⟩,⟨Z1554,(R Z5528 u117 117),Z1554,Z1554⟩,⟨Z2408,(R (R Z6876 u52 52) u68 68),Z2408,Z2408⟩,⟨Z3568,(R Z7581 u24 24),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R (R Z5759 u106 106) u107 107),Z1724,Z1724⟩,⟨(R Z2635 u52 52),Z7010,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3832,(R Z7744 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4239 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5240,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u46 Z1942 46),(R Z6530 u24 24),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7213 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4603 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z5421 u106 106),Z1368,Z1368⟩,⟨(R u46 Z2149 46),(R (R Z6791 u52 52) u68 68),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩,⟨⟨Z626,(R (R Z4813 u12 12) u76 76),Z626,Z626⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5589 u107 107),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2485,Z6896,Z2485,Z2485⟩,⟨Z3620,Z7614,Z3620,Z3620⟩⟩,⟨⟨Z794,(R Z4946 u90 90),Z794,Z794⟩,⟨(R Z1763 u106 106),(R Z5839 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z7064,Z2660,Z2660⟩,⟨Z3875,(R Z7765 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R Z5275 u106 106),Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R Z6713 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3105,(R Z7249 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4734 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,(R Z5445 u107 107),Z1392,Z1392⟩,⟨Z2247,(R Z6822 u68 68),Z2247,Z2247⟩,⟨Z3441,Z7469,Z3441,Z3441⟩⟩,⟨⟨Z663,(R (R Z4836 u12 12) u76 76),Z663,Z663⟩,⟨Z1642,(R Z5643 u117 117),Z1642,Z1642⟩,⟨(R u57 Z2512 57),Z6925,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R (R Z7692 u24 24) u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z827 1),Z4984,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),(R Z5994 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7100,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),Z7799,(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5325 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z6737 u24 24) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z7277,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4771 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R Z5476 u107 107),Z1481,Z1481⟩,⟨(R u109 Z2332 109),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3510,(R Z7527 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5711 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z6975,Z2590,Z2590⟩,⟨Z3783,(R Z7717 u24 24),Z3783,Z3783⟩⟩,⟨⟨Z897,(R Z5019 u106 106),Z897,Z897⟩,⟨Z1846,Z6154,Z1846,Z1846⟩,⟨Z2838,(R Z7132 u28 28),Z2838,Z2838⟩,(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4054,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5040,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,Z6206,Z1855,Z1855⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7143 u52 52),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z269,Z4462,Z269,Z269⟩,⟨(R u7 Z1149 7),(R (R Z5342 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z6742 u68 68),Z2030,Z2030⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7297 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4777 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1496 u125 125),(R Z5504 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z6854 u52 52) u68 68),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3521,Z7542,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5720 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z6985 u24 24),Z2607,Z2607⟩,⟨Z3801,(R Z7729 u24 24),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4197,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R Z5212 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u109 Z1908 109),(R Z6442 u52 52),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2961 121),(R Z7170 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4555 u106 106) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),(R (R Z6762 u52 52) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3341,Z7378,Z3341,Z3341⟩⟩,⟨⟨Z519,(R (R Z4799 u12 12) u76 76),Z519,Z519⟩,⟨(R u63 Z1563 63),(R Z5538 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2454,Z6885,Z2454,Z2454⟩,⟨Z3591,(R Z7590 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,(R Z5774 u106 106),Z1738,Z1738⟩,⟨Z2644,Z7023,Z2644,Z2644⟩,⟨Z3841,(R Z7749 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4262 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5254 u117 117),Z1082,Z1082⟩,⟨Z1960,(R (R Z6562 u28 28) u52 52),Z1960,Z1960⟩,⟨(R u57 Z3034 57),Z7222,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z334,Z334⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨Z2196,(R Z6799 u68 68),Z2196,Z2196⟩,⟨Z3388,(R Z7437 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4821 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5603,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6904,Z2497,Z2497⟩,⟨Z3644,(R (R Z7633 u24 24) u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z805 u76 76),Z4959,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1773,(R Z5853 u117 117),Z1773,Z1773⟩,⟨Z2665,Z7078,Z2665,Z2665⟩,⟨Z3884,Z7773,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R Z5294 u117 117),Z1115,Z1115⟩,⟨(R u7 Z1992 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3116,Z7258,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4739 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5455 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R (R Z6832 u24 24) u68 68),Z2256,Z2256⟩,⟨Z3469,(R Z7501 u24 24),Z3469,Z3469⟩⟩,⟨⟨Z680,(R (R Z4843 u12 12) u76 76),Z680,Z680⟩,⟨Z1650,(R (R Z5663 u106 106) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2542 121),(R Z6936 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,(R (R Z7703 u24 24) u52 52),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6038,Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z7108 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7813 u52 52),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4068,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z918 20),(R Z5052 u117 117),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1866 u68 68),(R Z6306 u24 24),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z7149,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4479 u107 107),Z289,Z289⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5347 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2047 56),(R (R Z6746 u52 52) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R Z7309 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4782 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1530 126),(R Z5512 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6859 u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3528,(R Z7550 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5736,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,(R Z6993 u28 28),Z2612,Z2612⟩,⟨Z3809,(R Z7736 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5222,Z1023,Z1023⟩,⟨(R u46 Z1926 46),(R Z6502 u24 24),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7195,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4575 u106 106) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5397 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2083,(R Z6779 u68 68),Z2083,Z2083⟩,⟨Z3355,Z7404,Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4803 u12 12) u76 76) u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1571 63),(R (R Z5547 u106 106) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2459,Z6889,Z2459,Z2459⟩,⟨Z3611,(R Z7594 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z779 u12 12),Z4931,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1750,(R (R Z5784 u106 106) u117 117),Z1750,Z1750⟩,⟨Z2648,(R Z7043 u28 28),Z2648,Z2648⟩,⟨Z3860,(R Z7753 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4278 u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5264 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,(R Z6622 u52 52),Z1969,Z1969⟩,⟨Z3071,(R Z7240 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4679 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z5434 u107 107),Z1384,Z1384⟩,⟨Z2209,(R (R Z6808 u28 28) u68 68),Z2209,Z2209⟩,⟨Z3415,(R Z7445 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z652,(R (R Z4827 u12 12) u76 76),Z652,Z652⟩,⟨Z1634,(R (R Z5613 u106 106) u117 117),Z1634,Z1634⟩,⟨(R Z2501 u110 110),(R Z6915 u52 52),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3651,(R Z7644 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z809 u76 76),(R Z4969 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,(R Z5966 u68 68),Z1791,Z1791⟩,⟨Z2706,Z7088,Z2706,Z2706⟩,⟨Z3931,Z7779,Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z194,Z4403,Z194,Z194⟩,⟨Z1121,(R Z5303 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z6727 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,Z7267,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4744 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1461,(R (R Z5464 u106 106) u107 107),Z1461,Z1461⟩,⟨(R Z2268 u12 12),(R (R Z6839 u28 28) u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3475,(R Z7517 u24 24),Z3475,Z3475⟩⟩,⟨⟨Z686,(R (R (R Z4849 u12 12) u76 76) u106 106),Z686,Z686⟩,⟨Z1654,(R Z5674 u107 107),Z1654,Z1654⟩,⟨Z2560,Z6942,Z2560,Z2560⟩,⟨Z3752,(R Z7709 u24 24),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z856 65),Z5007,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6110,Z1829,Z1829⟩,⟨(R u56 Z2826 56),(R Z7123 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7825 u52 52),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z924 20),(R (R Z5198 u90 90) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1870 u68 68),(R Z6358 u24 24),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7155,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,(R Z4518 u107 107),Z293,Z293⟩,⟨(R u57 Z1239 57),(R Z5361 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,(R (R Z6753 u24 24) u68 68),Z2058,Z2058⟩,⟨Z3319,Z7336,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),Z5519,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6866 u68 68),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,(R Z7566 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4889 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5754 u106 106) u107 107),Z1712,Z1712⟩,⟨Z2632,(R (R Z6999 u28 28) u52 52),Z2632,Z2632⟩,⟨Z3828,(R Z7740 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z35,Z4226,Z35,Z35⟩,⟨Z1049,Z5229,Z1049,Z1049⟩,⟨(R u46 Z1935 46),(R Z6518 u24 24),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3020 57),Z7207,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4584 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z5413 u90 90) u117 117),Z1358,Z1358⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6786 u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3375,(R Z7412 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R Z4808 u12 12) u76 76),Z620,Z620⟩,⟨Z1585,Z5570,Z1585,Z1585⟩,⟨(R u46 Z2467 46),Z6893,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3616,Z7608,Z3616,Z3616⟩⟩,⟨⟨(R Z784 u12 12),(R Z4941 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1760 u106 106),(R Z5800 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2656,(R Z7058 u28 28),Z2656,Z2656⟩,⟨Z3864,(R Z7762 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4299 u90 90) u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1106,(R Z5271 u106 106),Z1106,Z1106⟩,⟨(R Z1975 u110 110),Z6690,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7245 u24 24),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨Z2243,(R (R Z6818 u24 24) u68 68),Z2243,Z2243⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4832 u12 12) u76 76),Z657,Z657⟩,⟨Z1639,Z5636,Z1639,Z1639⟩,⟨(R Z2506 u110 110),(R Z6921 u24 24),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3665,(R (R Z7688 u24 24) u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z817 1),(R Z4975 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),(R Z5982 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7093 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7796 u52 52),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4427,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R (R Z5318 u90 90) u107 107),Z1126,Z1126⟩,⟨(R u71 Z2013 71),(R Z6733 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3201 126),Z7274,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4749 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5469 u106 106) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z6843 u28 28) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3503,(R Z7523 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z695,(R (R Z4854 u12 12) u76 76),Z695,Z695⟩,⟨Z1658,(R Z5689 u117 117),Z1658,Z1658⟩,⟨(R (R Z2585 u54 54) u58 58),Z6964,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,(R Z7714 u24 24),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z877 20),(R Z5015 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1843 u52 52),Z6134,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7129 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨(R (R (R Z4012 u12 12) u76 76) u106 106),Z7843,(R (R (R Z4012 u12 12) u76 76) u106 106),(R (R (R Z4012 u12 12) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5208,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1895 u45 45),(R Z6394 u52 52),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2953 121),Z7163,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z297,Z4535,Z297,Z297⟩,⟨(R u121 Z1274 121),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R Z6758 u68 68),Z2071,Z2071⟩,⟨Z3328,Z7342,Z3328,Z3328⟩⟩,⟨⟨Z506,(R (R (R Z4793 u12 12) u76 76) u90 90),Z506,Z506⟩,⟨(R u63 Z1557 63),(R Z5532 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2423 u45 45),(R (R Z6879 u52 52) u68 68),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3570,(R Z7584 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4896 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z5768 u106 106),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z7017,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,(R Z7745 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5241,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1951,(R Z6538 u28 28),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7216 u24 24),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4607 u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R Z5422 u107 107),Z1369,Z1369⟩,⟨Z2151,(R (R Z6795 u24 24) u68 68),Z2151,Z2151⟩,⟨Z3382,Z7427,Z3382,Z3382⟩⟩,⟨⟨Z628,(R (R Z4814 u12 12) u76 76),Z628,Z628⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5594 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2487,Z6897,Z2487,Z2487⟩,⟨Z3633,(R Z7616 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z798,(R Z4947 u90 90),Z798,Z798⟩,⟨(R Z1764 u106 106),Z5841,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,(R Z7066 u52 52),Z2661,Z2661⟩,⟨Z3880,(R Z7767 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z5280 u107 107),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R Z6714 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3106,(R Z7250 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨Z2248,(R Z6823 u68 68),Z2248,Z2248⟩,⟨Z3443,(R Z7472 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4838 u12 12) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1643,(R Z5648 u117 117),Z1643,Z1643⟩,⟨(R u57 Z2515 57),Z6926,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3691,(R (R Z7693 u24 24) u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),Z4986,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z6002 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7102,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7801 u52 52),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5330 u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z6738 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3208 126),Z7283,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4772 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z5488,Z1484,Z1484⟩,⟨(R u109 Z2334 109),(R (R Z6847 u28 28) u68 68),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3512,(R (R Z7529 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4861 u12 12) u76 76) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5712 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z6976,Z2598,Z2598⟩,⟨Z3784,(R Z7723 u24 24),Z3784,Z3784⟩⟩,⟨⟨Z909,(R Z5024 u107 107),Z909,Z909⟩,⟨Z1847,Z6158,Z1847,Z1847⟩,⟨(R u63 Z2842 63),(R Z7133 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31666 ok31666)
