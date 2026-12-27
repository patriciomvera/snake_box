import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s20499 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1008892085552283676) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 126450951569492) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724066449) (lf 7969732118148251156512) (lf 114912724066449) (lf 114912724066449)) (lf 3260715)) (node (node (lf 7527046286980976582794) (lf 1026915280154820652) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957927) (lf 891803990382395400) (lf 101717107957927) (lf 101717107957927)) (node (lf 745557) (lf 130854233178222) (lf 745557) (lf 745557)) (lf 3391851)) (node (node (lf 100066162565254) (lf 8486340043499488362550) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953460897) (lf 8191020978444014092300) (lf 12953460897) (lf 12953460897)) (node (lf 61029808136231) (lf 1044949476315889738) (lf 61029808136231) (lf 61029808136231)) (lf 126452897726516)) (node (node (lf 14966579351) (lf 900825485704495168) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013061) (lf 7674737328758622568468) (lf 119311039013061) (lf 119311039013061)) (lf 8121147495) (lf 837755296490618908))) (node (node (node (lf 1335435) (lf 1116987273641361452) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 891789696731021320) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704818709) (lf 101166882258980) (lf 5704818709) (lf 5704818709)) (lf 3440955)) (node (node (lf 1695919) (lf 102261695397940) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 15570698248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054863) (lf 909834889216999492) (lf 6376054863) (lf 6376054863)) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 1026920777310175286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 828744804740546580) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 102263641784378)) (node (node (lf 1008911880453079184) (lf 8412697187890150195264) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927853687049044106) (lf 8191075027137100775446) (lf 927853687049044106) (lf 927853687049044106)) (lf 25233924184) (lf 7379535384781250838556))) (node (node (node (lf 11074183301) (lf 864785692227010604) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 127553281097736) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 891809494383247398) (lf 5973401685) (lf 5973401685)) (lf 3424585)) (node (node (lf 1812127763) (lf 1026930672914726964) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 936856480001851400) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958062288) (lf 999917876880851032) (lf 123709958062288) (lf 123709958062288)) (lf 112159246352395)) (node (node (lf 2214830101) (lf 8265006138411358617658) (lf 2214830101) (lf 2214830101)) (node (lf 56630687899719) (lf 7305649324896429572116) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 109960223342664)) (node (node (lf 8338730055520019054755) (lf 109958277005384) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968211596) (lf 972874286602321942) (lf 114362968211596) (lf 114362968211596)) (lf 3449251) (lf 8486367050803601473564))) (node (node (node (lf 106507) (lf 1035922479140995116) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 96767760924680) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 1044949473899970598) (lf 136904298930377) (lf 136904298930377)) (lf 3473751)) (node (node (lf 5704491029) (lf 7114244148) (lf 5704491029) (lf 5704491029)) (node (lf 105015911309471) (lf 127558247759880) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 1044946177378304068) (lf 55531981545509) (lf 55531981545509)) (lf 837764092583575563)) (node (node (lf 4228128799) (lf 1026922976333430842) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 972874286468104212) (lf 40136939708425) (lf 40136939708425)) (lf 3014736) (lf 123154362876000)) (node (node (lf 6912532515) (lf 123151745466452) (lf 6912532515) (lf 6912532515)) (node (lf 13893198023) (lf 8191291199919214952470) (lf 13893198023) (lf 13893198023)) (lf 3277079) (lf 981870486714220572)))) (node (node (node (node (lf 548883) (lf 1035913683316555804) (lf 548883) (lf 548883)) (node (lf 6862972516324592599178) (lf 1035951066443415638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322158224) (lf 7969741125347505913888) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440941)) (node (node (lf 1187975) (lf 1116987273641803820) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 96768432095240) (lf 101717107859607) (lf 101717107859607)) (node (lf 794701) (lf 936857585956028486) (lf 794701) (lf 794701)) (lf 3285391)) (node (node (lf 5972877333) (lf 864791189785149494) (lf 5972877333) (lf 5972877333)) (node (lf 5033730115) (lf 828753600296828940) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012120989734) (lf 1044957173836922968) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 136348502523956)) (node (node (lf 53330676293661) (lf 105558888316992) (lf 53330676293661) (lf 53330676293661)) (node (lf 8560262142083443769540) (lf 7969930269934786052116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 974935) (lf 85767678754844))) (node (node (node (lf 1597603) (lf 8043600165833586163756) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 720657306387382280) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 936845490522816548) (lf 48934106488855) (lf 48934106488855)) (lf 3375425)) (node (node (lf 2214731789) (lf 105558753935412) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 111063023042568) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 1071964475802632260) (lf 123160269275294) (lf 123160269275294)) (lf 3539321)) (node (node (lf 102814874558611) (lf 1026920777310191670) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 7969669061156398088212) (lf 55531042054213) (lf 55531042054213)) (lf 8781695141208057757862) (lf 900825487919087680)) (node (node (lf 2886000675) (lf 1008911876761583680) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 828752501456273430) (lf 44535388921869) (lf 44535388921869)) (lf 136904835801273) (lf 8043618171436002656284))) (node (node (node (lf 1105927) (lf 9150449846254446313516) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 96767089754120) (lf 16040452263) (lf 16040452263)) (node (lf 5973401673) (lf 855785095410728998) (lf 5973401673) (lf 5973401673)) (lf 3293515)) (node (node (lf 10134659219) (lf 1026932871938015284) (lf 10134659219) (lf 10134659219)) (node (lf 1581229) (lf 936857579513495560) (lf 1581229) (lf 1581229)) (node (lf 123709555343520) (lf 1071978769453793374) (lf 123709555343520) (lf 123709555343520)) (lf 85770967089180)) (node (node (lf 88521223397525) (lf 900822185693216826) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 1044925283435839508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 125353386082388)) (node (node (lf 6778363941) (lf 1117002666804428872) (lf 6778363941) (lf 6778363941)) (node (lf 6376005711) (lf 855785094336987158) (lf 6376005711) (lf 6376005711)) (lf 3178765) (lf 900805693153017884))) (node (node (node (lf 1155211) (lf 1026915279752052780) (lf 1155211) (lf 1155211)) (node (lf 837769598262853778) (lf 936836688792256520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354476007624) (lf 101166882308138) (lf 136354476007624) (lf 136354476007624)) (lf 3277151)) (node (node (lf 85771907383428) (lf 123152416636980) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299262110) (lf 5903624713299868942348) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603336999258325028) (lf 1044953873959813188) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94563637493771)) (node (node (lf 6375596059) (lf 1035930175722405946) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 891813891221798932) (lf 48933703852101) (lf 48933703852101)) (lf 811059) (lf 774704901304713244)) (node (node (lf 127005875298467) (lf 136347495612500) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1044957169407737878) (lf 16040714439) (lf 16040714439)) (lf 3277083) (lf 85769021194268)))) (node (node (node (node (lf 1138821) (lf 837764092583641132) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 8412724223781565628506) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107603027) (lf 127555161292832) (lf 6107603027) (lf 6107603027)) (lf 3424565)) (node (node (lf 1302667) (lf 100061329932340) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 972870983906312200) (lf 105015642841239) (lf 105015642841239)) (node (lf 630813) (lf 972891880533196880) (lf 630813) (lf 630813)) (lf 3457393)) (node (node (lf 2214764553) (lf 864791191127326774) (lf 2214764553) (lf 2214764553)) (node (lf 13356277955) (lf 891813890684928012) (lf 13356277955) (lf 13356277955)) (lf 135805726957799) (lf 100064618528822)) (node (node (lf 123705863954589) (lf 1035933474257272896) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044953874766045380) (lf 1044953870738587668) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 7986667575) (lf 1035913683047710748))) (node (node (node (lf 4630585349) (lf 837764094328520748) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 101165002031112) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 972878685588357156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522881)) (node (node (lf 5436088337) (lf 1026926274868150324) (lf 5436088337) (lf 5436088337)) (node (lf 34638576050203) (lf 15570763784) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 999907981276201030) (lf 53332690018385) (lf 53332690018385)) (lf 3359103)) (node (node (lf 6862900449933387776138) (lf 8486484158687564480566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840344261) (lf 6051252713483388846100) (lf 125907840344261) (lf 125907840344261)) (lf 136904835916005) (lf 105562176667712)) (node (node (lf 11476967587) (lf 9150620994035402981440) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 828753600967917590) (lf 114912724082885) (lf 114912724082885)) (lf 1121531562716496056) (lf 9150422815860589019164))) (node (node (node (lf 581639) (lf 900814490588217388) (lf 581639) (lf 581639)) (node (lf 97318457409680) (lf 891795194289242120) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510288981) (lf 936849888703545382) (lf 6510288981) (lf 6510288981)) (lf 3342673)) (node (node (lf 10403111059) (lf 119852807913524) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 972888576092618760) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1044942878440718398) (lf 7181492323) (lf 7181492323)) (lf 864776894657298443)) (node (node (lf 88521223348365) (lf 900822187169611834) (lf 88521223348365) (lf 88521223348365)) (node (lf 927851487757353094) (lf 7674593213570546450452) (lf 927851487757353094) (lf 927851487757353094)) (lf 7449960551) (lf 136348502523988)) (node (node (lf 125905692565637) (lf 1117002666804592712) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 999900282413105174) (lf 7449731147) (lf 7449731147)) (lf 3162383) (lf 900805694495195164))) (node (node (node (lf 42334217805837) (lf 8412697176895033917484) (lf 42334217805837) (lf 42334217805837)) (node (lf 169328347742228) (lf 747687700647411720) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066955) (lf 7674728333653995716650) (lf 122610245066955) (lf 122610245066955)) (lf 3391845)) (node (node (lf 10470203524) (lf 126450951569460) (lf 10470203524) (lf 10470203524)) (node (lf 175926223028256) (lf 792714907673067532) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 7969930297422576746566) (lf 128108474179749) (lf 128108474179749)) (lf 102263909990452)) (node (node (lf 10805829787) (lf 9150620990736868098106) (lf 10805829787) (lf 10805829787)) (node (lf 12101460473106039095304) (lf 999900282278887444) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 2023635) (lf 774704903452196892)) (node (node (lf 1035927981061849222) (lf 119853881704532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465225) (lf 882806692369694746) (lf 5436465225) (lf 5436465225)) (lf 3260711) (lf 1035913683047989276)))) (node (node (node (node (lf 1204359) (lf 94563771777068) (lf 1204359) (lf 1204359)) (node (lf 164929764409380) (lf 1117019159479009382) (lf 164929764409380) (lf 164929764409380)) (node (lf 14698569875) (lf 999900283084193824) (lf 14698569875) (lf 14698569875)) (lf 3408183)) (node (node (lf 1433735) (lf 900822184887795764) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 108863462883336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338139) (lf 972881985465417790) (lf 6510338139) (lf 6510338139)) (lf 3391859)) (node (node (lf 1261056275651919880) (lf 8043699250522946633782) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13624729795) (lf 5903633724897170210836) (lf 13624729795) (lf 13624729795)) (lf 135805324288167) (lf 918836587893719098)) (node (node (lf 864779649745649808) (lf 1035933474257289280) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 792721505414021142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2039929) (lf 819740899725983772))) (node (node (node (lf 2483200005) (lf 8412553061706957799468) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 909808493555515400) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 8191327236412815376420) (lf 1777753) (lf 1777753)) (lf 3211591)) (node (node (lf 11879587985) (lf 109956800512052) (lf 11879587985) (lf 11879587985)) (node (lf 1414162721943142426) (lf 999903577189629960) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179345) (lf 127556906319946) (lf 123710025179345) (lf 123710025179345)) (lf 3473791)) (node (node (lf 1286173) (lf 7527136375461634375738) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 7969714097152671875092) (lf 918844288368394372) (lf 918844288368394372)) (lf 136355080093924) (lf 109960223162440)) (node (node (lf 12013854883) (lf 981894675970031688) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260804) (lf 792727002972241942) (lf 114362968260804) (lf 114362968260804)) (lf 210014640652350) (lf 864776896133988380))) (node (node (node (lf 73733) (lf 94563772039212) (lf 73733) (lf 73733)) (node (lf 3691421747) (lf 127553415331848) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 1071957877524906022) (lf 6510288969) (lf 6510288969)) (lf 3539285)) (node (node (lf 14161240211) (lf 7114227764) (lf 14161240211) (lf 14161240211)) (node (lf 4362592287) (lf 127557308121096) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 7969885260326791331908) (lf 15504007363) (lf 15504007363)) (lf 85770967367708)) (node (node (lf 720662262378037388) (lf 918836585679126586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 828755799856988180) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407076245678) (lf 126452897726550)) (node (node (lf 1026915284114751620) (lf 112157300260940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 7674728322658879438870) (lf 14027448523) (lf 14027448523)) (lf 3293455) (lf 8265060165114212745244))) (node (node (node (lf 112711552835717) (lf 8412724198492798189612) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 127554354970632) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 108864000622662) (lf 122060489244826) (lf 122060489244826)) (lf 3359079)) (node (node (lf 5838921751) (lf 837769591886659638) (lf 5838921751) (lf 5838921751)) (node (lf 106115691389089) (lf 7305577262904345001996) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909249589412) (lf 1044953874094030918) (lf 125909249589412) (lf 125909249589412)) (lf 9060384820)) (node (node (lf 10671579287) (lf 900825484362317888) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147973) (lf 7305793440084505690132) (lf 128106595147973) (lf 128106595147973)) (lf 1728691) (lf 8486276978811053899804)) (node (node (lf 19864535076) (lf 123152416637012) (lf 19864535076) (lf 19864535076)) (node (lf 101553310987325458780586000) (lf 1044942876024799258) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3424553) (lf 981870487788011548))))) (node (node (node (node (node (lf 286731) (lf 9150593952646429409308) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1117019159478976596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 792724804620042272) (lf 123709085556881) (lf 123709085556881)) (lf 3309867)) (node (node (lf 253969) (lf 9150611975841031946284) (lf 253969) (lf 253969)) (node (lf 101717107957911) (lf 972868784883023880) (lf 101717107957911) (lf 101717107957911)) (node (lf 745549) (lf 891820490170613828) (lf 745549) (lf 745549)) (lf 3441003)) (node (node (lf 819742003734659206) (lf 837769593363054646) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288670369) (lf 1044916486805815308) (lf 106115288670369) (lf 106115288670369)) (node (lf 65427854647335) (lf 8191327260602071187536) (lf 65427854647335) (lf 65427854647335)) (lf 7113965575)) (node (node (lf 14966841503) (lf 9150485886046581620800) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035269) (lf 7969885233938512265236) (lf 128107132035269) (lf 128107132035269)) (lf 8121147479) (lf 864776894657495068))) (node (node (node (lf 1597579) (lf 7379517379178834346028) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 127552744161288) (lf 11611234469) (lf 11611234469)) (node (lf 12544182333624451366932) (lf 882802294994272292) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3473723)) (node (node (lf 7600842271574581133446) (lf 1116994970222805044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 104465953177608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 936856486981271620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3449251)) (node (node (lf 85232590957989897477251082) (lf 1035927976699134006) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 7010438369321756573716) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 1008908580172857402)) (node (node (lf 1008911880453062800) (lf 8486484164185122619456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982089117834) (lf 1044923084546768918) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905775456473) (lf 7527109337371195686940))) (node (node (node (lf 13221666949) (lf 8043645201829859950636) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 1071938082556772360) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 972874287676063782) (lf 66526963769431) (lf 66526963769431)) (lf 3457353)) (node (node (lf 3422740499) (lf 1035937872303685684) (lf 3422740499) (lf 3422740499)) (node (lf 1581243) (lf 972885277557686280) (lf 1581243) (lf 1581243)) (node (lf 1013431976446263456) (lf 127557845844056) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 9060401163)) (node (node (lf 2214830093) (lf 8412580091001303466042) (lf 2214830093) (lf 2214830093)) (node (lf 56630687883331) (lf 7674584206371291693076) (lf 56630687883331) (lf 56630687883331)) (lf 1630363545429098570) (lf 1117002667811340360)) (node (node (lf 1351717) (lf 1117002666804412488) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 999895884366594070) (lf 1695823) (lf 1695823)) (lf 3482023) (lf 9150449837458353291292))) (node (node (node (lf 221195) (lf 94565114216492) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 101165807435784) (lf 12282388627) (lf 12282388627)) (node (lf 15034163400) (lf 8191327237512327004198) (lf 15034163400) (lf 15034163400)) (lf 3490135)) (node (node (lf 5704687637) (lf 1026940568519524404) (lf 5704687637) (lf 5704687637)) (node (lf 7084410014100092207262) (lf 130857453862920) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848542276) (lf 7969930296323065118788) (lf 195719848542276) (lf 195719848542276)) (lf 837764098019508268)) (node (node (lf 6375612447) (lf 1035930175722389562) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 127555161194516) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 1117015861950873696)) (node (node (lf 6912598055) (lf 125351037157460) (lf 6912598055) (lf 6912598055)) (node (lf 14966972619) (lf 1044949472826228758) (lf 14966972619) (lf 14966972619)) (lf 3293463) (lf 1008892084881096732)))) (node (node (node (node (lf 548899) (lf 9150620974244193681436) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 1117015860944044118) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229187940496) (lf 101166882226208) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3457325)) (node (node (lf 1302673) (lf 864791188308672564) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 101166478606344) (lf 135802102669479) (lf 135802102669479)) (node (lf 794653) (lf 972886382975057990) (lf 794653) (lf 794653)) (lf 3375473)) (node (node (lf 2214780937) (lf 8043645207327418089526) (lf 2214780937) (lf 2214780937)) (node (lf 5033746499) (lf 101166882062348) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1071984269159415896) (lf 131407277777123) (lf 131407277777123)) (lf 864791193073483830)) (node (node (lf 4362346513) (lf 981890277923520576) (lf 4362346513) (lf 4362346513)) (node (lf 972891882211819716) (lf 1044949472692011028) (lf 972891882211819716) (lf 972891882211819716)) (lf 974903) (lf 981870486713958428))) (node (node (node (lf 7158066364012550996100) (lf 8412535047308448284716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 738671705165299720) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 972874287541846052) (lf 47834326425623) (lf 47834326425623)) (lf 3408193)) (node (node (lf 5435957261) (lf 105558888153140) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 114361557975048) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610177917086) (lf 909835988728627270) (lf 122610177917086) (lf 122610177917086)) (lf 3187075)) (node (node (lf 120407060603027) (lf 1035927976699150390) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 8191029990041315360788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076843046387410583718) (lf 105562176651328)) (node (node (lf 3422871587) (lf 8486529200181396406336) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 7674584207470803320854) (lf 42336231399437) (lf 42336231399437)) (lf 136905708339416) (lf 8264979100320919928860))) (node (node (node (lf 73735) (lf 900814489111822380) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 101165136265224) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 882806693175001126) (lf 8120901719) (lf 8120901719)) (lf 3178833)) (node (node (lf 10403094675) (lf 112157300195380) (lf 10403094675) (lf 10403094675)) (node (lf 1581213) (lf 972886377069330440) (lf 1581213) (lf 1581213)) (node (lf 1859683) (lf 130857454469230) (lf 1859683) (lf 1859683)) (lf 85765396856843)) (node (node (lf 88521223397517) (lf 900822185827434554) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 792724803814735892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449960551) (lf 126452897726548)) (node (node (lf 6778429477) (lf 9150593976835685220424) (lf 6778429477) (lf 6778429477)) (node (lf 7449747535) (lf 891813891356016662) (lf 7449747535) (lf 7449747535)) (lf 3195149) (lf 8043681221830785957916))) (node (node (node (lf 1269899) (lf 1035922479141011500) (lf 1269899) (lf 1269899)) (node (lf 169328347856932) (lf 972865486348091400) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354476007624) (lf 972874287944499242) (lf 136354476007624) (lf 136354476007624)) (lf 3318163)) (node (node (lf 10470203538) (lf 1035953265466703924) (lf 10470203538) (lf 10470203538)) (node (lf 864796144030826654) (lf 6051198665889813790732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848296484) (lf 8781623064364780814404) (lf 195719848296484) (lf 195719848296484)) (lf 94567060389932)) (node (node (lf 4228112407) (lf 981886980462428218) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 909828289731313684) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 6862963500321660567580)) (node (node (lf 127005875364007) (lf 1008926169741606996) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 1071984264730230806) (lf 16040845519) (lf 16040845519)) (lf 3522845) (lf 1116978477548601372)))) (node (node (node (node (lf 1204357) (lf 864785690750517292) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8486529214475047567450) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 891813892027105312) (lf 6107619411) (lf 6107619411)) (lf 3473717)) (node (node (lf 1433739) (lf 981884780365135924) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 127554757672968) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366270349736509468) (lf 130857454403694) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3482023)) (node (node (lf 5972959253) (lf 900819986669961270) (lf 5972959253) (lf 5972959253)) (node (lf 13624713411) (lf 936849886958714892) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 1008906381149601846)) (node (node (lf 123708011454623) (lf 105560230494272) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 8781623037976501747732) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 85769020932124))) (node (node (node (lf 1409392645) (lf 837764094462738476) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 855765297221763080) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 127555698196516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567)) (node (node (lf 10805715085) (lf 1035933474257109044) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 130854232637448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 127556637884486) (lf 53332690018337) (lf 53332690018337)) (lf 3383707)) (node (node (lf 8043492070650799079562) (lf 981884781439172662) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571875973) (lf 828750302298767380) (lf 125907571875973) (lf 125907571875973)) (lf 128108608659657) (lf 1008911878707740736)) (node (node (lf 12013838499) (lf 1116998268758081600) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 7674593214670058078230) (lf 114912724082829) (lf 114912724082829)) (lf 136904768684216) (lf 7379562406379015110684))) (node (node (node (lf 1237127) (lf 9150485875051465343020) (lf 1237127) (lf 1237127)) (node (lf 105564995960976) (lf 936831191234035720) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426865737) (lf 972878685722574886) (lf 66526426865737) (lf 66526426865737)) (lf 3391829)) (node (node (lf 12013723795) (lf 123151745450036) (lf 12013723795) (lf 12013723795)) (node (lf 4362592315) (lf 127556905418760) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1044949475510583358) (lf 15504023779) (lf 15504023779)) (lf 900805696709787676)) (node (node (lf 10805813397) (lf 9150485882748046737466) (lf 10805813397) (lf 10805813397)) (node (lf 8486430125394151096454) (lf 7969741118750436147220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040902862) (lf 119855827861590)) (node (node (lf 94569074278532) (lf 981896874993287244) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 127555698081814) (lf 6375989319) (lf 6375989319)) (lf 3211535) (lf 9150485866255372320796))) (node (node (node (lf 80999653353768227677749252) (lf 8486484153190006341676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 96768029392904) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 7969876238833885413418) (lf 122610245001371) (lf 122610245001371)) (lf 3424613)) (node (node (lf 1237015) (lf 1117019159478976564) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 828743704692031500) (lf 175926223028256) (lf 175926223028256)) (node (lf 127558718603460) (lf 8191291226307494019142) (lf 127558718603460) (lf 127558718603460)) (lf 105562176487476)) (node (node (lf 10805829783) (lf 1116994970223198266) (lf 10805829783) (lf 10805829783)) (node (lf 12101460473106039078920) (lf 127555698065428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2023603) (lf 8043555121041219354652)) (node (node (lf 1035927981531652230) (lf 1117012562409111636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436448841) (lf 891813891624452122) (lf 5436448841) (lf 5436448841)) (lf 3309863) (lf 8265123215508996046876)))) (node (node (node (node (lf 1335431) (lf 981879282806980652) (lf 1335431) (lf 1335431)) (node (lf 164929764409356) (lf 666609712007053320) (lf 164929764409356) (lf 164929764409356)) (node (lf 119860928987282) (lf 8191327234213792120864) (lf 119860928987282) (lf 119860928987282)) (lf 3424567)) (node (node (lf 1695879) (lf 102260219002932) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 111062486171656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 127556101013566) (lf 6510338135) (lf 6510338135)) (lf 3252619)) (node (node (lf 1261056276323008520) (lf 100061330178102) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14161600707) (lf 6051207677487115059220) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 102263641767994)) (node (node (lf 1008894837821505680) (lf 105560230510656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410416455883) (lf 828750302432985110) (lf 120410416455883) (lf 120410416455883)) (lf 206716307161176) (lf 8043600157037493141532))) (node (node (node (lf 10000375941) (lf 9150422824656682041388) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 936830091722391560) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1071984265669754916) (lf 53332287348821) (lf 53332287348821)) (lf 3227975)) (node (node (lf 14027071633) (lf 109956934729780) (lf 14027071633) (lf 14027071633)) (node (lf 12819325099) (lf 127556100014088) (lf 12819325099) (lf 12819325099)) (node (lf 123710025179297) (lf 972891881070067792) (lf 123710025179297) (lf 123710025179297)) (lf 3506559)) (node (node (lf 18143888236557) (lf 864793388674187322) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 1044923084412551188) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108541542600) (lf 109960223178824)) (node (node (lf 15235080355) (lf 1008916274136907848) (lf 15235080355) (lf 15235080355)) (node (lf 936861435992506508) (lf 101166882144278) (lf 936861435992506508) (lf 936861435992506508)) (lf 210014640521278) (lf 8043645193033766928412))) (node (node (node (lf 139273) (lf 981879282807242796) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 96767358222344) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 7674728331454972461094) (lf 8120967257) (lf 8120967257)) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 136347495596084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 999917870841004040) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 1044943978355015748) (lf 15504007331) (lf 15504007331)) (lf 85769020735499)) (node (node (lf 1302559) (lf 102260353433658) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 101166882127892) (lf 1646665) (lf 1646665)) (lf 131407076245678) (lf 136348502523990)) (node (node (lf 125355869642884) (lf 8486529206778466173004) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448519) (lf 7969885235038023893014) (lf 14027448519) (lf 14027448519)) (lf 3326223) (lf 8486421093999130017820))) (node (node (node (lf 6346382602072256233604) (lf 8486511174787770613804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 96768163627016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 114361558761552) (lf 122060489179290) (lf 122060489179290)) (lf 3424615)) (node (node (lf 84023517546408279781031942) (lf 837769592020877366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691323553) (lf 7453151215494289850380) (lf 106115691323553) (lf 106115691323553)) (node (lf 127558718357668) (lf 8781623065464292442182) (lf 127558718357668) (lf 127558718357668)) (lf 5637570571)) (node (node (lf 12819095707) (lf 8043681241621995257920) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013063) (lf 7674728321559367811092) (lf 119311039013063) (lf 119311039013063)) (lf 135255098540210) (lf 774704904928591900)) (node (node (lf 19864535048) (lf 1117015860944044116) (lf 19864535048) (lf 19864535048)) (node (lf 114912858317001) (lf 1044949473094664218) (lf 114912858317001) (lf 114912858317001)) (lf 3457321) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 548875) (lf 8486529180390187106332) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 136347495776340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322191048) (lf 828753601639006240) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3375405)) (node (node (lf 81605370723245044590002182) (lf 1035922479409578028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 999890383049900040) (lf 105015777091751) (lf 105015777091751)) (node (lf 745501) (lf 936856486444400708) (lf 745501) (lf 745501)) (lf 3457387)) (node (node (lf 2214780949) (lf 7379562420672666271798) (lf 2214780949) (lf 2214780949)) (node (lf 869299194036617376) (lf 8781316788803793485836) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012121219142) (lf 1044953874765119568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 7113965579)) (node (node (lf 1318945) (lf 918839882737614912) (lf 1318945) (lf 1318945)) (node (lf 128107668906181) (lf 8191246162823429537812) (lf 128107668906181) (lf 128107668906181)) (lf 8121147447) (lf 900805692213329948))) (node (node (node (lf 1335443) (lf 819749695819005996) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 675621309442588680) (lf 11879686309) (lf 11879686309)) (node (lf 52232775721031) (lf 891809494249029668) (lf 52232775721031) (lf 52232775721031)) (lf 3522875)) (node (node (lf 1187857) (lf 900825483422728244) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 107764488110088) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708908190) (lf 972885284000301124) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473785)) (node (node (lf 85232590957989897410068490) (lf 100062672355382) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 7305586274501646270484) (lf 46734412161093) (lf 46734412161093)) (lf 9076870068535266394310) (lf 102261695397899)) (node (node (lf 2617548835) (lf 981890278997311552) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 6125057705276382412822) (lf 1679437) (lf 1679437)) (lf 136905775456441) (lf 837755298235498524))) (node (node (node (lf 13221798021) (lf 8265006130714777223212) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 720658405899026440) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 127555161341990) (lf 6510288983) (lf 6510288983)) (lf 3162443)) (node (node (lf 5570224147) (lf 109958276907060) (lf 5570224147) (lf 5570224147)) (node (lf 1532077) (lf 127556502716424) (lf 1532077) (lf 1532077)) (node (lf 123709958062240) (lf 1071975470918910040) (lf 123709958062240) (lf 123709958062240)) (lf 774704906874748956)) (node (node (lf 1946329101) (lf 8486367067296275890234) (lf 1946329101) (lf 1946329101)) (node (lf 98530627489893313900199942) (lf 7969732111551181389844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630363545429098538) (lf 9060401236)) (node (node (lf 6778298403) (lf 1008916274136924232) (lf 6778298403) (lf 6778298403)) (node (lf 5436465227) (lf 127555161210902) (lf 5436465227) (lf 5436465227)) (lf 3514795) (lf 7527172387765978988572))) (node (node (node (lf 352267) (lf 1116987273641623596) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 882793492458504200) (lf 12550824099) (lf 12550824099)) (node (lf 16644833497) (lf 1044957170481479718) (lf 16644833497) (lf 16644833497)) (lf 3178841)) (node (node (lf 46732801187861) (lf 1035947767908483124) (lf 46732801187861) (lf 46732801187861)) (node (lf 864796144299327662) (lf 5534689831825006821388) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 195719848542244) (lf 1044949475913236548) (lf 195719848542244) (lf 195719848542244)) (lf 864785695783780396)) (node (node (lf 2080595991) (lf 102261695610938) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 855785094202769428) (lf 44535120453641) (lf 44535120453641)) (lf 974899) (lf 1117018060974129252)) (node (node (lf 6912663591) (lf 126450683002964) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 8191327228716233981974) (lf 16040714443) (lf 16040714443)) (lf 3424537) (lf 1026906483659014172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548781596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199746654346) (lf 1035953265466703958) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728595) (lf 891809493980594208) (lf 1728595) (lf 1728595)) (lf 3375413)) (node (node (lf 1433745) (lf 900819985864507444) (lf 1433745) (lf 1433745)) (node (lf 135802102669463) (lf 882798990016725000) (lf 135802102669463) (lf 135802102669463)) (node (lf 696397) (lf 127556637818950) (lf 696397) (lf 696397)) (lf 3408241)) (node (node (lf 5972959255) (lf 8412580088802280210486) (lf 5972959255) (lf 5972959255)) (node (lf 5570617411) (lf 972874285931233292) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 1071984269562069086) (lf 128108608643271) (lf 128108608643271)) (lf 900819990092513334)) (node (node (lf 6510092321) (lf 1008911876090396736) (lf 6510092321) (lf 6510092321)) (node (lf 1044949476249747652) (lf 8781587009179482718228) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986798679) (lf 1008892084880834588))) (node (node (node (lf 872488965) (lf 819749697295401004) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 747678904554258440) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 127555161325604) (lf 52232641372183) (lf 52232641372183)) (lf 3440961)) (node (node (lf 2214731785) (lf 981890277923356724) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 118759604551688) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 936857586492899398) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 120409073885339) (lf 1116992771199778870) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571876035) (lf 1044917586854330388) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266164902) (lf 105558753935371)) (node (node (lf 6644097059) (lf 1026926275271098432) (lf 6644097059) (lf 6644097059)) (node (lf 44535388872717) (lf 7969732112650693017622) (lf 44535388872717) (lf 44535388872717)) (lf 136905708339384) (lf 8412553052910864777244))) (node (node (node (lf 188423) (lf 900814489246040108) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 855766396733407240) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 891813892429758502) (lf 53332287332425) (lf 53332287332425)) (lf 3211601)) (node (node (lf 12013707411) (lf 1117004865827602484) (lf 12013707411) (lf 12013707411)) (node (lf 1417373) (lf 999907975236206600) (lf 1417373) (lf 1417373)) (node (lf 6913040483) (lf 7674728344649111994430) (lf 6913040483) (lf 6913040483)) (lf 837755296490422283)) (node (node (lf 10805813403) (lf 8412616119798322495546) (lf 10805813403) (lf 10805813403)) (node (lf 127007083520195) (lf 828753600833699860) (lf 127007083520195) (lf 127007083520195)) (lf 909419) (lf 7114227723)) (node (node (lf 55528894341157) (lf 1026930673317609544) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 936849887629803542) (lf 5302214727) (lf 5302214727)) (lf 3293453) (lf 8412616103305648078876))) (node (node (node (lf 1400971) (lf 94565114232876) (lf 1400971) (lf 1400971)) (node (lf 169328347856916) (lf 999887084514967560) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 127555161374762) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 10000416900) (lf 125351439925300) (lf 10000416900) (lf 10000416900)) (node (lf 1581121) (lf 6124985642184786214924) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 1044957172494745668) (lf 128108474425541) (lf 128108474425541)) (lf 100064618266676)) (node (node (lf 6375596055) (lf 1008908578226700346) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 936849887495585812) (lf 48933166948361) (lf 48933166948361)) (lf 1666396739890462770) (lf 7379472334386467536924)) (node (node (lf 819750800901554310) (lf 1026940568519524436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092566125297862) (lf 828753601236353050) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211559) (lf 981870486714236956)))) (node (node (node (node (lf 1335429) (lf 900814488306352172) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1117012562409242714) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 936849888300892192) (lf 5839151123) (lf 5839151123)) (lf 3522869)) (node (node (lf 1695883) (lf 1026920777309929524) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 12349472776) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 882809992917844030) (lf 1826911) (lf 1826911)) (lf 3539313)) (node (node (lf 5972860937) (lf 900819988146356278) (lf 5972860937) (lf 5972860937)) (node (lf 14161584323) (lf 127555697999884) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 1035927978913873974)) (node (node (lf 123705863938193) (lf 1116998268757901376) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 1044957169273520148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130743) (lf 1116978477548339228))) (node (node (node (lf 2483134469) (lf 8043618180232095678508) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 882786895388639240) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 7969930278730879074340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178821)) (node (node (lf 11879456909) (lf 105560230330420) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 882809985133166600) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 1071965575314260038) (lf 53332689952801) (lf 53332689952801)) (lf 3408255)) (node (node (lf 8043618172539944263818) (lf 8412724203990356328502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840311429) (lf 7010483405318030360596) (lf 125907840311429) (lf 125907840311429)) (lf 136904835915977) (lf 1035933476472012864)) (node (node (lf 15235063971) (lf 918844280784126024) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 7969741119849947774998) (lf 112713566560397) (lf 112713566560397)) (lf 7449862207) (lf 7527136358968959959068))) (node (node (node (lf 1368199) (lf 918828887621337132) (lf 1368199) (lf 1368199)) (node (lf 105564995944592) (lf 972859988789870600) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973385289) (lf 999900283486847014) (lf 5973385289) (lf 5973385289)) (lf 3473749)) (node (node (lf 14161207443) (lf 125351037141044) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 972891874627551240) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 1044953873557159998) (lf 15369789635) (lf 15369789635)) (lf 85770967351324)) (node (node (lf 10805813389) (lf 918836584202731578) (lf 10805813389) (lf 10805813389)) (node (lf 1035937878814244998) (lf 8191102047635353419796) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040902830) (lf 123154362794070)) (node (node (lf 125355869642914) (lf 1008918473160163404) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 1071957876451164182) (lf 7449731143) (lf 7449731143)) (lf 3244303) (lf 918820091528314908))) (node (node (node (lf 81000833945388945089052676) (lf 981879283881033772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 101166075904008) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 104465954111550) (lf 120410684874907) (lf 120410684874907)) (lf 3457381)) (node (node (lf 5838659603) (lf 136347495776308) (lf 5838659603) (lf 5838659603)) (node (lf 21475368992) (lf 7010429357724455305228) (lf 21475368992) (lf 21475368992)) (node (lf 127558718603428) (lf 1044949476047454278) (lf 127558718603428) (lf 127558718603428)) (lf 105557411659787)) (node (node (lf 12819112095) (lf 7527172407557188288576) (lf 12819112095) (lf 12819112095)) (node (lf 114912455614661) (lf 1071957876316946452) (lf 114912455614661) (lf 114912455614661)) (lf 1859795) (lf 8264916049926136627228)) (node (node (lf 8486322024707295297670) (lf 1026943867054456916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223433) (lf 936849887898239002) (lf 6510223433) (lf 6510223433)) (lf 3375401) (lf 8412697168098940895260)))) (node (node (node (node (lf 1597575) (lf 1008900880973856812) (lf 1597575) (lf 1597575)) (node (lf 164929764360204) (lf 96766418583560) (lf 164929764360204) (lf 164929764360204)) (node (lf 5973385285) (lf 1044957170078826528) (lf 5973385285) (lf 5973385285)) (lf 3359035)) (node (node (lf 1433759) (lf 981886979388424244) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 114361021104136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001951) (lf 1071961177267748926) (lf 53332690001951) (lf 53332690001951)) (lf 3375481)) (node (node (lf 1269787) (lf 981884780365381686) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 6124994653782087483412) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 102260219002891)) (node (node (lf 1008911880453079196) (lf 1116998268757917760) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410282221763) (lf 7305631311597431685142) (lf 120410282221763) (lf 120410282221763)) (lf 25233924214) (lf 8264961085922410414108))) (node (node (node (lf 11074117765) (lf 7379562415175108132908) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 972858889278226440) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 828755801064947750) (lf 48934106603593) (lf 48934106603593)) (lf 3260743)) (node (node (lf 14027202705) (lf 981894675969933364) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 891820483057057800) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025113761) (lf 999913478834339920) (lf 123710025113761) (lf 123710025113761)) (lf 3539327)) (node (node (lf 2214830107) (lf 864793388808405050) (lf 2214830107) (lf 2214830107)) (node (lf 1026932878649892996) (lf 792723704303091732) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136355080093896) (lf 1008916276754251848)) (node (node (lf 12013887651) (lf 1026930672914825288) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260748) (lf 891809493309505558) (lf 114362968260748) (lf 114362968260748)) (lf 3195139) (lf 8265006121918684200988))) (node (node (node (lf 4899086345) (lf 1008900880974118956) (lf 4899086345) (lf 4899086345)) (node (lf 3959873587) (lf 101165404733448) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 7969876236634862157862) (lf 8120901705) (lf 8120901705)) (lf 3408215)) (node (node (lf 1220629) (lf 125351037157428) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 127557845057544) (lf 4228309023) (lf 4228309023)) (node (lf 1035953273856082082) (lf 7674755369545411149892) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 85771235967004)) (node (node (lf 2214846491) (lf 981886979388637242) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 891809493175287828) (lf 44535120453701) (lf 44535120453701)) (lf 24696963152) (lf 1026943869403299936)) (node (node (lf 1368103) (lf 1035940071595622476) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 8781541974282720559126) (lf 14966989007) (lf 14966989007)) (lf 3211543) (lf 918820093004709916))) (node (node (node (lf 7526974222789667537028) (lf 1008900881645305900) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 101166210138120) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 118759605272664) (lf 120410617757850) (lf 120410617757850)) (lf 3457383)) (node (node (lf 86871553228934) (lf 8043618185729653817398) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953526449) (lf 7674512144379207122956) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 1044957172628963398) (lf 1892455) (lf 1892455)) (lf 9060401204)) (node (node (lf 14966579355) (lf 8412616123096857378880) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035271) (lf 7969876226739257507860) (lf 128107132035271) (lf 128107132035271)) (lf 2023543) (lf 9150359765465805717532)) (node (node (lf 19864518664) (lf 1035953265466703956) (lf 19864518664) (lf 19864518664)) (node (lf 123709085573325) (lf 792723705108398112) (lf 123709085573325) (lf 123709085573325)) (lf 3522857) (lf 8412724189696705167388))))) (node (node (node (node (node (lf 286739) (lf 1026906484061798428) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1026940568519524438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 941365585509941392) (lf 7674593220167616217120) (lf 941365585509941392) (lf 941365585509941392)) (lf 3391789)) (node (node (lf 1187979) (lf 9150620983040286703660) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 127554489204744) (lf 105015777091735) (lf 105015777091735)) (node (lf 794709) (lf 972885283463430212) (lf 794709) (lf 794709)) (lf 3539307)) (node (node (lf 1543675913) (lf 864791189650931766) (lf 1543675913) (lf 1543675913)) (node (lf 4765294659) (lf 792716007184711692) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 1044957173300052048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9329000500)) (node (node (lf 4362346525) (lf 8043699256020504772672) (lf 4362346525) (lf 4362346525)) (node (lf 128107668971721) (lf 1044943975133790228) (lf 128107668971721) (lf 128107668971721)) (lf 974951) (lf 85767544537116))) (node (node (node (lf 1597587) (lf 819749695953223724) (lf 1597587) (lf 1597587)) (node (lf 11611185293) (lf 693635708220506120) (lf 11611185293) (lf 11611185293)) (node (lf 52232775720983) (lf 909823892758544420) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 1140957193) (lf 918839882200645684) (lf 1140957193) (lf 1140957193)) (node (lf 12886417590) (lf 108863999754248) (lf 12886417590) (lf 12886417590)) (node (lf 1008928926708908190) (lf 999906881764573252) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506553)) (node (node (lf 120407194837147) (lf 1116992771199762486) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 7674521155976508391444) (lf 55530505183301) (lf 55530505183301)) (lf 9076870068535266394278) (lf 900825487650652224)) (node (node (lf 2885984291) (lf 9150566950839874437184) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 792723704437309462) (lf 44535388921925) (lf 44535388921925)) (lf 136905775325369) (lf 837755298369716252))) (node (node (node (lf 882795696851353733) (lf 8412580083304722071596) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819226791) (lf 747680004065902600) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 1071953479478394918) (lf 66526426882121) (lf 66526426882121)) (lf 3195211)) (node (node (lf 3422773267) (lf 1117002666804314164) (lf 3422773267) (lf 3422773267)) (node (lf 1532061) (lf 1071964470836232200) (lf 1532061) (lf 1532061)) (node (lf 123709957996704) (lf 127558248497246) (lf 123709957996704) (lf 123709957996704)) (lf 774704900767711243)) (node (node (lf 10477894764999764770828) (lf 9150449853951027707962) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 8191093040436098662420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545428901930) (lf 123154362794068)) (node (node (lf 3557138469) (lf 109958277021768) (lf 3557138469) (lf 3557138469)) (node (lf 5436465223) (lf 1071953478404653078) (lf 5436465223) (lf 5436465223)) (lf 3383707) (lf 900805693018800156))) (node (node (node (lf 614411) (lf 981879282807259180) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 891800691847462920) (lf 12550824083) (lf 12550824083)) (node (lf 16644776136) (lf 1071984265803972646) (lf 16644776136) (lf 16644776136)) (lf 3342685)) (node (node (lf 85771907383428) (lf 1117012562409111604) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299327646) (lf 5682263784414951669772) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603336999258325028) (lf 8781587035567761784900) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 900814492534374444)) (node (node (lf 4228112411) (lf 1116994970223018042) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 882806691967041556) (lf 48933166964745) (lf 48933166964745)) (lf 811091) (lf 136348770959466)) (node (node (lf 88859811120685952352403462) (lf 7114244180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 8781623039076013375510) (lf 14966972615) (lf 14966972615)) (lf 3195163) (lf 1035913683047972892)))) (node (node (node (node (lf 1106053) (lf 819749693805723692) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 126450951569494) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839167571) (lf 972874287273410592) (lf 5839167571) (lf 5839167571)) (lf 3391797)) (node (node (lf 1695889) (lf 100061195714612) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 891806189405683720) (lf 105015642841255) (lf 105015642841255)) (node (lf 696349) (lf 1071965574777389126) (lf 696349) (lf 696349)) (lf 3441009)) (node (node (lf 5972877321) (lf 8486367065097252634678) (lf 5972877321) (lf 5972877321)) (node (lf 6644359235) (lf 127555161128972) (lf 6644359235) (lf 6644359235)) (lf 128108608643239) (lf 100064618512438)) (node (node (lf 106113677910173) (lf 1026926274868314176) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044953874766045382) (lf 8191327227616722354196) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 7986798647) (lf 1026906483658752028))) (node (node (node (lf 2483101701) (lf 7379535393577343860780) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 96766955520008) (lf 4228243499) (lf 4228243499)) (node (lf 65426780905495) (lf 855785095276511268) (lf 65426780905495) (lf 65426780905495)) (lf 3473729)) (node (node (lf 5435957257) (lf 1008911876090232884) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 122058139484168) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 972886383511928902) (lf 6510338081) (lf 6510338081)) (lf 3416479)) (node (node (lf 120409073868947) (lf 8412697182392592056374) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 828747003763834900) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 105562445086784)) (node (node (lf 11208532131) (lf 1035933474525855808) (lf 11208532131) (lf 11208532131)) (node (lf 5436448781) (lf 792724803948953622) (lf 5436448781) (lf 5436448781)) (lf 136905708208312) (lf 837755299711893532))) (node (node (node (lf 319495) (lf 8486403088396713525292) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 882787994900283400) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 909828290939273254) (lf 66526963769429) (lf 66526963769429)) (lf 3244369)) (node (node (lf 14161191059) (lf 5772050484) (lf 14161191059) (lf 14161191059)) (node (lf 105565599924380) (lf 127556636950536) (lf 105565599924380) (lf 105565599924380)) (node (lf 7181475939) (lf 7969876249829001691198) (lf 7181475939) (lf 7181475939)) (lf 837755301926486044)) (node (node (lf 10537361557) (lf 8486403096093294919738) (lf 10537361557) (lf 10537361557)) (node (lf 127007486189767) (lf 7305658332095684329492) (lf 127007486189767) (lf 127007486189767)) (lf 909415) (lf 9329000532)) (node (node (lf 125905692565667) (lf 1035937872572366920) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 972878684648833046) (lf 6375989323) (lf 6375989323)) (lf 3326221) (lf 8486403079600620503068))) (node (node (node (lf 1663115) (lf 1116987273641639980) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 127554086502408) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 127555698245674) (lf 52232909840411) (lf 52232909840411)) (lf 3375461)) (node (node (lf 85771907383428) (lf 1117018059967332404) (lf 85771907383428) (lf 85771907383428)) (node (lf 21475369022) (lf 6272559594774731063308) (lf 21475369022) (lf 21475369022)) (node (lf 128108474425509) (lf 1071984267817238596) (lf 128108474425509) (lf 128108474425509)) (lf 102258474123275)) (node (node (lf 6375858207) (lf 1026922976736215098) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 972878684514615316) (lf 48933703852041) (lf 48933703852041)) (lf 2023651) (lf 7527046286976412385308)) (node (node (lf 1035923583015338118) (lf 1035947767908483156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 101166882177050) (lf 1712209) (lf 1712209)) (lf 3227943) (lf 1026906483659030556)))) (node (node (node (node (lf 1597573) (lf 94563637559340) (lf 1597573) (lf 1597573)) (node (lf 1351104630041640972) (lf 1035953265735155812) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569923) (lf 972878685319921696) (lf 14698569923) (lf 14698569923)) (lf 3359031)) (node (node (lf 1302663) (lf 100062672109620) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 107763951239176) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 891817192172601406) (lf 53332690034775) (lf 53332690034775)) (lf 3359091)) (node (node (lf 5972959241) (lf 918834385179476022) (lf 5972959241) (lf 5972959241)) (node (lf 15235326147) (lf 1044946173620207628) (lf 15235326147) (lf 15235326147)) (lf 135805324288199) (lf 864793387331960843)) (node (node (lf 123708011454621) (lf 981890277923536960) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291179273090748661770) (lf 1071984264596013076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781943) (lf 7379517370382741323804))) (node (node (node (lf 4630618117) (lf 8264979109117012951084) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 891794094777597960) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215052822) (lf 1044949473765752868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162439)) (node (node (lf 14026940557) (lf 1116998268757737524) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814563866) (lf 972881979022753800) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 936859785516154954) (lf 6510223393) (lf 6510223393)) (lf 3441023)) (node (node (lf 8043618172539877081226) (lf 7379562422871689527354) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878649893058) (lf 7305631310497920057364) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136904835899593) (lf 1116998269764829248)) (node (node (lf 11476983971) (lf 109956934828104) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8191102048734865047574) (lf 114912724033677) (lf 114912724033677)) (lf 210014640652382) (lf 864776895999770652))) (node (node (node (lf 1630343) (lf 9150503889449974857772) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 999881586956746760) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 127555698212902) (lf 8120901717) (lf 8120901717)) (lf 3490133)) (node (node (lf 12013756563) (lf 126450682986548) (lf 12013756563) (lf 12013756563)) (node (lf 4362592303) (lf 999913472794427400) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 7674737355146901635140) (lf 15369789603) (lf 15369789603)) (lf 85767544340491)) (node (node (lf 10537312397) (lf 8486421110491804434490) (lf 10537312397) (lf 10537312397)) (node (lf 1035941177416278150) (lf 1044926382947483668) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040706222) (lf 125353386082390)) (node (node (lf 125355399856260) (lf 1035940071327039564) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 7969849206241004863510) (lf 7449862223) (lf 7449862223)) (lf 3260687) (lf 8043699236229295472668))) (node (node (node (lf 81000834017446539126980612) (lf 9150566939844758159404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 972867685371379720) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 107764488994884) (lf 122060489244874) (lf 122060489244874)) (lf 3539301)) (node (node (lf 5838725143) (lf 7379535399074901999670) (lf 5838725143) (lf 5838725143)) (node (lf 106115691389105) (lf 7231790286609372577804) (lf 106115691389105) (lf 106115691389105)) (node (lf 1044961022799544484) (lf 8191327255104513048646) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 109960491499572)) (node (node (lf 14966595743) (lf 900825484228100160) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125765) (lf 7969849205141493235732) (lf 119310502125765) (lf 119310502125765)) (lf 1859763) (lf 8412490002516081475612)) (node (node (lf 2617548809) (lf 1035951066443415636) (lf 2617548809) (lf 2617548809)) (node (lf 5436416017) (lf 127555698114586) (lf 5436416017) (lf 5436416017)) (lf 3408169) (lf 8486484144393913319452)))) (node (node (node (node (lf 1204363) (lf 94565113954348) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 101164465094664) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 828753601907441700) (lf 48933972254741) (lf 48933972254741)) (lf 3391803)) (node (node (lf 1695903) (lf 1008908577555300404) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 118759067680776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 891820490707484740) (lf 6376087639) (lf 6376087639)) (lf 3408249)) (node (node (lf 85231410240267290920763402) (lf 1008906378532257846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 792716007721582612) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 102263910203450)) (node (node (lf 8265006124671624773776) (lf 8265123235300205346880) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8043708269824413548682) (lf 7969714098252183502870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 206716307161176) (lf 8486322014807327686684))) (node (node (node (lf 13221601413) (lf 864785692092792876) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 999880487445102600) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 101166882275366) (lf 66526426882133) (lf 66526426882133)) (lf 3342663)) (node (node (lf 1204243) (lf 1008916274136809524) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 909834881834975240) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622460577) (lf 127557308973136) (lf 123709622460577) (lf 123709622460577)) (lf 100064618266635)) (node (node (lf 15944730714125) (lf 8043645209526441345082) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 828752501322055700) (lf 1630279) (lf 1630279)) (lf 136355080077512) (lf 1035937874518523976)) (node (node (lf 15235113123) (lf 1035937872303784008) (lf 15235113123) (lf 15235113123)) (node (lf 112713499443340) (lf 936845489583292438) (lf 112713499443340) (lf 112713499443340)) (lf 3318163) (lf 8412580074508629049372))) (node (node (node (lf 598025) (lf 1026915279752036396) (lf 598025) (lf 598025)) (node (lf 12550856883) (lf 127553683800072) (lf 12550856883) (lf 12550856883)) (node (lf 103972048137830297584173128) (lf 7969930279830390702118) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3424599)) (node (node (lf 3557007381) (lf 126450683002932) (lf 3557007381) (lf 3557007381)) (node (lf 105015911309487) (lf 1071975465952673800) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 7969903274725300846660) (lf 1876069) (lf 1876069)) (lf 94561490010123)) (node (node (lf 2214846487) (lf 1008908577555513402) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 936845489449074708) (lf 48933166964805) (lf 48933166964805)) (lf 3014766) (lf 1035951068658057312)) (node (node (lf 3691307043) (lf 119852807929940) (lf 3691307043) (lf 3691307043)) (node (lf 16040730831) (lf 7969930271034297679894) (lf 16040730831) (lf 16040730831)) (lf 3227927) (lf 85767679016988))) (node (node (node (lf 7527046280383705464964) (lf 9150593961442522431532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512780695877238806) (lf 882796790993436680) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794715) (lf 15570763952) (lf 794715) (lf 794715)) (lf 3359083)) (node (node (lf 100065692762246) (lf 8412553067204515938358) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526433) (lf 7969660049559096819724) (lf 12953526433) (lf 12953526433)) (node (lf 56631493189671) (lf 1071984267951456326) (lf 56631493189671) (lf 56631493189671)) (lf 123154362794036)) (node (node (lf 12819095703) (lf 8486403099391829803072) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906183) (lf 8191237155624174780436) (lf 128107668906183) (lf 128107668906183)) (lf 991351) (lf 819740897712701468)) (node (node (lf 1400875) (lf 125351439925332) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 7674584212968361459744) (lf 123709085556937) (lf 123709085556937)) (lf 3195179) (lf 8486511165991677591580))))))
set_option maxRecDepth 524288 in
private def p20499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbba6f0c0b30331377e27885a90a7d37761888d309bb716a42334dd9885a03ea6ebc24b0ab136d625c84089b63006c0e94daf855e0b8a6aec307068d34ce32583f8844f00f405982271a4f055403d46b389e20cea357c17f02011ab601280ee862f18c41784315862e0c542bd46ab819203f2351c37f06ad1a6e2d4853c854300ec6c84299853215cc1504697802e349a101c06504051a4e0578db48733019c1cc4689846636c2342c0510d3519fe1e78d5c8cfb01846d7467b8082074a339c36f1a6501de0308076840b0194102412180c60482092c06302490d1e028834680e70184039439780ce0e5a1a2c05106890d2e028834a869301441a4412380c6048a0f3c04f03cd03ee02680fa872b019c1ca407580c201d2103c065040d19b6351867a8cbf1a8c32f46418d46190230dc6a30c3517e635185f88bcb1a8c2f246458d4619ca303c6af0c0d174635585d08c671aac32246318c6618c2312c6330c49185631986148bfb18cc2fe45eb8c6617aa331c66d0cc519e634986848ceb1a4c33e46438d26190a334c6930ce915b6359856c8ccf1acc33f46278d6619e2249c6270925194631386508b7b1a24334400d8d5a00322b6c6970ad9124e3338492801b16f40064d7580aa35d269bc06d1a6d34ee0368d3a844701b41114d238176348a1cfc06f073d01fe034807e83db01540f643a180de0e820fac05503e907c602a81f083df01540f741f380aa07ca108c06d042108260368208841701b4105420d80da083268dc06d1a35083e036820e86a7015c1a9410380a6040a03ec06900f901ee034807a810301a404040fd80a603f2099c06b026504c6035813086ab015c1aa435780ae0d5a696c3191a593756309860b8d26182a6e9cd77114137460b981009b9f12fc0ce4dcd82a200ec078435980ae0d626e5c4bb02ee12a26e4c0bb080d371e035817d1b8934760b980a28957022c04784aa8baf01b468e455b848a156a042c5d70109371605e83dd0145370e0328d5a9b831a546dfc6330c620bd26dec5e70c710e66185839881d3010c07446478d5a191a6ddc06d0472028a6dcc0b51b6d0e8e03783a292af25642a889569b6f015411d80a29b6b0dac1fc4db182ce018c6d84db3811e02841284db1818209dc6ad4daf805a01da6d6c08f04a536ae1e2804b06160d941a345db8bb602126d4c08b1b4f027412843998a820e622e8c5d101091a6635786990ad923ee16a88fa9b4b01040734da3813e02742ab4da189fa156a6cfc09f013a14542ad466b813a094a2f8c00d010a17c42de46038cd6180a6cec0c91b3503fe02980fe9b37014c0c080fc9b33038406f889a9b2b014c0648d949b2f014c6cac17301f918fe313863e9b270bdc1294d91819203b20d1c1510345357e6b88d4b1ad934ae6af80848ba7174c042411f85620214695811e9b1f35ec17a42038562080a6c6c23d05d1361e04e8d869b170194101460f8d5e183a6c4c2d305dd187e357861e9b0f022c1294d4d84b635326c2c25b04da185431986a91ae1360e2d482ac9b0302e4129435180ae0f6c18883509aff010407645cd8c0619ac2e64d7d8476094a6bdc6a10c5935e66bb88d901c21e4a6bbc0df01c61fa26bac23b03d935ce30985fb8d2617ea32bc053019203fa2e2c5c50cad35c62bf859c8d431a8c35045d98bb20212329c6af0ca535be12d826c9adb096c1354d6b84ba0b6c15a4d538166354a6a7c3df0aad1ac635986b11a9d35a612585568bff081404285f10bfd1a6e0d4850103cd17be34d85ee8203014c0804d5b809a02146ad80fa8c3b1acc30e4d67817612fc0d0460f8c1e09aa2e5c6ad0b953596689866e9ac717b46b0c6ad0bfd357e2e886ab0b911de63bc8791039a20122eac5d5010918ee34d863a9abb0c2c216834a8bbf1a6c2ef4d5b8bbe1a6c2ea4d5380d205446a945e98d1217a22f3c6ad0bcd35661f184aa8c6f1aac31b4d5782420214695c5e70be31ab42e9413580d604d22f0c5e10d1217c22f9c06f1a5516fe2df85f29aab1ad4340c6af0d01076e2f980850b7e17620eac1d5002a076a6a9c03b00f5354635c86918abe170e2e186908b8f15fc2e385b89a87015c18883549a2b005c01481d2826f01ac09b42e78afe3452172c2e7013a0b92353c09f05d106ee6a1861c837306e40dd857a8b8b171435345c78b8e1ac26a7c57f0b7534fe69f861c9a9b09b46a5c69f1a931abc30745c78b8e1a742cf4d478b1a0d042184d458b2a0a942d741b5836a00aa30bc58b0b75184635986168b83184417885c10c59350e359860c90f321e4243885e84fb03e413e4d4180be112452a4d3f8d661a7232dc6b30cb534f6351861089bb009401384dc9a77090c1044d3983160bd269bc2410415102e2db855d0d621acc3454405880a023c20542238362088c1044d3580de0f8418c83a29a670d8c5674d3180ae0d4231ec63d0d121782697c50d0a2e15ea0dac1b3036a15ea696c05707c20d42695c3e3074534a62d4846a96572e3c5958429170916c62c985b09a4f009c07741a3819203a20cfc089012e067a0cec1a301160672692c4610b65348e25e83dd0811348605c830304a5347e11f85589a3b09141064d1b836e082268cc59d09ca1a7c338c6af0ce1345e2bc857102f205ec14e4d158b3a16e434e8d138d661ac2688c5830896167a687c5850b3d) (ReplayFast.packedGroup 6 0x7943804c0183ee2a7a5f0ce37178739dc1354bad80a62eb453b810b18012ede08a8b3c974b29240848a2e974301540298a83176a042c6044a718606310a523c05500a629c45238115163929c602a810f021228b2389ca6d0a6e29c4007801b03ae015402984450e261bfc3ae80f903962e92538c00f0036075c02a80530dfa1d5c0e58a71021e2e9255cc53515723b22536ca6d0eaa116439d4a6d888a112439e473f8e960794387418d9d8e1cfc02a800f0036063452b8a6d18c607dc6848c3903ae14dc6794a6d80a629b45f08ba100a602647038bc2974301540298a6d176e1cfc0c68a5719820a9455c85930b5614d46794ab9888a2a1638981e50ebd29b639f818d021e295e02b805315b6295c2148acc831b1cfc6608755150a2e8456d8ab90e62025c044818d034229b255cc05314ae0a94388810d15720be45364ba18e7e330454280570136026402a8ba1054a1c4402f81e50e761d642c985351d852e863aa87311a06025c0448053031a06845d04d038e7e1cc43aa8097011206840c6810f18352a16029805518c62a140878bb699831cfc7638cc099e7014c02b809b011210246818be119e60d9c765c4290e753306029805700aa33046588bd118aa10a42d785930b2a3b263ac81e50e213b1e04d809709513b1604d809700a63b14763810f09522f42763c09b012e12a46604ec58136025c2548aae9d572ab40868a4a8e7f026c04b84a90e7d3a0e6328e831462014c752c10514953a0e0298a6318cb31940858111164131965998107173530760f385e101f52fa600c800f01d92b5e0838bcc8e7f319404b80891d0616a42d38ad703420a94751873e95af319474185a917d23a8c56b4be9983a2fa2741cc651d4930660858c189a1b025c0448cfd83420b2c0cd4c1d821630725f4c05317d12ae60298a5704ee2ae2632c097013612a4763805318ca33f47608ec50e2a3a0c3ac4cfd812e026c2548ec700a62fa404b809b09523b1c00c800f19fa34341528eab01da03e451f874501c61bf2686c097013612a40448019001e0684536810501da28fa67ec1070032003c0768b9498cb026c04c805700aa13f42ac8c6519fa14046864ec78b520e1c65e4cc9996214046644ec58136026402b80550b263b0e2ab852c9d8316542d64ebf8a9e16da75ec2d50c2e3aee1778eb98c621af275bcd4904d9318639e818d0e4d30de07c873a8e7f003c00d8c3703ae3aa456c805500be1c3439f81e518c13ad604c808904a51cce39984870e5530de02a8ad918c207dc61b4c1380ae014c5e58aa70216304a759c1f718413ac638681e50e7d3abe3aa8ead890e1d12755c713090e1c3a754c05700aa134c2954ea7801e006c0eb4ea5997a3a8e04d808908113a860bc80fc9d3f0fa41a94e9d876a0c4c1cf4e9b837207b274cc46f02491b560b280c101f5196611681e68cab388426345678ace037c07187e48acf1e3c07088d489d313a436480e30da913a607080df0df10cf6194833d0846159c2b584e91cee09b219ec6550cb219a430a833c9d2f133c2714e958d1a1582745c4d31d153a4e2a584d10a850cb6196833300553a4653e8c4b06c23132747cc3d189e150462c46458c8a1a3a746c06f00d20ef2745c53309e53a260e484ea9d0f01bc035847a9d0b08b42e84e8381f22f42740c3ff099139fe68985b89cfb09b473dc6150d52167a73cc4e51cef19a43094e7584b2037c1364e7384b209b2738c4cf09c916462c8827c9cdf185432c4e6d802200840e94e6b8a1615ea734c5c30ab9188e33c86229ccf024c04382529ccb004401081d69cc710241de46f181ca1bc20dfc23b00fd06f60de81bf0af501fe0d781ee80fb01fc166807c9cc314041a44e5f80ce0f3c2e84e5d846605bc2ea417b82f60af40984e5b8b0e16e272cc0b902ea028a72bc303049d395605c81770145394e25f84629ca30fa41ab4e4f84720942639cc730472321a358c6b10d39393626784e89c9701146fd4e498abe391e2e186a49c8b2bfc0878ae49c8700b41d480749c8311bc1ca4e3f808a00aa71ec5970af5040e0bc80d1020509560bd82bd04860b8a127c255011a093a71dcd3d0c5938e62a7855e9c6f13342724e358a0e189c33740eb81e2004c0754e338a9a16e219ec26f0ad213a219bc337002e0cf2718c5c30ac101fe05b807e9c5f0ca427142b785a60ada716c4950b6d38ae3108d3d1add151e2a68546825b04b423c4e298afe167a713c24305d1389626b84d50055388e2c1859f1af735ec1784e21832a064405142b984b60ae270fc1b104151a0e35086829c3b019c1e885d09c3701a405980a29c33004c0e94e17807e01f270ac04103ad384e026842d0cfe18f407d4e119c22322c1b68c829c230d841b38c869c1f023c04685568197032c0b88149026101de0558037075a01da09ac131026a036423b4e0d807603b2705c17305f60682704c2fb02ea0682335c46d0949147628e85210af50a36335819885070a0c146831d863a0c6c2bd411f80ca08bc08f4e07817a094a68ec0531a39381604e81989c070bec11e8d809c0305d40cc4dff847a094a0c1c23d030637126fec307068937ee18a833a9bf30fac6eb4df787ce0d626fac3e706ad37ce1f38d309be300940764def84b60aca6f6c3ad00e937ae01481d69bd30f6c6984de784d637966a48de38c56)) (q (ReplayFast.packedGroup 6 0x9e41ad853f09e201545a58a3983ee2cf2515c09900a62c9c2738b1e876b06b40a7835b1d462d7c13cc2fd1d6906b60048b7d07a6053c1b28a4104f20ed42788a2b07ee06b21dac06100ce286c1da8a38835b015451681a5035a014c512816d009217542f78b7f03ce09dc5178b4f14652dfe04d809909fa153c2ac8a4284f32df41b2814f148203142d4827896fb053c0628be900ae2e1c5aec5a916ab0d6c2334b4f85ee3ad25a3c54f0a0917162e285a094db153c16a8e5a87630b1c099414f86b6031404d808914da053c20484bf1825053e536835b003a003c19c83b1001212540298b471462292c554842d029e297423d846f0ea52d1e0048a6d06b612540298b4716aa2f4c2168b4e96ab2d1c536835b0012125402a80530d662d3c2168bb103ee2ea25a7c01d001e0ce41d8814f08f61d142408752968f29b41ad80c50136022420484bf03c52c965188b6906ca2db2536ca6d17d22db2536ca6d001e00641b280ed146129b602b8be916d103160048b25018a2d1c54f849506b613045364b4780ae2d1c5a7836f19112d3e02b8c8a968f0d9c1b28c90818b00245a78b25168e03141b38b5516c12d3e0048b25018a125402b8b4f16b92d1e0628009168e2d5624a8b4f89fe13125a3ca2f164b2fa45928b45813202247038b4185920942592c057164a2d045c1836f17012d061b3836517112c9602b8ea7146d289e1b28cba8ecb0dbc65646ff99b60db467c46bf86ce1afa361c42d0ea91afe1b28d0481df006400780ee8cf7089433d45038d6235c227fc019001e054c07344e785fa381a215c019001e039a077c2cd01dd00265f48008861f39ec6b7430d83961bfa13cc35b0a7d06ae67a836f19f100260048057146e06ac5c08b870d7e01545a7835b0d6607dc5a04275803a003c19c41ab80ae002451b8b8500a62c9406284b9021e2e0a062c35b1d4500261ad809b011200241b28367018a2e445c58db517290316004835b018a3a8c1b0836516f606ac5ce8b42835701540fb8b50818b0d6c004836106ce0d9402a80c503562d4467b8b7a835712e45be80550d662d12062c05516aa2dfc35981f7168d002651f835b00121c4c53684691479002602a8a2d00a62894518809b00923aa4514815f021a28f425c8a3b0d7e29041e3835d016216a40048341085610bc0d581ad018a01840338063143628e451384731d3906b602a8a2d013202241198a331b2628ba062c15f0bb216fc06241ab947a28c42d48055145a06940d680c3145619bc34e84f109ce166c3b240c581f2079a061c1ad035615b2004c055145a014c51280490d861d6c13a82e7046609dc2ea8d5b0c76002406180c50696140c27f8eb084eb140411a85d50c760d2c004830f061a356c13c82751d63166c2b6869c9d5312ec25e8ea7947a0d8c51d4e8389a613d26f3c53f0a7a134c27c4d4d85960ab26a3c6470bd9342626684e28a5b352413845298a5a15bc2944d03812e02240d04cf78d6633ce0fb8b42998f0d8465146b3803a003c359414f8032003c0a780ee973b13c47534b3780ae014c5ce8107166d31862bf85b6986f0c2c1ca4c1b8c1e1a7a604cd4d0b412ed60e684ea975b025c04481a103c51b0603080670d82287c1da8aa88e9717c455347138e261d2c2d4818d012e022400c800f1743068407681e296f317046b7474b96f21d2c083810b012e063404481a10032003c0768b3a96f31d2c04b818d011206840298ba300a60064007811101da2cb23a5c05314b2025c0c68089034229bc00c800f020a03b4520474980a6296239fc40f1a8d1c061a08b688d7f015c35f836506d62de235fc057146e0d7451a41e380a63a0a0c6c1e300a61c4c0c685a90b46015414f82570136025c23184a90a6e14d435f8019001e03b43a386ff01c62dc235fc6bf090e1be235fc4870e9230e43a541e3831a078c38984630a6a1cfc2438a848be30d941b58c9e83c71c4c0c685a903c601540298019001e2ec408380ed1699078e02a8a7c831b2ae4389818d1742169c2f8805303c629622f8c019001e03b402981e3178a2cb418181111745078e00c800f01da015c2f881e3170e041c56745f180aa2d5c0838a8683c7006400780ed0036078c75481d70be229040828a6f06062a822f8c10703ee2d220f1c3c70032003c07680491d921c0407c80f701ea1afc387871501c6078c0f08343148202bc02c85f097433b1c6634ab98b2a0a942d64a7186ca2b82389c18d07de015c02987131572306c6a28a71071e1c34763873b01f22f92538cc1b1a8a2ae4389818d00aa014c5d0870d14e2302461b8bb4974314dc538cc1b19e61c4c02a800f00363b140eb8bad14e22e825d6c1f7175a0c0c6154b4596a607dc5a24c1b812e02240d08cf315721c4c0c683ef00ae33dc1c78c611d8e306a67bc0970112068404c800f00362e840fb8bad03ae14dc6308253181d33ce3898ec715b52ae6389818d1d8e015c56d836519ed1c4e679818d07de015c3898a6d071e169476247139a8a16ac5368ab90e2533ce0c683ef00ae003c00d8a6d1a120e3c681853703ae33ca684c6ff088a1bf2681c3ef00ae0e3c29b875d0e9210ec3ab4cf38396022404c825300a629cc0878ba6998309646f34c639a9218ac17a4c098a6230241fa8a849883015c02a8c409873072c5f04c098a6214dc75847018dda) (q (ReplayFast.packedGroup 6 0x343a566c33503a213e254dcb6516ea16d45b846a18d4235c2540c58b05aa2a02549c54f1cb52a3e11c825295172db459984b516e12a1e7378270889f06dc1208210889b1134227843b13912a060f28156823f059c08f4a798b0e2d1a538c04f1cb929a60b68e1294cf02e4705417b809e05ea532c1691d31294e1ea8e60946f02ac6f64a35847a3962101c22f04050e661e683988d0b08c4342467f80a219fa14bc17d052d11a60be84688cfb0344750461785aa185a03ec0b700f9090e053867c8447090c1114a2d8482346a515c06300ca0ae2511cc2703ee2a6a510c197098d1f5e0d781ec8eaf097c14d474983961392382c7050e921a0434687558a9a157a3a4c06700ca151a3a3c1c91c6d1bfe11d81f28dd719c42fb46c1804a004c0eb46bf8166349a359c1af03e11a0e341859e8cf715dc29546738ac2391c2d0466b8af20a7a2adc3e50ab519660d486588aa712042a945559972332c2a08c6e8aa7123c24687d6894f165c2698524835706ac56c867315b906ae35f81aa88d719142af444389b600aa1dac1b71a6d0a5e1f18473094d0a4e149876903961dda149c1c703921e3a13dc06f00a60a5c14981b90af60c8401542798aa602842aa41578a9e16e435b861b0cda09ec2b4850681df133471b854f1c69031601f807a81531104222844b13f501261648198807300e43a384430e8900e6227843f0ea900260298009009202a401c836706ca2f7c5a28bc08073014c52a836314a62d145244009809200e4054835b001203146948748818b0d6c04d808908120d940298279177d00260248009018a03bc25f805302222d145cc40ef801203bc16684e881df01240298039013202240778a48818b014c02480c5007209e452440c586b602a402480c500a601541b28be317661acc0fb8baa818b014c33d836106ca2f62024c009020e01240ab8009007202a40828b5506b616a41da80c48093055c01c8b5d00920d6c0ab800908d6041c56c83b5876a29ba235c10500110126004810501520d941ad8157007211ac02480a906ca055c01c86c10cd6288c51581970dd519ae2d4866b05fe1bac50e46c186ca0d6c6ed8a6e809302a40ab8009009200e2335c2fd05590126019835b1bb60d6c1b2801d001e0ce433583a5015601841e38099012e022402a8049003629bc54384bb14e20bfc0b6819902720b341638075041217247428a928cd70d6c235c46b0b52343453744ff897219aa234c4730265088e15d822284eb106c2bd41578012041c004810902ad06362b885790545055e01c8279153d00e6004803902ae041c0848aac82af00e4054805314960d9c5e74039801203740f180a906b6014c01c8a4b06ca0ed456b4039801203740f180a906b6025c044810702ae00e42168aaf097606840c6846882af002406e81e301520d6c552835d076a2aaa01cc0390012041c06e81e301520d6c04b8089076a2aac1e384ff175a066425d8aaf02da09d41d286c10272015453e80990092006c0aa82cd058e287c10480ab00ea055c54544ff89fe002406e81e3032e1b6406f86fc89ff002406e8d0d03c500e6004810701ba078c0198039143e089c53a440784ee1c42054c0a90012014c02b8407020e2f2a203c6ff015213fc3ab8a21173a101a515c0970112003c0cc82c900f528863ab805719191bfe27f80a900ae0d6c51086ff076a28aa510c0a900ae13fc5168b5d144128b63ab805706b60ed47084a2b99b60dac67a4a2194420dbc1b68cd6944333641b58cf08eaf0c0c75a46eb812e02240aa819889ff02a400484ff01ba2cda203c057080d13fe05481110011101e62081f718490d2e0078db081df0bf412640a980ae00240298aa714a203bc054417b80ca06a400640ef81de340c02b834a81df015c0bd8acb097e014c52884bb159a05b40778407032e0ab2203c057012e02240cc834b86062a620bdc05700a6042452840ef80ae2b2425d8acd07920154540835b0132025c0448049003a003c00d85a901de0ce41d282ff033204e40aa82c7059a28841048061006602ac03a8a8f02af3a142e4414f8b522b3a054c10514cd00261ad809b01120024204805f029e015c0548aa7154a0d7455540a9829e017c05480ef80ae2b3c062cac506ba2b62054c0c500120d6c694400980be053c062809900ae002405480ef14ce348454c40ef81de28d427f8a6481df03bc25f8be9145103be1ae809914d2348454e40a98012017c0a780c500ae2a9c5528a6306ba12fc5554009945a017c0a7800906b6015c0b180ef14622a9c55283d306ba0c1c555834b0152287c0ab842a8153173c04d80890092006403080a9006e176c119822d080e2a8c54583a500ea04e409d817b14b90d2e02b8aa700a6292c21683d30136026431f834b09fa14042ac8ab281df017c02b80ef17d228da077c009018a053c02f80ee8cf7014c527835d14a503be02980ef144a296421585a91a9903be00d80ef0dd6290433d8aa08dd7003c00d85a903a60b2415640ef885a0d6c5158a4114f213ec07786eb0dfa07343ab4a2d80be01545f48a2c945716a46f343b5897e3a8a0d6c4d309e5053e1ad801d001e0ce400c800f01da053c06281ad076a28ac5938a41171612fc0858b3a964f00245be80c5029e06b4515842d064610e42d48b2706e6190c35285a10eb52c9e062814f0b52) (ReplayFast.packedGroup 6 0x155a186c5810ec21d8c38980090e7a2ef43af854f00ae014c186875d0a6e2fac3618cfe861b002439e8bbd0ebe153c6a88a9305a22f1c542830d01dd2f1e02a8053054a0a625dec05700aa14d429445818b02015402b852900121cf429a87630ec3384c2a687608b03022404c82530ebe30345e387630b02167435285c317792f1e02b80530e26153c64786c3178d30363af80890132094c02a854f188d2ef602b80531e4e2a645de8d0302163032793c5010abd1fce01c875108761d8a077c58701dd11fe3f9847e976f07dc5db4c6398c635ba792c34100be2b2a499c93309022492791c23f1ca93c861698e6e9e3f01a403783be986f0f3c2378c369d4b15c42b980da930f3a944c3848d13153c7616988989e3704440828a488a57165c2954f1989ae073c27a4eeb84c604da772cc4903ee2a8a10cc201043125e6772843f08a625e2752c4810906261274ecc6514c63a945184e1984b6386271dc1c71c7531ae1698e3a862701bc1894b0d98d62c3410a8c2a9c330b4c15a4845907e121c422412b82563baa5cfc04509e528de01b8a36836715dc0d98e9c9673009470c4313862600aa52aca55167228f40858b2894ab3c5c52a8111173d3c5e082810714d53c562a082049e27091c0f7435387ce0d4a788c2d305e138ee1778e3b1ad9049e0938478956f2adc5bb4f0f8ae23972786c5971dc215ea785c2d311ed3c2623d841a9e0f071c0fc4f05838e35b24b3c99505a6259a781c29f1e0303542bd4ee184c23b82776c05501323bb2770c263005530c612481ee8e47314c61881f715591c6e38d872308761c824cecee113393bfe24a86a09dfb15e414d48fb85a623ea5ebc45312952ade5eb8107156d3ace61f8eb315293bee02180ec9df324ec16d89069de7165477940cd819a033c2bd4ef7854e16b277ac08f013e0682779c26305353bc60ba82e89ddf0b4c5494eed80a6025c17482989dd7106423c4e7b855a39ea774c2d305cd3b8e77484551dc53ba64c4844912ed26764ce89949dc3115c7704ee3888225e24f3c45713cd3b86225898893d33b8c77049c993d2115422089c8933b11044ce49e78896279a773cee708a610fc4264ee790b2111c4254b839706270422389e69dcb25dc22389889dc7115422089c69dc3279c22489c093d327a422489c28dcf00243734edf811a022c1754edd899e150a48cc481091a246276dc23d05d53b662cb85268eab170c3aa4ed785aa0bba208c411081e265a76ac54d1c9238a2282c54b0a093b4e2a5855e9da307242104ecf8d1a157a766ceb90b713a062c984611cff14d42d544d988c23a02201c40307fa028a221c4d908851ac62bf86b0896f158425b82f49c9b18cc2e44d1b84b209ba337ce7f0d1516f616a854d1a3515b602f81fc894702142de84a2884311ac738426f899e103c2b6866f0c1a3934210826e97b703e4224834117b52e7612c8b9c9d9316242c588909d8b15342a24ec3830a370275fc1cd17872f0c7384dc19b821582375c6eb03f93ac62b08ea99d260bba753c6450ac13a8e24388d89d4313442c7854b0803079428343fb87f610025f0c1cb04b22f8274ec4f3008a074a74cc54d19893a4e2e1862e917f115445f4e6381aa03fa71ec54f1c2537c61c983b89a1f0e4c19183b898c300546f84a0b865a13ca4f0c54f1901272e13c8c808d431a8463044f789a613da4ddc54d0ab90ce600a8029067117162698e3c82af162c0ab444d8b8a108a04ac06900de021c04a8e62815326ec226845b015227a24ddc9bb1a1e272a4ddc9e113f6111c4dd49cb939610f45054e85979e2ab40838b6e9cf703f414c4e7989a2152c2a24267888a22ea132c26504ce00aa73bc54f081539be75d85b89cc3071c1354e5d8a56149c72cc3e91a612f665ec82d51d7538d62a68e139c9235c2708c54d0a86158c2dc4e0b8432182c31782ee93f3071c3ec48019002121c24587e8900327e424788009a330734307c57f1ae2346434f85690c1d37b629685a08b83037c0c385c09b6b39e41384d558aa23a4c6aa8e5a9b63097c2ca857a93d7071c10c447f93d611fc24287e293d727ac24587e09b27097c1604cc185aa33023f9c48f0fe535360718c268fe7120424387f29a7f011419d4d37816601ea694c595054a0a6a3cec4870f39349e73b82709a373aec5ec411b8c5a179408d4d0f887e114c4e24c1b9836343a686ce3b04e133e60c282f493ab16042ce47d984b209aa3eac0090e1912263ec89d50faa12243f149d5891612444ea47d9891a121c24787d899ef261424887b68b830b542e04ccb839638da644c31907c20e8218bc3170d79306e12c8c1a9883164c2974c278a5a167a612c09f05d51d0e00487428e4f00243934ad785aa2b5a27dcde709f5304e013801701d9100620080a2973b038c136401d803a2e725f1cd8f0b3d2f7e333868a97b3162c16a85b8973b026c1d14b9587de15720ddc1bb1bdd2e161698d711a7e37ba190c321062613ca341c5810d063a4a350c6a10d6d2e0e21f8453138d2dfe1988e8a96fb02ec20445c18b8239ca5aac53109a62d520d6c53103592d762c38ebe8e93133c3a44b558b2614925a7c54f135d2d1e2a78a008a5b14b434f4b45802e075a15cc2b9037635b2358c6b10b3d14161a08504966f14bc29385351a612c9e19884f88b8f15342e34ad79af6)))) (q (q (ReplayFast.packedGroup 6 0x1a24572817f15ea08cc0ad817915ce018c2738afd02e62ba4058804f14360d941e385d50c76027c04e8348896b139c57e868915ca05cc5748181160212d457f84c306c610944e243498692294c27e8c168d13340c2738afd078e2c64576817102ee05d450d8ae716022bd4057842d0d11139e5798af1013a139a6ecc1bd04210dee1bd871e9b3f250c57a4b1994360f5c5828d9f16050f5e1eb86a395fe391408b817315d10f5e1eb8e4715d10f5e04e810b15ca2bcc1eb8dd915d90f5e04f83d71606042c5728af30b5239ac57c80ad02b6012c0bf8af5046e05e457380630baa18ec351846706b60e1458c83469cd70dfc23346a389fa14043518af89c8f391c57943d787ae39ac58081811c8937661448dd89cd70f541e583d115f22bf457d837b1a59391e04e8d2115e138fe13981ec9c2f352c5784deb86ca02bc1e38051047619f45738063188a13f428a8347160a18ec6ec829515ea08dc0b385d49bb307b401280fe988b08ec0df81f3188a2baa68ec0b91a3930761e28309072d001e11d8af0800705ac0268277000217546ad85ef000e079a000c001000630726dec22b047608f45768af5035209dc36ac1e70bc21b526c8c515160535ae0698f009a9702e4681cae919ff042c50d4cd595f6126457c4c8f95fa0df45814c4780ca08bc2ea4c4583ee2bcc1448aec98670c5471f4c1981a203f260bc5591609303617b8af297d736045cdc30315e52c661838af6960f0a245794943850a2bca288c5111cd524364868ac306ca338a486c35d06c22b52480c98f05a6258247fc8ff121a0b6c4a148ff85aa0b4c47f47538ea60b54169890094c7305c531810f17351da60878115022e2c623a7cba7042a2c1a383c7070ee2038c3b4470781be038440b46dd8dba1d3c07287069193038c4644be59866315c0fb8ab097c71f9c071879097bb0b54785484b9096123c3b64bd1859603aa5e3c01500520cea5dec0431b21275e247849113ad0dd61ba84f2974301ac037847b00d2348c1de40238046007c20d4b8f820e2d92598c18701be2cc2544c09506623c7a50eca89143a0854539467b8ae619ea33fc67f1b7a29924afc253045114b60e5852d1ae109a6014802704d11eae4af87ab090e1e924afc48b091e257a098c027082e11f40988476931b263424587b690071fac243880296ef122c24387e496a72d4c24284810f492d4e3d4848f12b92cd61698ecd1e2101160228deb06752cae2b4826a8c6f065c26246358c6e18d21dbc3b71c2d2ca63f580e30f292c7e2cb82a28803163c200432186420e82542cc5717a609dc64d4a6f9ae63c1a313c6270c19295e0e48e70863f0c7c23883a2921f0a6c14f817f1e0603f2307c1cb0c1d23be1f9856090730fac791482b9d4e13aa408caa1188a07dc61647f39072072c408425d85b6097415947618a9e161c205475f8ae23bf23a9c94505b6243a399c1610162176a390c24504211c7e1ed83568e37130405d84c48de31bc438f4713838e072447747118ebe158236cc6d9112a071c41546d98396072440746b19d56045c0858bce8c93192408b810b17811926524810d153d0a2e0f981ef051606e2322c4470b06166c6a58e60826711b409941d989e20762301c2330ba1169e1ba835082fb0c2c1e68346826305f409845a583020402096c12d1e3628ba259c4d30a6213d20dbc1b7048207b2254c593094307cc04e810089330f8418c8358875f0ebc10e44699d762a4a22dc23f1b5a347a228c24903e511160718eb683b301140ec443b83d2074a215c54f08d638da193c3f3064e157432284e2880f1284042430d88c216aa17cc6030c910aa61e6830b0689067e0688468831305b46ec412d8222042c58f4039807204b42cc8464825b0c340c48eac807304b4186805317d200e40cf82a9088a3a12154c5af0eb5067e029845b1d0900e65f4809b012e12a4186805700a600e4757849b14ae2f940838b2a807300e4186819f0552126c21d87130ea10aa60cf830d08a21d120cfcbe900a6062437e875b0e8a038c5948a55012e022402a81a101c60be41528b77080e2d4a0c4c30d09361c4c542412d8b4a1c4c24c85711d8e067c23c811d025a0c342ca8761031212cc3a9859905521c6c6b5861f0c563c420cfc5a50132025c3a9859505d61c4c0c4830d0966067c21584e9088a1ac459a45a5831200e40c487f30eb506262d28713031229ba2d2c75303120aa41868099012e2ef43ad859505d61d8416a85a71932169466a45a78ea6025c0448019001e169c5d042a9861a1cdc389849b0e6106263a987330552126415487110ae2125423c811d171e0c340c4830d092a15f42cf869f0c3e126c2b88721056a1b62390c57105a61b6636c812d0e412e3e2be8be28e230aa4186849b0df91ac639882d50e210aa63a98089012e06842cc809b00a612a435882a915b72f4460c8aae8d63025c3a9859900aa006435882d11cf51d8e64e8501192d1d4e3b180390136025c25487530ec616640298019001e03b42328be515b6041c5c742b584b60ad25dec49b06192a1624387508ec71d8c537c751090e0c323b1c7130ea73b1c24c85710ec611e224cc30d093612643a94763812e006416182cb02611d8624d87108ebf391c2ce475d820e0414537473d80aa014c361c5770ade0a7a2c0c54f17b90c36186809b0132) (ReplayFast.packedGroup 6 0x9dc13d8af480032bc41a48af902522c1428081a500b62b940b6842d057602fc18180011ab509ee578834915f204a45828501034a05e413985e115e506961a48af900b62b9405f8239047a2bbc57a827707420622097c00315ea2bcc17b8d8082532bc402d8ae502da0d2457c842d008e2b9c15d80bf02f208fc1fd80c31ab60494139827715d22bd417d80b905c604a40cc40c3808e2b9c013802500ca019c57780c315f5049602d8cff15c9030e1f28211025e0e8a023caf1008e2c1402d8ae50032007c0bc823f07f60a1c0238b0500b62b940b2806306922be402682bb07860f941f583df0bb62bec5808afd0c7e0c2c21686a30689011e57880c301420d2457c804715da140402d8ae502ca02fc0bc8239047a2bbc57a81a91b7a0ac413b827b08521a140d28b0115fe17b425a85e715fa13fc09240c386922be40238aed0a02016c57280bf0032007c0bc80c3085e029425a830301462bf4578827707ba0f6457a8af316022bec17b8daf0cfd10be578805b15ca011c57681a515e609dc57a80c302f217820d2c34915f20f5402d8ae502ca0aec031804d0bb618fc2ec85bf008e2bb428080db83ce002c1a3805f1435030e1a48af907aa011c576850100b60474572816500c6013415d80bf04e6098c06d840d060617642ed8d5b0b7e18fc21781e70016069406183470bea15b2181c34915f2016c57280bf0032007c0bc80a5096a028c57e83dd07b22c045348afa808f001c36a8025008e091c4a181ec808f016c08e8ea5004a011c25a8afd15e235d411d8e0704c60a7450d8303015a2ba2023c4fd16061454042834915f22c141ea805b023a3a94572816500c6013415d80bf0032007c01281790bb6356c31f842d08522c0457f800715e237146ba8afd04c60a7450d85a91b56119c57d8385008d02160428af081af035c06c851e8693016c57283490a222bb4579827715ea09cc0bc852315e2178617b82ea8a4708f457845118a22146c581418380b62b9400c801f02f2060c05e8af51b6e09dc576451180b6009c28883548693016c57282bb017e009c29183c307ce0f841ed8b0115f62bf40b68067096a356c2138aff0bc20d241aa45e18a460f9c580805b15ca0f0c0b683db15fa12d405f82bb07c22bec0338d5b084e2bfc1a78af31bb62c0a291c0271a62016c288ca1b069239121d0c5e10cb10a1e6a580a2810b08ec0128e3e80b7021402d8b0502bb08fc578405b82ba02140688ae700c6035406982bb15e208ec143805b14362c0c1d08d2f15f10e86576804f07aa174c056868915d1016e143808515e208ec576804f01a22b9c0ae8063057617cc2e9805b14350a1e0688ae7010a2bc411e8af504722bbc158823b15da06a40ae80a1057602fc0138d610bce081c092854108da0e8c57d415d810a02840688ae70032007c0ae816715d22bd451a8af0810b007c00c81790742028c0428af515e22bcc14382f71dbd0e86047808515ea2bc46068252810b034457380bf004a0e8404285e90a220fac1f28b0115f6299415886008a230e8406a80d30a46144458145238ab20e82042c3a107f6034457381670a462bb4027806301aa034c15d80850d360f1c1e28af915f6147424c469b804e034c06a83a101a22b9c0b380630576148c576804f07f6021400f801902f21a6c5808afd1b8a2bc234dc3c907a62be428e8c8f1d3d0fee00c801f02f2029425a80a307be2bf21d0c019003e05e458283a1014a12d40518afd07ba0fea300c69b15dd17ce1ea83d119a90e8658280d115ce059c2918aed009e018c15d80bf004e009434d8aef03520ac430082070a822bec1d080850bd2049423685f307f716d458043a1804e006400f817907860f2c1ea83a115fa2be41fd8de88c03018c15d80bf0c0235842f485d3024a0f541e8846d15f234d457d469b84220b141054523960e1a6a28fc51f0a4615ea36ac02503dd1a6e01281ec85770aec115802503da0aec34d8b05046e367a31ec0fb0c7a0aa2351c36514351a6e15d822b004a36440f7450b858a0ed416042bb95da08b4577822b004a08441168aef04660aec57a431f86fa37a213dc235085a140436a417b82f203f20b0c501068d011e03783e302c22c140bd8ae915f22bdc1ad83ef02f2286c1c6850b09fa140457681bf047636dc02386ff03de00946a5831f04f62b92285c307078e01441a3810b0c7e2bcc5728deb0b4a19f4576828715ce08d457a80630e6505ee1f7817901720e2c25d8b9b0341058657c8af707de08fc1c6816117d62ba20b0ca1b02c2042c57280531b361694009802701aa142c786416180620c1c1e38051096a156c6fc8aef15ea01940b0822f0ba6042c5728c451b362bb405f817a8d13286c57681f715e62bac1128e56846308c478a44e79682094a1ebc5bf0cb105e650d8b0302f22be41eb8b050a262bcc351837f0d3512d60578a1a86930dfc581417989ce2bf458c8aed009e056c04f809d078e1a24572817f02f206040b98af515ce2c04574823300c602c42ea863b14360d941a484b5084a2bfc4e28b051b420d1c1838b03070a2bda4e2c3d7143512d658c8aed0d122b940bf8af50466056c0bc8ae700c6139c57e817315d202c40278a1b06ca0f1c2ea863b096a305c28089c51609305e1a381f7060e2bac5798b031bbe2bda4e2c09f013a36821a4cb1915da)) (q (ReplayFast.packedGroup 6 0x22d402f85610d1e1a542fc863103fa36240e488a1058a207a07bc3fb11ea0fc44788e81118a03dc264843911b2238402f810506e21582082c8e10b120bcc24a81050cc61aec1fb4431859622d2082c3fb11ea0fc44788e81118a23842c488d9081e10e41798495086210cc1ae810507ef16ec16588b505a60b1c450410587f623d447080f9112e2364207843907e223c435a86bd0ce2194c3188423020a0b3440f82f51d1222d41f588ec87e303dc1fd88f505e612545ae86b70cbe0fc41f784c90872118446c88e10e7e23121f8c2f3030312543b040f7832e0bcc25d84bd0e0623840c084ff118a017c2248d41153e2b5407b824f1b0208e411d83f107ee084c1158a91096a2a0a27fc3fb11ea0bcc24a8e8111e213762a784cb9aa22d7225ac1a907ad12962c482d31b123ae42dd418185e6060407e80d301aa23842c482f30302236447084a5096a04041fd88f505e6060446c88e10b2a171407e85ab11e2110401385371bee3c9446244b5881e03cc17984950872169421985c50cc623c435d8b5c894b0bcc0c0810111da23841fd88f505e6060446c840f01e612542ca80fd0af6110426e84cb08663a0432e88c50ce238ba235ce490b390fee17984950a060fec45a82d31142236424782c70f250fee46c82cb07f50bce179846b0872129433988f4894b11ac23088c511c2236421c82f3094a017c1b8c68f0c820dcc1b8832306520d0447681ad11e11296179856088d711ac45a8637085d11ae179846a88fb153c1f1446b9d861312179c8d907de130424688cb11c20fec1f784c7030a065c45a846b11ea1184166881f07de131c0cb88b50b12061416388a105a60bcc31586290ce2344c77785b902aa23c42a483bd078234b41918b551d1223b2235cd8f1a2110be46c83fb891e1e4a092c12519e10fae2988ab887c719bc2ae43dd88ba112c22b89b687af01942ff41a1817206821eac26906390f3e0f280f904fd0f366938e3687431a443094399839636d214fc29d053e091c0054349980a2ec40858a7c868b122c3b84343839a0c0e3388d491656139217ec0850a4d0bee06f80e30f6d0bde28a845085c7010c609833a857b1d3c5dc42bb863a34c214bc0150d590a1e0468e0484f72f8c07080df11ad09766b28e9684ab0f3c7204241840239e2110c5450c460aca0f6c8fb1211079e54a8c7b06d631da0f0cbfd14c207dc60141df8a9e11ac3a341db98ce30ec0fb8ae28373238c40d874711c906960c380df18c50626754855e83073a4c2af417b891e1f2a0bcc1790fc2037c468417981c2038c3c5405b80b62c3a0b7c3ff0781057e5e68b6d020e2aaa0aec25f1dd504be742812f16420454525412f821e042451841298ae215e414e4125921a0dac565405980aa016208ec6b114c5036e08e82b108fa0e4c6aa40c38a9a2e5205ac20104b90296401848f091627ea042c5770ade0a6a041c3c902de1742040c0eb1d39016e63682151859000600080b50442393a023c3b3010100060008ae51c2e011a02cc1af1865011e578804700b2286c0fb824f044a2baa02ccd7d15d9011e17e8af2801706e40f74007878e0d746ae4001800205ea001c1631cbd00060bc801f0032009c1a48af9008e2b9c00083c307aa0f4c1e683c7160a2c0457d8afd08e60e7c14b815d080500060018b0500022c0400c801f024a2ba441c8af08007016c5728d03000600045808af10016016c572800715da021415d834915f2140409740038016001c576834915f2016c57282bb0106016458285010006148c57a40838142002c0038aed00022c041a48af900b62b9405f8083096a2bf45788183047e08e407d8b0515de178c28083d680b3002c0038aed00b62b9415d80bf0496091457a8aef02d609dc6e1400b800e2bb40008b0106922be402d8ae502f210a457f800b096a021457e8af1014212e40c1823f047212945828aef0a0219646a3812880170d2457c805b15ca10a457f80011602006400f800b02be05ac5748af5097601645788e5505f63bd202cc0a11b95002e02c8af50a46062402d8ae5000e2bb40058af304e6016457a804715ce013415d81790ba635840ef8af105ee09541718aef055e362c109824e8017000458080a500162c1406183eb1b42036a02cc34915f2016c572800715da013415d8277014a002c58280c30ba6036c1a1800715da016c572804d017e078400680591435036e02d8ae5057601342ea85ef0c76001c576834901b62be2005c0a5000e2bb40008b01008e2b9c1a48af900b62b9402682bb003214040c485d50c7617bc0f38af10016371c1a386a315f906260008b01008e2b9c00c801f02f2019c57d83e308e612ac05140a595e2001c576834915f2016c572804d057608fc11c8b0515de140403281db0cb1001e00380a48253011c573834915f211b4239839915f502960238ae701b2009c0098019003e00940f681ef1e1a143c58140858032007c0bc80a5096a028c1ee8afc800300940008aed010a091c71f800115da0214123805b15ca05b41a48af9085a011c57382bb017e04a46ad806515de0af42274129804a0622042c00115da0094042812915e208ec0c4c30309fa07ba094caf506922be405f805b15ca02140c485df00022bb40b6842d009a0aec6ad8c4715de090406185b516090216000808515d9000602d8ae50002) (q (ReplayFast.packedGroup 6 0x3ad454f401d9d6a0bc2004c09903c6075c6c082f10132078c6c08053149202640f18d8100aa29ec04c81e3012e075c1548d81011206640a48139049a094c00080571532296c214800904e6079415585350eb10026060816500ae2a6400480fb0c7a177451185e7024211b400e42a98132014c52382eb1b020aa2175c115021e07dc58d42a980a62e920ebc01b049a003c0eb8253055200020f1c24d04a60004029801b06560bac2f781e286573ad402a80530c920782175ce15055314dc156424d9d6a002402b8053049a0aa45248ecb15310aa654f824d849a006415482eb020e0bc45b082cd1b490bae0298bc085530934087811700a60aa45cc424d81320224029824d0c920bac5308b99021e303a178c05505e2043c61581f718850bc602a8053174e07dc5d742eb812e02240cc86e701320934029800f00360d2c16386bf04120af650e8b0d021e0af2129c01b001e094c02a8089013209340e9881084a70264044825300a60aa46088be902590aa604b8089059a06620f1c0530ed229140848a2881371664156407d80fa0562000c1e301360aa404b805700a6006400782eb01da04bc74e8bad1ace12ec00087090eb6038c5908b69085a2dc2000c053001e0064076812f1d3a12ec02a82f10656038c5a6848d00010cae029800f003203b474e818500aa0caa178c053001e0064076812f1d3a061421c8ad685d70aa402a80530032003c17586f901da04bc74e8439030a1d1468886a90c620bc416882990e1e306c07c8a4b03ee2ec2195c6ed0dfa0a6468882d11af50bae04d875083c70bac5f481e285d7014c02a832b05320b440c282a901361d0c004873b05d6388a195c18501361d0c00482a90e1a2b5c175c2eb08a6111c3a242eb8e7610fc39c409b80aa014c04d83f10e7a36c4776409b85d6026c154800917b215343a042eb81361f5215fc5930b5d026e15f85350132026c2ac808904a60bac4f0871485d70aa404c809705d6022412982d518e90afe1d48099012e0bac00482bf0e190aa639382a90132022402a800f00360cac39b83a90a6e094c0eb8eb28753349401c432b86561cd4154809901120154029825313aa3acc34f869d0386352468983a90e160a641688a9287531f64379432b86560aa404c808904a631fa195c0990112003c00d853304a6075c15480551d650afe02a805315090aa601c82a9055a1c9c04d809900ae014c74084610e6a15642a7873119f62f9c21684dc85531c9c04d809900ae014c39882bf0e6e3a0415487350ab210942138580857f1cc421f872a85531c9c74084dd0e69091661085a91855090e19884f2835f135c0d784f484670ea412140379d060cea003c3ad006e0d7418380070c6a0caa0aec47302ba000c09b421f8a8213fa102c413131505b62128bca82d315ec0b0c419082e00aa0adcc7908522eea074c4c902ee130205fcda501d213e2058c1a9045a0812002cb8f1545000e1d882c08003000c5b88b6d000200141bf8b72800b2d6c51880af07920d6c5b784b107f2192c00280b9146202bc02b804f16e618dc5ba82351c3a04bc2e88b6b02e601941f08dbb16b100160ad816d02d22c8460c8b2e80032db41ad8b69146200145ad80af07920d6c05c816107f212b405f80b10c7600045388e0916c90006032806100022d6205fc4ad0172013c216849d092e2c846cb817314ce02fc068819b16ca2cbc09c823300c6355a0b0c04f0c9e1934325863b0c8e02c42168b211b2e007c0688b2f00c605a42e8822b046a34745ba83e5186e2daa058c35b1bfa2d9c1c28b72800b28c405783c916de109425883f90c9e18ec5ad8a5305522dd45b5812f047e01bc1f28d1c8007000c115822d16b22d6c0028b3f03ee28c2002c1b1043e082a001cb6d15162dc41e4835b166602c41fc864b0c9e18ec0b1804f000617445b58005048a2dd40b08b6916e60dfc518811716dd09160318b2f00ca2d640028b7116da0f241ad824516d20d1c27e855a848b091469a84750932148428e82bf1bb1000e1e280b1000634ca31bcb5b0a260fa468f46298116027c2044623892212343e346178c2e110422b892c8c2f246c22589268c0335cc0fe4317862e2a4a062c3bd018a0ee22ffc4810ff5116615d852e84cf099c45f88d284cf116413345f58a663a0a2f9ca33021e2c8a2f7c769022604360868a248bc701a411445d9858a0b246c685d88bc313140b985de848f04a412383f08bbf1c6c0cc84c48bb72ca407080df11b5176671382288bab121c3c645d396761d745d145bf8aee0a7a2ddc25b0a8b072c5e14523931a123c24387bc8a3f061c63145118aee098c505450385a611a2117c233045e30f21cec5770ae615e40de844f0e42149a098c39d026112a62ca84a8885f15d421744ff874e307225ec1731acd12d60348db8876f02dc1db443384c63c0a218c593166d10be20b8f0e87f7042478b435187ba27220dacd2d06a20ef2020c04103690fde1228e1e87e315c43354125824a24341b3836306be2b02092c12507e20db41b48ac887e3335c1b78abc824b049466c43718e9632b2179c3ff06620ee20e0c24703e506fe0f781bf09ae13d207bc0f71d4623a2082c1e9038103de21782f3092a03dc1f78105112e10c430b8e310d7104161f888f107f623d42c982f301ee12e42d5853111da0fbc74088c51a8a) (ReplayFast.packedGroup 6 0xa45a2407980f20cea082c4db02090cae130832a888f183c37343dd892e17741ee85f50e2a0b342ad8979087e1c0c5c1443f888e10fc5eb46e392aa123c3d14497858a0f721f9c6e305a61b921eec5dd003214cc38a8599049e0aa61568c7e80331c541ee85a10d4a170c1f982a900310fce1ee82c70ab500661f9857f00310fce4bb86631309006624688a7003224e20b4c08f1c1e05a2154ced5092e15844ac83f312a1058615481608e07153477445dd8bae1c542ee8703091a1c222eec2c70bb91c6e1568cc28d4f028435345dd8bba384a38ac2cb0de51c3e0f482a28b7f15d42df45d79c6a279a2adced50ab504161308104837b165c1da820d0bae06f4050816887070e0c1c284c08e1b218c243887c8dcf38d407b464f8c9e123c373470b83da083c1a087528e13168435285c30e1215fc354863108d6362471a8b4e8e13255c2af47038b421a9435dc5c30d751bf67728c2e8df312443d246f39c6a156a376c2eb0001021e0368069010e024c4af40b19ac602c2373c771091a1dba36ac32f09f51b26290854b10011b1613283bc8d7f2814247880c862b131c1c384c484eb0c5413a449380ea124c2e746bb8d22157a358c55d0c7b0fbc31e44858d62123c242885a8d631dc424087728cdf2504243893a8bbb153c22c444f889e17722e9c5d30cde2902356c0e903321322351c481091e1fb234dc0a118491a462a68b4683db07b416d88fb127917fe2ff89f3090a1faa31fc4110c7d1a2677c82d305aa23e223ec58708f900160028bc88d0b11bc56945d38ba604440858b2c8ce719cc342836d06d22b62342cac506de339233fc0270675021626980848ce733a4682836b15b919be3ae8a588cc70fcc33946558caa198a335cc53021e2ec2331ccaf144e2ab218fcc43180230aa18ec71f063a0c7a32ecc7918ee0d8454a45179b4e066a18ec517063917c65468ac70a822afa1f1c54d07c50dc61b885f1198e2aaa32ac65515560d8c553465586ce1d922ffc48f0bfd17c62f8835d1549193e3b8849110a919260748de08c8319043c584810f0d1906247848511a118fe3db8485131518f633886811d2e343c76e4413882627b424287e48c6f278c24787ee8907246424146178ef6123c4314411891e1042223c949088e256a2f7c48f0f21166e40b84871039161644d8487113d104624087ba840b104410245118b36166430b859b0b0a167434e8d130a21166e76a859b122217bc416863701ed17be76a80f71daa166c16289030bde24922cdc63d0b0a166c35486311dad18f676a85850b361a7c6a480f7173a264a31bc5a10d5218c435285fb05ea071c0fe81111bd918d61f786728c47072c0e488128bdf038c604458d81c2038c3c241e1850e0782274c14105e90bf611d82fc80af136c02b44d589aa13a20dfc23b037d00e62c680388bcf115c225895a8a2315fc2cc861713ce14444ce45dd8e4214a22eac7df090a277a2e6c5cd091e12043cd45cd923a12143cc45c785a6171a2c0c989091e1ee2102c205131114862908487091e1ffa290c9f709161f9a22cc52113ae11622adc55b0fd212343ee455b891e12444ec452193ae1f9a28eccf7091e12343da44ff89fe247c245879887f32ddc1fc89f48a230b547194505891e1e12241c91d0906245a27fc48f0f390c3e187852689870ea426144e9865e13ca14ec0d50539135e04e80528887110c3c3848b11a505860b0847687130cc41ff82f31a6a0e22067c0cf1df50a7e0508358810b15bc2bb8575053e032407e809d02fe0212258c1eb0aad127618084c6810b135c0f78084836715dc0d984f4851708ec14544979c521aa4239c6311b11116624687da81470b7c17080a288a72f340858aaa8887123c2ea4413891e12043fa42fd8b2e08f411f82fc880707a429543f996ee123c3fe40bd817a188c4da43f19ae21a943aa83e18fa2123c4e043c58f2e123c489401988ae00620c1c18313790ec64a4848f0f41048609087c7091e12144dc420f97ba24145ee82db126d06f60de820e8753023c04f8198874f071c0e488c0873313341cc434b8402152c73c8bdf0abd0cb61228c2c84d309a415d41698aea15e422c4001800205a20b0c00102c10106000804086570004288431380021952187c00108850bc60008f0c85d7000471242ab800220e2154c00106250996000840284a70004770424d80020992101c0010659078e0008a3483c3000470d41d780023882051c001014500ae000802a83a707340d3cd0d05e9065e0c382f48307123c3e640bd891e02f20bdc18701be2de20b2c48f0f91055e24787d2825b18642c84121890205ea07dc03f0d7d039e6768ce108de2fe205ec48d0f8902660c182f4812f0b1c166882e806b00d410a81a700e61734101408981722a3a02bc1e91db1015605e8db680a735ac07e403989a2141200eccaf18a61404662401b874e0eb458b401981c60c3a007c1e502ad000601c801d012e003c27480dd0002065c02b400f8036003c0e980990112094400c80e701da0154000819700a5039e00d800f03a6006436280e70d92071c59e405383c2014c096401d803a025e164800080af0264044825100aa014c007801b03a604b40f0401d827213a409c80990112094402a8019001e006c0e980e7169628e4517400988c23512000c00104a6360c0eb8009003a))))) (q (q (q (ReplayFast.packedGroup 6 0x31640b5816718aa087c5d88bed033e313a039c693095a145a020cc4900d601b403782c317da30f41dd82b10e3100d61e583c918b20aac62a403194fa00d40c2811718a606bc0888b4d0692010403980eb02fe04e404f8bed18aa03240568efb189600c407f875f0536049c2ca8c131c1a11942338b0902de09541cf8c4e80e7061405a4041830a19f41a44035830a045c62981af18aa04445a68349019202b42bc85730aee101c584802d096e0a4412f826118923bec62584d1006a313439584d7068a31540b180ad027631240168c55009610bc0208c3d045e048a020c06104121c841098c5900e608dc6954035819203f433e809117da04ec12a8c4f0632126469680410ab6307c3908035187913460648efb189600b41ad8e9106d634b46288de90cfa313c34b8bed0272095225bc18502222d3432b8348885f10bc01684731bfa18e42e580730426094461f4407830a04445a682a10691048e24f82b100c6048c2f48406835f30140d78a7c88e711cc60280b9187d11ce53e8185011602d2217cefb18950d1633e8bec844313c402241af869204446ce8b4c816b0d2408886ab169902a623f855e814b029405482c7016a06bc33783450a9a157c23f8584835f06bc2398221085d06be05481af05a6121e71d80f6835f02a4100854d05a606bc2b28e6e88e702d431e44438a6204c2217c0b50b1910860e3869f0d52352425b440d800206f408242b3840206ba110c219015106be2a682b3044218942b181ae868b02941638965090e25b2173c1cd085506be35e8e32815302a405ac2cb014902a60d780b5068a029416380a9108a0b4c173854d0e190d16432848710fd036e12d82d30b0e15442688e5b04421ad430f86991c32103406d40b5835e21142cd80a5058e02a41a281c30e0621e4259850301690fe62d48c8a868b02941638c6b015106be16680a4816b21ec2438860815320c42438836814b108405283f9035e2002052c0a505861eac39f82c9068a02a427f8801016a188469e89f88843153440040a58152108428880a48843148c05484ff08860b546608469038612cc290424183aa093c61641af8842072c22141318b2a06b45bf84d3066a0cbc2bd8001035e10ba054c44304820d1416287ab026211cc05486950d92157a25bc4b704e109060548521048204c225bc6310bfa1d72244c11103f911fe0e3847e8483071c120847f8d1a1a3c34a8d490bf218c43b042419da62002098c0a90a460b24161873f0f56096c1a285211cc2184c33c8241100102a6054852305920b0c39f87ab068a04c41fc83eb014a071c6af41318f56096c1a28ebf100102a640080a908fe12dc1a28443058a1eac12d84890262165c2a283f916fe134c12384b30a622b3472e8281039e2a2400040a9896e0d1422182c50f561224052860f07f220045bf80a90b8d12de109876703aa12dc22181c704260bb407580e3049e2cf225bc4430ece0fe43b487e3068618ac34684b68ed3110c0e3821305da0754075819d16611d9e109848916fe10ec400853101523b54052473f8596110a2c6c8a9090e22ba2a5c59308cd0d462c985aa83b716343e380df117106fe0df82cd09ea15bc2ba8e831e320b240ed85ad08ce0d4466141db84f635e42a581db051630c464941db83b6116c40841bf859a03ac7418b49148207dc5b181bf16ad0eae24789be856b10f439f413d891e270a072c3ab01ca0b1c4b840e591e61d9c4d882d305de18ac30f8def01ca0b344438201143103963b389b105a623cc40580e51ade318c306861d027a0ad23b3c2cb0757202c2478a02867b0b4c705432181c60cf2124cb7f064101fe28a824900fd0c2646681c710ad095618483ab04aa393403a47138ece1c4c0e588208ecf1c4c44146d58b321b541ee41bb837635ba123c593048d1d9626985310b2639743eb80a1049234c45aa416582ca22ea3a8c1e514de27e20b2c1650eca21344e382c70ea11d9616681648ec309c43aec1fd02220bd23adc1cb18d51d661a18ece8ea308644a5443b8b2e134c26a84f3066a397421d803682cb05944db4219838e08646ea8f048e1f3b7c6ff45718af215c4387474f80b212ca3a5cf1d11491d1e15385950559093612682c08e8b2b2c2138a5089df13bc360412d888a04b2311c6231162071c423420d858e08323a1caa9155e11bc52e474199da33442da8cee84d309a469846279d42189c73943fb822a2edc0878b1c821b29543b4810d07f6044c522410d8ed20434514473d850e34822f9c0a11b59130e6fa83570e3e130a084cab70be604540848a4c8343068404e8d80836f06dc37f82288cff004c33f473b8a9e026239ccef516f91cde2ca85ae8e6b29745fa836517e51cce5888a1f06ca2c4a398c04b00a22a9a2dcc5710b711cae62683d318a91c9e2a7827a8aab01b42aa8766848f14c42d64129848e04a214ec29d0af512ae24d8e76818b12ac06247159bea12641aa831b08ed0cbe197833504a5039650180e510151c260e581c910290d161a2885d091e1dd2381c1c90396166a372c1cb0392206a361c50f0d851ac62a689d08b7315d42bc890e84bb153412e85b8836b34b40da83be868b121c1a240c59ab2031231ec993090e26a22fac54d01ed178e2a686b082530ba409445dd80da178a2adc52f06fe149a1f1c54d1c660f8c31e86b4892f) (ReplayFast.packedGroup 6 0x6ae6e881aa805f00bc07582ff021906be0758d7f059a2ce20d5c5a50989068e07c86d88113013c301407785b6003a03ac0770f32038c3bf407380ea01cc46e40758396068a026c1ab1a8619ca017c1b7035e16cc6a2804d1122022444a8537111a00bc5ae86b70cbe0ad4447402f836e351444881af111a0d0415f80750e2a00bc02f8744811306dc0268d45035e077c164880e809b06bc04482bf1a8a01340f8820905960a5a104c6ff16b507163608d7e836f08240d780890b6607140db820904b206bc04485af0afa39cc3068611079d06de15f81b71a8606bc2a781650caa0fbc1178e690c2508be10480891ce508260d7854f036e16cc6a282370a6e082411784cb092a126c1c18934846f351404481af036e0afc6a1816b0596153c07582c90e02209c0e3820c845f06bc0448398836f06dc0d7854f011216bc2b784f9038608320dbc1af0a9e02240db820d874209c20dbcd45036e0b2436c4209925207860e5842a836f06bc04485b3036e071629b82590ea20b243138c39110106de2d7856f0b66351415f81af03ca14ec01686b309f106be16581af011216cc15f8d45036e14dc0e289231ce61aec30941c5838a123c3f841c5891e1f3c13c8809087a3a620dbc2cb035e16bc2be82bf1a8a07140db848f05921e7c3f888090ef2346a0e2c2bf13fa06bc15f8d45124609641648a011d7e21820dbc2bf091e20120d7c1af057e235a0d7c2bf059617ba044c089057e0b2c13d4089836e06bc6a285b3057e04e402682f703821bfc16180891ba60b6c63a41b7836e0afc2d98d450596071417b86ff01121fa20e2c04d035d06de0d785af036e110407c804d09522f3a0dbc0e3059603843c441af835e038c16581af1a8a037c3cc41af9a8a223c2478d4505961dfa0d1c1c710d1067e35185d482970c7c1fd8ba48293052407540f181e2052c1d4419b8b2639fa0c9c4610a6e16ac3a385b282c7058c549418f87ea162425540f182e203c2055c0ab1c85060e35981b6816f15bc2df4047816e011a0bfc4db08050586743816082eb14c427b416b878a0b34163882311ee086448a41678306059c165897c82cf059c4a689cd009205920b3c2c70305058e266854f0d6a1adc35c86710cda170c6848a7906ba15720a1c163039a08740a1814504e1050e6a4862b02860bd20b1c1cd0c12182c69e862f09d209c20aecbc51542041c5b14157838e1804730413f80be290209dcb6d0b522e22093ca950b522a82091c05f023f072c0fe83030bed042e3b28e8282072a1c21140f582ae270a078c14b03c1034617d87828193125426e40c78a620d42060c461014902d674080a4815b1bc436740a7973e13d2051c97905a610fa049c201067902463998735027e2c92044c5511901020e0518d9280ef038406f888e80eb224424f8892809b0794016404985a615342c48e6e80630b54737402f82061694018400d86f2350a003c049001a001c0e58072801b0134127807500ee0d6c02680070b061c4423583cb0b3a1a7c12782ad18fe14e41c2837f09fa2a5463b8c790e6200bc2708307068e18e40e581c9038a1b7c00680f5082a2eec34c867d018e2fba03bc24f0a7e0aa203ac2ad089631f2039c1c91031001e127800700e60ab46058a95021e04545dd8d9516b501ce003824f055a045c54a4007849e001c29c82a8800f01342d086a90c62012431182f5049e13f41568c7f18fa14fc1c2837f070e31dc63c8c7b152a001c585811102162d6c1508bba80930754024404d83aa1c4c024c24f055a3082020c167188d00ee1788e9a806b11b41d140319cc611e2016c031180a29f4039803518a201040188c0508e600d462884bf005a18a40cd402d8062301401a8c51097e00ec5848a7d005a029c239813900921ce4204840501420f0c1ed83d907be0e946268c4f00ea0c2c2e48633072e3a3c164820c809300d46288041870e315a01dca7d006a31440188c05007605445a68107022a2ec462984bd060230fa01dc03518a200c4602847314fa01040cd84bf18a619ac08a803b1699010653e8031180a05cc0208bb0806b11cc0268031180a012401a8198809300c403b8c04806b020c0268035006230140c98a7d0092354c69b8b4d0026041c07e8bb0809311cc0188c05009a020c0c98048810700c46028473009a066c03bc173176200d453e8041820e0102026c03500620554602403b8076068a020cdcd169900d65848031180a01040b88bed00ee2ec453e8107169a03040ba8c49187e024401a804d015603ac09c818f023e022461e404180ee2ec40188c0508e629f40838b4d0082054c0cc40418082312c03b8bb114fa041c5a68043059603c203bc041189600c46028d95169a29f408a807718a6315c233817301fa009c00981010b4610cc276833a80ef00c46028d95169a0104625811518a60e1462b407398a619ac08a8d951699010658483ad06460fbc0188c05187e01cc0498e0300823602039c031180a00d453e83ad00e6084c03b85cf0ca21a4c25681a100620c046024073806230147018c49006a29f402580ab00c211cc0398139146e172431982511b5208ac11c823f0ba2020c61e8c5902d6059c62a821f17622fb462780d102ba040a039c031180a380c624803514fa012c1d680ab00c211cc039864d0c96191c128822b047208fc2e88083187a)) (q (ReplayFast.packedGroup 6 0x1e0378061058e193a001c5990006001a037c2c500c3175c3738d710d3e352403f8d6d038e35c4030807f05960b34354863100de12046c4883e80df01bc04486351d19022603082cb00de134c3738d710d3e352403f8d6d038613e4197806100560b3419a85970d5218c46c4840d108501fe269807f038613e419186e700c20b346b8869f0ca602244188833081e038c211408980fe071c373407f8dce01841668d71011201fc41840899ae21a7c6a4814680ff1084165893a80df01bc3738d710d3e35241ee81c31ada051c4aa406f8dce35c434f8d4907ba070c6b6802b091a198c4a440618dce35c434f8d4900c20f740e18d6d0dc6123437c406180561b9c6b886a90c62018403781c71dce0b244bc80a305dd01be373806100de35c43548631011201fc0e38771059236243db40899c6a259203fcd710d3e352406f8d6e80df1b9c6b8869f1a9201bc6b786a50b8601fc36e80c31d1901fe03081c3091e35c4240806f0d5218c404484d300c2070c27c833500560cbc04d82c900fe067a04dc4d300c2070c27c832f0dce096c19a802b059201fc24286450f9502260448d890821022626984f9066a0cbc3738d710d3e35246b78597000204140ff8b8505f501be2698061038613e4191848f0f4e103c2268e351ba501863738d710d3e35246b6859709a601bc030826b04ae02240e78271015a00045a9408980de134c03086e71ae21a7c6a48d6d16a635c434f8d491ada165c340826b04e215a412b80ad000204146e981ff1d8901be3738d710d3e35246b6826b04e2095c0378b53015a134c27c8335005601fe2cb840c80df1b9c6b8869f1a9235b4015827104d615a421d86a50b861a042788dd3137615341f78df10a8500ae37384d304362dfc015806f058601c6163851c80df35c434f8d49038635b403885e700dd01c66b6893b091a24e2037cd710d3e35240e1826b0aca35340e18d6d04e2366416587a4805700ac176809a80d7170c2fa855e80c3074456683dc80af08643d8405180c20222020c061094500ae2998051005601041ef84d305610106269853300a214ac659817f00560e3c020838c80a314cc015834f18fe0bf42ab402b805614cc26985970a4e129c02b81eb06ea0d345bf8c891d160ddc26985330a4e16c41c883330aaa00ec10180d5019a04ba020c53315620e0465f804119720f941244041815e0f1c299805106b613f40be830b0c7218ec32385cb00de097c195839d051e01ac6378c9b00822fda037c53309a6165c2e2806f040609d4034846d162a0e541198071015501be06a80cd17a6041c5b9402b80561524709402b89a614cc25385d719860ddc27940078b2e134c12f890e8007165c161825f0a3614fc12782b5000e14fc15a82c30006143c12f83dd09f60c8c015806b00da007c034806f058e0b0405f82d1052a0ef41f7845d0b421a9435486430c620dcc0488ba118c900ae29f800307ba13ec19a850f0daa097c2cb857b056a146c0f4802b0002036414e80cd00fd0246177863e80ff0b8416883dd0586093c0f583b50bae0b1c2d0869f0d3a1a0468980a504ca01fc06280fb098d01fe13286c50e6602441c982151c221dea003ce6d040d000e29f807f0586093c00382c30a3631e40ee800305a2076445b82ef1d6218b41b285f903f5000e29f825f0b8a14542cb84d3053a320428d81e904be14fc1da850b00d6345c16382070006019c6108de70dda124419a8308800f093c111825f049e001c11684f103ce0c7432e422d849e3aca111cc7f0a2a32042a68888840f2ce402c865c83b3093c10381c703d2146c61081d90cb9081e0168007049e097c13982af038e308463f84f10a7a13f42cb829b05be088c1168659035217b46b082070a9a32046a782a8844730841118c68856b0adc03fc8c710a6165c161824f038e308415a853113061ac40c48c8105a201fc3ab42b7856e1b9a15cc785091e22e215bc2c31ae238d435286a90bf618c415b82d105de260215bc5970eae07747838850856b093c63f42b18b2e14ac258852485572d8c0888aa08553144c1b842a187f232320a7c14f15950a5e22a832084f709ec3fd429183fe27aa13dc48f13e509863c5848f11a109565098e8114210946060802e847f0c340524237824e2a7a10acc69042a308210dcb2707b9085e4f6821b12ba096c10b421b93da086c30789f2843727b410d81cb0586262c08f80a51d0227bc71b83cd022236fc33b421b93da048c4dc421783962f0c4f840678a9a2032032c42d02c9018e027804b03f501860338061042e018c24786e880c3085c03080650436182c3178196842f018c11b806100ca1b1c36b86cb038e085c3048d3d028f038c1384067846e08fc368848f0e59018e162825500ce01942a386870c4a08dc0318251056e051c3664251847e09420a3c06700ca151c34386250bd6018c03082b70dde061c0a34255846e1b6c247874c828f037c0a342518e2e28ac37a4237859a08fc163823704a21bea11bc2370dea1b7c377806300c2019410d86050c3a0ada11bc06700c2019407182370dc2086c30286670a8e1c92128c06300ca1ba438e81c7057108fe11f86fb05961b5c06f823705861c7211fc705091e038c11b82cb05861b3211bce2b145508be5ad82099776041c54a41b78e0e07242b3402f9a8a02940d582cb005d) (q (ReplayFast.packedGroup 6 0x17c0bc8a308163037c07187e0814f123c48e4093833e190405387e1123a096473a860d0c22024c161895c814f19042e68b9d04b21834161861101262d4a04bc55313a612443f0407786d20102032c54d1409018e05c828c80c315344b940598a9a285a020c0610596010402c8065137d016603080b100b2018c0ed8d6f02ca096c306861101260f141f5807702cd024e2c482db04f901de02c806303b635bc30986690e920f82031c06105860ec416580618126025c03087b3058e24da030c165012e024c03180590162029c0718441017e1e8436980510f2e01dc05e8121058a110c03081d5049e091205fc441081e0164071809700c602c4163807704e2040c30983230cd206b40b3874912a1029e3e382c71291025e031809700b201dc63540978e52016412d80630162025c03b80a702ca25dc2c48481091a25ec4ba813102ce09bc4c040a780c60164058853102ce16ec4c0409780b2096c157820f120a059409689768127024c058848f00fd024e02c806301be061c0d380778162070c0e584b302cd018e020897f00c60b4c4a78041137e0b1c032c48f0f9d018e02089bf00b2038c03187cf058e253c0dd8041058e253c166884f0402273a031c0410755014612c826d1a92014202cc8b900b2229424782cb0f09016645c8505016205942c482ed0082230c2c986f7058e22643a584a51cde125424f8549117a04ac166881500c612cc29884d3035a029c0d98059061d018e1d3809301ed01860b387090481014616a8de2808302fc0208077008209640328051105e0b0c41e82d514da0c5c35a8d4904da0504163876c80a301041628273001e0b24107404180ca0144020883d0596212a020c06500820144281882e80a301041668121059203ac0ed854f09fa02c413c8051172e16a45ba405182ca153c27e8279172611044f48ee301b62522020c06505860104162883c8083153c032858701621664234855f05a20b6416b868d0d1e1a2c34a8d490bca17e43368d130c62018c5ae82f500c212bc2ca825f0186025c136856914f2141c1e981dd03ee0a8c079818b0232014421286650082120422f409783b60abc04b40c3891209c2032c54f017e02a403282c3017e153c2af81c70d1a0834303821d028a0b1c3d94065817e0194061854f0162157c0e380610d1a1a3c3458d490bf2344c782826b1e0e2a4c49b825703ba0b4469440c3817e153c05440bf817e153c2c388991e42229416582b8817f0b0c452854f0132061c163878480cb161c0f2854f0abe1a3c345861b0cda344c200850916ba15a4032827e8127024c44c40b1817e02c437382cd059635c471a88510842260205fc3f10163231c09e87d301620b1c4a940b1827a1f4c058898305a60b3471d885281630b2c07a40ad9a7628b40c640ab84ca0c4c26383e502aa0ef2051c4670e35026e10a8b0a812b0f7c6e44091800214f2041ca43146616d451f406182d62232015c8df00560184162896880c301844cc802b05a60b340bd87f080df02c432c402b91be01bc506886b039a01844cc8c6b12d2050c015406f90d601bc43580a511be01844cc81c7198224ac2ca808302ca022629b830c8107017c0fe85fd0d2a157c2a68a0e80df01bc07240618106237c030802f0112282423089e502ca123c02f81570fe20b34435408989160b2c3f8408391be096c161896880c3039446f8061059221aa037c8df00c327940e38d710d3e35246b6848f12d200ae16387f0800f018403f8995000e00ac4c8808300de263a041c8a900fe183c4ca407f80fe0b14003407f915224ec12d80a500fe263c0e58bc3132501fe003802b132214c4048400780fe001c4c7883f005626440e488a904820d0c29a85f70ada25da03fc007131e20fc4ca8d191151001e015899100c2001c0008994800f20fc4548007127608644c9400780c200ac4c885310e5e093c63f84d304be14c42cb807f0a56149c1f48d69000e2c7a03fc4d31b62097c2cb82850a1603643a781ac8057153c03f898f0106265401584fd04f20224052809180c222a42ca830d059a25dc07582fb027d0226454853712ee017c16680eb05f6290a015c83f011224ec2af802b0d190226162883f058e22a40e382fb0419020e71a899280ff153c2af868d0ce2332c454406180c2264403f883f120e1d44454407f858a01844c8890700ee24ea030c0610a222652030c071131e264c483858b00c225dc267854d064e261403f8ed1107d01fe162868907c501c629885931ded0186288899500c214dc48380a51d020c344c8856f001e090c038868880c3263c03084471329018603080b5132101864c7890717c222a2015cd491e0a22a2011cd4916a612147828640800f149c6d180528007160c21b400180c2000416386f28003165c030800704260b0c015824f0bae134c12f857b000613e436a833500fe0414011841900020254746816100d212e458640239ae21aa431880230836036412682c705a2024203fc6e7000e35c434f8607052100f612f83b504160b7c58f40038056018400382130876000c269859704be15ec68a8b391cda13c420d82c70112000401e81b5077e0e6c23a807f076a0fdc297407f8b2e020c6c9828502d1001e037807f000d02262cb801503d206c40b4807b07820efc1ec8475010501fe015843b00c20b0c2cc82ad0005) (ReplayFast.packedGroup 6 0x51410e40018592040c0018511000200642478e351c7a202200cc6911c25000e1668103010a0f740e18003059614440008d710d4a170c2b08e3d1c6a1a7c30383af13b9000e00c808502060f740e18e35012235c434e865b0d4a170c2fd8e1303f238f42b0854903ba22141f785331442175c000886d0a52125441680f9067e000a048c5111c7a000444240198032021609c82cd1ae21a7c6a480850a220b2c1618e350ef603dc78287ae810b02441ff810306622dfc1798499071a040c04880850bae2dfc051824f038609e42bf8599055a32043488d4d0be9028e198816f16fe0b2c161822701463bfc18a40858122040c19883ff16fe09e427c808505960b0c05186a1092a131c24e82ff1901028e6b8869f1a9217d439382711b0a071c3b54085820609e42cc824f055a02146408b5b0d22038c2fa40918206166404885990bae028c1658bd10206166400084670a7a09e468587271721040e0818e35088e201c223848f13fd040e16581051ae21aa43188d89058e040a082c4471c6a26b2081c4471c6a25ba03cc3bd00f20ee2043ce65010d03ee23b800881eb0c9402040f388c200ba061c43d008102f628785190af502c66538ca108de2fc2053c1250716010204bc649099101fe455858113360b341638841043224f201ccd990f4a038c3c04031850219ea004c0b1006201fc4d18009133e025c0618040801300e407a80a7006202c400480bd1216025c02084c1018e268c4cb8df501e503d601c80b1006201fc4d180bd1216025c02089970e3e03ce0d58bda8073025c02080b1006201fc4d180bd1216163c21c8997040a03e41a084350cc219d401c89a480ff029c0588009017a01c2004c097008202c401889a1014e01fc19480bd1216162c00482c7127e0b6c12e89a480bf010402f82a7149503be1b88040817b002416580bc81cb017c02040db8082017c53a40bd81b602f401889a3014e025c020807f115a11542a780e300be265c1a0814f1ca20d546098a4281b700c404b804100be02f44d188ad014e01fc4cb80e3068228c46098355154d030e0c78996817b029c018807f017a268404b804109a614c4456859500be038c52080cd1afe3bec0ba40bd812e00c44568041014e072c14b807e812f029c12880a50062029c04b853708c20e244c34097814a025c0538461005e00c474089a30012077c1668842812f00c40538251134100c601880bd0abe1a543188d89012e227205ec0310be901461f7803381263a52018c0a7014a030c01880511d02010406d80bd0a6200ca06dc2d501b637945ce40db8b7a27c2028c0c3006201444f78a81123901460618051038e036a019c051006624ca06dc0e3006209c430985c3198238e449840c380a2084c17680a709be073405280c301b6038c14b82710082184c230866903aa093c615841d1769036e02882e713dd02f6018892e80a3029405e8867017a014441482d504b2164430c844510b5014602880bd10e2029c176859501b621cc0728041061a1b940ea824f079a03bc08f824501ba2eda072c00902c60b4c163883481b7014405e88710187029c74080bf82460102028c009059a137c018882910b6038c028403386b6029c0048483058e135447e810b069624c2018c2ed014e165401880a50066022402080bd049e017c42d8455046d00ce01880bd10e100c605280a7095a165401880890082002409c81c700be07f42fb85fd0bf6352434a862f04e223bc69c80e3006500c605384ad04261654176824f017e01042308255061a07542a78031038e30ac089820c817f084c0538a07089207540e3832c814f029c05ec2cd0011029e05f80a680673524303821d04e200cc24940a7814e35c434f8d49017a35b471a8009058e25aa05fc0bd014e38d40e38874817b1b9c05340b185960022053c009059a0b2c4d38a150a9a21dc2af847f11cd025e163800880470ca40204009812e008c0588009014a010405387f50fc20bcc5bf845707261fdc34187f8814f008c00480b10082123c05f8b7f1c7a27ba011c6410012008c6b886a50b861a7c3f085530bc61fe2011c00901be14b2004c0c30046137c0588009030e02f402080a504f63a0437282f50c5619c46a484e5165606e2011c023016200240c3827b008202942568031061a165405340238012061c0588041014a09ec74085c105aa008a018c5370e760952004c0bd04f61dcc0588041014a3a043fb858700121eec3c5854f0eb200c43fa879b01b314dc2ca830c817b02c402080a504f63a042308009017a1eec3fb85870a9e0b143d482d3166a11f4062c18507de132205ec009014a02c40208e81017a22b447281870b0e153c59a82c5113902f600480a50162010405e81930825030e004863e817b137c2478216816302c400480bd08ba38a43548631091e065c00340bd817a17fa05fc48f13d902c605e835b0f161fec2bf845d0b3e1a7c32980b10fc2309c73e81c30ad6108c191832909f61fd205ec0bf01861fdc00480bd06b602943f6844909860d04657805f029d030e05f80bd04c2031c09187f4817f03ac13080df017a002402f8a3d08aa001c0c381a505ea25743158d4904e20b140e3885a817b017c13080b101d628c42d48a4080470c5c472400985860b2400485ff1ae2008c34f409383960c0a004c0a50126002402082a501d6)))) (q (q (ReplayFast.packedGroup 6 0xbc4d541978a6200020c0c535000105f6017888a82f300bc12741738a6e0002087c5a90001037e2d7800081b300bc4094065800201940b980de819f00bc3874065800204ec00c85a90a6a036406f81790512043c01785f304760a2c0f780cf00520192087cc91021e2efa0bcc001003216a40bc40d9827600bc0fb8019054e00040178537003216a40e280d9185206840be40d98002118406c81c5186a05f40878d95175505f661a811717fd05e662f8117021e301c6ca8bb282e7165411f40b5816a000209dcb5f022a08940bc411596862d7c000802f027605cc29a8537022a116c0e58059171905e6017824f16bd05ce000802f027600640528747061904ee0008b8b027605cc5c0813d147505ce0b98d4300022e2c28d8b510a6205cc51d83111a7e33ca0b9c001171604ec5bd812d1475018e01780628287029401780070286000400c85a908c205920b3c00f0fbd057e01782a6828b003c3f2407f805e01fa08ac0a5022a03940a48145015105260178a9d059a093a0a2c12b02350456000811508c2050e76184c88237000408d8018822b045401780010032001c09580e502372b642d48ad4822b00040178461033613040c088b281bf00bc1538018818300bc24787828153003c3c340859df603041714019803202140af817d015234b40bc8efb05c60514060c0010b4613b406640a981523054042815f02fa030425d814902ce0022060c019010a118c0be4085815230540b98aab0cfa365407e8dd116da035408a8cbb00021654131857b0152305400c84631d8212ec04281671a5a05e4276867e81530064555811108a62db45de80ef0d56027c6098d30803300bc5558019182a04442298b6d0d56361c63d4019800200bc00c8aab1b2a2db408a8cbb08c2068463d401980022aac5e6810f018232ea007c00f005e0062007c00f005e1704003400f800200bc007800701be2484038892308d2153c34482c50152209206fc02f001e001c0a1875b104a0b1447c40b19bba34b4698831b016203ea035c02f000e23542b38c6312c1003e017800f0033001c0c3802f000e0bd4035862e801f003c0178007030e069417a862b0c0e3524049801910be0b144b0400f8002029406c802f001e001c0c380df023e039408d82f48327000407280db146216a451e400f800200bc00380a50326003c06c88cf01d603940c380df146228a439e8a2e801f0004017800712360b5400780710055064e31b802f000e233c0c380df0a3e256c16281d310b1063e006837b16ce04dc5b6418b897e0292033c067001105b62c38589005500be0008251005d036e0728a40805f0004072802f02da16a416580eb08c6036c520416d80020b2c075802f08c6036c0b4c0e51461010e518813f16d100de021803682cb039456c41339a860512058cd2d1a62039c0138132808301040b28ce4808302c45628041159d059667a814115b1039e0b480e7026e062a058c137027e336a033c067016105160b28cb28263033477d401d805a0074664842702d9048e214802a82332a8c64c813d025a325c6a18c9482071bf463a851b047635d47038bc701dd019e3a18141031d01961ac80a680af2ab46528141195d000603380570001018601184e280af0b340328061058e015c09180490205015e032821900ad0186163814502620b3408c80610151041e53a8ba9020e2cfa03cc3371a5a169c1888078831f32c45f9846f195505960b28ab0831b0634552813f193d06360208137154d03ce0798b66826705c4099418b97f6341c2378d0082fb2f3465d810f155505ee0908aa682f3328c5558141195905ae129857a82cf059c65b4161956632a40a08cb481e728c40a08b6881b703cc06d830105fe05ba06dc2c90596036c0b58161005e36a4080816101ba02042d485d281b70b2c0b58161054a0b246d98175048e06dc0ea80da82eb1c9c68f80e5156505ae165816102d60a940b7c0e5152905ae165816b060a1abc040416b8596058401785a901ba0aac60840f381e60b2c0b0416995c21a1452f4167997a11bc5fa4165827e32fa0b1c4670a9616b202bc5f500ad01061ae8040829f0d8c020414186c2010209fc365008104f61b38040826f0dac020405d80ba0102096c36d008104ae22a8040824b0d7c020412186de010208fc4490081042e2368136801311ec00441058736002207cc471001100ee20b8008801700ec00540a384c60a7202bc0650262015c09e80678596000202bcf2105a61594159400180ca000402b82c900ce123c085818905a60b14082406782820624162814e80af000402b848f024a157c34686071a9200640964057800204fc2af80f900ae11fc161810a8003019c2478000812322cc4d589450b7626ba026c04d0081019604882cd0242028c09582c7023e0b4c051848702550006000806480c3000403040578002015a033c00100cd058600085da829f00044b341458002251a0a0c001132904fe000877c827b000445b41318002228a096c00111b504ae00089b2824b0004432412380022122090c0011111047e00089728233000441d410b80021f0a082c0010f61040e000886e81f300043ca40a38596024600086be810b11e400440598a9e0162001c25f0af5000605280031ae21a7c6a486e7000238d40e38d7704e1000600180011c6a185a00cc1c704e2) (q (ReplayFast.packedGroup 6 0x125c75982410432014a012c005036a00bc001809f04aa014a00fc0a50466007400681c9003e0b3439389cb048605d200fc0a5001a07240bc816e8017007406e8005014a08fc00681c90026009c005823306aa009405b803509da007c33e80190e4e12e4729815900ce0ecc03e4025804a00140da84331e26028a00fc027001a02940e4801d001608cc1aa8005047e13b413c81608017001400681c904c608fc29d86c10cfe002c0178eb303de34bc11e81d301dd002e002800d039219fc11f853b0026009c00f80dd036a07ac287851b001603bc06a80439ca63a7200ec0a500e6017c043801d005b0b34075401d801a0724002823f0a7600740028b3f047e00340e48a3116b607dc1218241005a146c02a8043003101ce02f8005014a08fc00681c904660b340758a31031e03cc02184f100322d6c13c84b9076e09042ec8a9a80bf017c0524071804603d4464405f800a08fc00681c902f22d6c0428c13152a31dc09b8141003237a463c4057827e31e2029c053053101361698200805f16e4002400981ce0022002c0051cc6040407f809d004a034c017804d017a07d2026c005020203fc017800d000a398c06981b90af609042778eb2806b14ec276818c805f0014080824118fd001600280a4803b125c11080f314622d9c6f481370031001600e80eb000a00340e48168800b0074017801d01d6020400281fb04a500be03a82d50053025c0708006803b0b1c00681c9005212e425f801d005e07b40728e9d15b6292c609842d1bd22a9a017c1a7001a07245518c950282325c64d8de903720f5200ec00d097e007474e4029834e00340e48019005200d4026822100ae01c401781ed059a017c0d1810680af069c00681c91a86015c55382571545015e00681c901c9013600681c902c604ca01ac019001a07240c6803502c60d5c6fa80a1098e076463f4035801a072400c818d034e06e41ea826906aa37cc0508071098e076463a80d101ca2a92014c00d0392304c00e818d06aa34c40d981630a36028404784e70a1a0334759401d801a31840e482e3010a06bc11981f117c9003601a800d03a200740b981d506fa08ec02b80bb18fa0134759802904f20704212808c80af00740bc4035803a05e401a80b918f900d600e800d02f202ec38f8c78801b02ec00c800d047602940e88173006a00a2026c01d03aa05e40398c20806b12542604029803a07540bc8c210db23af4100401d84760074014809f020100a601a801d005202ec07f8101004e02741208359058a156463a804d040d00d6357801d806a02ec014801d044e375c0678c7d01160d64026815b0055007600e80bb04f1007605d801d00ae0d64013801701da04ba045cc7f1d6605cc24b4057803a023c04f805719fa047202bc3e707b6130200ec02901760b14016805703da081c064801c80af2f243b18c970246326201ac0bb03a2003400c871f006a00a429d84f100ae090412482c50232079c0f680c30e45015e05d800d00321c7c01a81d10a7613c40148eb2801b0fbc00640298176015c11d80df038200a422884a1058a31e463e808b18ea153c103408b993a022c5ea40df8482090c25a4057847602ec0c14035806a015a05dc1b301bd02e609e8a94811710a40f6404d805a32042808c78801b0034026402983e207cc014829e801b02e4045800d02f632ba05cc0b900ee048455240b9994a04dc556408d996a16d464b408b829e04fc5564035806a2a9c0968c9e806b049409e8aa4804300d404680b9046d005600a802501da008404580fd021902e60a0824c811b04940968a98806b2a5c641813d190d0086014808f1a6202ec010804d0042073c0bf815e80430294081808f011a02ec0538bc709e20054010802505d60ce405980b9011600a40ca83bd042e00d40148021002a03e40b281b502d505960f9815f1d65040e05d8103014d052600787e682770a0405e406580ca029201bcc13035e00da032c01900ca04ec08781648277019409d81490032091c10580a718260d4c260420b837604c617184ed0261052606382e3014e13046098df28207065c5e340d183ce008c10540cd819a35fa032c13b00ca0524075402f805e040a04bc02f01a102460178090810f00bc0434089805e025a000c0890001017e017805e84af00bc3854071800200bc0384237846e000212ac02f0d4d094e0178e0084a300bc733424f805e373a126c2a10001031e06380008337066c00040f1805e03c2093c127000109260178eda848f00bc3a34245805e1ce2121c02f0be509060178d86825300bc094423f9d82000211dc737000108ce1238000845b00bc1f94227805e1a6a0f6c02f03d9089601786ac844700bc1d4421d805e3bc210dc245000108660178d8c842f00bc2ef4215805e1782107c02f050d082e01788fe840f00bc3a94205805e3bdc0004203805e2402100c02f0c4507fe017845a83fb0c3400041fb805e3b7a0fcc02f1de907be779800083d3136400041e7805e1a220f2ce8100010776218800083b7310400041d9805e36020e9c02f1c0d07462d98000839f16c400041cd805e0b3a0e4c461000106ee2d580008373168c00041b58b2a00020d9c593000106c601787c0800f00bc00341ad805e1efa0d5c02f05d1069e01782e4833300bc0cc419d805e06720d2c02f1165068601788b0833f) (ReplayFast.packedGroup 6 0x161c2a78e3901321a2c0c284c51a2638b2005c00b0bea02a4009818905a60b1c44d400b8026000c00485f50abe1a343458695014a19c4689863105ea061426484c507de1254205800b0ac6066c0304013802a02d40d2801301b2005400b81df0341005e0b98002802b00c4009c007059a0302006c0a50012184c6a485c30c56158406282f4800700340da80a503fa00d4010800d036a02940fe80030026038c16282cd005e009c00d4013814a00340da81fd006a000c009800701c2005404b401380260b4c0da81fd006a000c00a8019058a00e200ac2cd0041004e00980a5002a005c0be8ec90bea39ba00bc1b503fa005a00cc0010e0d005e0da8018802b000c00a88cf01c20b343c4401581ee162471987550d71000e0018017002900b60168192806b10e40dd4019803206ea018c00702f201fc220801e804f070c0df402182f2007e0728236802f07f4052401581ca2a8406d802d02f1004e139800c801705b42db4003848e000a004c10f00050016001800b001200140c08197021e13f419b801f014e146c00980170042009c0bc8d2104a2090c0f182390482084c1158c89002a2ad454685f100de09cc13b8101149d0056027812119ce33346388cdd035215041e8806f00ba0052013ca9702423212010cc5b024229fa00bc003002600140878181032e002c19b8c87000600140c0800b032e0cdc00f8013021e33ac00480a70a36317411a8ce3158602bc02583cb09fa05e469082510486078c6398213199e06a46448cdf0a8201bc00ac2dd07ad004e0018005021e0604004819700160cdc053851b003e004c00a8137153e2a0c56f81791a4208e41098a91191206a4568821f05f208c200ac013000a060400480e50235004e0028181001201dc032841f0285002e0058005030203ac03180010026000c002810f0302002c0528009044a0054044820f00c6005c0cb83c1008a0844114401b828a02a40e5802e801f003c3b84017800a0604075806300020b14009400b801a000c0028181032e005c33f810f036604c46cb800a802f000c002810f030200240538d2d077605440af8003000a043c00480a7002e0a0c0054017800600240028181021e37cc69884c103f1004605480330289002600882cd0011004600180051cae06041f78197021e061400881d5002e30ac0968a728023000c002819703aa060472b801107b60fbc0c280171bba308a00bcdc1040100460018005030206cc00482cd1cae005c0988010802f000c002818100120b3472b810f0042000c0028181048a00240c8815f032e043c33f80fd001500460018181021e0082004c003000a0604122815f1a46043c10a80eb0015001600b818b014a00d400b81b3040a07f425d80051a5a004403c83b9001205c407880310196006c0138003036607f4696820501f615d401d8e5d1cb20a140fe874100e20394041401b800634b400481b3000e050c01380fb0aea00ec72e8e59050a010c169895500361d02013c10b004e1b0406b8d3104862042018c2c5002306cc0fe8035002200dc33f8d970081004600b81b303fa001469684bb001205c4008814d026900460fe820504be0aec1638222800b00d40d981fd000a011c166867f1b2e08140bf8011007a06f2008c0030366005c0fe8035000a011c1668179032208140188e4b1bf6004425d803f036607f419b8205102207ac055403f800606cc0fe8035002e001410280311c9637ec01f8337008e0b340bc805b002212ec29481eb058e075c1f681050902001c42c8863009220c2023c003036607f40028037006a08140188e4b008e37ec01f817f041e000438382c5089e07641144047822a290409f8b86808733446698137157500d60528035002e06cc0fe82cd003305e400c404182f2057201ac4d3002e06cc0ce824f044608140fe84bb01620ac2017c00f0152001c63587a4802f06cc0dd400b830200bc0bc800b0002004e38380248017004c0058197005e07540bc8181002e04242b882c7015a0af40728a73009a1fca00bc003005e065c0ea8179050a052a009c003005e065c0ea81790276052a005c02f02aa000c05980f1036a067403d800b04a606640098017054605dc074813b008e3c22017c181032e0614166820f058a08740848029005e00d40728a3c806b00e407082d3012d00be05480bf00d500a6095811f02cd007e0c08513012a0012006c15f0005000600180eb048e084c00680a502f2000400e801e80030004012c0e5145d007e0ea829316790076247800e801b00a40068d790426029400e81e50ace06dc07286eb14ad0076001824702f20004063801981ca049a006c21302f21c9c04c8113022208da005c25f0399001600180a7021e0102001c00b003a037400280a5047e00340e4801f0a76000c0178043004a090c01a83fd0032015c54a40438d860012017c00d039203f4120816e804b009412082090039009600e80dd004a00bc1174035801a072419b8034805f0b140bc40258006003405281c9000a08fc00f853b003a03740da81290af600940f5828f008600bc0ec8e9c808700340e48045006b010c077402f98ea00bc03680690bba026c116402f803a0374052802f03ae3a72017c01d00720b4c0144025800a076c14c824b0355000e00680a50392001411f801f0a7606d428d850d0a2600bc001802503ba))) (q (ReplayFast.packedGroup 4 0x4c0118181002a0b1c04840158006003c003801300460604000848f0361004e007800b039613ac33b8615028e001a007c0030002067c0c0800901ca001c095800b01c6064c07581c5059a080453b400180020b3400a8013001e001c24781ac802b003c003848f0006002400b800f000e025c07580e5025628f2007c015001e000400982cd08d20b4c16287ac802b005400082cd002e00a200ac0030012000400b84fd01ca0b340758a3d0e4e00c2007c1390039000600a80010036005c00a800f000600240bc80eb003204ac5b0401b802a004c00e8776802b00542a784fd0036000c00b8009025600d200dc01b002a002c23482d301c6000c0bc81d50016007c0e382c70fe5007e138821b1a9229cc315811705e9006e00d80150a9e002c0718003001205e400b84fd003e070c09580e5004a2b7c18f8c611861007e106800a803700542a7800b0402038c10640158006002400a800680270784005c00b005e004c00b80b511d5004e0018013032e002400d80e50bea00c2009c0030012006c009800b005e23ac00280e5003e29ac0bc8187059a1e3a01ac0e5006308dc0ff8ade805f000c00480150025009e29d8002802b0054052401b8036004c21c8003032e05cc133812b002a235a00dc4390006002c00988d5025602940c088eb002b) (q (ReplayFast.packedGroup 3 0x24c02c400d800602940e48b608013000c00580e3088202940e480eb0012018c5b040098006029400081e908b1001600b8003800a002c0728003032e00040048149001a21840ab825b058e258a006c0050006065c00082cd0291002609580210256002c071802c800b009c001800900260014008800b014a13241f780e30016003c00685611ade09c423f82c7059a1fca009c0a50026009c00280110006002426483ef001e3ac416382028027000c004800b004e001405280510991004600880130ace03ac0c94013802204ac0a24011804e029400180090016001426483ef0022072c011882a801f000c00780070002) (ReplayFast.packedGroup 2 0x180b5000202940048003000a072400389fd001600cc04983ef0c5633e42644009800200ac0018005014a072400084410016038c004800d03d213241f7848d0066276a006c005001e002c0a98003000a061405281c9001a07fc17a8b930c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20499 : (runProg 6 (evenMask 217) (s20499,get4 s20499 0) p20499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h84 h90 h94 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s20499 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5038 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,(R (R Z5779 u106 106) u117 117),Z1032,Z1032⟩,⟨Z2069,Z7407,Z2069,Z2069⟩,Z3522⟩,⟨⟨Z297,(R Z5299 u117 117),Z297,Z297⟩,⟨Z1369,(R Z6811 u68 68),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z7696 u24 24) u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3803⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5426,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u94 Z1646 94),Z6898,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2632,(R Z7835 u52 52),Z2632,Z2632⟩,(R Z4294 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5594 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1855,Z7153,Z1855,Z1855⟩,(R u57 Z3020 57),(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5206 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z6724 u68 68),Z1105,Z1105⟩,⟨(R u46 Z2154 46),(R (R Z7512 u24 24) u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3593⟩,⟨⟨(R u71 Z332 71),(R (R Z5336 u90 90) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R (R (R Z6837 u24 24) u52 52) u68 68),Z1392,Z1392⟩,⟨(R u63 Z2418 63),(R Z7742 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3860⟩,⟨⟨Z621,(R Z5467 u106 106),Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z7043 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,(R Z4386 u107 107)⟩,⟨⟨(R Z809 u76 76),Z5626,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1920 u117 117),Z7199,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4967⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5238 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R (R Z6746 u52 52) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2246 12),(R Z7581 u24 24),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3654⟩,⟨⟨(R u1 Z398 1),(R Z5357 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u125 125),(R Z6858 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7763 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3931⟩,⟨⟨(R u46 Z665 46),Z5514,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1773,Z7088,Z1773,Z1773⟩,Z2735,(R Z4498 u117 117)⟩,⟨⟨Z859,(R (R Z5668 u106 106) u117 117),Z859,Z859⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7244 u24 24),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3333,Z4986⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5272 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z6782 u24 24) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R Z7625 u52 52),Z2285,Z2285⟩,Z3721⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1591,(R (R Z6881 u52 52) u68 68),Z1591,Z1591⟩,⟨Z2570,(R Z7806 u52 52),Z2570,Z2570⟩,Z4199⟩,⟨⟨(R u7 Z713 7),(R Z5545 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,(R Z7124 u24 24),Z1822,Z1822⟩,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z4658 u117 117)⟩,⟨⟨(R u20 Z921 20),(R (R Z5754 u106 106) u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2016 71),Z7284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3427,(R Z5013 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5047 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1070,(R Z5797 u107 107),Z1070,Z1070⟩,⟨(R Z2081 u120 120),Z7419,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3530⟩,⟨⟨(R u71 Z319 71),(R Z5308 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R (R Z6818 u24 24) u68 68),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7713 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3823⟩,⟨⟨(R u12 Z550 12),(R Z5434 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1666 1),(R Z6961 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2638 u52 52),(R Z7849 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4306 u90 90)⟩,⟨⟨Z774,(R (R Z5608 u106 106) u107 107),Z774,Z774⟩,⟨Z1865,Z7163,Z1865,Z1865⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5214,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),(R Z6733 u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2198,(R Z7517 u24 24),Z2198,Z2198⟩,Z3614⟩,⟨⟨(R u7 Z336 7),(R (R Z5342 u90 90) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6842 u28 28) u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7747 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3864⟩,⟨⟨Z631,(R Z5475 u107 107),Z631,Z631⟩,⟨Z1726,Z7049,Z1726,Z1726⟩,Z2662,Z4424⟩,⟨⟨(R u1 Z823 1),(R Z5634 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z7205 u28 28),Z1928,Z1928⟩,Z3117,Z4971⟩⟩,⟨⟨⟨Z88,Z5245,Z88,Z88⟩,⟨(R u71 Z1174 71),(R (R Z6753 u24 24) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2251 12),(R Z7588 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3668⟩,⟨⟨(R u65 Z415 65),(R Z5367 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z6864 u68 68),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7767 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,(R Z4058 u90 90)⟩,⟨⟨Z679,(R Z5522 u106 106),Z679,Z679⟩,⟨Z1790,(R Z7093 u52 52),Z1790,Z1790⟩,Z2825,(R Z4566 u106 106)⟩,⟨⟨(R u20 Z877 20),(R Z5678 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1986 7),(R Z7248 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5279 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u90 90),(R Z6788 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7633 u24 24) u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3754⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5399 u90 90) u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1603 u127 127),Z6886,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7813 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4215 u106 106)⟩,⟨⟨(R u7 Z720 7),(R Z5554 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z7130 u28 28),Z1829,Z1829⟩,(R u57 Z2946 57),(R Z4921 u90 90)⟩,⟨⟨Z958,(R (R Z5759 u106 106) u107 107),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z7290 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3446,(R (R Z5017 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5194 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u117 117),Z5817,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z7442 u24 24) u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3566⟩,⟨⟨(R u71 Z324 71),(R (R Z5318 u90 90) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R Z6825 u68 68),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7723 u24 24),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3829⟩,⟨⟨(R u12 Z557 12),(R Z5439 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1689 65),(R Z6994 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2644,(R Z4334 u107 107)⟩,⟨⟨Z788,(R Z5612 u106 106),Z788,Z788⟩,⟨(R Z1870 u68 68),(R Z7168 u52 52),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u57 Z3034 57),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5225 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R (R Z6738 u28 28) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R Z7527 u28 28),Z2210,Z2210⟩,Z3619⟩,⟨⟨(R u7 Z343 7),(R Z5346 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1461,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1461,Z1461⟩,⟨Z2459,(R Z7751 u28 28),Z2459,Z2459⟩,Z3880⟩,⟨⟨Z646,Z5483,Z646,Z646⟩,⟨Z1750,Z7068,Z1750,Z1750⟩,Z2694,(R Z4434 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5645,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R Z7217 u28 28),Z1951,Z1951⟩,(R Z3121 u122 122),Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6757 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2255 12),(R Z7592 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3696⟩,⟨⟨(R u65 Z424 65),(R (R Z5374 u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z6870 u68 68),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z7774 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4071⟩,⟨⟨Z689,(R Z5528 u117 117),Z689,Z689⟩,⟨(R Z1813 u107 107),Z7102,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u63 Z2836 63),(R Z4582 u106 106)⟩,⟨⟨Z909,(R Z5703 u117 117),Z909,Z909⟩,⟨(R u7 Z1993 7),(R Z7254 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382,(R Z4998 u117 117)⟩⟩,⟨⟨⟨Z267,Z5286,Z267,Z267⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6793 u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z7662,Z2332,Z2332⟩,Z3776⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5408 u90 90) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6890 u24 24),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z7823,Z2602,Z2602⟩,(R Z4260 u90 90)⟩,⟨⟨(R u71 Z733 71),Z5579,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1843 u52 52),(R Z7134 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u121 Z2956 121),(R Z4927 u106 106)⟩,⟨⟨(R Z967 u84 84),(R (R Z5764 u106 106) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u56 Z2036 56),(R Z7354 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3503,(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5199 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5864 u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z7450 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3574⟩,⟨⟨(R u71 Z328 71),(R Z5328 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R (R Z6832 u24 24) u68 68),Z1388,Z1388⟩,⟨(R u63 Z2404 63),(R Z7737 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3835⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5456,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1698 65),Z7038,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2648,Z4380⟩,⟨⟨(R Z805 u76 76),(R Z5620 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,(R Z7191 u24 24),Z1897,Z1897⟩,Z3071,(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5229,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),(R Z6742 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z7561,Z2242,Z2242⟩,Z3644⟩,⟨⟨(R u71 Z368 71),(R (R Z5353 u90 90) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6853 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2485,(R (R Z7757 u28 28) u52 52),Z2485,Z2485⟩,Z3884⟩,⟨⟨Z652,Z5510,Z652,Z652⟩,⟨(R Z1760 u106 106),Z7078,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2714 u84 84) u120 120),(R Z4474 u106 106)⟩,⟨⟨(R u65 Z851 65),(R Z5664 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7227 u24 24),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5268 u106 106) u107 107),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u57 Z1239 57),(R (R Z6762 u52 52) u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2260 12),(R Z7596 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3715⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1563 63),(R (R Z6876 u52 52) u68 68),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),Z7799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z5538 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1817 u107 107),(R Z7108 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2876 u120 120) u127 127),(R Z4602 u107 107)⟩,⟨⟨(R Z915 u90 90),(R (R Z5713 u106 106) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2007 71),Z7267,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3388,Z5005⟩⟩,⟨⟨⟨Z292,Z5292,Z292,Z292⟩,⟨Z1361,(R (R Z6804 u52 52) u68 68),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7690 u24 24) u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3784⟩,⟨⟨(R u12 Z503 12),(R Z5421 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1638,Z6894,Z1638,Z1638⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7828 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z5589 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1847,Z7145,Z1847,Z1847⟩,(R u121 Z2963 121),Z4932⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z5770 u106 106) u117 117),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z2052,(R Z7375 u52 52),Z2052,Z2052⟩,Z3510,(R Z5032 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5040,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z5781 u106 106),Z1044,Z1044⟩,⟨Z2071,(R Z7412 u24 24),Z2071,Z2071⟩,Z3524⟩,⟨⟨(R u7 Z304 7),Z5301,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1370,(R Z6814 u68 68),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7705 u24 24),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3805⟩,⟨⟨(R Z545 u107 107),(R Z5427 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1649,(R Z6899 u52 52),Z1649,Z1649⟩,⟨Z2633,Z7843,Z2633,Z2633⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R u71 Z751 71),Z5596,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1856,Z7154,Z1856,Z1856⟩,(R u57 Z3021 57),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5210,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1107 94),(R (R Z6729 u52 52) u68 68),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2160 u58 58),(R Z7514 u24 24),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3594⟩,⟨⟨(R u71 Z333 71),(R Z5338 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,(R (R Z6839 u28 28) u68 68),Z1393,Z1393⟩,⟨Z2423,(R Z7743 u28 28),Z2423,Z2423⟩,Z3861⟩,⟨⟨Z623,(R Z5468 u106 106),Z623,Z623⟩,⟨Z1712,Z7044,Z1712,Z1712⟩,Z2659,Z4394⟩,⟨⟨(R Z810 u76 76),Z5627,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1923 u117 117),(R Z7200 u52 52),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3105,Z4968⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z6747 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R Z7584 u24 24),Z2248,Z2248⟩,Z3656⟩,⟨⟨(R u1 Z401 1),(R Z5358 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6859 u68 68),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2502 u110 110),(R (R Z7764 u28 28) u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u46 Z667 46),Z5515,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1779,Z7090,Z1779,Z1779⟩,(R (R Z2740 u54 54) u61 61),Z4506⟩,⟨⟨Z864,(R Z5670 u106 106),Z864,Z864⟩,⟨Z1977,(R Z7245 u24 24),Z1977,Z1977⟩,Z3335,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5273 u106 106) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z6783 u28 28) u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7627,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3722⟩,⟨⟨(R u12 Z456 12),(R Z5391 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1600,(R (R Z6883 u52 52) u68 68),Z1600,Z1600⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7808,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4200⟩,⟨⟨(R u7 Z714 7),(R Z5546 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,(R (R Z7126 u24 24) u52 52),Z1823,Z1823⟩,(R u57 Z2939 57),Z4666⟩,⟨⟨(R u20 Z924 20),(R (R Z5755 u106 106) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2018 71),(R Z7285 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3428,(R Z5014 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5049,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R Z5800 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2082 u120 120),(R (R Z7434 u24 24) u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3531⟩,⟨⟨(R u71 Z320 71),(R Z5314 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z6819 u28 28) u68 68),Z1376,Z1376⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7714 u24 24),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3826⟩,⟨⟨(R u12 Z551 12),Z5435,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1672 1),(R (R Z6982 u24 24) u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z7851 u52 52),Z2640,Z2640⟩,Z4318⟩,⟨⟨(R u12 Z775 12),(R Z5609 u106 106),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1866 u68 68),(R Z7165 u52 52),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5216,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z6734 u68 68),Z1129,Z1129⟩,⟨Z2204,(R Z7518 u24 24),Z2204,Z2204⟩,Z3615⟩,⟨⟨(R u7 Z338 7),(R (R Z5343 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6843 u28 28) u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7748 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3866⟩,⟨⟨Z632,(R Z5476 u107 107),Z632,Z632⟩,⟨Z1735,Z7050,Z1735,Z1735⟩,Z2663,(R Z4430 u106 106)⟩,⟨⟨(R u1 Z825 1),Z5638,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z7210,Z1931,Z1931⟩,(R (R Z3118 u122 122) u128 128),Z4972⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5248 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z6754 u28 28) u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2252 12),(R Z7589 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3689⟩,⟨⟨(R u65 Z418 65),(R (R Z5369 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z6865 u68 68),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2507,(R (R Z7768 u28 28) u52 52),Z2507,Z2507⟩,(R Z4059 u90 90)⟩,⟨⟨Z680,(R Z5523 u107 107),Z680,Z680⟩,⟨Z1791,(R Z7096 u24 24),Z1791,Z1791⟩,(R u56 Z2826 56),(R Z4570 u106 106)⟩,⟨⟨(R u20 Z879 20),Z5691,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1987 7),(R Z7250 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373,Z4994⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5280 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6789 u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7639 u24 24),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3756⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5403 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1604 u127 127),Z6887,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7814,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z5562 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R Z7131 u28 28),Z1831,Z1831⟩,(R u57 Z2947 57),Z4923⟩,⟨⟨Z961,(R Z5761 u106 106),Z961,Z961⟩,⟨(R u71 Z2023 71),(R Z7292 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3458,(R Z5019 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5195 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5823,Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z7446 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3568⟩,⟨⟨(R u71 Z325 71),(R Z5319 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R (R Z6827 u52 52) u68 68),Z1381,Z1381⟩,⟨(R u46 Z2370 46),(R (R Z7732 u24 24) u52 52),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3830⟩,⟨⟨(R u12 Z559 12),(R Z5444 u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1692 65),(R Z6996 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,Z4342⟩,⟨⟨Z794,(R (R Z5613 u106 106) u117 117),Z794,Z794⟩,⟨Z1871,Z7169,Z1871,Z1871⟩,(R u121 Z3046 121),(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5226 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R Z6739 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R (R Z7529 u28 28) u52 52),Z2212,Z2212⟩,Z3620⟩,⟨⟨(R u71 Z362 71),(R Z5347 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6847 u28 28) u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,(R (R Z7752 u28 28) u52 52),Z2461,Z2461⟩,Z3881⟩,⟨⟨Z647,(R Z5484 u117 117),Z647,Z647⟩,⟨Z1754,(R Z7072 u28 28),Z1754,Z1754⟩,Z2695,Z4442⟩,⟨⟨(R u65 Z845 65),(R Z5648 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z7222,Z1954,Z1954⟩,(R (R Z3123 u122 122) u128 128),Z4979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5256,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6759 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2256,(R Z7593 u28 28),Z2256,Z2256⟩,Z3708⟩,⟨⟨(R u65 Z427 65),(R (R Z5375 u90 90) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1557 63),(R (R Z6872 u52 52) u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),(R Z7789 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4076⟩,⟨⟨(R u94 Z690 94),Z5530,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1814,Z7103,Z1814,Z1814⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4590 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5709 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z7255 u28 28) u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384,Z5000⟩⟩,⟨⟨⟨Z268,Z5287,Z268,Z268⟩,⟨Z1341,(R (R Z6795 u24 24) u68 68),Z1341,Z1341⟩,⟨Z2336,Z7663,Z2336,Z2336⟩,Z3778⟩,⟨⟨Z493,(R Z5410 u90 90),Z493,Z493⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z6891 u28 28),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7824,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5582 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1844 u52 52),(R (R Z7135 u28 28) u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2957 121),Z4929⟩,⟨⟨(R Z968 u84 84),(R Z5766 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u56 Z2042 56),(R Z7355 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3505,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5200 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z6713 u68 68),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7483,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3575⟩,⟨⟨(R u71 Z329 71),(R (R Z5330 u90 90) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R (R Z6833 u24 24) u68 68),Z1389,Z1389⟩,⟨(R u63 Z2407 63),(R (R Z7739 u28 28) u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3854⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5464 u106 106) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1700 65),Z7039,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,(R Z4382 u106 106)⟩,⟨⟨(R Z806 u76 76),(R (R Z5621 u107 107) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1899,(R Z7192 u28 28),Z1899,Z1899⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4958⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5233,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z6743 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z7566 u52 52),Z2243,Z2243⟩,Z3645⟩,⟨⟨(R u71 Z369 71),(R (R Z5354 u90 90) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1475 94),(R (R Z6854 u52 52) u68 68),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2487,(R Z7759 u28 28),Z2487,Z2487⟩,Z3885⟩,⟨⟨Z654,(R Z5511 u106 106),Z654,Z654⟩,⟨(R Z1762 u106 106),(R Z7080 u52 52),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2715 u84 84) u120 120),(R Z4478 u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5665 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1972 u110 110),(R (R Z7238 u24 24) u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4983⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5269 u106 106),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u57 Z1242 57),(R (R Z6768 u24 24) u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2261 12),Z7607,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3716⟩,⟨⟨Z436,(R (R Z5380 u90 90) u106 106),Z436,Z436⟩,⟨(R u63 Z1566 63),(R Z6878 u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),(R Z7801 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4107 u117 117)⟩,⟨⟨Z705,(R (R Z5542 u106 106) u107 107),Z705,Z705⟩,⟨Z1818,(R (R Z7118 u24 24) u28 28),Z1818,Z1818⟩,(R (R Z2877 u117 117) u127 127),(R Z4614 u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5738,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z7274,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3390,Z5007⟩⟩,⟨⟨⟨Z294,Z5293,Z294,Z294⟩,⟨(R Z1363 u28 28),(R (R Z6807 u24 24) u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7692 u24 24) u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3787⟩,⟨⟨Z519,(R Z5422 u107 107),Z519,Z519⟩,⟨Z1640,Z6895,Z1640,Z1640⟩,⟨(R (R Z2612 u118 118) u122 122),Z7829,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u71 Z745 71),Z5590,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1849,Z7147,Z1849,Z1849⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4933 u117 117)⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5772 u106 106),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z2057,(R Z7390 u52 52),Z2057,Z2057⟩,Z3512,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5042,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R (R Z5784 u106 106) u117 117),Z1046,Z1046⟩,⟨(R Z2077 u120 120),(R Z7413 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3527⟩,⟨⟨(R u7 Z317 7),(R Z5303 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z6815 u68 68),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7707 u24 24),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3806⟩,⟨⟨(R u12 Z547 12),Z5431,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1657 u128 128),Z6900,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2634 u52 52),(R Z7844 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z758,(R Z5598 u106 106),Z758,Z758⟩,⟨Z1858,Z7155,Z1858,Z1858⟩,(R u57 Z3022 57),(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5212 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1113 94),(R Z6731 u68 68),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2194,(R Z7515 u24 24),Z2194,Z2194⟩,Z3596⟩,⟨⟨Z334,(R Z5340 u90 90),Z334,Z334⟩,⟨Z1427,(R (R Z6840 u28 28) u68 68),Z1427,Z1427⟩,⟨(R Z2449 u107 107),(R Z7744 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3862⟩,⟨⟨Z625,(R (R Z5469 u106 106) u117 117),Z625,Z625⟩,⟨Z1723,Z7046,Z1723,Z1723⟩,Z2660,(R Z4407 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5628 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z7202,Z1924,Z1924⟩,Z3106,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z6749 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2249 12),(R (R Z7586 u24 24) u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3661⟩,⟨⟨(R u1 Z402 1),(R (R Z5359 u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z6861 u52 52) u68 68),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7765 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4054⟩,⟨⟨(R u46 Z670 46),Z5516,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1787,Z7091,Z1787,Z1787⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u20 Z868 20),(R Z5673 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1981 7),(R (R Z7246 u24 24) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337,Z4991⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5275 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6785 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7630 u52 52),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3725⟩,⟨⟨Z459,(R Z5392 u90 90),Z459,Z459⟩,⟨(R Z1601 u127 127),Z6884,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7810 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4204⟩,⟨⟨(R u7 Z716 7),(R (R Z5547 u106 106) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R Z7128 u28 28),Z1825,Z1825⟩,(R u57 Z2941 57),Z4686⟩,⟨⟨(R u20 Z926 20),(R (R Z5756 u106 106) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2019 71),Z7287,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3434,(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5052 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u117 117),(R Z5802 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2083,(R Z7437 u24 24),Z2083,Z2083⟩,Z3563⟩,⟨⟨(R u71 Z321 71),(R Z5315 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1377,(R Z6821 u68 68),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z7716 u24 24) u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3827⟩,⟨⟨(R u12 Z553 12),Z5437,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1674 1),(R Z6988 u24 24),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,(R Z7852 u52 52),Z2642,Z2642⟩,Z4322⟩,⟨⟨(R u12 Z777 12),(R Z5610 u106 106),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1867 u68 68),Z7166,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u57 Z3032 57),(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5218 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z6735 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R (R Z7520 u24 24) u52 52),Z2207,Z2207⟩,Z3616⟩,⟨⟨(R u7 Z339 7),(R Z5344 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6844 u28 28) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,(R Z7749 u28 28),Z2454,Z2454⟩,Z3868⟩,⟨⟨Z635,(R Z5479 u107 107),Z635,Z635⟩,⟨Z1741,(R Z7051 u52 52),Z1741,Z1741⟩,Z2664,(R Z4431 u106 106)⟩,⟨⟨(R u1 Z827 1),(R Z5639 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1937,Z7211,Z1937,Z1937⟩,(R (R Z3119 u122 122) u128 128),Z4973⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5249 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),(R Z6755 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,(R Z7590 u28 28),Z2253,Z2253⟩,Z3690⟩,⟨⟨(R u65 Z421 65),(R Z5371 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6866 u68 68),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2509 57),Z7771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4067⟩,⟨⟨(R u94 Z681 94),Z5526,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1794,(R Z7097 u28 28),Z1794,Z1794⟩,(R u63 (R u56 Z2827 56) 63),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨Z882,(R Z5694 u117 117),Z882,Z882⟩,⟨(R u7 Z1990 7),(R Z7252 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378,Z4996⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5281 u107 107) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6790 u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R (R Z7641 u24 24) u52 52),Z2295,Z2295⟩,Z3763⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5404 u90 90) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1606,Z6888,Z1606,Z1606⟩,⟨Z2589,(R Z7815 u52 52),Z2589,Z2589⟩,(R Z4254 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5568 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z7132 u28 28),Z1833,Z1833⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4925⟩,⟨⟨(R Z964 u84 84),(R Z5762 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2024,(R Z7322 u28 28),Z2024,Z2024⟩,Z3500,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5196 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5833 u117 117),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z7448 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3570⟩,⟨⟨(R u71 Z326 71),(R Z5321 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R (R (R Z6829 u24 24) u28 28) u68 68),Z1384,Z1384⟩,⟨Z2401,(R Z7733 u28 28),Z2401,Z2401⟩,Z3832⟩,⟨⟨(R u12 Z561 12),(R Z5450 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1694 65),(R (R Z6999 u28 28) u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,Z4350⟩,⟨⟨Z799,(R Z5615 u106 106),Z799,Z799⟩,⟨Z1893,(R Z7170 u52 52),Z1893,Z1893⟩,(R u121 Z3048 121),(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R Z6740 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,Z7557,Z2213,Z2213⟩,Z3632⟩,⟨⟨(R u71 Z363 71),(R (R Z5348 u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6848 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z7753 u28 28),Z2463,Z2463⟩,Z3882⟩,⟨⟨Z649,Z5488,Z649,Z649⟩,⟨Z1757,Z7073,Z1757,Z1757⟩,Z2700,Z4450⟩,⟨⟨(R u65 Z847 65),(R Z5653 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,Z7223,Z1957,Z1957⟩,(R u63 Z3231 63),Z4980⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5258 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6760 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2257 12),(R Z7594 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3712⟩,⟨⟨(R u65 Z428 65),(R (R Z5376 u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),(R Z6874 u68 68),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),(R Z7792 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4082 u106 106)⟩,⟨⟨(R u94 Z692 94),(R Z5532 u106 106),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1815 u107 107),Z7104,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4594 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5710 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z7256 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385,(R Z5002 u106 106)⟩⟩,⟨⟨⟨Z269,(R Z5288 u117 117),Z269,Z269⟩,⟨Z1355,(R (R Z6796 u28 28) u68 68),Z1355,Z1355⟩,⟨Z2339,(R (R Z7688 u24 24) u28 28),Z2339,Z2339⟩,Z3780⟩,⟨⟨(R u12 Z497 12),(R (R Z5413 u90 90) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6892,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7825 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u71 Z739 71),Z5587,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1845,(R Z7136 u28 28),Z1845,Z1845⟩,(R u121 Z2961 121),Z4930⟩,⟨⟨Z969,(R Z5768 u106 106),Z969,Z969⟩,⟨(R u56 Z2047 56),(R Z7357 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3508,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5201 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z6720 u24 24) u68 68),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z2147 46),(R Z7486 u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3589⟩,⟨⟨(R u71 Z330 71),(R Z5332 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R (R Z6834 u24 24) u68 68),Z1390,Z1390⟩,⟨Z2408,(R Z7740 u28 28),Z2408,Z2408⟩,Z3858⟩,⟨⟨Z599,(R Z5465 u106 106),Z599,Z599⟩,⟨(R u65 Z1701 65),Z7040,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,(R Z4383 u106 106)⟩,⟨⟨(R Z807 u76 76),(R Z5623 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1902,Z7195,Z1902,Z1902⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4959⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z6744 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R Z7568 u28 28),Z2244,Z2244⟩,Z3647⟩,⟨⟨(R u71 Z370 71),(R Z5355 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,(R Z6856 u68 68),Z1487,Z1487⟩,⟨Z2489,(R Z7760 u28 28),Z2489,Z2489⟩,Z3886⟩,⟨⟨(R u46 Z656 46),(R Z5512 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1764 u106 106),(R Z7084 u24 24),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R Z2717 u84 84) u120 120),Z4486⟩,⟨⟨(R u65 Z854 65),(R Z5666 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7241 u24 24),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3319,Z4984⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5270 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 Z1248 57),(R (R Z6769 u28 28) u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z7608,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3718⟩,⟨⟨Z440,(R (R Z5384 u90 90) u107 107),Z440,Z440⟩,⟨(R u63 Z1572 63),(R (R Z6879 u52 52) u68 68),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2556 u117 117),Z7803,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5543 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R Z7121 u24 24),Z1819,Z1819⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z4650⟩,⟨⟨Z917,(R Z5743 u117 117),Z917,Z917⟩,⟨(R u71 Z2012 71),Z7277,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3424,(R Z5008 u117 117)⟩⟩,⟨⟨⟨Z295,(R Z5294 u117 117),Z295,Z295⟩,⟨(R Z1364 u28 28),(R (R Z6808 u28 28) u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7693 u24 24) u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3789⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5423,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u94 Z1643 94),Z6896,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2613,(R Z7830 u52 52),Z2613,Z2613⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z746 71),Z5592,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1850,Z7148,Z1850,Z1850⟩,Z3018,Z4935⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5774 u106 106),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2058,(R Z7400 u24 24),Z2058,Z2058⟩,Z3515,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5043 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R Z5790 u107 107),Z1049,Z1049⟩,⟨(R Z2079 u120 120),Z7418,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3528⟩,⟨⟨(R u71 Z318 71),Z5305,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R (R Z6816 u52 52) u68 68),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7708 u24 24),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3809⟩,⟨⟨(R u12 Z548 12),(R Z5433 u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1663 1),(R Z6906 u24 24),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R Z7846 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u12 Z770 12),Z5600,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1861,(R Z7156 u52 52),Z1861,Z1861⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5213 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1119 94),(R Z6732 u68 68),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2196,(R Z7516 u24 24),Z2196,Z2196⟩,Z3613⟩,⟨⟨(R u7 Z335 7),(R Z5341 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6841 u28 28) u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2451 u127 127),(R Z7745 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3863⟩,⟨⟨Z629,(R Z5471 u106 106),Z629,Z629⟩,⟨Z1724,Z7048,Z1724,Z1724⟩,Z2661,Z4422⟩,⟨⟨(R u1 Z817 1),Z5630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z7204 u24 24),Z1925,Z1925⟩,Z3107,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5241,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1172 71),(R Z6751 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,(R Z7587 u24 24),Z2250,Z2250⟩,Z3663⟩,⟨⟨(R u1 Z404 1),(R Z5361 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6862 u68 68),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7766 u28 28) u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4055⟩,⟨⟨(R Z673 u30 30),Z5519,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1788,Z7092,Z1788,Z1788⟩,(R (R Z2743 u54 54) u61 61),(R Z4562 u106 106)⟩,⟨⟨(R u20 Z875 20),(R (R Z5676 u107 107) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1984 7),(R Z7247 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3341,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5277 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6786 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7632 u52 52),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3749⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5395 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1602 u127 127),Z6885,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7811,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4206⟩,⟨⟨(R u7 Z719 7),(R Z5549 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R Z7129 u28 28),Z1827,Z1827⟩,(R u57 Z2945 57),(R Z4716 u117 117)⟩,⟨⟨Z943,(R (R (R Z5757 u106 106) u107 107) u117 117),Z943,Z943⟩,⟨(R u71 Z2021 71),Z7289,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3443,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5193 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u117 117),(R (R Z5807 u107 107) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2086 57),(R Z7440 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3564⟩,⟨⟨(R u71 Z322 71),(R (R Z5317 u90 90) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z6822 u68 68),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7717 u24 24),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3828⟩,⟨⟨(R u12 Z555 12),Z5438,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1675 1),(R (R Z6990 u24 24) u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2643,(R Z4330 u106 106)⟩,⟨⟨Z787,(R Z5611 u106 106),Z787,Z787⟩,⟨(R Z1869 u68 68),Z7167,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u57 Z3033 57),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5223,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R (R Z6737 u24 24) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2209,(R Z7522 u28 28),Z2209,Z2209⟩,Z3617⟩,⟨⟨(R u7 Z341 7),(R Z5345 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,(R (R Z6845 u28 28) u68 68),Z1447,Z1447⟩,⟨(R u46 Z2458 46),(R Z7750 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3875⟩,⟨⟨Z644,Z5482,Z644,Z644⟩,⟨Z1744,(R Z7058 u28 28),Z1744,Z1744⟩,Z2665,(R Z4432 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z5643 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u46 Z1939 46),(R Z7216 u24 24),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R (R Z3120 u122 122) u128 128),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5253,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6756 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2254,(R Z7591 u28 28),Z2254,Z2254⟩,Z3691⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R Z6867 u52 52) u68 68),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u57 Z2512 57),Z7772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4068⟩,⟨⟨(R u94 Z684 94),Z5527,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1797,Z7100,Z1797,Z1797⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4576 u106 106) u117 117)⟩,⟨⟨Z897,(R Z5698 u117 117),Z897,Z897⟩,⟨(R u7 Z1992 7),(R Z7253 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380,Z4997⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5283 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6791 u52 52) u68 68),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,(R (R Z7650 u28 28) u52 52),Z2310,Z2310⟩,Z3775⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5406 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6889,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2590,(R Z7817 u52 52),Z2590,Z2590⟩,(R Z4259 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5573 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,(R Z7133 u28 28),Z1836,Z1836⟩,(R u121 Z2955 121),Z4926⟩,⟨⟨(R Z966 u84 84),(R Z5763 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2030,(R (R Z7343 u24 24) u28 28),Z2030,Z2030⟩,Z3501,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5198 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5853 u117 117),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2126 121),(R Z7449 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3572⟩,⟨⟨(R u71 Z327 71),(R (R Z5323 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,(R (R Z6831 u24 24) u68 68),Z1387,Z1387⟩,⟨Z2402,(R Z7734 u28 28),Z2402,Z2402⟩,Z3833⟩,⟨⟨(R u12 Z564 12),(R Z5454 u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1695 65),(R Z7025 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647,Z4371⟩,⟨⟨Z800,(R Z5617 u107 107),Z800,Z800⟩,⟨Z1894,(R Z7172 u52 52),Z1894,Z1894⟩,(R u121 Z3059 121),Z4954⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5228,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z6741 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2214,(R Z7559 u52 52),Z2214,Z2214⟩,Z3642⟩,⟨⟨(R u71 Z364 71),(R Z5350 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6852 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z7754 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3883⟩,⟨⟨Z651,Z5509,Z651,Z651⟩,⟨(R Z1759 u106 106),Z7075,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2706,Z4462⟩,⟨⟨(R u65 Z849 65),(R (R Z5663 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z7224,Z1963,Z1963⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5266,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R Z6761 u68 68),Z1235,Z1235⟩,⟨(R u12 Z2258 12),(R (R Z7595 u28 28) u52 52),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3713⟩,⟨⟨(R u65 Z430 65),(R (R Z5377 u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1562 63),(R Z6875 u68 68),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2542 121),Z7798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u94 Z695 94),Z5537,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1816 u107 107),(R Z7105 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4598 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5712 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z7261,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386,Z5004⟩⟩,⟨⟨⟨Z270,Z5290,Z270,Z270⟩,⟨Z1358,(R Z6802 u68 68),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7689 u24 24) u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3783⟩,⟨⟨(R u12 Z500 12),Z5419,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1637,Z6893,Z1637,Z1637⟩,⟨(R Z2610 u122 122),Z7827,(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z4268 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5588 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1846,Z7141,Z1846,Z1846⟩,(R u121 Z2962 121),Z4931⟩,⟨⟨(R u20 Z973 20),(R Z5769 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u56 Z2049 56),(R (R Z7360 u28 28) u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3509,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5204 u90 90) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R (R Z6721 u28 28) u68 68),Z1103,Z1103⟩,⟨Z2151,(R Z7491 u28 28),Z2151,Z2151⟩,Z3591⟩,⟨⟨(R u71 Z331 71),(R Z5333 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R (R Z6835 u24 24) u68 68),Z1391,Z1391⟩,⟨(R u63 Z2413 63),(R Z7741 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3859⟩,⟨⟨Z620,(R Z5466 u106 106),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z7042 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,(R Z4384 u106 106)⟩,⟨⟨Z808,Z5625,Z808,Z808⟩,⟨Z1919,Z7198,Z1919,Z1919⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4961⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5237 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z6745 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R (R Z7578 u24 24) u28 28),Z2245,Z2245⟩,Z3651⟩,⟨⟨Z387,(R Z5356 u90 90),Z387,Z387⟩,⟨Z1490,(R Z6857 u68 68),Z1490,Z1490⟩,⟨Z2498,(R (R Z7761 u28 28) u52 52),Z2498,Z2498⟩,Z3915⟩,⟨⟨Z657,Z5513,Z657,Z657⟩,⟨Z1765,(R Z7085 u28 28),Z1765,Z1765⟩,(R (R Z2718 u84 84) u120 120),Z4494⟩,⟨⟨(R u65 Z856 65),(R Z5667 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7243 u24 24),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3326,Z4985⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5271 u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u121 Z1274 121),(R (R Z6777 u52 52) u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2263,Z7623,Z2263,Z2263⟩,Z3719⟩,⟨⟨(R u12 Z452 12),(R (R Z5385 u90 90) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1590,(R Z6880 u68 68),Z1590,Z1590⟩,⟨Z2560,Z7804,Z2560,Z2560⟩,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5544 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z7123 u24 24),Z1820,Z1820⟩,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z4654⟩,⟨⟨(R u20 Z919 20),(R (R Z5753 u106 106) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2013 71),Z7283,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3425,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨Z296,Z5296,Z296,Z296⟩,⟨(R Z1365 u28 28),(R Z6810 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3801⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5425,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u94 Z1644 94),Z6897,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2629,(R Z7832 u52 52),Z2629,Z2629⟩,(R Z4286 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5593,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1852,Z7149,Z1852,Z1852⟩,(R u63 (R u57 Z3019 57) 63),(R Z4937 u90 90)⟩,⟨⟨Z1023,(R (R Z5775 u106 106) u117 117),Z1023,Z1023⟩,⟨Z2067,Z7406,Z2067,Z2067⟩,Z3519,Z5037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20499 ok20499)
