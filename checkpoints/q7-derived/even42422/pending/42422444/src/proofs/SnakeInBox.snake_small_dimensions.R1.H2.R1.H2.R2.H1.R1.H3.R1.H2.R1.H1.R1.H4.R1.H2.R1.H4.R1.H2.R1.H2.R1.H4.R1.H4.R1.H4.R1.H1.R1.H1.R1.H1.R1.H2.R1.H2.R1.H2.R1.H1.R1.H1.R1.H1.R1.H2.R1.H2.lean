import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 14630469684) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 765688910319009804) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 8781559997477323096102) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 900814488306450476) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 134705745363024) (lf 6510223437) (lf 6510223437)) (lf 136905574121656)) (node (node (lf 14027202705) (lf 1053928081825431576) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350219) (lf 693631314334793740) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 102814874558611) (lf 1053962166686400536) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 8265060189303468556360) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 909828289865531414) (lf 7181459523) (lf 7181459523)) (lf 3211591))) (node (node (node (lf 1204359) (lf 94560952975371) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 125356808634426) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 134705744920602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 909828291610361904) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552835717) (lf 1008906378532012043) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 9150539918246993887276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 1044917586049024008) (lf 5704933395) (lf 5704933395)) (lf 16040845503)) (node (node (lf 7748434236364146507923) (lf 954857684640038936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096552530086) (lf 8412670160794827784246) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305045) (lf 7453340366678639755276) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 103914386186389) (lf 128653330300956) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369674947) (lf 9150593976835685220424) (lf 15369674947) (lf 15369674947)) (node (lf 15638241507) (lf 7674611231267590848538) (lf 15638241507) (lf 15638241507)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 128656283091016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 1103496269055787046) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 108863999901766) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 1008916274136809479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 102258876825652) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650886656020) (lf 7453376393276635529224) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3350935)) (node (node (lf 954848892909928580) (lf 900819985864507416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 1116994970222854202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 828753600833699860) (lf 15101321435) (lf 15101321435)) (lf 3522861)) (node (node (lf 778271) (lf 1035913683047809052) (lf 778271) (lf 778271)) (node (lf 1026937276964864132) (lf 9150566961834990714964) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 131407277777063) (lf 1044928583044513828) (lf 131407277777063) (lf 131407277777063)) (lf 3277151))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 136354475212896) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 134702926594110) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 8191264200311683235902) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 1117012562409111559) (lf 1187857) (lf 1187857)) (node (lf 11879678096) (lf 1117002666804314164) (lf 11879678096) (lf 11879678096)) (node (lf 66526426865737) (lf 7010429357724455305228) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 1677910025) (lf 954873077803057176) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244535) (lf 1026930672914726976) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 8191264177221939052564) (lf 6510288977) (lf 6510288977)) (lf 3440955)) (node (node (lf 6509797401) (lf 9150611967044938924060) (lf 6509797401) (lf 6509797401)) (node (lf 44535120453641) (lf 1103458883646619656) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 828759099599880230) (lf 136355080093924) (lf 136355080093924)) (lf 3457387)))) (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 15704342580) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 909804098395127820) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062978719843958954) (lf 7453277332776530870314) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1663115) (lf 116553870114827) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 5682227753418909384712) (lf 123709085556937) (lf 123709085556937)) (lf 2105565)) (node (node (lf 1812111379) (lf 12482723864) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 1117021358502264884) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 6862900449933387776138) (lf 1053965465221333016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663171) (lf 8043735289215570313288) (lf 1663171) (lf 1663171)) (node (lf 15369789635) (lf 7453340372176197894166) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 1597579) (lf 112155286503435) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 13422362688) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 1103490771363348516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943791) (lf 7453340386469849055280) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 1026922976333217803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 8412724198492798189612) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7453223270889304653832) (lf 14698586323) (lf 14698586323)) (lf 15973728446)) (node (node (lf 46731190542357) (lf 1035922479140667416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515702) (lf 9150566945342316298294) (lf 1515702) (lf 1515702)) (node (lf 14832803997) (lf 8191264172823892541452) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 103914386137229) (lf 981870486713958428) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674953) (lf 9150620998433449492552) (lf 15369674953) (lf 15369674953)) (node (lf 130307766132901) (lf 936849887898239002) (lf 130307766132901) (lf 130307766132901)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 10000375941) (lf 10000375941)) (node (lf 58826892337187) (lf 119860995244116) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465227) (lf 909820591069544490) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 127556906319946) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1053954470104891403) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 116553870213172) (lf 16040452263) (lf 16040452263)) (node (lf 14967005383) (lf 8191264170624869285896) (lf 14967005383) (lf 14967005383)) (lf 3178761)) (node (node (lf 84022336846697872777953286) (lf 1026920777309929496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 8486403096093294919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 7674611227969055965204) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 4228112407) (lf 8265042150715703230492) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 9150593983432754987092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 7674638258362913259556) (lf 127008828350631) (lf 127008828350631)) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 15704612970) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695816810634) (lf 900814488306352172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 134704134553680) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1044949476047454278) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 1053965465221333003) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 1053954470104891444) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 666609716570521612) (lf 53332287234073) (lf 53332287234073)) (lf 3293455)) (node (node (lf 5972893717) (lf 1117002666804314136) (lf 5972893717) (lf 5972893717)) (node (lf 11732417495893935505438) (lf 1008922871206674496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1153045214564942032) (lf 1044949472692011028) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162431)) (node (node (lf 10625612833327407104016) (lf 109962706092076) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 15638012103) (lf 1103478674856214536) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 909828290939273254) (lf 1925227) (lf 1925227)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 123157516910646) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 134702523645972) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 127555698245674) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 125351036878859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 8412616112101741101100) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 828743704423596040) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007229)) (node (node (lf 10403094675) (lf 14227767320) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 7527172402059630149686) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 1044928581433901068) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490077)) (node (node (lf 8043618172539877081226) (lf 94568469331996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 8265123239698251857992) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 127553415872534) (lf 15504007331) (lf 15504007331)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 125351036649483) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 15033172032) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 134705745002532) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 8191264192615101841456) (lf 7449747505) (lf 7449747505))) (node (node (lf 385041) (lf 112155286831115) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 900819985864507444) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 828759097586614280) (lf 1728707) (lf 1728707)) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 112155286732824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644513974) (lf 9150593966940080570422) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 7453160227091591118868) (lf 53332690034767) (lf 53332690034767)) (lf 3162411)) (node (node (lf 990895282651873428) (lf 7822239228152575868956) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14295867525) (lf 8634031101774372962380) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 7453376403172240179226) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 1220741) (lf 1105984) (lf 1220741) (lf 1220741)) (node (lf 90068884532267570048622602) (lf 123159932829786) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1103486374122078256) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 127557308973136) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 1008922871206674439) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 126450682822708) (lf 4362477615) (lf 4362477615)) (node (lf 14899888326) (lf 127552476348424) (lf 14899888326) (lf 14899888326)) (lf 3293449)) (node (node (lf 10256632915856606773254) (lf 1053944574500093976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844155546) (lf 9150539925943575281722) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 909828289731313684) (lf 14967070927) (lf 14967070927)) (lf 3473717)) (node (node (lf 12819095707) (lf 8265096193911231774748) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 8486511200076538052698) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1044962122311188646) (lf 127555698196516) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391845))) (node (node (node (lf 900799099506311300) (lf 954857684640038919) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1008900880973856812) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 134705745215550) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 127556905533514) (lf 2039929) (lf 2039929))) (node (node (lf 401425) (lf 1117021359777448042) (lf 401425) (lf 401425)) (node (lf 12282388627) (lf 1026937269984591924) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987383320) (lf 6272568601973985820684) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277077)) (node (node (lf 50031738724379) (lf 981901273039798296) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1026940568519524416) (lf 12819325111) (lf 12819325111)) (node (lf 140752589668560) (lf 6493992586751244533782) (lf 140752589668560) (lf 140752589668560)) (lf 3309887)) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 909801899371872264) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545428901930) (lf 127555698212902) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 109963645616186) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 134702523662358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 8191264189316566958122) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 100059853537291) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 9150503889449974857772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229187940496) (lf 828744803935240200) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1153055660864929980)) (node (node (lf 12013723795) (lf 15704342552) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 909828289194442764) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 15944730714125) (lf 116558702215196) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834819) (lf 9150566955237920948296) (lf 14295834819) (lf 14295834819)) (node (lf 1876069) (lf 7453232287984164061210) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 2483101701) (lf 85765396856843) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 16643981376) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832771277) (lf 134702523793446) (lf 14832771277) (lf 14832771277)) (node (lf 24696717360) (lf 909831590682116158) (lf 24696717360) (lf 24696717360))) (node (node (lf 647179) (lf 123154631229504) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 1008906378532012084) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 936849886690279432) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 85771907383428) (lf 125351036878872) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 8634112154473037873206) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 7674539170375017906196) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867)) (node (node (lf 1302559) (lf 9150422815860589019164) (lf 1302559) (lf 1302559)) (node (lf 954875284611940484) (lf 9150593979034708475980) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407277777123) (lf 1044946174559731738) (lf 131407277777123) (lf 131407277777123)) (lf 3473755))) (node (node (node (lf 319495) (lf 14227767307) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 936845487368699952) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 130857454469230) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 954873077803057204) (lf 97318457409680) (lf 97318457409680)) (node (lf 122059885166742) (lf 6124985642184786214924) (lf 122059885166742) (lf 122059885166742)) (lf 3244301)) (node (node (lf 12282224791) (lf 125351036977176) (lf 12282224791) (lf 12282224791)) (node (lf 12685107357) (lf 918844280247222336) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 7453376399873705295892) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 14966841503) (lf 9150566931048665137180) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 9150612004428334268512) (lf 15503843527) (lf 15503843527)) (node (lf 128108608659657) (lf 909817290588504100) (lf 128108608659657) (lf 128108608659657)) (lf 3539301))) (node (node (node (lf 1138699) (lf 1008900883859898412) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 8043600165833586163756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465225) (lf 936859781019861066) (lf 5436465225) (lf 5436465225)) (lf 206716307144792)) (node (node (lf 11879456909) (lf 981870486713761816) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 1008926169741606964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275530) (lf 828747003226963980) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079)) (node (node (lf 85232590957989897477251082) (lf 1053958868151468056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 1053965465221333056) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 7674593214670058078230) (lf 7181475939) (lf 7181475939)) (lf 3473729)) (node (node (lf 11208532131) (lf 524340) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 134705744773128) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407546245291) (lf 7674755353052736733222) (lf 131407546245291) (lf 131407546245291)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 15033172020) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1103478675124649996) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071986469458690250) (lf 936839987864404006) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1155211) (lf 4295393291) (lf 1155211) (lf 1155211)) (node (lf 103915728511147) (lf 954857684640202796) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 16443572312) (lf 6510223433) (lf 6510223433)) (lf 3113076)) (node (node (lf 936845489248239752) (lf 1116978477548142616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 1053965465221333044) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 8781343810401557757964) (lf 122610379350171) (lf 122610379350171)) (lf 3244315)) (node (node (lf 120407060603027) (lf 1117012562409111576) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 8486421118188385828936) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 936849887629803542) (lf 7181459491) (lf 7181459491)) (lf 3227975))) (node (node (node (lf 1335431) (lf 102258473893899) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 126456320278586) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1103473179177041956) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 936849889374634032) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552966797) (lf 102258876825611) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 6272586614173472079880) (lf 6107586627) (lf 6107586627)) (lf 17181819102)) (node (node (lf 1220629) (lf 981879282806915096) (lf 1220629) (lf 1220629)) (node (lf 855785096552530070) (lf 8634031089679745056822) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305037) (lf 7453376395475658784780) (lf 15101305037) (lf 15101305037)) (lf 3309861)) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295867593) (lf 8486529204579442917448) (lf 14295867593) (lf 14295867593)) (node (lf 128108474425509) (lf 8191120065332397817882) (lf 128108474425509) (lf 128108474425509)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 981870486713761803) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738445) (lf 134705745018918) (lf 14832738445) (lf 14832738445)) (node (lf 974931) (lf 127556637884486) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 1008916274136809483) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1116994970222805044) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 1044943974328483848) (lf 14295916693) (lf 14295916693)) (lf 3416479)) (node (node (lf 116558702747780) (lf 918834384642424856) (lf 116558702747780) (lf 116558702747780)) (node (lf 105016045559979) (lf 7822320309438543102010) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 7453232284685629177876) (lf 1843423) (lf 1843423)) (lf 3211569)) (node (node (lf 2080595991) (lf 1116978477548437532) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8412724220483030745172) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 828759099465662500) (lf 128108608413863) (lf 128108608413863)) (lf 3318163))) (node (node (node (lf 1630343) (lf 15033171979) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 134703463465030) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 1044946176975650878) (lf 958517) (lf 958517))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 954875276826345524) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 7305577262904345001996) (lf 48933972287513) (lf 48933972287513)) (lf 3211535)) (node (node (lf 5972893719) (lf 981894675969933336) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244527) (lf 1117002666804314176) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 1044946174157078548) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473723)) (node (node (lf 6510092317) (lf 11543150636) (lf 6510092317) (lf 6510092317)) (node (lf 48933166964745) (lf 1103463281693196296) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 7453277330577507614758) (lf 128108541542600) (lf 128108541542600)) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 16643981364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 134705744805900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 1044931881982099498) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 119852807651339) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 7822320301741961707564) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724066449) (lf 7453115184498247565320) (lf 114912724066449) (lf 114912724066449)) (lf 2105533)) (node (node (lf 1812127763) (lf 524312) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 954863182198341686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (lf 3375389)) (node (node (lf 8043492070650799079562) (lf 1117015860944044056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1728707) (lf 8265096218100487585864) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 7674755344256643710998) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 1335443) (lf 116553869885451) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 13690830912) (lf 56628540203047) (lf 56628540203047)) (node (lf 182524098199564) (lf 909817292534661156) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040911055) (lf 7453376415266868084784) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980775231620) (lf 1035930178205564986) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 8486511174787770613804) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 828753600028393480) (lf 14295916739) (lf 14295916739)) (lf 2105593)) (node (node (lf 46732801155093) (lf 1053936877918584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 8412724203990356328502) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 1044946173620207628) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 121506572181645) (lf 1026906483658752028) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295834757) (lf 9150639012831959007304) (lf 14295834757) (lf 14295834757)) (node (lf 15638241445) (lf 101165405241370) (lf 15638241445) (lf 15638241445)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 425995) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1103492970789290026) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 1071967774337515594) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 1117004865827602439) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 119852807749684) (lf 16040583343) (lf 16040583343)) (node (lf 14967005335) (lf 8781559980984648679432) (lf 14967005335) (lf 14967005335)) (lf 3211529)) (node (node (lf 10256524826167014998022) (lf 1053942375476805656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 102816351084699) (lf 9150485882748046737466) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070927) (lf 7453277320681902964756) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 9150611997831264501844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1044931881579446308) (lf 131407143297191) (lf 131407143297191)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 16643981323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 918828887084269612) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 16443572408) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 127556637098054) (lf 8121147495) (lf 8121147495))) (node (node (lf 139273) (lf 1117015860944044043) (lf 139273) (lf 139273)) (node (lf 3959873587) (lf 1117004865827602484) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 8191020978444014092300) (lf 66526963769369) (lf 66526963769369)) (lf 3326223)) (node (node (lf 5972893705) (lf 954875276826345496) (lf 5972893705) (lf 5972893705)) (node (lf 11732417495893667069982) (lf 1026937269984591936) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709958095056) (lf 8781587009179482718228) (lf 123709958095056) (lf 123709958095056)) (lf 3211583)) (node (node (lf 10625756948515482959888) (lf 116559775957036) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 13490512009) (lf 134702523547656) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 936849888703545382) (lf 61030076604459) (lf 61030076604459)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 936830094205911060) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 7453340383171314171946) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 126453166161972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 7453151213295266594824) (lf 941365585509941392) (lf 941365585509941392)) (lf 1941725)) (node (node (lf 12013707411) (lf 15033171992) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7822320307239519846454) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 828759097855049740) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785)) (node (node (lf 1286173) (lf 10469408796) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 8412697192288196706376) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7453223280784909303834) (lf 15772442819) (lf 15772442819)) (lf 3457357))) (node (node (node (lf 1089541) (lf 128649974185995) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 15301640256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832738507) (lf 1103512761596231716) (lf 14832738507) (lf 14832738507)) (node (lf 24696963152) (lf 1044946176036126768) (lf 24696963152) (lf 24696963152))) (node (node (lf 647185) (lf 116553870213131) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 918834384642424884) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 7453277314084833198088) (lf 1728659) (lf 1728659)) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 116553870114840) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2031801) (lf 8486529194683838267446) (lf 2031801) (lf 2031801)) (node (lf 1576312652513886286) (lf 675621313871790100) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3195179)) (node (node (lf 990895282651873420) (lf 8043600157037493141532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369609349) (lf 9150539935839179931724) (lf 15369609349) (lf 15369609349)) (node (lf 65428391780423) (lf 7674755346455666966554) (lf 65428391780423) (lf 65428391780423)) (lf 3359067))) (node (node (node (lf 1351813) (lf 524299) (lf 1351813) (lf 1351813)) (node (lf 90068884532267569981440010) (lf 125358956118106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1103490772168654896) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 15570763864) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 1008922871206674443) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 128649974513716) (lf 4362477613) (lf 4362477613)) (node (lf 14899888278) (lf 5534689831825006821388) (lf 14899888278) (lf 14899888278)) (lf 3326217)) (node (node (lf 100615985488019) (lf 109955995140120) (lf 100615985488019) (lf 100615985488019)) (node (lf 846779546229620890) (lf 9150566947541339553850) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 936849887495585812) (lf 14967070879) (lf 14967070879)) (lf 3506485)) (node (node (lf 14966579355) (lf 8412670146501176623132) (lf 14966579355) (lf 14966579355)) (node (lf 13893181639) (lf 9150593986731289870426) (lf 13893181639) (lf 13893181639)) (node (lf 1071984270166769830) (lf 7453340379872779288612) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424613))) (node (node (node (lf 900799099506311300) (lf 954857684640038923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1053936877918650412) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 1103496271203270726) (lf 53331750412365) (lf 53331750412365)) (node (lf 1693419988264583256) (lf 127557308186704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 663569) (lf 10469212184) (lf 663569) (lf 663569)) (node (lf 12550824099) (lf 1035944469373550644) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 7453160222693544607756) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 50031738740763) (lf 1008922871206674456) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 1035947767908483136) (lf 12819325103) (lf 12819325103)) (node (lf 140752589652176) (lf 7453223278585886048278) (lf 140752589652176) (lf 140752589652176)) (lf 3350935)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 1103492968507588616) (lf 15638077641) (lf 15638077641)) (node (lf 1630361895557480490) (lf 1071957877524906022) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 85763786211339) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 112162668904506) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 134705744887830) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960551) (lf 1044946175633473578) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552868493) (lf 954863182198259719) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 8265096202707324796972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 7453160220494521352200) (lf 1728595) (lf 1728595)) (lf 17248936159)) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 7822338321638029361206) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 936849886958714892) (lf 14832853205) (lf 14832853205)) (lf 3326241)) (node (node (lf 1946329101) (lf 119857237147676) (lf 1946329101) (lf 1946329101)) (node (lf 15369576643) (lf 8412724213885960978504) (lf 15369576643) (lf 15369576643)) (node (lf 195720855199842) (lf 6494019610548032061466) (lf 195720855199842) (lf 195720855199842)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 819740897712504843) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 116561655005256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906513101) (lf 1103490771497566246) (lf 15906513101) (lf 15906513101)) (node (lf 974965) (lf 127556101013566) (lf 974965) (lf 974965))) (node (node (lf 385055) (lf 125351036977163) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1026920777309929524) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650886656082) (lf 101164197281800) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3260675)) (node (node (lf 954848892909928580) (lf 126450682724376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 900822184887844922) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312652513787934) (lf 693635712381304852) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3326251)) (node (node (lf 253979) (lf 900805692213428252) (lf 253979) (lf 253979)) (node (lf 1026932878649868420) (lf 9150611993433217990732) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 128108608643271) (lf 828753601907441700) (lf 128108608643271) (lf 128108608643271)) (lf 3490139))) (node (node (node (lf 581639) (lf 14630469643) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 125359358771296) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1103496269726875696) (lf 7449862223) (lf 7449862223)) (node (lf 134155586912434) (lf 7453376422963449479230) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1695903) (lf 1008926169741606923) (lf 1695903) (lf 1695903)) (node (lf 11879694508) (lf 981894675969933364) (lf 11879694508) (lf 11879694508)) (node (lf 53332287332425) (lf 6272559594774731063308) (lf 53332287332425) (lf 53332287332425)) (lf 3260685)) (node (node (lf 819742003734659206) (lf 128649974513688) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 954873077803057216) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 7674737328758622568468) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)) (node (node (lf 999903581552459926) (lf 8412724189696705167388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 9150621011627589025888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 936838888352776228) (lf 136904835915977) (lf 136904835915977)) (lf 3457383))) (node (node (node (lf 106507) (lf 1026915279751708683) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 8264961094718503436332) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223439) (lf 1103496271471706186) (lf 6510223439) (lf 6510223439)) (lf 141303956185273)) (node (node (lf 14026940557) (lf 1008892084880637976) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 1035947767908483124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224275482) (lf 7305604284502109274124) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 1117009263874179096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1117015860944044096) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806339) (lf 7453250300183650320406) (lf 6778806339) (lf 6778806339)) (lf 3522881)) (node (node (lf 11476967587) (lf 13422362676) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 1103512759717183496) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411962059) (lf 909818390100131878) (lf 131407411962059) (lf 131407411962059)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 15301640244) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 127554489614374) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1269899) (lf 9328656436) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1026915279751872556) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 134706148212846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105589)) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1117015860944044084) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510733373595) (lf 7453223273088327909388) (lf 121510733373595) (lf 121510733373595)) (lf 3277083)) (node (node (lf 120409073885339) (lf 1026943867054456856) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570617411) (lf 8633995070778330677320) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 101165136805910) (lf 15504023779) (lf 15504023779)) (lf 3260743))) (node (node (node (lf 1204363) (lf 4295163911) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 128655343566906) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1103478676735262756) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 101166881636400) (lf 16040943847) (lf 16040943847))) (node (node (lf 6346382602072256233604) (lf 954865381221548043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 8486484153190006341676) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 7453178234893030866952) (lf 6107586579) (lf 6107586579)) (lf 17181819070)) (node (node (lf 29139004465171) (lf 1008900880973791256) (lf 29139004465171) (lf 29139004465171)) (node (lf 828762948696850582) (lf 9150539923744552026166) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 7674755338759085572108) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 103914386186381) (lf 9150359765465805717532) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369609417) (lf 8634103157169387765832) (lf 15369609417) (lf 15369609417)) (node (lf 15369789605) (lf 7453277323980437848090) (lf 15369789605) (lf 15369789605)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1053928081825431563) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1103512761730449446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 936859785516154954) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 1008916277022687304) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 109955995140148) (lf 16040452267) (lf 16040452267)) (node (lf 14832803989) (lf 7674755336560062316552) (lf 14832803989) (lf 14832803989)) (lf 3482023)) (node (node (lf 1237015) (lf 981884780365135896) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8265042167208377647162) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 7674593213570546450452) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 4228112411) (lf 7527172387765978988572) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 8486511196778003169364) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143526599) (lf 7305703376888051138596) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 111063023394890) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 8781560010671462629438) (lf 2040053) (lf 2040053))) (node (node (lf 139277) (lf 1117012563684425818) (lf 139277) (lf 139277)) (node (lf 3691421747) (lf 981896874993221684) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 7453151215494289850380) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 48929945346057) (lf 1008916274136809496) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 954875276826345536) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025212113) (lf 8781559987581718446100) (lf 123710025212113) (lf 123710025212113)) (lf 3506491)) (node (node (lf 4362280977) (lf 102266124582956) (lf 4362280977) (lf 4362280977)) (node (lf 48933703852041) (lf 1103472077786349576) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093896) (lf 855785095410728998) (lf 136355080093896) (lf 136355080093896)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 1103472078591655956) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726117) (lf 909828291207708714) (lf 15906726117) (lf 15906726117))) (node (node (lf 42334217805837) (lf 123154362794036) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8043681230626878980140) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 5534689829625983565832) (lf 123709085524113) (lf 123709085524113)) (lf 2007277)) (node (node (lf 5570256915) (lf 13422362648) (lf 5570256915) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 1026920777310011446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 828755799320117260) (lf 120410684874907) (lf 120410684874907)) (lf 3440925)) (node (node (lf 8043618172539944263818) (lf 1117018059967332376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1859779) (lf 8412670170690432434248) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 909809594007109654) (lf 15772475619) (lf 15772475619)) (lf 3342667))) (node (node (node (lf 1597587) (lf 119852807421963) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 14227767360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 182524299550732) (lf 1103496268921569316) (lf 182524299550732) (lf 182524299550732)) (node (lf 16040911023) (lf 7674755358550294872112) (lf 16040911023) (lf 16040911023))) (node (node (lf 139275) (lf 1053944576715079738) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 8634085127377715462188) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7453232278088559411208) (lf 14295916691) (lf 14295916691)) (lf 2105569)) (node (node (lf 46732801187861) (lf 1116987273641295896) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513974) (lf 8486511180285328752694) (lf 16644513974) (lf 16644513974)) (node (lf 8265136760400524181660) (lf 8781559983183671934988) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309863)) (node (node (lf 846763051944411276) (lf 1035913683047710748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369576581) (lf 8043735291414593568844) (lf 15369576581) (lf 15369576581)) (node (lf 15906676901) (lf 127555698114586) (lf 15906676901) (lf 15906676901)) (lf 3227993))) (node (node (node (lf 1155205) (lf 1138740) (lf 1155205) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 128657088397396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 134705745051690) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 114361558040656) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302667) (lf 1117004867103031372) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 123151745286196) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 936823495189987336) (lf 14161600663) (lf 14161600663)) (lf 3227913)) (node (node (lf 10256632912558071889926) (lf 981886979388424216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221098) (lf 9150503897146556252218) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1827035) (lf 7674638249566820237332) (lf 1827035) (lf 1827035)) (lf 3391797)) (node (node (lf 6375858207) (lf 9150503880653881835548) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 9150639019429028773972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071984270166999238) (lf 909828290805055524) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3514795))) (node (node (node (lf 9740205143287027277830) (lf 837764092583575563) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 954857684640104492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 1103490773108179006) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 936859779073704010) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 1117015862219309152) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 981901273039798324) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 1044916486805815308) (lf 66526426767385) (lf 66526426767385)) (lf 3195157)) (node (node (lf 1269787) (lf 1008918473160097816) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 1053958868151468096) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140752589668572) (lf 6272586621870053474326) (lf 140752589668572) (lf 140752589668572)) (lf 3244351)) (node (node (lf 10625756967207314882576) (lf 119858310889516) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 128107132035271) (lf 1103486371437723656) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630363545429098570) (lf 101166210547750) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 136351656640566) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509461699) (lf 134705744871444) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676909) (lf 7674755355251759988778) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098442) (lf 136347495333899) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 8486421102795223040044) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 7674512142180183867400) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1941693)) (node (node (lf 14161191059) (lf 15301640216) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8265042165009354391606) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 7453277316283856453644) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553)) (node (node (lf 1946378261) (lf 10469507100) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 8486484168583169130568) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 6272640667264605274138) (lf 15772442787) (lf 15772442787)) (lf 3490125))) (node (node (node (lf 872488965) (lf 128652189450264) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 15435874368) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980237) (lf 1103478676869480486) (lf 13758980237) (lf 13758980237)) (node (lf 24696963120) (lf 8781560002974881234992) (lf 24696963120) (lf 24696963120))) (node (node (lf 253963) (lf 119852807749643) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 954863182198259764) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 117108525670547) (lf 119852807651352) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 8634103147273783115830) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 828747003763834900) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244331)) (node (node (lf 8117414155484147122316) (lf 9150404801462079504412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369674885) (lf 9150566957436944203852) (lf 15369674885) (lf 15369674885)) (node (lf 61029808136231) (lf 909811793030365210) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 909823889604427824) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 130854232637528) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1026937269984591883) (lf 1433735) (lf 1433735)) (node (lf 4362477585) (lf 136347495432244) (lf 4362477585) (lf 4362477585)) (node (lf 14094483606) (lf 5682263784414951669772) (lf 14094483606) (lf 14094483606)) (lf 3178765)) (node (node (lf 10671546515) (lf 116553870213144) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 8634085135074296856634) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 101165002588180) (lf 1827023) (lf 1827023)) (lf 3522869)) (node (node (lf 12819095703) (lf 8486457122796149047324) (lf 12819095703) (lf 12819095703)) (node (lf 15503794375) (lf 9150612001129799385178) (lf 15503794375) (lf 15503794375)) (node (lf 1071983720075411622) (lf 7453376408669798318116) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381))) (node (node (node (lf 109960357789828) (lf 1008900883591462956) (lf 109960357789828) (lf 109960357789828)) (node (lf 24741897609229) (lf 1116987273641361452) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 134705745281094) (lf 5436465229) (lf 5436465229)) (lf 206716307161204)) (node (node (lf 5436219409) (lf 900805692213133336) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1053958868151468084) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 1026937269984591896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 1117012562409111616) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 828753600967917590) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 2885984291) (lf 128654404042796) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 1103496267042521096) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164155175485482) (lf 7453340380972290916390) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 119859250413626) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634058124478226456714) (lf 1103475377529241626) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449927759) (lf 8781559999676346351658) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293049477) (lf 954863182198259723) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 8486457131592242069548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 7674521149379438624776) (lf 6107603027) (lf 6107603027)) (lf 17248936127)) (node (node (lf 12013756563) (lf 94561490010136) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 9150503894947532996662) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 101164465717260) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 1279038238836817932) (lf 123155772080156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295867587) (lf 8486511190180933402696) (lf 14295867587) (lf 14295867587)) (node (lf 1603345245797105700) (lf 828755800259641370) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3260753))) (node (node (node (lf 2483134469) (lf 837755296490422283) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 123158724870216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432077) (lf 909818392046288934) (lf 14027432077) (lf 14027432077)) (node (lf 958563) (lf 909835988728627270) (lf 958563) (lf 958563))) (node (node (lf 647199) (lf 136347495432203) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1035927976698888244) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623764) (lf 127555697967112) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293443)) (node (node (lf 116558702747794) (lf 128649974415384) (lf 116558702747794) (lf 116558702747794)) (node (lf 1414164371814629402) (lf 918836583665762362) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1576312102422429726) (lf 7453223277486374420500) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3391789)) (node (node (lf 253975) (lf 981870486714056732) (lf 253975) (lf 253975)) (node (lf 1026937276696379524) (lf 8265123246295321624660) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 128108608643239) (lf 7453232293481722200100) (lf 128108608643239) (lf 128108608643239)) (lf 3162463))) (node (node (node (lf 1122439) (lf 14630871130) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 134705745100848) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 7674755366246876266558) (lf 991349) (lf 991349))) (node (node (lf 1695919) (lf 1026940568519524363) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 1008916274136809524) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 1677910037) (lf 136347495432216) (lf 1677910037) (lf 1677910037)) (node (lf 103916332482716) (lf 981894675969933376) (lf 103916332482716) (lf 103916332482716)) (node (lf 6510338137) (lf 7674755343157132083220) (lf 6510338137) (lf 6510338137)) (lf 3359035)) (node (node (lf 4362330141) (lf 8486511165991677591580) (lf 4362330141) (lf 4362330141)) (node (lf 1646665) (lf 9150639026026098540640) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 828755801064947750) (lf 136904835899593) (lf 136904835899593)) (lf 3359083))) (node (node (node (lf 221195) (lf 1053936877918584843) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 9150404810258172526636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750395977) (lf 134705745313866) (lf 53331750395977) (lf 53331750395977)) (lf 140754200461544)) (node (node (lf 11879456905) (lf 1026906483658555416) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 1117012562409111604) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558297154224209946) (lf 7453178237092054122508) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326231)) (node (node (lf 102815008792731) (lf 1008926169741606936) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592305) (lf 1117021358502264896) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 7453277321781414592534) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 12013838499) (lf 13690830900) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 666609718516678668) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 8191264187117543702566) (lf 131407411962027) (lf 131407411962027)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 15435874356) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1103490769752735756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 828759099868315690) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1400971) (lf 109955995041799) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1116987273641459756) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 5460866824533992112136) (lf 114912858317001) (lf 114912858317001)) (lf 2105581)) (node (node (lf 1543675923) (lf 426008) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1117018059967332404) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1044925282898968588) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 120409073868947) (lf 1035951066443415576) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630403) (lf 9150503904843137646664) (lf 1630403) (lf 1630403)) (node (lf 15772459235) (lf 127555698081814) (lf 15772459235) (lf 15772459235)) (lf 3293511))) (node (node (node (lf 1335435) (lf 109960491499544) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 136351925076026) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524299550794) (lf 134702523777060) (lf 182524299550794) (lf 182524299550794)) (node (lf 16040943823) (lf 127555698294832) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 981886979388424203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 9150566939844758159404) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (lf 17181687998)) (node (node (lf 29139004497941) (lf 1026915279751708696) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 8265123229802647207990) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 909804096448970764) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 121506572230797) (lf 900805692213329948) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758963845) (lf 9150611991234194735176) (lf 13758963845) (lf 13758963845)) (node (lf 15906709733) (lf 909828290133966874) (lf 15906709733) (lf 15906709733)) (lf 3490133))) (node (node (node (lf 1122437) (lf 1116978477548142603) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 136353133035596) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1103478677137915946) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 111063023157322) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 1026932871938015243) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 112155286831156) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364884) (lf 909801897425715208) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3514795)) (node (node (lf 30238650343447) (lf 1008906378532012056) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 8412616119798322495546) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 7453250299084138692628) (lf 15101321423) (lf 15101321423)) (lf 3260721)) (node (node (lf 6375596059) (lf 8043681221830785957916) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 8634085149367948017748) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 7453277329477995986980) (lf 131407143526567) (lf 131407143526567)) (lf 3375457))) (node (node (node (lf 9739988966106397196292) (lf 15436177510) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 136355146301546) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 134703731900490) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 8781560015069509140550) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 1026943867054456843) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1008918473160097844) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 7674512144379207122956) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 1677893641) (lf 1026930672914726936) (lf 1677893641) (lf 1677893641)) (node (lf 96111964126363120197550110) (lf 1117004865827602496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 936830092259754004) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 6510092313) (lf 11543248940) (lf 6510092313) (lf 6510092313)) (node (lf 14027399367) (lf 1103473177297993736) (lf 14027399367) (lf 14027399367)) (node (lf 136355080077512) (lf 891813892429758502) (lf 136355080077512) (lf 136355080077512)) (lf 3309935)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 119858981978166) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 101166478983210) (lf 15906726093) (lf 15906726093))) (node (node (lf 80999653353768227677749252) (lf 123154631229492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 8265042159511796252716) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322191048) (lf 5682263782215928414216) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007261)) (node (node (lf 10134659219) (lf 13690830872) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 1116992771199598646) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867210) (lf 7453250294686092181516) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 1117021358502264856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 9150539933640156676168) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1044946174291296278) (lf 15504007363) (lf 15504007363)) (lf 3375437))) (node (node (node (lf 1597603) (lf 123154631229464) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 14630469696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027432139) (lf 134701180977188) (lf 14027432139) (lf 14027432139)) (node (lf 1076488969238724782) (lf 909823887658270768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253969) (lf 1116994971498381370) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 9150593961442522431532) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 7453250292487068925960) (lf 1794259) (lf 1794259)) (lf 17249018081)) (node (node (lf 46732801122309) (lf 109955995041816) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644513974) (lf 8634085132875273601078) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 828744804740546580) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 990878240020267148) (lf 1116978477548339228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369674957) (lf 8265096220299510841420) (lf 15369674957) (lf 15369674957)) (node (lf 9003074085041039229092) (lf 7453340374375221149722) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277145))) (node (node (node (lf 11074183301) (lf 12214255627) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 136353669906516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 134702523875376) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 999913478834339920) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 125351036977204) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907031) (lf 1044949471886704648) (lf 14966907031) (lf 14966907031)) (lf 3260681)) (node (node (lf 10256632915856673923078) (lf 1008908577555300376) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844221082) (lf 8265096210403906191418) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070879) (lf 792714904183635988) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 10671579287) (lf 8043735265026314502172) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 8412724223781565628506) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071984270166999206) (lf 101166076330020) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375461))) (node (node (node (lf 79174032212100) (lf 918828887084204043) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 981879282806980652) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 909831586185822270) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 999910174259609674) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 1053967664244621323) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 1008922871206674484) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210304249880) (lf 8781316788803793485836) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227925)) (node (node (lf 50029725442067) (lf 1117004865827602456) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309487) (lf 1117009263874179136) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564942032) (lf 7453178242589612261398) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277119)) (node (node (lf 10625756967207314849808) (lf 123156845821996) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 114912455614601) (lf 1103490769484300296) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545429098538) (lf 999900283486847014) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 12482773050) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 1103478675795738646) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 909820589123387434) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 136348770959412) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 8633995055385167888428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 666607517547266056) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1810621)) (node (node (lf 10403111059) (lf 15435874328) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 8633977046484216512566) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 1044931879968833548) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)) (node (node (lf 1946378253) (lf 109961632350236) (lf 1946378253) (lf 1946378253)) (node (lf 15235375299) (lf 8634058121173113978952) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 828753601236353050) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 15704342592) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 101166210785318) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317522141232) (lf 936845485422542896) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 385035) (lf 123151745286155) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 981884780365135924) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 909828288926007304) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 117108525670533) (lf 123151745187864) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513886238) (lf 7453178241490100633620) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3260715)) (node (node (lf 990895282651824268) (lf 8486340029205837201436) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276964864194) (lf 8634085144969901506636) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 13208400242012121219110) (lf 8191264180520473935898) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440987))) (node (node (node (lf 188423) (lf 13690830859) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 128657491050586) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 1103492971191943216) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 127558248497246) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 1053958868151468043) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 918844280247222324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14899789974) (lf 6051198665889813790732) (lf 14899789974) (lf 14899789974)) (lf 3195149)) (node (node (lf 12282159251) (lf 119852807749656) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 9150639005135377612858) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 7453340371076686266388) (lf 1826975) (lf 1826975)) (lf 3359031)) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 9150639022727563657306) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 7674755351953225105444) (lf 136904835916005) (lf 136904835916005)) (lf 3506533))) (node (node (node (lf 109960827576454) (lf 1008900880973791243) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055082509) (lf 7822239236948668891180) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1103512763877933126) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583256)) (node (node (lf 9731940489) (lf 954848888546885656) (lf 9731940489) (lf 9731940489)) (node (lf 837769598262853778) (lf 1117009263874179124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033349713947) (lf 6272586616372495335436) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 1026943867054456896) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 7453232285785140805654) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 134699301928968) (lf 15638012041) (lf 15638012041)) (node (lf 131407546245323) (lf 7453376409769309945894) (lf 131407546245323) (lf 131407546245323)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 94567060045848) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 123157785346106) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058123378647646346) (lf 909811794976522266) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927727) (lf 127554758049834) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479093893) (lf 981884780365135883) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 8634031084182186917932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 675614716802023432) (lf 5704933443) (lf 5704933443)) (lf 17248805055)) (node (node (lf 14161240211) (lf 900814488306286616) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 127555697999884) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609411) (lf 8634085142770878251080) (lf 15369609411) (lf 15369609411)) (node (lf 195720855199780) (lf 7453250302382673575962) (lf 195720855199780) (lf 195720855199780)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 85766202163211) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 125357748158536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 1103492970520854566) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 936857586492899398) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 136348770959424) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1053942375476805684) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304852) (lf 7453340364479616499720) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3318163)) (node (node (lf 116558232961156) (lf 136347495333912) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814563866) (lf 1053944574500143162) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 7674584206371291693076) (lf 15101321435) (lf 15101321435)) (lf 3457325)) (node (node (lf 516127) (lf 1026906483658850332) (lf 516127) (lf 516127)) (node (lf 1026937276964814980) (lf 8412697198885266473044) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407277777095) (lf 7453250307880231714852) (lf 131407277777095) (lf 131407277777095)) (lf 3244383))) (node (node (node (lf 1237127) (lf 15033171975) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 128657893703776) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 1103512762401538096) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 909831584239665214) (lf 958565) (lf 958565))) (node (node (lf 7600842271574581133446) (lf 1053962166686400523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879694480) (lf 1026930672914726964) (lf 11879694480) (lf 11879694480)) (node (lf 53332287332377) (lf 828743704692031500) (lf 53332287332377) (lf 53332287332377)) (lf 3326221)) (node (node (lf 48929945346069) (lf 918844280247222296) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 1008916274136809536) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 909808494495481876) (lf 6510338129) (lf 6510338129)) (lf 3391803)) (node (node (lf 4362313753) (lf 9150593952646429409308) (lf 4362313753) (lf 4362313753)) (node (lf 48933703852103) (lf 9150639028225121796196) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 7453250308979743342630) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441003))) (node (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 9150422824656682041388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448841) (lf 1103512764146368586) (lf 5436448841) (lf 5436448841)) (lf 140754200461496)) (node (node (lf 14026940553) (lf 1035913683047514136) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 1026943867054456884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558295504352788506) (lf 7674539165976971395084) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162395)) (node (node (lf 120407194837147) (lf 1026940568519524376) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 7674638250666331865110) (lf 6913024067) (lf 6913024067)) (lf 3162439)) (node (node (lf 15235063971) (lf 14227767348) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 1103463281961631756) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411765419) (lf 1044946175365038118) (lf 131407411765419) (lf 131407411765419)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p32228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2014364806b000e3c0a7f5c0c10dc21b9440287f50d921e0c03480090791108604484209fd3018415d80de9fcf01b47f2cf6f03dd3f7e0e2807d1fbd3f8e06e82dc9fc30c1c3964fdf82163f761838f3e9fb7094c00881749fb300d40494fd781960b7a7eacf6d0e693f46224805507063f427e9c0551fa30f841e54fcd9f9a03027e7c05507c20f3a7e6c6e51eda01aa7e5c28d1e713e0e02a803903ea3e0c12946eb8dd603027e4c7350fea1bdc7e3c05502c2052a7e2c0c701b20b727e1c5eb08153f061b081e88d73015435c4fbf8dc20302781cf03045d3d3e02a803900cd1d167b687449e873bfc0364f2b9e561b22787c16101d60a9c396c0551e861f0c396822d0022001c7874f4380aa1b4437d8f4e84633d0c1184fbd80aa05840a7476f8fca1dba78cc0c11e3207ba7ddc0c701b20b7a7dcc26f05b13ede14682e09f6b042c0e1807f066e0c1c0ba8f9b1e8a1c0a7d9c7c30e713c8e0438f229f5b071403e8fac9f6307ec14e4faf821e3dd23c4c7730f113eb61b381751f571dc43e187069e773cec0604fa980960a1c7d3c1fb04393e9637180c09f4703e416c4fa19ede07a27cfc05501c6023c0348f9d9eda1b627cdc10b0291093619b824c9df7018477d4f9980fe09327cbc2bd05311d7e406875e9f2b3d1438b4f938fca1cda7c8c79f0ee61b7a7c7c08f1f1b1ce43e186dc9f17038416f4f8981f20a3416c4f8785760b7a7c2c08301f20a347b14f838e72005c3e186bc9f0319d4405c6830ff220344054f7f818e034c7a446778cba127427286769df70aec77d4f139e261cd23dac80d0f691fee3fe87fa8dd31ba406047a1901a1e827bec66305ce0bf27bdc1f71ebf3d7c7804f7985ce0bea7bbc46301bd1b0607b86c09dfb031c0668efc9ecf198c7b34f7580be075418b815a9ecf0b9c7b34f1d81823c743994f73900a1cc2037c0f700dd3dc63fa87289edf1c5c7b6c7f50d993c2602c8f089ed7015c0a54f6982c207a279fc0571e7d3d9e17d8ee506791d7640b875c9dd3198c17d8ee90ce93c2601b80668daf201c36b4e8f8c9a1a0c74787f08f9f193478487ce9ecb03ec7b1c04b01493d8603f805903ee3d4c7afc24f0e4e3d7640387329e873d0c3944f5b80b23d4a7acc1bb032e03040488f3b8dc2201436a46c18106010405246bf8f12030436086ea8d671c9439686b30d7e1b243c38f3a9eaf1b9406046b981821b8437286b30d721b243c18f3b9e7601aa7aac7f50f053d4e0fb822e9ea30e0c1e84f4f80ce00140a44f4d808a3ab27a5c08f05ae1b5c40387429e93010c0374f478112117406f4f419e8203027a2c7f50ded3d0e3fa86e49e831b9c76181489e7f03043728f3d8d721bdc0a847498d7e1d2279dc00907953ce6025821c9e6f20143794f1780ae3c5a79ac057007203ac0b08f3380ce3bfe0608eff0d913cc63f287049e173c2c3924f2f83860522796c2c706493cae35986f302953ca640287249e4f201c3804f25810e0b0c791c1fb04d91dfe402877e9e43030437286b90f060f2278fc0c10e023c7640386e29e371c4c0f54f199dfe1c4a0c6c08503193c5e0858f1581821b94789c6b90dee052a788c10f02b51be637c87e50e553c3e0a480671e1b1bcc785c8050d911bb640386ec9e13205c3f84227810e089a75ac0891d693c1e35f872c9e0b01040374f038e5a030435f86e8844f0b0c134421f843e00741134191810a0642780c1f70459064608b81909dff20143704efd8092029277dc1f904753be602e80749def018416381f904791fb631a86c58d8a1fb277ac01f005e0872779c04700e1202640486829de302140c84ee59dca1d7233fc6690cfd3bbe10182050cb51b1e33285db0cf919de25e87a70cee1b1c4004eed8cd619ca775c52f0906158a774c7f90e9b20343a64ee79d6e00c23bac7750eaf205c3ab4ee5902e1d2a75cc2fd0e9f1a0c75c874e9dc71ddc361c6c310161a0a3f9c7f30c991e8e3fe87a28f671ecc40b870a9dc3047432d4edf902e1eca3fbc7b3102e1fda76ec7fd0e9d3b6e015802d0b2d3b6610482c504cd3b5e161826489330b04133448f891e032c24c4ed5803600b41dc4ed3869e0d4c04381fb0586099a768c4cf09920482767c05d01fa01ba2b3c38f0acd3b360448465071e1082765c10f02713b261ab83528ed320143b44cc387be330a763c009000a000422583df0792052c762c7851d871f9437c4ec187b63afe2dd865a81af034406b80309d7b197c2cf8ebb8d061f4c75cc7fd101d3ade0fe81ff0cb53ad623384209d6711bc06f4eb18caa134a757c05d00dd1ef640287bc9d5b01741fc80729d57199433f4ea988c2125a753c05d07ee01ca752c4850efe20143cb45678112119420c45658ace159434c4e9f81120e2474f4ea388be018c1f3838707b53a7622f8e9c9d43017422f83ef07b501c602e80ff07ea01c274fc42f08ba106274ec3ef092d3a6e341837f101620343bb4e998a560d6c34c4e978a561a6274ac4011d2713e4748c6830f663a3e40b88088bf317e4746c2c504d13a2e10082649d1310042f84e878cba19d42ce87f90fa320343e84e8584f63a0e341873f0fde2042740c40109fd39fe08f818a895b19743368676895712ac25680309cfb0b4c31c4e7b85d60d8419d4e7984020b041214e7785a609ea339c65d0ce539d623f84831771) (ReplayFast.packedGroup 6 0x1b8c38a870701d603043738d4b021e03ac03e805f02b6075c79e8e31032605e439fc53103d605ac71746e780fa04240ca81748dc306bc0a586e11b3e377c657807d038a01641be873f0dce351a7f3c56107ca3f9a81cc59300611b9e087805f02b61b9c805c16b1c2d1b9e0eb8e1901b6031c1be80ed0dce07bc2ae8e168dcf03b415487170e321fd43f286cd0dce01b480783dd1c2a3dee21e84928e7f03b40b381951f423c22398c7510e031fbc39f46e1835e052c02f870100b207dc7bd8ca50e6234dc087815b03ae36dc063810f00920df40df80ed00fe0aa40418f3d032640e44038733049e09bc054903d01821b844028713201540f6226843d1b6540e638a900b83d23d960b58db48e630df40df80ed03ee016403f82a90106059c78486c90d9a20143fa86e10e621c5c060824f03de07a4137827108f6064c6c98f651b653ce615481f7021206547ca470180fe0aa402f8cad1b3203b40e2833706fa40dc6a1810f02b6031c81c88070e021ccc1298f390022402a81cc76b06d140de0b381951ebe07a281ac0ed1e1106be0a5805f035e36946f18e0900fa071419b82b303ee094c39c87c30e0e01bc68a8f8f032e3e5408490371a953e3e03e8105021e05d40cc8d4a835f052c1548f8f206a367c03e80f106fa01bc6878197207640e20d6c1af0d2e06b281dc033008a36fc13b8f4aa073017c03a50379efe056a03ac07507ee386a81ac2a900fe07dc0378f7b19fa09cc814d029049d40ce07f83f11b66112c6d8503181ce09cc0cb8fdaa05f04140878f95205b065c0ca8ce49ef70aa47bd50298e66201c3a18f9a9fb701fc19b82530e721f0c36e8f95000a023a7cdc2a901e20df416b4f9580fe071419b902902e93e3e1548ddf1b3201fc0e2833701e201bc6858273032e094439c87c30dba1c1c7cd4f5f80fe1c6438a87e5100e1cdc3808fda80df010402f806e9e573e3c128414b82963cac6fa8e291b5e384c6c48059054e01f40e181f701e21bdc6908273032e093c3998739100e1f0c37186dd0182023c019807180ba01d403883eb1cba112c72d4f2b9e5636946f18e091afa01f40e283370216016415981f7060e40c2795c6f71e563d7c6cf8d7b1a1e039c1be81971f2a3fe60b18e169f2b07147898f9503d13d7e7af83291b013e6e047800502e93d7e18381f700fe01641548f9b19fa09cc7af4f9b860e07240fb807f00b20aa419b90329e570aa46ef8d991aee342c03f81c5066e042c13982510e721f0c383819702e93c4e0e28059060e3e6a382c0571e251bde02080f71d5d052e37b87051bea38a46d78e13197e36240a581651cbd052e08581c301da07dc03e82a700b2052c7958d570092070c07681f700fa0a9c02c81930de63d3c0368fc91ba60f7407d80991cba0f8472d8e63070e16ac1dd46f38216070c36488050de63f1a7e4c0ed00da0f747b1824f0e66201c3718715018207ac223855908ee125c72e4f6381da01b4041826f015210f472e83e51cbd3cae08581c301da01647958f088297052c7b0824f0b621cd439987f5100e1b34371806d01820f1c816414b82c203b402c808304de09c46e9804b014a03ec72e814b1cbe1bcc1f288051ff11ca6017802d044a0ebc0a047058dee1ca46f18ddf195a36646bb807f066e0714085870502ea06546a18fc9009201fc154825304a207c40fa826f043a36f279cc07f0106094c12881f504de3d8c6de4705866e01fc15487050fca1cdc129825103e207d41378f391b79409608581c500aa0cdc15481510df61dc41b6472985661ca41838d6f1afa35ec7bdc07d038a0cdc0fb82530e66201c3b5837d06d13cf602481388e531ca46528da51ade072478746f7a05e3cf47bd8de31bbe32b46cc8d771a160aa403f8337038a042c13982510e6a1fd437b8055029605946fd4f7b860e40946b74f3da05e3dec817807d038a1ca46f18ddf195a35dc68582a9066e015408582731e7a0942394c1c500fa016415987291c1235f419b81f72067042c818c2531e7b3cf439a47298566016403e9031066e07dc12987350fea1ca47805031856607146bd8caf01da1cb40b28e16a05f37d47148daf1c2632fc6c48d2100b20a9c03e81f701da070c085803504e6093c7b087350e6616c43fa88070d6e1b34371801700d603041e2902d88f240ae72d8ea31cb93dee6cc8da519fa367c02c82b300f609cc7bd50299f26094a813c35706a13e4e7c98704a04b01f402c82b3060e35f464d8d7b19e603b419b81f7006a09cc12987350e661ce43fa88070f861b343a186dd00ce0b5c0ef808e8ee31f0c3b8478d8ee61e32767c0451d9d408e40286fea04301ec0738277007a023a80fc29f203b03e416f501b822200c280cc02f077d405e0fc8222a02b0f5426a501381821b9c3f287c10a693c7678e82529d1b021c746501180ba011403944f789ee3a3a807c0f5089a0302806c6e70181402e0c981749f6b01647da50098202117c06f50078202401623080de9e773cec0495003857e0b7a378c7e50de140061be81e89fff0e0c790478380fe3cfa372c0c10dca1fd43c18fce9ffb1dfc36446bf80aa020435f8fd09ff73c9c3c04ff98d9201b27fbcf9503dd3f0e1c18fc2846308c40604ff5855a3c027f9c1011fdd3fc63c0878b900e1e2a7f7c0870572037a20ec08908393fb602a80c10dc2)) (q (ReplayFast.packedGroup 6 0x3d3612987370ede0db279cc0431d5d397e0cc8f0e80eb397c3948f391c26343c1be8d9f032e071403a8caf006a402c73f40759a1e0df46cf819701ce01f4153805d207601d2782c0e7007a09dc7824f4b8f2a203a7a4c49d09753cee3958ec302a13ce639481f7054e397c03783031e7233f4139824f0e6a3dc47184f3983ee0a9c79c8253049e0cdc1398d209cbf1ca403783031cbe38a67148da51c120abc19b81f704a63ce639a8f7104593cbe0b087429cbf1bdc394806f1e5e367c7098caf038a0df472f8d4720160c0c4028d7b1c260df41538f3b045a001c0f98f391cfd3cf61378f9a9e770c0c4028d7b1c260df4076872b1e0e1c6436881e91e9e3ce60c98f391b7d3cbe39482a70dee0164037830300fe07dc79d8cbf18de36bc076880503761b847188d891aae1c9c3958f071eba1c6436886e9049e09c46e980491e72064c39280ed1e5e01b40f580fb08ee397279dc2a7060638c4395876f06fa06fc1b54f39821e012c09c4f359e8a0542787c1091d391ca603783031b3237d46ef8de3066e0abc3948d0b04e6094439b876f06fa39e23b5c10b02a11ca66cc8df5038a377c15783371bc601bc18180830dee32b407690251aee017c1be83671e1e1dac6a18f5d0092043c129825103e200440fa826f00623eb46de81930e5202aa797c0551ec53c3e0dd90369e1301547f34729803e1ca2782c07b1e953c0e03d8f3a9e030164781423180b208c277ec0e51eb13b060318ec09db301fc7c146bf88a21afa359c05b0d653b5e0de8f349d3b0abc7ca424d80fe0932745c0811f85330e22d853c902f0acc7ef481588a63d42409c07b1f3d204607e8f04901b018c8044807837a3f1a402c1bd1e1d1ff62258fd28feb01ec7ec47f3855a3d823f7c04f04391f9e1f28cc280d70154035406780aa019a034c05500d101b602a806c82eb01f40ba422d80b208b2049c07b0125093e03f824e82ef01f40bb417b80fa05ea1e6c05b07990f2e02d83ca811f01ec04744078102101a1e4c05b07910f4602d83d0879f016c1e7417980fa05e2119c059046508be02c822e82a3015c0a8414d80ae05320a7c057029d052602b8148880b0204202440981021022048c07b0121025603d80948fcb120421342ff8cc60bfa17ec66305f90c0633183008983198426044bf8cc212fa25ec66109790bee33182fa84a701fc129440b8102102a33ac65d0ce919e632e86788977198425d425180fe09422cfc65f0b3d166e32f859a8b3b197c2ce47e180be3d223e9c7fd0fe51d6e3fe875a8f9b1ff43e94791901a1e4239ec80d0e791ade3fa86b68f5b1fd43d647218fea1c82377c7f50ddd1df64028fbe8d632014358477b8efa1dea3b3c77d0ecd1d563be87548e831df43a047cb8f9a1f2a3ddc7cd0f751e9e3e687a68f2b1f343ca47118f9a1c423eec7ef0fc11f6e3f787da8f271fbc3c947d58fde1f52326c8170c991f1640b87dc8ee71dcc3e247b18ee61ec23cfc7730f3d1f0e3e187e68e471f0c39147c18fca1f023d7c7e50f5d1c663f287188d6b201c35a471f900e1c7a341c8150d05203e40986828fe3204434146bd901e1a0a326c7f10c99005e35e80168d771aec00b46b78d6e005a35ac6b5002d1ac635880169cff03ac02a8f389cf30cdc0e282af06cd397e02a81bb01da059c01b81951e7138c602c8ff48e87042c02b8f2e8dcf06ec373473f8cc63de239cc0871db1126604384988e67021c76b46ff81fe3a7220cc089083102ae04180aa8153020c05445af8cce16ba11dc0610475106e044841a883f022420f424380c2090a11fc061047d08f6030823c84830184120426d810e09b2132c08704c9099e043826684d3021c13446e3810e3a2a135c08704d519f6332867c898f19a426345f9810e17e21edc06307b5056e02f815a80ef017403b40a78106029a052c083014901ce02e80728d03199434046cd810a39fa0c5c085031506260428188831f02140c741af81fe3d320a5c0611cf10306356869880e30b2c7bb406f829606bc6fa8e291b5e384c02c82a700fa07dc0dd80f100de34841398197049e1ccc39c88070f861b8c36e80c1011e00cc01a8071197d01be7148daf0376384c03e8c6f00de32fc3708d57021e012407881f7054e016402f815b018e075c73086ff04de3bf40c986cd0e4b05ac72f46cd81e23f2436687f50e2e07ac2ae8e5e8dff07dc1538059049e3d8439985b1100e1b8c060900f08ae40aa370c0f1037607dc03e82a700b204240b38195006e3c2436488050d621bfc39280170dce05dc7a98f010afe128c19c866f1d1d06be0a5805f035e1b843a18da51966378c7048d1500fa071402a82b3066e07dc07182530e661ce440387c30dc61c5438380c11f1e065c0bc815b03ae1cfc7184f2b82d607aa3a1c2a90e86366467e8d9f00f609cc0fb90288e87071479580590e8632bc68780ed006a0df40cb900b1e733e84033474380b201f4154833703ee3ce481782530e6a1ccc3fa88070d9a1d0c7ed80ed206240f47ca800500ce3cf481f503d81da064c81e8197207f05ac693503d80b2019c0198138a06333941398f9a9fb70aa48188c8a9e7b09cc7ed4f2b80fa0aa46ef8cad1a160cdc0768197006a09cc7954f1180be3c42370c1af02961b846d28cb31bc6382403e81c5066e015415981f704a61ccc39c88070f86) (ReplayFast.packedGroup 6 0x1bc00b8ddf1896367c6578059054e03b423a8d4700923ebc6bd81c302162014181857f1c2a03ec220875b1b7e386c7ac8293043e02942d481a90d311d6e0b087298e523d3a2bfcfaf1af6367c0e1807d0afe113c2268e1d0d4238622bfc1610efa1b2403683e51c2d11d60768d9f00fa0a9c02c835f021200dc0dd819502ce40d436486cb0d9e408c3be86ed0e321b9c0bb8131026607ac173833b093a14c43b287bb09f10a4e14a82930d31110607d81ab087e029a00bc47501f6359437b806f06be005c652875b1a6e01247d78d6f02c206f42bf401788ea3594037801708823ebc6c68049037603ec2bfc57f01e203ec0fb8059054a01fc12787351eba3db47d2806d088e0f747bd457f84de3f62220cd5f01f615fc0258c2b04de02a4220903e88eb34c40708d6503ee016437b806f06be11d460f8ca51b66416469b80491f5e35bc0b081bd0e9611e46c98db904de1fbc10f802b03fa07fc2d4902b0c1206a47698a091ece289282cc1f7054a0d7c0b390350d923ca47b9822d04a60bac19e875d101111d66988d6500de11d400b4dd787ca01b482c86c888eb11d47d78d8d08ea3ebc024902904de375c48c903d843e183481e5055870e0ee2804c02f077511d68048d5f08e93d0e3be86eb0d921e2482f4475837603840fb8059054a01fc2bf847904de41544798099121e11d40f5847308fa3d0a23ac0e100b20a9403f871308ea1df282ac04b032606540558d631232183c30485950b460882814c1bb01e207dc02c82a5049e11e439a90291b15402663c86e11ab934c66b281f700b21bdc037835f01e234c46528db30eb634dc0248faf1ade05840de874b08f2364c1378dd98152415448c475b83ee0a940b38037206a1d2c36486cb1b263ca47b986ed009608b47ad824f04a619bc1378f6705d6029419e81930ec204c43ad8107061534c66b2806f002e376400d804900963dd42bf816702c234c26ecd0091f5e37646c6c16b02c236326ecc1bb1bae246482d80f103ee016423c8d8b06520c0c4024dd78e9603c46eb8d730de601b41f28dd888f30a9403f824f0e6a3d747b68fa508f201b2804cd5f2011417e035905d80120f22804c1bb01e207dc152807f010615fc40e89192012093c82dc26f01524156307903ca013016439a8f5d1eda3e9481a82f88aff1d2c2bf81951a79357e0b3816b1abd3c6e7b381309acb3e7c6cc4d618efa3c6a00bcf9f00de005c06480c701ee03ec66280f1037607dc02c82a500fe40c43748f071f6640223e7c19302811c160fb82a50e09005e0378f9f002e3ebc6b08c9b0f9e058c66347cf80de3e7c00b8d610f9e0ca26b0c0491d5d256e2678c9a85f3111c6ae844d089e35846b281d905f1005e0dd81f7054a005c07b8c93032a04247c9833512b6031c064837b0f9f0c0c18b87cf1935005e00b86f71926256e0b48cc6802f07dc1528017049e09c44ad4ca982661bc637886ba92b709bc37b8ca900960294054852b03621a5481e8918802f03c40dd8059054a01fc39b8f5d1e621c647d286f717e2324c0ca810903d605dc00b8531195233244ad86a10c0e2462694c44d089e4154694505983ee3ca47b99009845a40241295057a08a1f3a82ac6a11a5930ae0fb82a50fe6093c2d887351eda30aa829c72900d93e4e0ba8f9304a5414675b8224a09f01ac826cf0b1c61412e2368d59870e0f6a615c0ed206a01b46af83e507c635747518d588e9703b415282711f910cb635686990cca0cb22bfc1f700b20a9403f904b04e234f46158109206a00dc36486cb1e523dcc35886ed045a3d6c129857f026204cc33783390e7e127c326874aa09703b40fb82a51f92093c69e87351eda40d2824c37b05961a8a823c22d208b0c0c19450438fa2166a725c69d1c95410630882988537070c0858f6a852f0a6c34a8296a07f0b4c51b903d843a07fc304401783ee0a9413887f3002e093a81dc38707d20ef281bc797090940c6226844f19921a8466546ef8c1e1a6200bc1f7054a1cd47b8822d0cde1c843778fb300b201fc00b47cf9c621be43a142f98596037a00bc03f002e085410b81330afe0be42cd849f0f9d40be08481c31ed540a60859028a05705041d780aaa0533d144035025822a196a807c10b03761b6436a8f45204605240ba900986063f7e19a837a9f8f3b7c29884f89f3f03c40378f9f195a3f7c6858273032e00d404786d91bd23db47e380671a8605847d78d769fbf37a407882a51f8e350c0248faf1aee37ec7ef826f04e236f46ff8ff58b56087a7efc1611f9236f47ef86c900da0f741f283e31bfe37e46fb85ab087a3f9e1c383ba9fbf042c79b88069fb703ec7ecc43d01513f561f28dfa9fa70e1c1de4fc983ea00e41278fd500cd3f1e02a80f1037630f4152807f032a059c084803700ce1b2436586cf20461df4376871902ee04cc0f5849d1f8714c47494f9f8dee342c0cb8de91a1609cc0378f9f1f5e35dc7df81631bf53efe4798919120a0d6c7d6c61105393e8601e81f51f1b023c7c6824e9f3f01bc6a181ad11e605746bb831706511c16382824e9f2b3d147b54f8f9faa01aa7c1c38d1ef30e2c32d495b80960a54054860f12560b4c4ad4f63838e1df27b0c0671e1a1d0a7acc67b06553d4e3558eaa9ea31ab42a186a29c53019c394c6c900eb3cdc7b5406f80de0c0c39480751c51))) (q (q (ReplayFast.packedGroup 6 0x34b481683370086094c7ae8fa508b2348c1f78072878b06ec15f819300fe1b04244826f051e0a4437f824f06a2181c7ae8fa5078a0cdc73284591cb50f1659f81e316a9091e15f82ad03ee01641e282471a490f160dd82bf03260ab40fb807f00b21b04137828f0522093c1a886070e6a3d747a28fa5187a0f142278e65066e11ec5aa4c3d9cba3c4c0ca8d8b0fc235724a6d02d066e1f841298cf30e6a3d14789474b83261b0405280490e7706546494489808201cc24480a6878b156415f86c1008209bc03980a7049e0f74211873b0f3e0fac242844f0896399a123c07f1a4234b419b81c5089e3c7209dc017187a36646ef874b195a04ec685803501c60f1415e8197037625341588e0105be032c0808df918ca01a440986c90d9e091c811871902ea05e40f5810d0abe3a4a632c3dd07c237fc6fb83870b7e0f6a4a6c0171b32377c3a58cad0276342c1e281bb032e038c01a805500fa358c6de8c65020237e44a680690d921b2c367877d0dae1c64048847303d52536071803500aa0f741f08dff1bee014c2d58387129a0eec36a84230121319600b87050789253603e877d089e113470086a11bf911de1588f56878b1d2c656813b1a16038c01a8ddf1b32005c6fa82af066e07141e28a251ebe1b54364808f012201a4137842307ba3f546fc810103d6156416c80dd09210f166cc813b032e342a0b7c4f302f504ee00b80f90e0a04ec6ef8d991bea31946cc8ddf1bea0abc09d874b195a03ac19b81bb1ebe07ac51286c9002e03e403e806902de3edc6de416f87ba156402a81f504a63d747d2844708ee125c6fc413b802e03e4382801701f2064c6cc81951a8601240528291051e09bc053874b195a03ac0dd8f851b7a37fc01c8ddf03ea020c02a807d1bea0d441578337049a1cd47ae8f6d1f4a01a422383dd1b020f14082810b02de35dc02f80df027625340eb85270a250f161ee84471bbe3b641c083c51bee0f6c2df89518c0e25426c0c447187e0afc700844f08b637e46fe8565092d35460ec837a9a9701547e1877c9a2b149c34c4cb3944a1b240338c65800a001c74e4a25866e0abc8118f730fe6004412947f3866e07140ba474b9b32005c3798d0b01ca065c07e8ddf0e960abc6b18ecf1b791d2e6fa8705857a0b7a379c06f002d1b8615e81d9200d11060ec84408c3b163430444798ac21212037c05d1021005e00b806f1c4101c60ea805f00e101be00b806f1c1911061658eb280eb161c304406f802e369c03a81f7054e01bc139824f1f66039c03f8059002e06ec0cb8a250dd230240198cb71de639142258e3d07d63be2037c0171b4e005c68c8075002e01bc37b8cb7088211d60b58e46888306ec23a86e101e20a9c6c081d50882032437944418e96373402480f103ee016423c8e4508823f6463381f700fe0a9c02c826f0526093c3f98f5d1f4a18747254479809203c423c826f014a064c72383e50ac201b47b781ea8dc303c415386e10192031c379c0fb1c8a375c72346e19c8e042c23a8049037603c4382826f01521bcc03683e5087a391223acc650dc2354200bc06f002e11d46f18da51c12345415681f7032e03946b18dc71a9632cc604826f043e16ac7194d7d81ca1b3c38c8e9b03d1352e68a8de3055a36940cb80e51ac6371c6a58faf1afa363c0b18e2e9b1f011475780ff1c5a032477c8f7f01ca065c0dd900f1b1e0fac7178ec71c55363e047826f043a087c01583a9027d352e68a8da5032e352c0d688f302d238ba6b1c2751f41331e11085a30cb5302601a80e31f1911d600b806f00ea016415380f11812367c67e807f03ee09cc12787351eba3db423a8d371f5e35bc0de8fa5198e329401a816100cd331e1538d9f19fa07dc23a8d3700863abc77c90331b7111d6078819b007611d2604ccc71812343c6b1816702c2351c7d78d7a9ac700d40cb8c49037603c41af8e7f00ce1b2436590230dda1a0c3b38d631a8e3ebc6bd810b100a39ec0ba4d6382121b9c0988d2b85ce0cea604c2a703ee302401a8a24981330243708ce51f5e33cc0b0874b1a0a34ac2d5821f04de40a43f983f30b62178a663ccc71ac63fe46bd8faf1acb351c0b48e169ac7331c6878197195e343c47981ad00863efc48c826f04ee40f46df4cc79aca3ab40198cc71c323d6401d8ef91ac63ebc1fb8d8e9ac70fdc6b14cc79d5a058c663816300663be41fb8e709d5b07dc1538a251d5a3d666798faf19ca349e0b48d269d5b0a9c0fb8a2502c6349a71ac0ff1d59387629384c69acb415c6b24e199916326c01d8faf192535966b28faf19e609cc0cb8fbe9acb40b40d688f2944b03c40cb847584e63e3203acd991f3e377a00bc06f0dee005c6f18da51c1232cc23a8075144a38b2698c02f044530ae3bb837e944b03ec23a80eb037601f415681f700b2020c1af8a2500ce1b2436590231e523dcc3be86ed1c623d6c129844705d619bc6158d7d0616017c0ea8faf0eb2037c6a587b5059604240ca81331c6a1ac40bb849f08b613e2615c10b1c51289607d82ad03ee0164019843d015209bc12787f30e6a3d742d88f6d1f4a3a8c03683c71c5511d60b381611a963ebc6be407581d606ec03a8d7d1f5e352c01b819508ea01a436787191c5e1d6e2b081ea8b533adc1114075821601d4364847500d915fe22f849088eb0f9471740178dee) (ReplayFast.packedGroup 6 0x66c6b142d99d9e0ab40fb805905b20be637b902d14490b6676780fd00ba01fc4088eaf205a0064019847b13420af421f82d9037609bc1278f5d1f663e9436e82f9011e05746794a259a32358c6e645698a8615a20bcc44d02f126866908d631ba511ee74e847b0212358c672413b821a04ec656816b1bf50e461c983910cb525463c483c88277005c360813a8fdf01fc15783371e3904ee00b810d1d9e36f40fa80fd1b32350c084815d032a37a46bb8e9d087e37d2086c10d02761fbc0758cae8fdf04ec086801701ca01bc687413b821a03ac09d4743857a253239acf8307711ca622f83da8277043400b813b048f3294070806f19fa03a46d9807707f236e209dc10d002e091c09d46e7827e14a40d943c581ca03cc6924247857a3e2a09dc10d002e04ec12386c101ca322a123c10d01c2005c03780f3198a32fc19b894d05c20afc1e2413b827607dc0868017048e0ce4037836186c2042474e80e51a410d860728ce4867332fc7878c92848f40b4037873a821b005c086833906c2091c70643c7893a13e2123c35f1b3e312416682471a8e3ebc6bd81c3078e343c01a8067032e35f21e3cd471f5e35ec08581c3057a3e243948dbe848f00dc03386c92046367c1e38d7b048e0cd437343c7806e019c3648f37205d0d86086813b0672005c6cf8e13038a0acc7f08d7b0e6a343c01a80670d921b2c79486d7032e023c13783611a8e0f1c181894f045a36fc0f887ee878f043c7e2815a86c3019c36586ed0d92408c15981c5059a0424485813102ea0d844a783c68e6b384c1598d9f038a3f846bd80f90e6a1d0c6a388f3121606a41a8890906c2253c7db8dbe929f07cc7a78f0b04591d0e15981c51fc235ec39a8109006e019c36490231e5205d44858361045a07c40f98fcb1b7d1cd60c981951a8e012476543c78e7e1cc413d4339821a005c65780fd1b3e1b046a3806f1a1e066416f86c101fa0afc0d689a10c0e1844170410d8276005c0fb82ad021a0ce415e83c70e8633f401a8735129b040416f4743878e03e415e8f891b260af41568fb91f910f1e0dd82ad03ee01641e387428e970fa41ed47438e860af403f86e91f661d2a3a1c70502020af44a681970e8630224a6cd291a491dd6226877c8913017c0ea80de878f0af480e4339867236bc0df810d0672005c09d8489078d1cd639a80690d923dcc3a5c24f0e8709bc16d47359b660f946da43c79b5e33f401a82ad03ee0f1c03382530d923ca47188361121512266d781bf1b5e0ab40fb84890e6a1b243678f291ee61c647188fc104a51cd607c8f4f00ce364c019828d1bb1122607c82ad03263e146c984891f911ac635685430d4d0ce6086813b002e0ce407c86b11a42065c0fb82ad181209bc6b18dd31fea398a36acf9d01211ac60dd82ad03ee0cdc1e38252891309bc170447b9a0a397c69e447383ae056a19cc1bb0276043415681f700fe016419c83c704a60cdc690803500ce1b2436586cf0efa1b5c38c8447032e02440f584230ab211cc24a8e5c878f0ab403f80590e6a3d747b68f711f4a019c0368f5b088e00d41ee83c70b6235646914339802e04ec086847b0daa0ab42448c6f028a0b343588d57009202a448583391ba61fbc48c81ff0dff183c3044339855a07dc7a786c91e523dcc7188f5b04a619bc19c830b0eea0dfa358c2ad03ee01fc02c8109006e065403386c90d9e408c358871902ee07ac2518d4a8dab0ab40fb807f00b20cdc659825303261cd47ae8f851eda3dc47d28f4f00da3d6c22383dd078e16c46ac8dd488f70ab40fb847b1b120cdc659825303261cd47b68f4f00ce35cc01a86d488f70ab423d872d060e411471c46d59f0a33ca244c26f051a3f246e9410d8276005c08684890daa3292379c6270d451b5607e87048d8303f479c4489855a07dc38280c701fa03e40808c8b198a065c0dd84890a63326c65b8faf048e324c19a81091f2512260dd82bd055a07dc03f805902163e4c19a837b06061d0c7619031201910fe7ba801b1d5d05e60bc8fa4848f075415e831706f505e616c8f5d04de093a086c13b055a07dc03f8059002e043407e80f90202329465f8c8b0376331419b81971ebe3e4c1298a2503d600147ae86d51f4a11cc048410d82760ab400b810d1b5e32940378cfd02f235bc123819b0fc234da0bcc30700de33f40df8179055a07dc13a824f0e6a3d140a742479ac605e67678d92821b04ec15681f700fe016400b82470376065c21f8bf1197e0cdc74e8f5f04a604340f587371eba3cc47d288091f8e05e221fc2ad1ac610fc7678dd2887f0ab46b181f71cbe3ed421f87e11d9e34f221fcecf1ae50a46181836c851f0afc16e424782760ab40fb807f00b2005c12381bb051e32fc64583371f6a020c7af8253193607ac39b8f5d00be3cc47d28179088e14c466481d7099e037c66082bf08b2332a147c13b03ee1bcc6908e9d1f6a042467987e119c9091e00b813b055a07dc03f80590326091c0dd848917e632fc645833701061d2c0ca8253051e0a4464987350e6e3d741a880491e8a1dbc7d280a71e26111c64d805f01be075c664844d198a10fc34c86ad06d2078c4a74489855a07dc37b894d1a4111ee0e281c31b11091e09d8017057e091c65f8c8b066e1d2c1e2c28f05220d444a8424783760afc15681f700fe016412383c51a42)) (q (ReplayFast.packedGroup 6 0x419e34a869320cb06cc0d880490151418e2c382570c094186046905f8fe21e4c2164f4b9e961f9282dc61b0afa17b282cc35b0c2e028c14e505787360eb40185045809a02aa30ec089010e187281fc20d1f87198c7e1503d9bba37a42f58df28fd71f343f550398b0a40d61ea85d0a067197440550318cde15f4747502f86be1a92816c35f1d6540ae23f8632a0530224042851f0a25403e3d384baa01714ac2224d359a6a065c66f4ff98cba13745124ff586be1ac27f8c6190d493f663368e869fab1f543a84fcb85ca0bf27e4c75510063f1e33686749dd30b947744fc58a42350a7e1c74f0e7d3f060918fbf85ca3ede17e86630e9d3ed626f849d09793e8604480850a363e823d4c4bd05fa1d543d446e78106009400c80850dce06b27d0c4a90a293e7e00c802704393e4e3a782fa9f1b0334012815a9f1700d40334f8985be0a5a2dcc5b90cb53e1623887638fe21b14319434184960d042f787dd0ec51fb63f687f09eff1fc43ea859a9ef70a7406780c305bd3dbe2c2865a9ecf006401382229937326c2f74f658fe21b1431b4f0b811202147854f5f86be1a9a256c80109593d662a1856c9e9b125c2224eb985ce3ae267fc19b032a33fa78ec0cf01860b72690cd210d7935766ae84ba9e2b19745124f138cda3c3e32e8f809e1712bc2a685169db30b04100823c9d970aec7534ec5809a02a2759c24b10121d7419d4ead840e082432d4ea783f208f274ecd6506b6029a73fc45107060f447f8840a9cf7040424a474b870e1d2a73cc455070616d41e84e718b6a0f3a737c41b084214746624e6d8102114c3be4e6783e60852732c165029d398e2ad853a9cc303e414280a89cbf07441a481889cb70ae416e4e4b88be124a723c2b9050207ec1324e3d893a13ea704c05f1c1138e62bc859c9c6737dc06f808506a538be40584ac9c5b0b4c74d4e2b8d8a1ffa70cc38308a20f8c1b0c3610791385e674816519a5384e305860f083138361948eaa9c13018c26b4e0188da1a8a2b8c44b07c215c41e74dff806a10940484dfd809e04fa6fdc49d1d2937e67ce808e9bef021c16180de9beb3b342b3860f0c09378e08e83471bb315347784dd7820e042c66a4dd5823a3bc26e9c0571e29373602985ab0445371e0e18f950e0605d26dfc053006136f62c7865a9b730a940fa8271049d35de2328d769b4f07441a482c306f5363e1a4873285c303e405442db85c2032416d4d8d8a56028c0db41438aee167209ec143003604f26c5c65f101d36262ee867c9b0319843f84d7d81f612526bbc38f07b51e3e33187f087831e3c21543b7876e007c1e04d738fe21b1431c4d6581f602a26b1c04d086a0e241dc4d5f85ca1d5417d4d5d8f4e203a6acc51b0952131a6abc7a10fa2166c32384ba9a9720243e285f09a8f1fc43ee85f29a87129c26347618ec23b747be4d3d84ba3b2269bc5870c0534b628e84130a1d34a628f8d288f1f1f143c74d29830a1442692c58b0061348e3d388010ce534863d184bc9a331fe43394d0b8c82166a682c58b0b1200c2679c65d0d85332e254850e99930614662c4af0a21330630c86a2997f0d5c34c4cb785a609f2659c2cb0c5d32be096819c995b0b2c3534c9b8fba1fc2649c75d0e15322e12e860498df198c40482e70eba0d02632c54d0d4d30f612e834c967f3d2c59f4bf185ce0d025aac1fb04cd2cfe040807b0851289640586728853120421449a1893a13fa4adc0590f0e3d547838f57001a08ba408c51d0a291dc602680a68e870cdc1b6473b809e088a382c6d70f011b061e585719ffa01aa2b5c057102a3b140a8454b8336023a23dc66704450f162c6860286cf0aa41be86e90ee20d9a1b4c525036d0d867fe80688673152c17cc4af0a1d0a460e781170311091e28486cc83cb15c4344856a82f303f409dc0471d4d04360e7815a80eb12bc28c853f0a1d01be3068074802f005c086806f0276402c657413b8d823592037c17901d605e400b824702f204ec086801700de0a440f28cb702f2038479c41e5815e0ab40fb86c103ca0be464d8faf06d232fa17cc6c106721d0c65f4291855a07dc17c805d01c22044816870506c101be0bc8017078a01bc0798cc482f304341488f65052204ec086801702f21d0c00b810d02760a440bc847b1abd1c9608082dc88f70fbc23d46dd807201aa23ac595207105e60bc8d5f1b1a3ebc23a41799abe0ab40fb805900fe06ec23d80d9018e36340eb817903ee01643f7816b1cda113473745318b8a196a23dc1bb1b1a043c0ad83030e4a0ab40fb83371e990fbe06c894c86d30cdc12987370ede0da216cc5970cb505e672e81791cc10a4609d82ad03ee043400b82d9194a0be465283ef02020a443828cbe85230fbc15681bb03ee0cdc19c825319361cdc3b78290887f14a434c4291855a043c4a680d90522056a1f7ccb7198a0fbc65f82bd055a06ec0fb807f1f5e326c0858705018e03e464581971f260cd41bd830320623cfa1f7c1bb03ee01643f7844d08963324660895b067307dc156833704a61cdc3b7810b060e3a740ef8e7885f306ec649873b02ba14c419c42d982760ab400b82d905f21b0436e42f981fa3ce476782ad03ee0be476780fd00ba20447578077205a00641f7847b134210fc37084d685b3005c086813b0d820ab416c86dd9d9e34dc6c9806f19fa) (q (ReplayFast.packedGroup 6 0x46a45cd84ed130946a627384eb12cd1fde3fb84fea037022426383892035469e0168420a34b197432f8b06a3471aac35351a181b6056a8cfc2b904d9467607f8072a33713748ab5199805a007c09f448b8916037a8cbc12b05f9465633286af0d3119de0958676a31f0e5c210514586e21aa2772cee51a553ae63318eb88c7b11a4162918e8be7451431e863f0be6464e3dc84fea28b20246a38edf2289464674889a0a05f1864817518f84da00bc210518d89ba13845cf518b839e462608b818aa2b719cc3fc874d0f42456a8c3c64b0979431e8638678a30b1b0c35e87f91dba39ae7358674a307191c6a351818aee3dfa8bfc4830c6545f62be8d46a2f7056c26c5179a19a1fe28bbc03105ea45d6259865a824312cc090517380a6088a3e3cedf0f8d1ede76e87b6a2e3007c111516f87aa447a818c2e5206145b676e82fca2d719743308af6a2d33b747e5516789b613745d3516589b613745d5516383c225628b0c65f22b1457e10082c104d945760888140a2b712f432582fca2b315e46a35157901619e28aac4db09ba2b821b4c52506d11fbe0e287ee9e1303bc784510988d24422852c0ef21493cae0758f2a9cc71134731457181de15c28a9c1d91bc515ae0e5856a8e870abc3a146bf81de1afa881c6112205024e01e8092a10b071c84251518cd241ca733c0391ccd39c622c8e70a25b04047254dc78216371a2a5c03b0a950936157824c9d1711447454cc3839a330a40ac05b1029204e01a88129163146c4584203840644b28a7c1d321f543b601d90eca0c718448314e9d81f63a72664c51f1991043608b810c8feb038c3fa514d8b6a219269bc60d1a6d14260e98508a2971abc755424783a6091a39cc5fd0e71452635586a48dc70b0437151478712106a359c5b50d65451632384fea28706148a0c511227f19641a9513d80fa01fc5f8513b88de0b1406f51398902158a13fc84b04fe198c040807b1d071fc43c9842a918f1a1c35148b1830a4442437c5d70cf9215e0fc823a84ff198c03d807f04fe1854309886f10ae21ee741827c90af0b4c458427f84fe198c03d807f118e185c43d8e8304fa0b4c45d427f84fe212430b885684ff01fc03d821304fe1d043318682a26f0bb4190513588e215ca899c2bb048144c6015801b04453fae7f58003001e0d82897c02b06aa0d347778359095e062a896c311047d44ae0fc823ea2530e443945127801e0f22892c5870c1a16ba709ce130c0938ae31c8e2b0cf1448e07686b2a2431b240344f9b84e23e6a360c469058a17fc31746b38d821aca83fc1f720fd447e257854d09a144762a68cc4a237392472c85eb1c21446629084c69da704040f24e738b0a1732734c0fd05bd333e1a982811da51f9e7348ccf0fce3342734ce731cd137e601a8df88a13047c284507b80820fe483d511783e60acc11651158d2e1a4c12d829ea22707ec110511189521442887c65b1f0644362c88030a21716fc84851098bfe39ba24cc201093137e60718df900cd441e08f850d1de1267e08b8f749327183c2c984110c0526464c8899f0426264a882c10f0626056a881c25d0531440615d823ca1ff3d541e450438cd615dc8218674a12f16d484b50fd8a5606da390c6d90e42085a850c1f3214143ee285818a9a03066c0ca8d00a1f30a1416e45698d5a15a287bc1bd21eb041c7b550f383963daa878c42f1d3e35641dc50ef89223f141dc45418a82125a876c19b01ca0242875c5291a8543a61838804812709dc04950e78a6a1dcc37e50e583e608b2871c35903150c063aa8300a1c3196426c50df81da0a9c86ec77d1ba61b240028066a1b70f847264e3f87ca38fa739c3e307c239ca86cc1f71e013d6e7ea859e9c130ab47ad481d903a150c7044e6b8c8a0bf2734ce6907ca39aa86bc7851eaa3b0c7ab800b1ed543562c285aea1a7195426a4efd80fa3bf2868c5770b35433e1598fe0a19b1d3418050cb8a4e350a864cf37029110161c184049e2f070c78b50c78ff2323e3a682fa991332246438197191d32260cd819519111b0600a80070d814316364877f07911c163828090a187185434c485186523d4a40ec851103943061728e8ea17f3f5417d50bd8cbe35ca85dc06300be42e625384d4993332ec0b18c989e77057464c4d2f82c2059c69748619e7608ca428c86103ce21426c6c35b1b1942de0838dd2a16b1aac33e40d581aa031416f50b38a3e1a62858c06100be0dc41768326a15f1aac33f50ad9e0242ae00a83d0a15316142e850a79d5e007411d50a58d9e1e141f083c9001201a2851cf0d029d42861538f008d671acc117509f8caa1964105509d86ae0d3a84dc51f036d42660f99097856a08ba84ac04120f5424e06b83daa12311b41ed508f8b1a182a846c5c31d4d422e21a908987121062284c5091de1421e777823a9d2f0d6474b508589ea05ea3b5c1c30ed5420e02b81cb0dd1420625883970cb541fe1568232a0fb07240a8507b81ee01ca1b4c35b03660da40888ef0a0f311a42fd8397083541de3568f5893a71fc43ee85ec8f731f743dc49ab935641dc47e812b13a541de093812d12e926ae49c89ab02522bc283ac061047a009c06f5043a0861fe2839c4a70cb541c60218ef8a0df178c33e506d8af2166a3d4c6430c8a1ea22b7c5250add41ae257850f1aee1362834c7e90c71) (ReplayFast.packedGroup 6 0x1eec860858302e9092633186bd0ff63f1c20092090cc61fc4362889b113a2c2c1248e950ab639f2124c4eb0cc61af476e880f0f76191c3258d471f6e0bec12482110aba13f427c8109094632a2250c20f2476198c1ac921b242e05b412292671761127e2c285d920690ffe107923b16ca079c4b5420fa476198c1ac8193066a234c4688a9b178e2ebc200880f0d7a1e543dd8edd07fe2c7c172866d05fa0bec108820f02ea191c6a38275085505d674a87d31d02071c2c0810902e90ffe90d921702da0914936412fa4a604bc91d91550f8e127c2508aeb15c22bdc57e8b09093a10041ff44a1825e494c91d87c7093e45548b584a1095a1ade7178ab6895b45ac35b84ad1c5e2ac2256c49d07fe3d2420087a7095a2afa35bce2f15651286097923b13fd127e8aa8ab9160a2bbc35d8af8825f1f1c929812e88fb127420084db07ff11f425d84270f261e92097c335032648ec58d88c10cc6482c361880f0d061f243ca87a70eaa2c9c5cc8b2917ae23844718aa7176a136c23e8d5d0982158c213849f094204bc0e083ff0a7a1adc3df4b278cc6127459391dd22ca157474a46b78d6e083c8e24b278cc61b0c3f48a99170e39d473e8b66918713748ee46bb8cda1aea460d2250cc61a0c3aa880f0f762c9c270918d24ae2e045c88a8f1182230c20082e50cda12744d08fb705f63a547478109025e083c0e3858102e92c6e91d8eed0cc6203c3ca8b1b17822e3c5e68bb308fa2dfe200842696372c6c33186c30ff22dfc2738fc7162538ae20084270856156c13a918309f12dfe9098b1314ee11f458582d31c552c6e58d921516fd3bb63318bc9163e348e3368f808d77348c7a4417582ea3cc435d4b278cc6203c3d392131e922c9a3e3d25324c248ec8aa916b05da0d6490d921702da49c429787c71d222bf44058eec9d233a4471e47c795c62b645768af50f8e2bba776ceed1aba499457d5261a4a6498491d92730cc60d6490d921702da203c3dd87cb24ea49c42978e3d176a2e6423e84db0ac549c68a282c524e149d65dc925b17a63a045ee5225a44a2f72939c35917822f345d98401243648869109216a4e3099c934c01d005e0ee2930d2610cc6466c331926922ad498691d9260a4df132c32d526d975e2ef45e39267880217ca932c49b1edf199c7b74a258d061d5417d8645144933262a68cc8a4a70e94932852b24ce44749295263a4c625a2935c4dd24d313842728964a4cf06149329253a4a6499c8ee8a58a4cf298426d8a42a4a749941ac852b0c263d341d9839f24a648ec93384dd1e26495a933c66122ad499691d8a4f24c3498492052538666494a818cecd09a12f6e3318b3117b6496c8188bdca4c7137c2718ba0a4c3292c2738a3aa4bf2cc426d8b18a4bb195c2c591f0a4b349645b4525b97a612745e45155a2aa2b8458284db15ed455692d915509ce2b6292dcadd09c22bba92cc4e716b5495e58f84e1162925a64c5896909b625ea92ac2d31ae53d360418089018603447a6525386e244dc030849924a348d41a6425f8046082c12f80dea49f021401391f0911f223c4469238a49b12042418ad68f8f100423e87c6a4971074924c46708d23a1a923c57d0c3617ba3e3c5630f8e13f2922c4810c65490e57c8ae71d022c0a920c65d22ad48fe1a78351010e48d291ec085010e0d4291dc3b507420d6437384a7240642ec91cc359246a00c491bc18123e148969128bd2a46b0bcc17a8030a467162c10551a19d9a10748d084d8a463120c73e48b18a9a22c2917c2c50d4948b6176837123e60c9a915c6870d49480e3339202a44b198c5dc9225174148a61d18496a44f175c34052258fe210043c9922388fe109a910c16d048a17ca90fc6670c263a5a90ec12d0601486e1768371069d4866122921785da0dc41a650c7a18e3c5290ac4e7242719b48db52118cd63e025d8ca9f16da2ec4907c2d3241b12046b9520b89ba48263319156a40f186431a520580620bcc887520385e6162c32d52018712107a743c6ab0d45323e74387f90c92323a85fc645217d357e1098d5ea3ff048c6a151fd824635628fdc213235947e610989eea3ef084c8f251f58b22196a8f9c499069947b632a91eca3e30d4c1a782c304cd45b632e916ca3df084c4f651ed846e17528f5c657069947a61769150a3cf01441dd516da36e1af4322916ca18f1914863436f85da0dbc1a651e58cc6357a8f1c66505da196a590c6631642475453b500f85da0d523ebd00f0fad279e10989e6a0db0e542684ebb9d7641b28edc75523b547863308e90a3bf014c1de51dd893a35728edc64505f5476609587a8a3af091414f51d5842646ba8e5c2e306a52a7654e91cb14ed474e1ba86a68cdf0b94337864c957b19ac55e4d258b5e0ecc69251d18a1a196a6aec6611ab9473e59891c7155d47361ea84d0a39719bc32f8f80a39319ac33a51c78426471617282faa2b3198440786bd22b21e543e6842b04ea38e28a1c51f06b2450a180c3010d05357e6af86829d07023474151c389ba04b43d4515b8096029a7eacfd505fd1ea63d4915aa383203c3a782fd0f4e46fe32584bea37b022c14f51bb841a0bea8dcc3710d4d46de3318a24a36b0bb46de51b3871e119420d51b18c32274a8d7c579235b3aec2ce49d38af2274a8d5c1e303be26128bcd1790ce5458e8b189bea353))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c6648bd504922632185c759097a0c2c32f874f14e21b0c35e87f91dba39ac09589248e9f0c2c3ac84bd1992197c1ac8a770e9e2c0c1098a2509ca26223a7c5790cbe1b0c35e87f90f9a2a5c57c849d0e9e3f1c55c4a77861629dc1af8ae2952f084c71c4a778cbe2de48ea8acc92f33e44242475986162f1c54d84bd06b22da457782130eb22c7c90b8245152e39da25eccc90616160c5e9925b097a160c5ee8359160a15e432f86bd1dba473c3a7d21b242e05b4122880f10121eec3e284fb15f617ba25ec30b0b06197c1b88b050e9e473a185c30b097a234e26e887b8cbe455a35bc6570b9913e632f86b70426289225ec30b1992197c2c184bd14ea2a9c35e87a3049224b225ec5830616197c46989790d7a1e8c25e8b090492263a25ec8d1156e0d64575852b0cbe203c3dd86bd0f461b0c3f4849d09f212f4091887b1cf929b63dd8d8a92f3234c2c18ad50cbe1af43d1824912b9234e2c18cc916ea079c4c1487b8362157c46944f9901e1eec24e855d0ac238f427c875702da17ac43d81b291a705b471e46bb8aaa1a8a185ccc9007e0d64574865f06161aec8ab84eb12411d662bc8fd88d77234c32f87592436485c0b6824510121f1435d8619154a2bd44bc821309d6289235dc65f101e1eec36187f90d5214bc57e86ba8eb31d6455a8b2116451d6632f8d2286170d7c1b8830b16da2b8c54f430b8cbe15e45648a6d14ee0b9433686c3153a484c747875909ce126c1858a8b028a4052564cae30cbe2b246af8b0a95fb13ec321867495f714bc30c86a895d3197c2c18aa1179a475457b4ae785ca22768ff8fb68fb30bb48f991368fa31f643e8877b0fd222741bf4ae586b200ac91b4ae38cbe38b204fc09f21f91a06194868095a7048c7db4acb85ca465a55fc16d03612ade200915892eb079c4ba4ab389be04ac35e8fb70f46461a555c12b060121ee045887a954b15e42f74a979c721d043ec487b85a621ea54ac66311812a0e331821314e71af452fcedd0f9a0bec324859c861b0c341bf4a4d8fd618e244dc6c306be1fa444d48d391a62db2522c6ab229228de23786a689170074015813e890f121c2454a2b84263e4a4b5c65f1d75249e3308eba91c3079c49345838d5619942c18e0c91a72dac5648a8311a3197c8ea48c38cbe46ba438c049027d1de616490868b03014c10e403f999200fa097c5dd216900fe097921f0d5600fa23ec4e9171d0c363628778825f48ec2c0812f061a2c0c57c8ae715de12743308a710d562b341698870861b0c345748a7315ea2b4c24082d30cc235ca186d24b08fa2bb45648a6d15c60b4c2008481061a31e462a8e7b02023f8a23ec6ab0cc211f45728a6f159612043ab861b10de2bea23ec66108fa2b1c53588c18d861fa41698e9b113b0d7c44dd207229111f624e86610d56120423e889d11363624534489d8d563624562489b8eae3a54439c6190a5e3a1a438c6c31d2a1ddc2978f5f06fd1fee16987571d3618641af91488fb70b4c51647d385a628ba3e3c46708391e9616987ec8eaf0b4c7b246f19dbe13ea2c0ccc90b011aee0f389708c9b01340da4581825e1604355921f216a17742eb86630d761b0c3f487570de22dcc3268b5c8de31bc424086331cfa186c55247578cc620243e287571456100482d8a348eaf20243e286c30fd21bc4200848120b639f44f946f18de22a243268a948de30b4c73e86350906186c5c146bb8cc628dc36187e90d76120473e89f48d772a5c9188b848cef0b8c8dd464d8c3645fa2dbc2d30c69160609790b50d56487c33185dd0bae297c52285810d861fa46b9863508fe186c5ce45838d560d641768371245a485c8dc91490e7249ba2c0c9ef05a628c2256c12b1f6d1296257865a841f119c20d412f999200fe929923b007e45ac097820f15c90ffe3ff87db0b6d083e57c8a6f241e2b2a097d23b007e04bc9298aeb160a45ac56a920f14e904be929803f247645ac097820f2476230c186cae314da483c564427d8b0a0c32107d23b06b22bbc24e8b0315ce100440788091d2a1eec3e2852f248605b492e921b07fe09f41078b00849304ac7da403fa4a604bc01f824914b1128e2e684a1859208ea213c3d507f50926331880f0f2a092424e84a10946129452384011d2a156c21344a5a476092425084a3093a198c40787bb06b22ee493a8e9502da14bc90d820f17b5128e5ee84df131d12868ee8249a476198c407879517922f345d984010fc900fe01f8249241648ec5244249a4762ef44be817589ca476201fd253025e00fc9058249093a198c1ac880f10121eec3e28a4508023a54740852f02da497490d83ff04fa05d41078aaa87ff1904336866b0bda2cb430c85d9061b0f542e641758cc6203c3dd849d1d0201f40b68e950a5e100435e8edd10121d5c1ac8193066a19dc6e3827d07fe0b9474782fb1f6e0c342c1821100b205d21ffc20f165909f62be917d0c9a09148e542498cc62edc40787f10d7a1eec38086c50ff609247e38b2e84932ab424e83592436485c0b68245134213ec2978b7905a6451413e8619084a18da107d25d0bb20f542e884d1093244fa01fd23b0326083c1ff84a1149a100490484eb0cc61af476e8335049221cc4388a7705ca19b48e28fb7007e12b432384a3094a351c09981f50de112b633186bd1dba471401f82e5101e) (ReplayFast.packedGroup 6 0x1547e64fd58b861d2a7e4c037021206540758177162601a27e0c0ff00ba07648024fab810e0b0406f4f9588a20e0c1e44f93821206ec0bb420984d2099410486029f2315740e08f2a9f03161c3024f5f8a3644427adc0ed00d53d0636780689e7716346454eed87fa180a74ac5ff08353a3e0968fca9ceb0b9c19e4e6b8cae0c9261ec357187938f63358f0e9c73322c12e91ea991718446454e2f889642923a1c1c50e8538ae0ae90f68c7b17fc31e4e0f86ae440a049c0e7012537e61f6912c8a9703942a54cad8d5632b25e3c519178d2a5e28f8a9697b718545ed4dc78cc646920afc15f1f29362e179912e9b13015c7a04367837e0d9a6afc05721ad351e39586cf00ce001c117436182c242941f08ec3100e004c00283609a6701f478b4d2f8a4241da656ccad0d45348e0218072998318b43524ca9825a3df264fc05107710c2e35282c506160d4408e818a992f011c77c4c91975e0b7263cc085010606ca62cc15709aa2d942694c5582ae0c92462cafd22e920be042808303590ce628f8338904f20bc27384eb104d20be41784ed11892c4e79386ca954f127425f4339954e145419c81d301bd2b665898ad897b7162c10c85ae97af0bc47784bcd8062060491f427b849609ea5e3c53f19892f066978f3b19212ef61228d2a976f02140438352976b1a2c0db4b4581122d12190c33306412ec657e84a4952f060c54b4baf85720afc3024b058b0e16bc0298b04973b07ec135458183fa16025a7c1d11de12d161c4803096372c6c5a284e1169d2c6e26e8b1a97172e2c64b81611a652e2e0ae8167193d2e0e161826c95872b0c53a4b798bd6093a5b9c39508312c4e92b84e716252db6331916a96d30b1c11e47f382121fcc7d5874296cb11ac1ed4b198a3e12dc0c18b19041e145258cc51f154e144420d818301ad05fe0bf851096272c4c58a84dd16312d0e73a8a4296532bf432d4b27820e06f46e94b2185ce3aca58dc4e716852c367128dcf04e2383a584c31309a92b0e561824b16112a2e54784dd15152c162c386091f4e16ba57ec2ef15f92c0e0268fda95272a4c55784db15412c0606d83da95ff12bc5534afd85e200c257dc46109212be6164823c92c32be44b084eb17152be627284dd12c925a602c90de88fb498c4b4847d17912bd682b8aef89660bc432d4ae98a5212ac0188135098d2b9e051900a95cb32ec6fc8d1c95c719641904ad9a4be2c92569cad316c62dbc26d8b7a95a7496427084dd16bd2b3617b8f829593016c7f54abb80a204fa55bc52523292ad60899024955b047c32d4aa78a3e143a0edc15903b52a9632d811909a92a7e0fb87ee953b31646b94a97896e144253dc15909b129de1ad85870c2209743028a77030a147c8a086a106a129de2c3861104ba1814304846914ee422253cc6630fd929de2c3861104ba1824044860506b6028c29583b320b2104414f82bf04320b7c0628031030206ca538c525018129be49984ed15b1247e53784e109ca247a537ca8b09da248252fc03f1457149483b4a259eb60bea4c4c4d508e6134249bc2771bf124c601f88b186e21ac2447c6191ea11f6635785430fb121e6200865f23623d423ecc5250ad91bc637888088b071abc36344f986b20dd40be834e86170dcc917834c807f13e401f87d90b062f6418582ed1e262caa43ac529098d0c2e27c87d9007e0c2c57f88750a522b9a3dcc7b91d0121d64588b2a8fb30d6443a830b007e13e43ec86e705da0bd417986590a5221e432e89311c5e2aea43ac30b116221d401f830b0a5213e4253887990f22c340f3894890f30b944c44875861622c43ec865d09f200fc55d8e2f09d624e23ecc03f09f2160c583830b0a52289427c8583007e2c1c1858529094e22c42638fc1166d13e62c184f905c60bb43ec887516062f745568b2f04263f2417d48758fb213e417a82f305c61964185852914de297c2638123026e223c515887510f2249401884ed07322a3a447c30b09f219642948a5f098e04dc53787d905e624dc44784ed07322b7252fca5f061614a451284f894bf13e43ec8a6f05da297c55c4a6f8b061f6458288d1155d297e32f8e2e9457084c7ea8e38927b1f1c8d047d98fb213e41ac830b0dce24f42948a2585c619644c4cad3098d24f617a82f30cb221ec498c52909ce13ac85d84c7125e04dc1cc80309257197c51549298bda1ee427e481f8cbe47ea27cc30b103e13e4294892911622b9c53d49299506207a48ed0bf0b3922362c7910c903f207c27c8ae506b2493c18586690a5222342538d43026e443c8218b00903f13e42c18b0489f3207c3ec898909d613e4185892b23ee22c44a5481f8fb2262427584f915ca0d64927830b0cd214a44688d43094e04dc40f910f208624a227cc7d9131213ac48e893d0af21f644c484eb09ce13e432f830b125e203c1d187950f761af449887cd1c5616724c4c87b0fb113e627c830b116342c48a8866906b2493c90b90eb041204dc7c1923889f31f6418584f911622a0c53c89230cda13ac8db44f986161f644588a6f126a13ac27c47d98b061f6432f86bd14be084c54381e7125925d62978cc08fb32b540f3893e8e9f0dc43ec44bd80a64142185c30b097a00fc52d44bd897a00fc185874f0eb31374920474f92ea2daa25ec30b0b0600fc5e5803f0b062c1c5ec8661101e)) (q (ReplayFast.packedGroup 6 0x33b22e4c5c90cb53a862f4826c8f0f0ad407f83f50f0e338c22f92ad21de16c475092af19d94ab602e87270e563d7438f8ec3029e3dac18380050216375c6708085202207446fb8cd701be336c15e92ad19b943be84c901119ad1e1e1fa80ff056a16d422c87871cf20f44672838108ba10bc02390ee8f0f1e143c38ec31e0e3dac977c011045d4bb602e80fd01bd4bae19a819303114ba60df82a90ef94b9e03f82af1ead3fce15382ad19ba3fcc66d4dbf9f0636fa972c63119b94b8e1388cdaa5bf4b7c00e92e100e54b7e06592df25c30fc467652df805e0f6c96ec5c319d93f0622b8fc119d54b6e3188ce6a5b303bc03552d787be33a296ac31919bd4b4e22c83cea5a3215c66b52cf862a337a966c3eb00ed436603f90d8a597336c6d38cd4835f06bc67652c98b6a11647aa8f7107964b1e00a909681eb03d415a83e10d654436217910c9f8311442258ce519ce02247e052c58a163b32961c1cd038a33ac2858cd4a583334c95fc4cf19d53f866698e171fc14af67aa83cea57707540ad801b19d20f7c1f18ce7190e38d467652b9990e4ade1f18ce8a56b18c467752b38376043466a52b18d4233ba957c01f1c694ab60fa8271042a3e643b08e74a5570a3458152a987d2442a935c35b012e06da23ec47d12c32584935897389da139c4b948f791ee23ec26e8902a31b2ddc26e8b6a9a6b463469a52a789923bba7b4c0eb1ed14a965b789c3025a2b52951cafd064505fe28f817ea5430cdc129529f98222fca94ec667202d4a6e0de814ea53319941998c04a52f01240a04c11809a199c3348c10a46301440a04c11871248c25fbc665066630425f1cbf724a62f8a94ac66506562faa949c33306454a46332832b18d548b6026922c9abf374c6af89d580260f2247fc8ff13aa04ac4d6528f932a4a3a707c65b068a18224cec20d1c1d26564ce81e703c226524ceca3103be2672947c9131216078c479528d823a06224f3c9f913ce28ca219c4330a02451a8dfc12d237e3eda69dc12d1f6d34066808d3aa2db049c8b6528b8106021c7d652898d121a2c63c49d38cbe274a74cc6171d31423e0448087211d4a1e7aa8f94a50b184c1d28f4ca5070bb45db4ec9810e02141768ec8a503215c86a527f810e02141b8900ea4fb065c0f550278f12465a7fdc087010a409a40ac8151ff642128fdc58d23f534963098d24a4f735dc3948444a4f300bc01682f6a4171614905527786ae49dc12c9250a4ef00c40c3923ea4eb161c016825d05ea322c0378ec908d2061c20c5273810e0224037527184ba0d5c707926f853e03e4053526d8a9a1a8a933c65d0fd9498e5fc9263190149967ce87f4a4870f849218c74a4c70f8463a526181de03b462d4ee98cda3ba2698c0531a620ef252dd1f914b5497e33386650bc149761f685e6a4b71dfc3d5525382d2494a92cc66506662faa929d2530cca246a929c669122213749298912a4af3ff47ca52538d1e41da927c15909a5490e029922ca4770ad41538c5ea47307cc91bc2a7045d3a967528f94a46310d41df4bd9887a1dc2382c0e91f2a10943824bc993be04b45e44bcb9796459c5ec4bc389c22f0a917cb9b22ce2e325e1c4e7178548b633386691fa52f165e284eb12ed261e26e84e5130d48964eb812b135d464e1628298925324a42008e890c8e464a494c4011251173e2e785d507aa179a90fc6110b1a18128c4c54d231148562c692138c4a1812907c66906b610fa905d0d70ba9482655a8030923b084c48e4d199aae3462903c2591d9147ee31285cca013007480440ab809202aa8fbc0511a8547ce30a85ae90df1aac43748c5918a00c28f5c6251d0d47662ab86a6a3ab18942e751d1895e2dca8e7c55f03d9472e02a80ed054a4032782c37d05523c128e2c6930d2a06ca011c02f004e008c00e835924a11d163a28f4ea37719a428d86989acb012c6b251b780a23f128d8d1d106a546be308825d06a20d3432b811d229e1822499c6610cc624ca2bdc277002a0024393871f042e15ec7bf51a582220454288518d83364632359c4590d654686071806aa32f06fc07986ea946f28dc3175195858a09b269dcce9032e34ea8c6c19519f1461e5318a0b042627da390c03d04ee1c840494d85807201a23a3c7190e8d326664c816b02c236128c1ceef047945fe0158138a2fb00d4047516b956a04e28b2ceb70e7545667568264a2ab119c2859088a28f119c84451419d5a1cca3a2c74505ad44fe1548f18a25f1c640f7512d870611441e55123806a01a2888c0c701b6124a886c45d228d440e2908572a1ef006c87b50fd80fe01f467b50f7805a0eea566c02f005a2b327fbc1bd1fee052255bc35b0c222ada4eec9dd11fe079c4e0475b81e61d6a86fc5850bae16ba86bc201058208ea860c043027d42fe4ad83cb2177003c00a8f0088f30f7c23c50b18a2a1444107c389041d3e063068f80a14b0b241204c8f8a36447248ecc8f0c822472647cc8f0ce9406602990190449353e09584df1a9e2ad409f505188ce1062492c65909a52486828892509ba2482828c4eb09ca2a6a3f5c6330fd6166a81ac4170a1d40c625984d48423084439f50259d6a40c26bec053168910c62188d7ca00b1abc33e4aff8a9a2bfa7f5c05f247e045c0184fe38b6a390a7edc2a7224509861308255007d3f6630b82da9f9b) (ReplayFast.packedGroup 6 0x17ec73751ed839a4acc18b8ce087a711943d8420597fe4a9c675820519d2080400e8fd519de336c065846507a6339430585eb23da01cc64351ed8ab60f947a88b9e8edb0bbc8f691f486d7113c22c845519ce338c6728089101901960de830301c2030c66e82c9001e01940b0810319be0c54670930506fa0dac676876d0b823db4753930e9f7b07247b6805701e64b9c66d86c900161df41598cd9255e3b62069c1c902c21ff47de80f301a601a23fec1c900ae03cc0018009000a00e40a48cd70dfa3d1476587890b621ff467185cb19de4a6e22782b71ead3fde0df8ce09f73121421185671f0f13cc29a4f7787f2040403b4e29857e3dda6f1c0eb02d601a2372c1c107c203cc22c805b056201fc3be86c91bc61b942da8cd91d961b7466b46e580fe0ac422c805b01e61b926f1c05b01e61bac3c4930296f30ac45bc47ef8fde34ce7c38cd88fdf16c422580f300b6003c2da8cef08de0afc31786a10bd2338406a8fef01be336c04281f70fde33520a7c38716ca053c3c3d2dd19b1053e23584cf19a613245b285b1001e2ffc0a78ce70f0e03cc67685bf1d8233bc15a8d3325fa33546f18ce08f0f053c673844f0f0d375e3508ce0829f133c0a7878799de442c67641b99e0e41fa0a7ccd3037a1e1a069c3e519d1003e67480d319b2053c673800f089a33ac0ec8ce103ae334c18381d31bae03cc2b0816325363fda007c14f19ce06e40078ce103aa07440ec8cd31bae33ac98e8ce91ed61bf43b98e62801f053c67380f3001e38a40698cd900b206e4159900d0e323ee466981d719d6157c94d92df03dd4a6e06380d906fa4c5a7dcc0d319b2053c67380f305664bf2714c14f19ce03cc0698cd900fa02dc66a81cf03a2334c97e8ce092d3007c039400f8b62003c67180db0f631d2c676400f81a633640078cd303aa338415981b9039e335403e814f19ce03cc0eb8ceb00b2112c80687c102a7157c29d400f99d2053c67383df0896034c66c8059037203cc2b0816302a61bf47a287890f620f2473884f1001e3d5c1539266829f053c676415382c6034c66c929b02a638a20a7c14f190e0fe40638076829f053c67081d503a2334c6eb89691abf3b0c403496999da053c67081d919d64a840e880eb07e625a46718d5f19aa01f40698cd900b206e43678f4f19ae3ee48064d5f88b6114c6778d5f19c93ee60698cd901b20ab4153931a92d3053c67081d119aa01f407581d919d607546698dd72542034c66c81b901b2115c87989691e2e3b0c66e82ad0d9e336c7a7931519ad053e06c814f264d357e1c7910a829f3b5c0a78cd301d6075c67581b906fa357c0f7855d19d1357e0a78cd301d6073c66a807d03ae33ac0698cd9056601640dc87150e263d743be8fb908ae33bc6af8ce2829f3b5c0698cd9060e06e40a786fb1e0e4c7a993c94d19b94c7e0698cd9060e06e406c90cf222e38c40768cd72637336c66e931585021c92950c1d51c2d4426756826ca14f10bc2494fb9816602fc0698cd90372116c67581d703b23f846704e29860e33820b7c26d08420cd40b74d5f816602fc0698cd90372036c297845319ca0e3c7f081cf19aa39bc88485e919b607dc9504153837207540e8931f19a5034e6af80d3190e4b5485340d39dae034c6af80eb039e33540ea8ce1018e036403386c90da23dcc3a481530476435c0f881f919b6335c7cd824d1f7233720a9d2d51abd034e6af80d901a603345ff803919ae07e411d831d02a636fa6afccd31c5233bc98d8c87262a3b5c6af531ba63633b2992d2cf19c14c8e2e1823ca62b334c0dc80d9190e3b5c0758ce91cca3b0c367806d00ce0f8c01c8ced19c6423466b4e299c524c52990d31d19a538a6063801d1d5e321c66981611c51279666d8cd719ba0a5c13889e4a63f375c7b550a7818e0364853531d82c633a298dc0c702754c6622c8ceea62f0b7c66e531581b24c46957823c9c53321c0dc81f919ae00e49888ce103aa07446698dd701d638a2988c20119b6321c0fc8cd7007203ac03386d10e923e6c98852df99d2031c96f8ceca6271f043c252df82d604ec6434ed782d633a26afc30321ae336c158807f01b208ec0fc8cd7040a007412086190372031c76b807325be0f7467184591abe03cc67383f90b993b5e6438ed719da11642e18ce2a6233eec66e530f9e9e335a986d0d700fe336a985c28105b94c26181823aa60f03bc7e652b1856233bc1528cdd255e4ac2982c2a9056e3374677810108c63fa2981c5b11f9d4c0686b8cdaa5ff0cdc0bd52fd8392015c18388611eae3cfc7b8801104652186005800d10c14bee15182bb057a336467081f7060e4be611986f90ed5150667780dd0192113c22c845b08aa339c6718ceb19ca0f5c1ea92f90b1a150470952f987aa3b3429f8ea8a5ef07d4156822ea57f0404673844b089a4afc67152b181fa321c0808ce701c203249588cd925f24bdc11e4fbd9e1a3ef297cc0e101fa321c0808ce72562336406492fb19c64be411e52fb81fa321c0808ce701c20d8297cc0e101fa321c0808ce7256233640178161037a032c5ff83db07ba4a9c6748d8519d6158436487bd0a754bde5ff844b089a338c9538ceaa56301fc0b081bd055a3b5c867844d089e33849588ceaa5eb0584979c15b19a54bc615282711fbe3e62957c5c119d94ab667390ef87da))) (q (q (ReplayFast.packedGroup 6 0x33ac22d8531190e06bc67186230b621cde97083da8c4706bc67180f10192428466b92e1202106be07885b52142335c31881af19cd14c60b78059022e335403e83431eae3d543748f070a62338c2da85d3a156425a298c16f022e335403e834300e2037408d8119005a2ffc18284f787ba3b0467643058a623fb2133d30f01e2006c1338c870c6233b471a8ce684cf05bc02c811719aa01f41a18f57099e338c95b92c882df045c0dd8cd480e30c14677930f022e33540dd84f704ce33941828cef004a0084007807101be03846678cd900b201f41a18105005a00ac80686e91e621f0c86c862319b617a40b744f789ee338c03885318b621ec227bc30519de0094010800f00e2037c0708ccf19b2045c66a807d068616d422c81bb12b642b2133c30519de0094010800f00e2037c070826719c2333c66c811719aa0d0c22a84f719c616d40dd853089ef0c146778455004a0084007807101be03846678cd900b2045c66a807d02320d0c7688ceb038e13da298c07d046242fc18192ba89ef13d4957900c860b00b408b8119023601c40128021001e037c5ff8ccf19b233b42dc931101c2099c670805919aa01f41a1865b0d4233ac0e3900d0f820c1467285fb2635102e18b8cde860b071c27a853c80e3333c66c84f7060a336c08b8cd5023601c4671846b08ca11b4675851719ca33bc0e384f50bd6102c52b407180e2339c6678cd909ee0c1466d844700b2045c66a807d068614c4677846f08d233ac67281c725ae3ffa298c1f7088e045c66a8343212e16d439790d90f12071c2988ceb0706119c672407189ee0c1466d84470196099c6708ccf19b2045c66a8343004a117c038846119c633bc67585b5038e436227bcccf022e046c0798e6319ce118422e851709ee03ac64344f799aa03cc673845d19ca118467584f508be33bc0788cdd09ee3ddc2e944f799b203cc673845f19c616d452a430584ce33841828cdf062e4aca182c447199e336402c811719aa01f41a1900d0dd23d5c3758f311e0e3d543c6830519de13dc232845d19c6339c2da92c70a63111c96b83ca89ef045c66a807d0686111c6678cd900b2403479886eb0f1a0c146778f571eaa032c082801b00563394205826d066a4214675846b08c2338c67385b507063f441e58c8707ba01ca205cce519de111c03e834300b21bac3c68f571eaa17a469b840b09ea33ac235846119c6339c2da8383079611fc203440b888e00b400d840b08120e0c2118ce307760c261f48cec860b111c082802b08da11bc2348ce319d6339427a908507063a82133cccf19b2016408b8cd500fa04641a1810500560d7c0e287371cc614c47988267088e11b423784690dd6338c6758ce50f1a13d48428383066e4ae420542678e6e046c08c8bff260a14c479887371cc6045c66a81c506be333c66c811b02320414016802b26224c7c1828ce5262e099c75a8cdb09e64bfa182c02d0e6e398c08b8cd5038a333c66c811902364c44298876f1e620d7c082802b17fa2ffc54f826719b60cdc3a1865b02f60c24182857509ed2a7e02c8bff0bd2196c2fe8a9ea63f1cdc731811719aa333c66c802d0232046c98885311e620d7c082802b17fe33ac98f8ce5210a0cdc66d92df04cd4c7e66a93172637108420d851d0a214c5e02c85e90bfe2a7e54f8cdaa6232ffc9888ceb08a6339498ad2a10cb54c465ff84cf19c64c542288ce48a631cdc731811719aa07146678cd900b201f408d8119068600b4806931119d614c422584cf19c514c6016811902361cdc08b8cd5038a01f41a18ccf19b20164731900d088e1cac1af802b17fe14c4671845119ca4c542d88e0919b617fc13353158c5e4c4e2fd865a8a632ffc298531197fe113422b8ce30a6314c495690909cc70084012800f01c203cc06f846319cd1cde08b8cd5199e33640108025001e33bc39b80e101e6037c673845f08c211746718ceb19ca13d473152b98bd2099c66d4e639cf24c4c661473799de045c66a81c5199e336402c807d06861cdc987900d1eae1f047aa8e6319c639c464bc3dd192e4ae2731c11719aa07140168021004a003c2678ceb19d2330c73184f309ea339c6728729090e159a39bccef022e33540e2835f199e336402c807d023604641a18105005a00ac5ff865b0b1a099c66d81f7066e1cdc12985eb19ca4c3c8068f3102f613cc75a86a8a61f046408b845b08b233ac7688ce28e6f01f41a181050e6e3d747988fa502f6116422a84f319c63b34672426784da42741334ccfa5aa333a750c40b066a3a82981cbff0cb63fce2de8cec999f00ac11d434386860a8c015823b0686333c67782b72649333e1a182a300564c42384c5c70cb50d0e05882a3020a00b400d8021004a003c66c82b505660a9c1568cef19c2337466d870925da321c7f98335246a0d241a18cd52606333c66b86a10c5e33ac987811b096e334c210816119ca3d3c5899084a61f2ffc982c5b919d94c0e66c82ad19b63fcc01680250042006c15a8cef00562ffc2fe91769fe7336400782a3056633841568cdb056a33bc0158bff04da17f4577837a8e13336415a8cef08d233942378ceb00423fcc67382ad19b60acc67080bf01760a8c082802b0c4e09b419a834919aa13d484287090ee6157c29c4ff3856a33bc00784631fe54b7e2fe865aa55f1f0429e52a188d2) (ReplayFast.packedGroup 6 0x118c3758ce519ce1e240a74121829a33bc0388cd3038601f40038ce300ae0d0c66e80f109ee1bac3c4812108d2118c6728ce7029f0e0c96b83c882433374078807119a6070c1a1807d00ae13dc37587731f4a3d740908cd9029e0c1c6708303035e053467786a119d615ac66d812119b207dc0388cd303860d0c016800f0a7a13cc27a8ce5084217a47ef82528ad701c4669814d19de33740a7812119b20c1c67086a119d603c40e1834300fa015c27b86eb0ee600b429e84f309ea33942ff842089ef01c4669812119b2053c1838ce1029a33bc0038ce308ae08863508cea829f33740d7812119b2001c671807119a60884670814f1f822014643414f99ba03c40a74221835e03c40908cd900e2334c40b800719c601c46698021004a003c223844b01be339c07f90e9190d06be078814d19de048466c807119a6070c0038ce30686041401680dd05960b146708cdb060e0cdc0d7814f02f611442798ce50c5210820a6c12119b201c466981c3000e338c1a185b508b205341108cdd01e213dc183878719c108860a6800719c6048466c85b500e2334c15c92fb19b505360038ce3024233642da807119a604140108025001e08842b580e101e6053406f8ce7060e118422e8ce119d633947ef88148ad7001c6718459024233642da807119a6070c03e805706861ba43758f070f12174a27bc00709ee338a110c00719c611640908cd90b6a01c466981c300fa0d0c08283031e7e05360038ce300e2334c0828021004a003c07080f301be339c230845d19d615ac67241218056053409080f122023372090c16d029a04840158221029d04860038ce300e200ac22c8cef05920484121414d805605341638531a59e08ea0a6c14d01e603c46738cdd057625320a6c5b119c233b42de85c1029a001c6718cef09ef11640a7c07119a601f40e1810506863cfa0a6c00719c633bc22c807119a6070c03e805706860414016802b060614c466e80f10476435c7d286eb01ba336c7938789066e05ec2798e13084233941c183d0828f117c6734007829e321c0a685b1000e0c0c0388cd3068600b45ff876f19b20c1c67086f9015e072c0e1814719d63354235811d023e369c66d81f7045e3ca436484f700d91be63b78cd906861be40a685b100e2334c003830719c21e1c676814d0b76001c181802d00360084012802b001e2ffc39b4787857a0b0c66e8cdb01e243623b7d2dd0299053e0a683d50ede01c40a784b309a51be60388cd30f0e338498e86f88f0f0534003830300e2334c015830719b2172c86b854104751be637c8c87088e05340108025001e1e1c06f8df7059615023c3d2e101fe053c673844d19d51dbe03893208df301c470b86f88e6f45dc1bd46f9816602f40a685b100e2334c1a181050df23daa383cce11bee336a184c07119a60084012800f0e0d0536016814d07b60c2495647078dc204046708fe9060e3362184c07119a606f40168707190e03cc184844f19de4aa46764707805a053439b4623896601c429784d2861300b40a683db07ba01c46698343020a0c247b58dd31d86000c7a0430980e2385a0a6c07119a60d0c082844708d6119422f8ceb19ca339c0e5808101e64c846e9400780e2334c1a18105000e111c235846508be33ac6728ce7039602040798f3e800f006c184800719ce05348ce8c86829b188c66e80f1005a0c241ed85b100e20d0c70b814d0df33b0c6a387868c47001c673802d06120f6c0108025001e1be4080880d1c523fbc2a04007805a0c241ed85b100e2334c1a180f30ede33ac674878d190e1c1c0a68e1707ca337437d8ec30c463c1c3678cd900d2001c119478d82c6053a383cce90686053437d8ec31e0e0f9436787430e0e33623b7c0f3005a0c241ed85b1096601c46698343020a2ffc0e5844d1e7e01f44308cd519b204742e447439faa33b2311c02b001e1be415d86228e0f3d6c003822c829b01c466981051c2e053237cc07119a6015c1a18105005a1c1c15d82bd057233646708cdb039201fc79a8f5701e6339c87783db0b6241f437c907e8e0f01c46698343020a00b40108025001e2ffc06f92ed01c2321c0b081bd02923624761807d00061b3c66a8069023a047c27b462386d633bc2e5823c8a630aec015930884cf0d0c082802b1e7e0886181823e82430bc409041af8e063dc40fb816f860e08b2038c343020a00b45ff81170232046c66a807d00e205bc0d78cef057e0b2c16282c919ba338466d8cd901e20cdc02c822119c6133c675931519ca42142298f1e844301c40d78cef059233641628cdb03ee006c15f8ced022e33541658ce1066e04641aa816f023604140158bff13ca08840bd87071f6609341378cc6844301c40d78cef0592336415f8cdd06860164078816f022e335403e84f304423e94228844b19ca3a7c673422180e206bc67782bf0596046408b82c506aa33546708cdb066e006c1648cd913ca07dc676802b1eba093413785ab044106be133872700e206bc66e82bb19b20ae466d81f70a62425c671453180e206bc66e8117057a046430c8ed10d51099e08b8cd500e206bc66e82bd19c20ae466d8337057633640fb816f01ba0d0c082802d1eba3c9c129817b0bd217ac279842119c906be0d78cd919be046408d802b06324c0c11f41af81e205bc03880dd022e335403e802d04ce)) (q (ReplayFast.packedGroup 6 0xa9c39b8c8701e2003c07a862307c2112c677814719b6021c16280df00be334c1028819040508160e4822d19c1051e0908cd90e6e321c06a80f519de0f0c311814719c20b2c102822d19a612240428cd5038e0882116c1cb044108160908cd900fe112c39b8c8707c2035415380f1040701547a14147824233640fb807f08961cdc64383e101aa0a9c07880551e86112c39b8c8707c203540908cd9054e051c116872f1e521b247ad800912a1051e0e487868243035409082c919de4b6c0a383f319d9051e6768bff028e338c2e1872907263de41018cde828f04841608cdb00fe0b1c67082c919de0a8c06a80f10e6e321c02a8459028e33948868389085e3a7c2f48f8107764b0c02986e919ae3ecc6dc414782420b0466d82c919de17ac06e80d50e6e321c0a38cd7192e099a0a3c1f91b990486030800f0242339c7a38ce5040a051c67142058242339c030800f08be037c0148ced0b860fb439441478242339c03080d50e6e321c007814719d611847d580df19b606e467785eb040a0f741338cd71d4e423c43442058e6e321c95b8854828f1cdc64392b708a202040908ce701aa03c439b8c87037233bc15581c10d723f342d880391d4e335a090cced01aa04842e092b48243048467180d5059a003c972823d0dd641d2090c2050b86003c236907481ab1cdc6438cdd19da03540908ce7028e336415d85c30ba5051e0908ce701e6337406a8063028e003c66f828b1fde0934223846b08ca11b466b8ceb19ca33bc0f9808121320ad478383cb1e010a2e66f812119ce03cc66e80d500c6051c6768737190e01540078cdb00fe0ab47048f711e0e0cb414580df088e11ac3748ceb079747b48418cd28517336c044886705163392196ccdb00fe03cc39b8c8700aa0afc15e8cef19c23fdc94d428b8b7616fc3058cef0bd621a2126c6fb19b9048666e800f19da035422f83cb19b2018c7f78cdb03ee0fb424b8121037233bc6fc814705be0b6c7ec82bd04de338414587270e563d743e08b79049a339466a8d7719de16ec90f8df5258a13cc6618cea85170b6c97b907f19ae0c0c145832d19bd0f2e15d85c320e903566998ced01aa1d141e58ce50f1b0fcc85343cb99c603540dc8cef08b2051c1c18c9707961e047ae82df05b60ae41378cdb03ee2de23c3c3032566334a06acce319ce112c39b8c8707c203cc3a2814700aa035466d82df057a33847fb92bd25cd035600780d51fdd1e0e86b8efb053d1dbe1f092d8828f33b48018cef028e33642da8ce30b621d2c3a2c0dd05bd1c8e92b806a8dcb07cc01c92d9042e1c8c36841478576051c4a68ce6828f16c476c8cdb001e400c67782bb20ea051c6718737190e1b943f78cea828f0aec39b8c870ba6051a3a1c0471d5d1cde37c8cec8df70ae498546f9808e0fdc77c462399c63364153805b01e6111c3188cef08d211bc6728ceb01020e0c96b86228dd733bc2348ce508de33ac96b83830102016c07984470402336c152862383823c822e9c5d308da33b4102c2052645174e298800f20e915ae23587428a6314c4899453d88e633aa298c10119ce034e66f830306320c5466980d319c113de01c80e100d50f461c38ced0c624aa4677434399a607247f0430987c6338c22f874a84cf00e415580f10d6601ac66c86c900c23dcc00782ab1b721acc66d8fab19b106e630c81af88e205465fe8762829f0e1c95441218926148c24b40b3857614c2057cef119a901960e08e6c8043321c010806501aa3372010c071001e008415f900680e3001c0138019005202246728ced08a2338c2df83ed21250196030807119b100866438cdd0042111c00780df00e23364350806519c20df4643802102c202cc05f885719da335c2e0874502964b8a038d0e91bad008616482cb19b243a4670400797fe00b40038ce30242335408e811f0042111c22c845708a233bc6758ce50a164c4c2104021815e0084677814f0c4633ac0d7807119a60d0c08281bd263a374a010c00719c6008466c85b50c4633ac05781af00e2334c1a181bd029902be0108cd9000e338c0388cd30686099c05783d119de16d497e8ce1057a0b0c66e8cdb0c623824673872f0f1239e474f8ce4815f03740108cd90c4633ac0038ce300e2334c08280af01e603c46738cdd06120afc15c815119de336c37d85b503710f460108cd900e2334c1a1810505960b146708cdb03920c1c3c14267804233643118ceb024233540388cd3068604142858ce50102099c1e88cef059633840e48fdc87a3099c0908cd50c4633ac2858ce509e6008466c800719c601c466983430b6a4bf473f8ce10bd60b0c66d426781ba188c675807119a6041405780f301e2339c66e8309057e0ae40a88cef19b61bd43c58266804300840908cd5023e04749814267824233540038ce309e6142c7458ce48043008415d8cdd01e201c466982c719c207241608cdb00fe099a010c12119aa047c016801b004200940158bff047608f47f98b28835f0084012800f01c203cc06f846119cd053e0908cd5005a00ac03f808119b6053c67241878bfe46520a7c4690bfe09b40c38420829b256c85d83d0824304840a68cef00e2334c03e800719c60d0c0108025001e0afc731814f01be4bb40808c8719ce05842258f16829f0534677807119a6070c03e800719c6015c1a1844708d2) (q (ReplayFast.packedGroup 6 0x3e07c82851cb5001e003830300c6336400a8cd30042017c0078efb19ae4ac4980400f8e6e0084007805e800f1cdc010805f000e003e66e8103055606ba003c06319b2008400a8cd300be02bc670800719b64ac466b81f90165001e0578ce100c6336400a8cd30e6e321c0b0805f01c2001c007820100e233547b080330072335c140821c815f017c0808ce700c6336400a8cd30e6e321c0b08021017e02ec07082b70ffa33bc03386c91f7a4322038c3491cbe363c778851f24d5018e66f801519a61cdc643816100be03840318cd7007200841598ce1054e33741568cdb000e003c16d828306520c0c7b08cd50692397c84d8ef080c700841538cdd055a018c66d402180e21cdc05e805f0206008467280d519c600546698c87015e336406286c91e6e3ca48778d770b624bbc4034021802a334c39b845508a60082062c0af19b200546698737190e058405e805f020601c406a8ce301c2019c0028ea30b62357c6a340af815e017c06492d1002a334c39b8c8702c202f466e80af00be0384064800f1e9e1b243688f730e9203d466d8f9b018a338207ac0af00e2035467192dd029502f60578071002a334c02f80c90e6e321c007810106d6339c677844d01ea05846758cd90d4233841838ce90d6215844a340af80e20c0c0578cd9017a0054669805f01c21cdc6438e170e5902be18180bd002a334c02f80e10e6e321c0578cd702c2428c7a740f581aa338c226856b19d5035600a8cd30e6e112c22c845719ce0086677802119d502be0fc805f019208f4676908d0b824c646714071815e33640388cdf062a0ca2062c1f525e102be00a8737190e385c038801519a6017c0708737190e06f43968303015e01fc03e92ca815f0054669805f037a038439b8c8700aa4372038c05f01c21cdc6438055002a334c67081c9015e3d5c7b88f4500e23364183816f002241f2038c0710e6e321c062803919ae07e402f80c904750316038801519a633840e48737190e015402f80e1015e001c00792f51e6502be038801519a633840578cd9060e213a057d30d00e300546698ce10392017c07080c50e6e321c003830300e23364057807f0102002c66d8ce5040235f466b816102923c347a740af8606005466981c900be038439b8c8700aa1df47ab87131e8a02bc00a8cd30392017c0708737190e0154003800f19ce040466e8f2f06fa0d9c66a92eb1ed102be39b805f08e202bc08140d383f236fa057c73701a6321a038c01519a633840e4805f01c21cdc64390cf0e6e3b5c64340158e6e321c76b801480c70a0416d4015815e3364038830300c61da400a8335081633840df82b306d900560578cd900c63ca403883031c62336c3de805f002a040467380e10e6e321c7238cd7129e445c95f80bb056a338467786a102a633aa057d2d500e302bc0388cd8815f017c00a80af19c6133c0808ce719d2158439b8c8707ca3b4c06a8a5d07aa28f206ac05f002a040467380af19c633a42b084cf1da633ac03180e10e6e321c02a85b107a63394032822b142102be031877f00be00540808ce701c21cdc643800707c2112c7388f95079e33bc67285b10d82336c1568ac9038214f2038c0630efe017c00a810119ce032439b8c8717fe14c42d89087099a338c95f8fce80c71b2402f80150202339c0708737190e33a41f2816b00d9005666e801519c6133467480630d9233b4038805f01c203140618737190e001c5ff816b00da3d3c033830919ae00cc1eb8ee680c700546718cdd00c601c61e88ce680c71ef400a8ce3099e33ac6748cdd00e233641538737190e017c0708055038215740328ce50a7614dc22d90ef09e633bc6bb86251d99005666e807119b20a9c03186c90efe3ca464b80af01ea08bc00a83cc815f1cdc081805e80c71cdc6438cdd00e2336402f80c50186001c5ff806319d6132c67483e309ee335c1018eb71b7d018e15384570382017c0708737190e01540a680f519ce0f840314071800e003c96a815a80c73d0c001876e80bf018c673805f19c60f4406a40638372017c67180630b623a8a031c15119ca33bc02f8ce308be003c0318205045a08846fb8cdb0bd6048466c81f700e2035415380071c121c9c7ae878b04a60cd42498423081213cc0b980ae845b0544672808100be338c22f807100c603540908cd9054e03c4007823121b208b4383423181aa048466c82a701e2054467280810e6e321c038805f19c6117c1828ced0b620c24674422d80e203540908cd9054e03c4003800f04620c0c18392f2844333840e481cd2581081602f90ef19c5080e003800f02b60c4c66f415180be338c22f878d19d901c602f8ce302a2339c038820519de115467290ef1aed05461018ceb01aa048466c82a701e21cdc64381510686338402f8ce300c6113c2248cef19ca02242204205801e017c671806300e233bc22a8ce51e8e111c06a812119b20a9c0788737190e05441a18ce11bee1502038c20319d603540908cd9054e03c439b8c8702a20d0c670805f19c6018c0388440840703540908cd9054e03c439b8c8702a20d0c670805f19c6018c007844d08b6114c6738cef19ca0b2c7a3415180be338c2678ceb089a116c0a8414788ba1e3207ac5b5035d017e39b8c87256e017c67380d5024233641538737190e03c435981ae80bf0f0c06a812119b2) (ReplayFast.packedGroup 6 0x1443264d178d3a322a68ac65f2301284e32d834b22b11de6335866d14251ade32b86590ba21de435b4d11974a3acc5484d0b8c06182416291589a0f199c901917699fb162c0fc85ae99df10943fa4a5b94b6280a676c197032a001a675c1ad007e3bc2182c3051a86432c34990d507750c161de83b90c26435202ec05d060933a603d808119f9141e283846716e501962af806499cf0d5c1a64ce589aa434c32c88c499c701fc03d80811a1d23167bc88c499c31ab466044b7896e12d40184af58752088a02ec3f700b9215e4fb82d31471017602281f90446017402285c781863aba02ecaf50592215c0fc8045253a017482b8af90b8e2bba57ac045253a07e402e8ce319c208f406782230b4a2bd2671c1f922560fac02282230b4a1732670cce1008a405a670c3eb1ce5226e44d8e9a99bf110c3b84cdd824211a46454b138096088a4cec2cd1339093e0fb82ad049d205640a8b1300cd336e308859504b6181266cc16520a5335e1ab825d1f590d56331921c846308c41aa4cd588d23a52669c0872275333e03e8f6280cb11240798065206d332e0e883472519331e1f08fda998719a468a4a9f953e3ac2651c4e109ba2a3a64bc05d00864822646c2131f85321e25784d280cf00dc075816700cd2ffe16d8e2297fb01fc1528f56892f040424b4a1194222854506c4dd14192f66234908897af0ddc6604bd1a24a0e942f2489d85ce2272558c35b15624a3a5e6c1e314052f160f38a5091ff0e1c47f83da976b19748c24bad870e2d9258cc3fd15db18941e24ae795fa00c42ca91509593176486a4abf8bca44924bdc0e912f515162a2924e9567058c6464ab18d161a5c7ac4aab805a007c0a04a9f96ca434a539cbdb20ad29762b38b7309a925c60678afd12e1295e02985ab2075289603e84f508a6404a3a3c0f105ae1d1c0f749719e5a4a8a49ac0e31f1508861108971025a24d24f2c4551e7d25ee21284491e0525d61ee806a927f24fc9128129024e2bda49fc97b120604b449f49518d2e1a2c2a6911d0d4e25444ba44ad85ce12b24c9c12d1d7125de330866313fd20166cd8d951ada20146514951895e1a5c348868b0a9a49b488e86a712a20ddc2878469052217ec4bb84d8930f45a4386495b895e15344ad49778b8a18ba4bac1d106590abe15982af1bb9258e257895b998a0a442694951895e153488e86a70cb60744946494f8ca61964884493b89ce2ac247fc5551c01063e08e818e8f0f06ec3c346f18a761bc21e9c1bb07a50e5e1cb92a090d30d5c8d7485d80fe472a3f5c02b0fd510162288404845b1564116428f82020a3a42ac58d23a920660719122902f00d48d0443188ba10c240ac1951f250f2e35683ca901b01ec87e4191839e0642403c0fb17b10c2e1b9830a84bf0bcc12f415f820e057a3fec35917990ce625783388fe70e3c83647ef8402362a3f5c01b16311f0e0e287f28f8305ac78445538aa6474a3dcc2ef23e91ec687390f48aff0f9c2bf478d809e3b9a3c3c0e524f91dd6139917c8ed31174853474583a237da39bc5390f7a1c4a398c137026a2232120c2c704811cb632e872b8fe21b0c3ea87f91a1619d2394c4dd1a311c1e2a6851b223e46cc66546fb871a19fa378c03f0c2e3a5a2b1c6c309061f243b189750ac5082e11b820a8dd7148c06046e982e21bc235ac123157d15ee30b8cbe8a9f199c8614215825a1302092c1f300b209dc01e807b0e4e15ec36b871f0d6a408410a82e9024a3eda0bfc54f02fd1ae632f866117191ace2c6859104d9188e29f8075221a07922f5c4d5021e26222e9c2630415169e29285728b1f0c8c19282c7230515ae6ba81611955090e16382428a8f169c2f1454188021ee42f6453d8cc234821c6c4a71a8601441dd838d070e134426a81d7220a454229dc60f1d2d14de2b08d728a6327ac26f890489ef15342578d2c891b198c539446b8cc62aaa21fc66315650d862258360881706f40f543ed82d21d6a1e9c1671f910f461738a24879b170485243cb8a8e0f0e31586a284a7119c129439380a246641de436d858e35421b5c02b005e49a469283bc86cf23fc1b38129025a24ea1b3c977024e2bca1a1c4570aba0f2492d84ee865b4124353418b8222062a053c049014d0c36304829f08d2422a184c02f04ca09ac1628992860f0d242844305808a3be2165c61104ba0d5c14f42c18cc63a6a15aca51045b08b47a8428b8c863482141c35b036109e62c783d70b99099e276891284770c3431a422d845a08ec52842538712108211dc62d0c5608ec2a18d2f0d62094c5c489630cba13948ab425387aa135c129885d0911094e24681e4849b11c40f2423ba0ee148c29086190cba1d8c23f8bad09c24902118d0e3069908b6116866b17a21ac4165862f08c6150c0f2422d8c4a19ac52a422b805a007c09c42218442273c0938aec844304a409589a8840b2abc2408a988407261c5e2406380c6345c68382711a2106e60e98ef0835f0bb45eb41738b263de20b7c6170925034e2bb87ea80c30184069415382023aa20a8c2790e620bea0a5c6191f01052689290b08243184412e860881eb104c37f40d58c1e185c01f40c586b219a421f40bf8cc23a4205ec61715cd02ce21a9200815f066c782406380c6382c13a8dca80c709dc1398dc080bf1a245da402181e61dd200ac04d1689)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a06756826a94e7462c1934a378cbe3dfa4b3ca370d4922763078cc281ab035451445ef894e269a06ac0d50bde265a2aac1e314790f4631286a88787155406f438d8aaa0f0a0bacb4f23b23bc206ac17507a203541ac866914e600fc373838d094e432c1d88135073a11d43e4865a871b00fc0ba85290cd2350c44e8135026e0bb47c189c481ab0f441ac81750a521b9c06a921b242e060412c838d1a8604dc1ce8030871b0f441ac837105da05d437385290cd2350c1c68323026e3e0c7f540d587a229cc0ba83590dce259c05180d50a5219a46a184a7026a04dc2f583870e5649ea50cc1231b19259e0ba889d8a52129c6a181371fce17aa1e8c89d07a22b144b38a8104263f0c59d43d1913a28644b383d114e62b740f3892e92cf05d44b386ab0cd23a6437dc5290df527a656683ba87a30f4410989e8913b05d42948b47113a2b7a548c37719c1259e0ba84a702ea21d4091896716963ae457049678e5a29cc5b08b9b03ce259a547ce8d044e1aa2546c35b16912a2680f829894e734bc0ba4a418a9a14b251fc5e71905207640e8d209477207466949d3903a339225bc81d096d231640e88c49393207468349c5903a2b9a3c6c81d0f1925c640e8970937720745394731903a1cc23a2c81d0e890dae40e836a911b207444649a7903a443a00ac81d0029264e40e8dbe92a3207493b48f5903a2ca2468c81d1a09221e40e917690e7207492847fd903a1ff219cc81d06711fee40e8b448fcb20745d847d9903a2ba23ebc81d15f9121e40e84868f93207491a4741903a48fa395c81d24091ca640e8d248dc3207480d46b9903a415a321c81d1bed18d640e8e3288832074220456f903a1b82260c81d200d037e40e80de8063207401844ab903a12aa0baca3b145205d4260856f0bdf077c486456f934e272421f88f489831ae4126c5431ea21864126876282eb130433281750d5615bc3788a3f06b21ae431a86bd0d063b743a08643199217bc75e8a5b0a6e0b4c298464395ae2a2410991c71cee48645884635898205d43558a3f0d7219f42f18df91d7629022f7c5ef0ff647742408b908bdf1ba4547456f8fb213063958a42867b11d4645433b8af614ec52f41759476130450c86b902ea26ec341875519522b120bac17506761ae42b784c106760cf428e81750d56199430b89510d3113060ba86ab067a286419d86b9098217bc3328e991502323456245ef8d720cec0ba833d0d56199474c856f8ade0d7c6eb456f9c5a27a2260c6ab0cca3a6454888090eba1f142a684f7174a092c2f744bba22215ba19ec33b0a9a28ec51f86b9067605d470b8e870c320cf472387630ac23aec5cf433d8d720cec0ba8e171d0e186436187e9067a2d649228b5e867b0cec50c8175147e1ae470b91a306be38b419e8a89067612bc35c8a1902ea0cf45c08e870c321aac3328ab10976147c0f189c48977143c34c83fd0c22274c5c2433d8fe21e4c404875d0d7a1e8c8d1835f1aba130424d864b067a05b428b851107fa147c3f28195139105d650c833b0d7205d431a87290c86153423e8b8f10121f143ae86bd0f46147425784f7223a143c5d5816d07fa15e42f686190d520d7c19e864b09751ca63e4833b0c8618d619d86b90c6a2e3c70b8b988c6b05d4394863506761ae43e48b8717423d2c1fe8aff03c6272a3e4c6b9173118d65b18ad30c6a2d7a394ce17067505d65c68ba715be05d44b346e99aae1f243f4913910e64912321c51d20ed18d639486410c861f5c2cd433f84da465416186a4867728ec19d83b70d72286419f863517262d7456d8a8d04261e943f888d10c322e5c3078b948c6b127431a86e915022a0c56246e9918227a231acb6115222b7c73187a505ce20241fe86190eba45241af8d11174634aa19fc6650d563a6419f8adb1326271a19fc6ab08461ae45d48171093a1fc440486e90d8a3b7c3ae852f13423a1c8d1861906be1d8c31a8e75067e0a9444380649753199474c8996974709143078606973311f48ab433b867628ea5cac7010faa39dc2ce82450aea181219dc6b9067628fc3958ebb17552d2630b80a3053d1cae35c872b147d0cee35c833b173238f45ca86251692466c15a4b499ff23d445c8433b893a1ae41db8ba31692183c34187671cfe3a2c5d4858d15da189430283fd048a3a4c29786a906be39b419d4e8b8d721caa73fd211148539b61738ae096932d2c73f8b490c4a39b48ab4e7f8cd63c5458d8e798a4641da5d1cb931cfe2e8c3128e7923b939fe5d3866b1cfe39e478a4e7f974e19ac30c8ff90ec62e6c23885230ad139e68b38f51173539ce2408e449ce3022c0d64e6d9ea22c6a379cb730a0e1bca731c7a510e63a4a72fcbaf1f45391e355867d23d6178a71ac359216538c62f285ae9c53207425b90350061385e28c90769c2711d432d4e0b85ea04e223ac81d08e9321e2a68c869c030b4c4f44df98c4a3cea069c48101a5052e122814a9beb18943514dd78a9a468a6e9c6110d3134a640e91431a52096425b45ef8d4e1a8c1af8619067619242f748c78b1a189446386049b970c5486b4dc18c2218126d3c5dd2009365679486c91eb5362e22583c89b1313cc20c4d7d89e605da6b6c615241d357e1ad80a30c2e0a826a3c6ad0d4934ce0e081ea87ff15dc1ff4d2d8c4a1752690c659096e346613183528c9b) (ReplayFast.packedGroup 6 0x186469b4a7384b238fa3d8ca73213914360e587b0817b253428680bc9d53096c1864e3d94c2246c26f8a4e95c72b8c92045bb8b76434a571ce3d0405118e2a1846303c925b6571896d064d2d4e5a6840116a53a8e04380830186033c7c44029804e00a42cb4e5581b20de44b34e418c4a3e026d5d2731915260e37b8ecf053925be4c1840112dd347602f81ad06921a925efcd772122181a4eec6cd2316134a046c9a3148e02344fb45b59bda347472a8e411b56065c2da89dc97ab2eec5ea840117bd3a862c6862510aa3afc2ea4b7596ce2df42008b7485b33adc16c48c7918e45041e84c8b8c52189c06f49d195fe153464542e180960b82196c625065a2bb42b385d491ef23dc27589d0865b189486b921f06593a561fe806e9d2315f40b885409d171ae42f24e7f8c36326a0edc0df07860de40ed4e6d8b260eea731cba7071201ba5d2cba50c11322e8d98c8a9c8f3a3411386a4990f2d3c28486a8968f18143038593083125b625984cb1eea1a9a4afc18d03a2074c353495b92da257a3b7c0390edd0db67d08b4683073c2c0c1432d8b1a189437188c70c0a0db491541d58a9a256c643868903aa0cb240ec185103a196a71cce391c8e079c4ef4b4788ea2d1a728c353069a062a723c95d1c72270a1a6c34d03a20d4a4c5cd772096180a481c98b120537de6fb856c896b061428f84b5082e1452184c593061210425e5c05d162d2f0e9178bc3179538fe937829892c714fc4b14e3983c2077c5bd498b9316078c4ae46ff8cbe46b235dc6270d75104620886fe9a433484269427584ea0812719c88d0ba937de23084929b7f3b344c4802d204924f649e802d083d35760e984d688c73d442318cb29aaf163456fd17515be00c2694cd77212234da692c58d22a1138e48f8aa109c624b2690c0db1e2113a6274891b09ce244a274c4ed09d229824afc95f09022592595cb2b1a4125b6241847f12d90f3686b83cd1f0133466688caa9a43390486d8cba99a3379c1f08dea997333440b08d9096c301441de4b3981ca3c6259acdbb1a1209d46ee449788be125a597c037006a001a596c0eb03dd2cae5958cb907be32d2595c3e31c7d2c8e1d7848e962f32f472883e11c852c56523840114b126c615f862e92972da4192494991a22d824a3cdbd111a23d2207cd5f151a0ae4884418385f24474207818300610a2e1458f14928b3c4c3388a112481250e04380831ef525060438083053d190684a8caa894317642504179a12a05e41504267a482099c789894b09da13942758b1716462cbc50683a91672410c59a4267a4823c4c4d88267128e197478787f10c821f747a890771c2e186429189450bda10044a142679e2626c492089491a5e099c1d489409617048c5da49499e2626c44b5894893633c4c92084e5165a2c5458581df13612c5692084eb09da3c4c58a924109d63c4c697896b16552cb69208f13165a28ac4a34b2da4823c4c27684eb165a2c5669783a916292cb692085291e2613b42758d2f16562c546469043165934462c29150894717642514557853e467c15043c38aae0f0a683c71f042d341604b80de95172a2c8d5916316ed2d7e2c28b5e99d340a4694433b8a560cea3bac0e30ee90dae013836a90c302dc4304ce587ba490a23cc0f308f12a6e0798a9a86c303ac1b04729873e1ca213ec5d904f9045626181148fd700b43f545498d5a1522651c07d19d10c3618686048c770154799428b8c760a2a038c1d100e10c2e06c830a84bf009c12f436b803a0daa430c0b510c12d6e07892e8804307040104b058c2249c2337c6630cdd11e62258478953707048e74a938c1a2c124aac955152525467fd895090e748f44394a8b937e23f40f389da92ab2a2c65184e71535254e4aa84e509c2254a4aac95509da2d6a670c051077d334e1ea84a71311330e32d8f830986327a258c02d07ae12c2133c4e704cd18d61ba83730c6928362908c8c894340e4250827c93d71a1c345829885c30a3417047db8fb627aa4a3ca0d128d32ce3588cb31ea12cce7fe912c89470f545ed8585094640e258fc18100611ade0eb81d583aa1a9a336c66d0cd62cca1a0c6530d6d0bae1758340957b19b455e4947928e139458f4ca98a5232361ea84a70bd6350a645c17f095e2a5c8bd44b1896226225d8c04f0061274627289d09393161425391b7074227222f7c6690bdd1bae33386130dd52eae7fa8e2c835f06bc1934ba986b6153a5d3cf8100de2e963138418971b3b645c64ba3841a431a5cfc1d7064d2e6e01888d11ef12e662658326972f153428d906a972b12cc62c4b3b87422cea17cc54d05f12e4e25b850e822b045455d4b8f8b4a23125c6c23d05760a6259dc585076a2cea5c3cc5902712e16333858715dd2e0634481b296c708f457c906296c31f5c8a845818cae16042d74b5f8b122a7a3e1c1990f852d7676d8ab48a930de42a486a696b30e643ec4b4b894e13620bfc4af02fd08261048606969347bc5004b478cd212a432d4b45a3ee00c259dc669095623d218ec659063a1362594cab1053d1b868fb86e096270a64589829c925f1394270892e8ba3195426685d09623076406f49d382ae274a57ec2370ba118ae316862b01bd2ba6275916c95cf043c1924ae186ae38e256fc4b1134d2b7610691d695b712048304ad786b62b36051852b0365)) (q (ReplayFast.packedGroup 6 0x34b62648ec09a3b34f432b81208603198c1804cff99fe13ac2728a4a99ff244426e89129717132c75b429580963a746b282950ac927561a38dd488af3cdc3bf845713aa43ca559cb8b02d205ac5594ced84ae0a7a663c0dd1fad32d6840841895cf0af48a44241848242948a44aa980aa016c65a4a85845604e43eb8ae691c32a144708aa898b3379c22b8dee98ab225c47888811643198c5904c3d8112021c88d88f092170b4c4f84905920a0b4c4854b9584b2082a4b8c3ad073625c435c4b9399da33fc69c4b6996d22be48a44b8d8cce19542c4858e8e532f6c018821b0e51163e3eb858f006125c60ab8ae312e208f2255c3b509552e1e30d876296fb19943558e9896ef15f464d4b6b9dee3a9c164914896b30e7c1d987d6967719843318af084f72d0413d8b7c96170d5c90d4ae9825a293a572caa1025a26924faca09042627d2537ca6f12092b8e1788c5495b3420420f4acf87562d6255fc5290c992ae670e83ba953f164c54f4aad9d5a38fa540c2ed06e230f2537c213120d28962cc89e68047096401149db918628224dfc371226d26ae32c88c4930b011c1de409f877a2d8404f495984b62a320c7c51f152e063a47ed1a71de120460888aba8d6b1e3431ac02f22e1181e7be86b51ce90d3640887fc8143084c742409b8c1e0d5c12e82cb0142026c20880830f9221cc1a6863519161034303481184c621ca2e9c2f30ba50a2e408828b12b226ac038872d11fa2ed409381e3130923f6396807111f926ae5858fc491fb276c92084eb11f92566396807114090a2e038872d13562ed4145481180e21cb456789bf12b220445748b76902334bc038872d137e2dac4088ace86bb2ac41ae49538cba3b8a49cc58d11e924be2798566924324bc537428b95e224e4272828a8ba716542e9491f805a2e52105c591041510462c9841090d312e46a741c7838e28920c7c18f1c51209e2258cc68443064c110481d90d21a9a3b6c6251ea119b63368f0e8e9f18946a3438b8242337420c4323a04e0f2212ad2792101063e04280890a2501c6191874f1d4616140c7866700e20ed440e4071864616143a786151592063c333825507161854564858524d23b54312921315da418c1c48d63193e2ac403882a11fae4222038c62524da2ac4257854d0d120a841e8851100e20b7a1c5cab124d2155c026838b077238fc14c8387012e0b7c80182390ba9095619185850e9e185456491f3031e199c17683570e6a330c026829f0542095416f80c7243612941b882ed1ede1b3402f8d1d0b8225b23a7c3230e9e0ea40c78585079a47a4920876d1a5e209a254c6671f4212a43dc8b3a8e9f0c8c48f8ac90d2a1a4c34385d9224a063c33882db06663744713874f1c8e384413892411eb2248248fd2410ce211f448f89531ea20b4c30c9266863b170c18e4a1186b2485a231c7fb17250c8e23183a906462b8a231ca110646063c231924094230c8c338847d2481163e0ab858e91ef3ad45c6432394560c8a2dad02b2446186477643238646063c92083a90b691bce787866b140d16d66978463904e24d21e6d273170a231a191c323031e19c41e68ab10c2a44949398587170a118c5c2858724e6199c2a684af094a0bbc35c898b09a1118e7548e8a86470c8c1e6c46315c50c8e0c786670ce2183489292730b0e4114379813d079a24ec1f483ad07360fcc16d83330fae040c32d832306f20dc464586031f02441c76c8d3511ee16d2191c3231332056464549998c06141c35446f38b0e49cc892818f0cce0f341d6839b07e61f5c35886ad1c2e196c3798d370d4207920d7c191035d24ee1fb85ae926b129c1d08c59118f0ed41d08948911f14a409b81b6871749a41dc838b070e46d48af91950ba91db62c2866716761db4105481d87421f5c839420b85de082a3b6c227093209ac7468a81040e1db426683268f43129c6a191f704562e1a25acd5d1de10f363388abe831f3c4c0c783cd0a5224d492084b523fe2ed225acab9075224ea1e6c267096a44941e68d2d1d751de61d6839b0ff912d649a91251e26063c33884b50ef2223c33888c715b11de67898935224a19c41e687a114221de478a44b58a3e161c939866706b2061425a864d0f92207249aca2b031d231e1f4911e911f161c33388c7133120460968bb4896f03f415042158c2a0a820eac88f0ec5063e3388267042a075419591250c1a0e945588179073e161c1d983af04de49cc33384b70dd60c34754803109662ad40c785e50cb62bb408c8435178234d423e8ae4831f063c556430d86ae097418644b7882603d412d8031096e3b844084747a4ca24d2196c2a906fa1d1a0eac267042a2c140ea8267224a0cb41f482150b0e49cc3338e6304b61ae4552c4b3154932ee34b82a0865b099c10a8b0503aa099c10a832d160b2c1402682ca918f09bc892859907ba0fcc1fb832b079a231a4ccd2691daa0bdc25248c79b9e37b472686e519750cb689286710bca18342c3832c842b099c75d9125079a08543d0c6671c8212bc2a68ea107a20d14463421584ce3acc75d83af224a17643128f510ce23b4433c87f90f42266410a8a4b03c628b2759cebb04ce44941e68d2d8b0e3acc69642159e920854500499993363d244cc4ed19e262b6275dc7791e1d3ac61fe8eb09d6b3b6411a8a889d6716fc2b38d369d63) (ReplayFast.packedGroup 6 0x30e40028037007235046dd82a51bce0d846ba84cb1ac90a960498cab1bda019477080e1099e35d40de8cd883bb11246f440bb812632ac01a8ded00ca3b8407f8deb0ac2378c0b586cb0d9e1b4c36b87190f3e1e1c6cb81dd0846109405d41dd9dc203fc6f580e1018e43b404884851a8211240ee41ed899e35d2049c0931bce01940658c39070e0fac6968df0812703dc684807b01fa37846f6806501fe37ac07080c31872011c0498423084a37a41c48507041e451c74684f31b2e065c0dd81ed02ee041470941ed8896016c2b08f312046403438982d103d9024e07f8deb089637b40328ee108f21e6c3cc8f550f161b5c82e80f71a1243b46a080e1018e02440498193032e13cc0c5c18b1b2d061e6cb80bba2aa37a2049c0e1018e43b40488405186d019607f8deb1bde01942ad8dec80cb37bc05d8de70db23424032807b00b603fc6f5844d1dc2038406581c1012600847ab8fa50f2e101c7ae84851956108c21280fd1bd237840238df107ee116a049c06501fe37ac2268ee10a7232ac07e8de105520a946f28ddd0dbe1e6c3cc8f550dae024c7ca8de88127038406485ff0ede024c6dd81fb16aa061c13783491dee02523b7c4230712335236fcee101fe37ac0708c39090a108c2128bb11bd114e60e080ff1bd6113477080e10196101c3cd87bf090a108c2128de91f0e4222203c0351dc23db4776406580b603fc6f5844d1dc203846f985391bd20e0c212848500ca1e6c3cc876f0f16101a29ccdf31326378407e805b0dbe070407f8deb089a3b8407080cb0c3e1dbc3cd87bf090a14e42118b5b89e642223b7cee11eaa4b4a36fccab006a01ec07f8deb1dc200843648eec8db302ec6f38def0db237bc6f48383038203e46f0805b01fe37ac2268ee101c21b7c6ee90ff17f91b7e0268de901ee03fc6f580c90dbe1dbc1438b55222616ac549476f99561dbc6dd46df870603fc6f5844d1dc2431236cc1c101f2378402d80ff1bd6113477080e10db21b243698f6d0efe1e7c5fe86df090a18c46ee8381084633546f946d9838203e46f0805b01fe37ac2268ee101c230e436c84850c62108c6f98bb11bba2ff45ad8f550dbd2ec68408cd496b703dc6558ee100123bb236fcee101fe37ac22683c88db3016c07f8deb089a3b843cd87971eaa1b6489380208db303e46f080cb18720aac1528df31bba17fc21a9081083502ee6f78b5b1dc637a41c780bb1a1203e46f082ab054a37cc6ee843519a902ee6f78b5b1dc637a407f8deb089a02ec36c86df1eda1e7c7738de101fa3b9465540bb9bde2d6c7718de9071e030c05d8cab01fa378415582a51be6377466a85ff08463b3404990ed0a3a36ec6a091a503f62ec205dcee31bd202ec07f8deb089a3b840708ee50d921b4c3de879f1f713bde0cb8d969dcb00d47708eec9dc703fc6f5844d1dc23b943cd8f6d1dc6378407c80fd1a1232ac01a8eed9bc637b2772cee101fe37ac0708485084a342407c8de11dc70aac7714b5b81fe37ac5ad8d0901f23b92773cee101fe37ac07084850846159c07f8deb187218c46f9907909493b966f086311dc737cc0a78df096b737bc0e0807b01fe37ac2268ee101c23b8c3be90130f2e13cc2428423084a2d6a771c0ff03ca217a770c0ff1bd637b41f283df1956379c6f880fd029e37843188df2986f35040eec1dd1bd12d6e2b38de8932703fc31dc6311bd5116e1c48cd508360eec6ee85e90b5636e46dd445987c60b5e6f8814f1bcd07760c981971b2e044487d40ff81fe30dc7c2410182d637b207fc1011bc20aac07f8cab00aa03ec684803500f6038461c845b1bce11646f683e31bc61b2436586d116b61df436b87491bca07040dd81bd1bde365c6ba863b1b76408413b81dd05ad18ee08b80c308e60c6c5c5899288b70f9c0808de1055603fc65580fb1a1200d403d8ded02d6116c2678d750c7611546f4842f1d3e14fc247463b837a038431d445b81fe32ac6f6816b02023784155805501f6342403d80e1018e37bc2ae845b038235848098193032e13cc4ee8d969db732ac2b581671e2235026a8c6ab1d0e35443524c15982a1a62378c6650d561bc276bd16f08f93b565ed85dd24d136ae2be8e7e959b36ac31740bd9b1a0d6c5668111017a2a341d78dfc817b36341ad8acd0222021405e839f1c8102f66c6835b159a04440428d5f017a0ecc1cf803104b23b5a05ecd5f05720d6c5668d8d02223b543338185017a442276bcfbb1de13b561cf83b324e639044ac80308c0f198c40486830eba181a769c35f0d4a18641be86369da31a249354ebb8cc24702303c7550c0d3a561228e9509fd326e3318c9b0c923eda75ac0eb1ac13ace18b84d69d4317041648ea69d3b26d40968b249d1b142c8284b1188c22c4259dc65f16750ffe33583ff2391188600e917e88ef01fc23b44078c42101a745c39f00e13a1632e8e849927324c65747fd86b21bac1b8921707661ff41318259007d2e6e3338b9a8ffb0e7c3fe4e858d06476c787430d9dca3df207ac6150b0e29dc12e830d01ea2c126b6c6ab1ad928ce31a838a9217242c5194e41843608640184e298fca056a0c7c0531d8a456c10c818e9b9f03ac03643418592460c38485c106220d02153c2a721c935960878f830f1935760f98125246d353e0db81b30222430269cc5d723e534d6029804d0aad))) (q (q (ReplayFast.packedGroup 6 0x4c389426580a201920e6c0e9017506662b384d08317206407186d4828b0a8c06f4009801205141f98df0828b37ac6f68561001205141fb8df080271dfc79b83c900263daa0a2cdeb00a200241ee8cab028a062c0cc8d08831703cc0028001014e108c21a8de9089212140b3c79b1eda01b20a2ccab1bd605146f78ded00120f740028193030e34240cf8d9703761d6c38b8f4502ce062a0c3c0f3000a00d440c86cb0d9e1b5c38c80911bfe1e1c211818682cf064c65581451bde37b46f58005033e365c0dd875b0e32133c7178de6828b059c0a28d75021e2aea0e5c0051f221c64717825e828b37ac6f68009028a072c6554145828a14bc0e6800883970f7400281cb04bf379c103c3e91be1072e07781cb1d8e115c89041cd87d6135a0ccc167000a457477b88fa82f7179c6f8400982f6379c6f682071956066421181cd1bd6112c1f184790f363d547b683c90012378a0e6c005087a10bc68480ff1bd106660bd8de707c6059c0028001193e0e246f480ff1f2a34243c28771033e1c640c98d971f2206ec6f7875b15f637aa0bdc05102ce30e47e983870772108c0cc8d97039a48c401581050226043c6ba817b0b0a45d20bdc1c3070e00146bb83db16ca412c6948de901ba111c6f7829b09ea1bd4793878b02f6102419a826d207907360b38051070e0ee47e9852b250a0734015816700a23f4c1c383b9017a001412f85870b0a00fc1358d77209640f448c425f98722ad20e6c16700a23f4c1c383b90332365c01888d1017a07341b5814f1be607c42cc826506d637b400082dd01b2037415c82bd04be1d2c6ee8de5244e0cdc58d8a2684cb36ec2118de10e42342421e863a839b295c6f841999022059e00281671bd637b40cc81cd12ca059c6f585611bd9081e0008d22839b00041f28d23195506660b38df107d2379c1ee8ded1bd612e400283f7195638bc3d7856109dd062e14d8d7482cf059c000818b08ba12520c5c18b07ba059c000857f1bce37b425c8de9033237bc230849483330e0c00283428317123c0b3c00102ce379c22f922882cf0ebc1d18ded000203546f883e3027632aa080c29b1b2d03fe1f1838308a2431440c40bb9bd600841fc8df0812b00043a14093884a3a92032c3eb00e5010e7b386b4800b00040808cab000a35d40ae8f391a8100160028d4102d237b2010c00100ed00160808cab0fc2000606180c70002342407b8cab0042064c00281671db635040248a84800b000468480f71956015407c8de100ca37bc0e080ff1bd6157c021844d000a3b8407080c7012a3774049826f1b9e0cb436486cf1bca1c644ea81ef1b2e0b44667409580aa07042268bfd1eda373a049c0011a1203dc655805501f237840328def038203fc6f5855f089a001432b865901c2032461c820704ca284c1a28d971bca01f41be913e8043000468480f91bc203dc65580651bde070407f8deb089a3b8407080210e2e1c647b6885d1bba37c40498d8500d236ec01985ab050e444a049c0050002342407b8cab01f2378407f8deb00ca37bc22681c100421c6442e8ddd040e024c08c80c70192059c76d8d4105da01241328097027100860008d09012603e46f080f700ca37bc0e080ff1bd6157c00280e1018e2a6c0f5837d1bca0c6c76d400180ca37bc07f8deb0abe113477080e100f602ec24287990f2e1e7436b871903162a6c0488001007a00d40108dbb19563b3c6f082cf0129062e0cc8d410086031c0c981970315066607f8deb00ca37bc2af844d1dc2038401d819b017625e404840bb808603fc6f580cb084610948448de8808713cc05d80431b2e073468481991a82014400284f30176010c6cb81cd1a1206646a0811300ca3d7c3e741cd80ca001427980431ebe365c05d8193032a35040899296808702ec0c980ff1bd601946f7844d000a031c08e8ccb031237941a582ed039a37740218d0901ee03e46558de110ba157c1be87191db62cb2021c0050176064c08e80c703120d2c6ee807f1996379415780651bde07341528cab033635040218e0a854b03fc6f580651bde11347708035260d02ee07f8deb00ca37bc226800501c2031c2af81c1054a379405d8d750a6a1dcc38d81eb02c637b2152c0651bde03fc6f582a515360df46f080fd19563e446f642a580ca37bc0e080ff1bd6157c22687368177046418d815a812703fc6f580651bde157c07b80e11aea15ac20587171eda024a032c0ff1bd60194227844b05ae37ca049ccab1dc2373a032cded00ca02ec655816b012502ee07f8deb01fa0a946f0409380ca001465580bb012635d205dcee101763b0c3678dce8177001414d91531b2d024e18d811908e501966f280651956011c6f68065195603f46f0837d055206fc0498d0900f6001477080ff1bd6031c0618561017605a40b18d411aea133c7888de70fae016c1c08322817701ec4128b3880cb06fc0498d0900f6001477080ff1bd6038402a80351bda15840b580651bc61b243678f370efa1c6415783650f0e3cac7328d97032635d41a58290812703fc6f580f701f232ac6f0837d037e1f046f640658ac205ac7f28de2800b3b8407f8deb01c237b40498cab0176342407c8de10ac205ac00280651bc63794367837d037e44ba032c0bb1a1203fc6f580f91bc20194152c6310d4237ca002c0931956019407f8deb0186) (ReplayFast.packedGroup 6 0x2a473082e104de37746dd81f516f102466f883f700ee0242053c3dd2129024684a8d0880ef00246a0819b00ed005604880151a1102460048d410336029c03b8def0122365c2858e9e812300246a0819b00ee04240dd80910e2a3a7c7938d7c814f0ff407f80091a82066c053807681ff32ac0718ded1bd200246a08cab006e015400280ff1bd60f9403486c90d9e1ebc08087bd0efe11342ad8de9000a11942348de71be64b4c2d98d8b09e2187c33a8533070a333c3fb41019bda03fc6f5855b19560f9422680050012350401b80690da61e7c2428423211213cc6558ded1bd60f940048d41000a00dc03486c90f7a156c226853281ff00040a38df081df00246a08037000a117422f8de91c32379a03bc09504d6025465580091a8201dc0848d971bd600ec002818b084610946f483891d1a04046f740779bd600246a0803b000a37b403b838901de0254655818b1032204c21186cb04de1bb409984b9020a03fc0299019077216ac1fd41058012350401d80051bd637b403b80ef012a32ac40c86cb0dda04cc25c881304de062c21191b301fe014c80c85a5020a37841398fa71bb904163068001192103fe137808b000203fc72d8b3481df0f7c0778de680ef37b46f580091a8200ec00280011bd210940828cab02820f7403b4141800a00246a0803b1bd637b46f48425020a32ac0008705259a379a082c3e5031503fe6558dbb000a24dc6f04015886a00043b8800921d630e40008009020a37ac07f8ded086a1dc40c983891d8a01341df8615002a147c21980b317b237bc0e585871f0232ac7d4893a802b0004004804d086a0e241df8c39020a37ac6f680890ee23b140a08def0ab611340b380b30ace2f642c38cdb154a00520b3cdef001235040028c3909e605fc54b850d11a238a46ba4141886a0e24746911d228d041607f8435009a0e2422e8e9f221a0fcc6ac83bf224a125414a818e820300246a0819b0abe061a07fc4350ee243ac6b140f187be37b2077c3dd000203c403b80ee81e30f741c4800101e2159c28280ff0ed237aa07fc47107ba00241358d43008e0ee2078c3dd000210bc03b826a81df32ac07783dd01e210bc13540f19aee0e240008567178e3d7c662857f07720edc3498deb00a6437c0388b4281df0f740008ded07ca37ac74f842f0a162f1c57d40e99c5635d2048c0091a8206546f680911956029e1c4804707ea43c2048c0091a8206ec1f68deb01223e446f784cf1d3e379c27983e307a502460dd80091a8204246ba815f0e0602440bb409381e24002048c4f31d3d01960048d41000a075c0e98d751b2e065420540098012019428c80911bce024c6f48e9f08660792048c065098a024408292308127000407780910002019466f8d091bda001407f4065812637ac0328de71bda3bcc65583e3012637ac7798cab0122201c6848051000a206436486cf1e6e1ebc05384b90282043c08881011ae9029e6f680090ab20014277409380ca379c6f68091000a00041ef80930f363db40748de9014e342440c80ef9e7232aa053c435014d024e0328de70126059c6f683df089611c4028809100121564002817b195603bc0de84851a12108c40c8c9f077e1b3c1fd87af0b560a2c278417b80023ce20b3c091155503a66f683df250d024e6f38ded07be112c04880090ab200040b38389073a37a43b88d0901d2024a0b3c4c30972379c6f683df089600242ac800509de1eac3d6877f0f363e546f484d10a7e119c828908b08463424074848480cb059c0328caa82cf0414048800902ce37ac1f3914b246206cc1d7817a83670f9c22f80010925059e0b38d09020a014404880090366108c2128de9011211943fd85671be20fa43a59231201227244b141b3800a37b41f288190da61e7c367871901c602440048559090a11342248def1bd2453c3c38d9682cf37b40488005100e37ac0328cab01de0f940b381bc80cb01440008064820b00140008105021e04446ba8d97038606cc68482071ed61bf43cf81bd00ee32aa0dec091100e37ac00080a71bda00242ac80ef07ca07320d9c10f1aea04446cb81c3020a00242ac80051ed63d1438b878681230244684819f1b2e06ec0c98009000206cc21e82a5037a07767798caa837b379c2ac800501d607ac38b87191eda06f46dd8d8507c637b20decb03087a30e49558287052a37846ee8c5910b906ce0488d09033e365c0dd8193001215640028deb01e607ac38b8f6d036606f46558cd11b9d06f66f581b31bce112c0048559000a064c07980011bda0f7c0de41b3800206cc9668caa83670244684819f1b2e06ec0048559000a064c6f580f303d61c5c7b681b31b9d0736211843503ba12120d9c2651bd5024600481930ab2073465580911bd609940c3c0e3000a20640c386cf1bde1c6469940918366365c0d081cd195600246f6808501c6064c2ac8005000202441528de707c6206436586cf0dae1c640f58f91037e37bc6f284610e8a15bc6ee87751bc10a961f38e4a812300d40718c39084610ec04885650db637bc38c8f9083670734655803501c6022c004852503261564002800102da1e1c0d987170e2a1a2c7b686d7103202441ee84231bee169a135cdeb195609961f28dec839b3bcc6f58009039a00046f681930ab200141328de707be112c0dec0130fc235d2009c1bd0816)) (q (ReplayFast.packedGroup 6 0x30c01d849f159900ee00a801107ba07e401d85b107aa12841818aa90082021404380830112347c65e8e111c92390c6d680e3225a11443c28f551d861dac6c3831f1c76071497340418cce00ec2c2801503f2128457786b8807700548958ea7019e07e44b84015a16a0e94038912514ce0104532861b0afa00544fb8a4700760eb41d4839b149e198402b805d13463a0c1fe807515b6298202ec4af00e2449453386670fd6147c46881490fca05b40c28a1505d6289a02bca4714ce186c2be8a5900ae2c5424e85410116023482d816d0fbe1e8c25f81230359010685a83a500e244945338a470076199c13e83ad07522b242c2849f05920e6c52786930cc201042578b1520ee3d2c530404191ea421a00ad0b5074a01c401d912517b62ac48f98615075a0ea435c85750b0a299400a808b008238fc3f5805794ce291c58a861b078217b2020c08b048a299c52392470fc61e54215842d07fa2c54240807514c1005630a8ab123e616140388575224a0a7c1228a4f0cc2299c73f8a64802342d400a83a500e2004401dc087010600ec30a8b288077020c0438f1d00c62202008c00500221bdc00a83a500e2449485a83f5075a1d0c07e8021093200ec34386930ae6215c7118dc31c0e09d4689403b8b5e435467e8b8d047d00865588214802300541d28071224a42d424f874314ca0324065862f07d6004200ac3a9002a011475780c307362aec35c81fb03fa0e941f588d11376032c06380c90dee017424f90b50cce0ccc2528ba70c5e32cc0088ceb14ca0d9c1018d54802b199c1f585a51549004e012802b13a5004604a80099fc63962002d0b50665000600980771a12008400080550c81000600880131bd6157c07980151bd2114c0e0808100123504002803b1eae3e946b08f5d032606546cb8067002637ac07980151bd2004422981c1010200246a08005070e000485b8d748003000400980771a120134052826f0106045c8c582910062254419a834903e23e646ee403b802601dc684804d0042020c008852f0012000461c82a3007635d402b806700ca37cc15580411bc1019e0098deb1bce03c400a8de907063d540098d8b1bd501961c3904b029e11b42e280df099a196c9278155060a1f240fe82f680af004c03b8d09009a020c0088deb0abe03cc0e0852f002a00246a0800500021c5c0f581ef0326065416880a519be365c6f08285051a045c8c58463213e143a01dc2a3000200ec16f8de080830a8c00980771a12000415890f91bb900ee0048d41020e00440098deb0abe03cc0e0800505a207bc38b8f4521e5008612f83dd002601dc68480111bd6157c07981c1002a37a40028001070637b46c587851eaa1c643cd81010eb5004e0048d41002635d47158ec30d9e3bcc0338caa8027004c7798cab0042365c04281cf1bda03ac02a80151bd2004422981c101020014000855d01de051475a4021995600246a080151bd2004427a8814802700246a081930336201c6844011802a37a40048d411bde37b4008845108aa379c6f98013004232ac01b8de30d923cdc26780e8804300546f48011089202ea009cded00020f7422c8cab1be225a488540119bda00846f9801108b232ac0098077014e3422009c0211be637b4008845903b900460108df3002237940df8ded1bde00546f48081001235040008013195600dc0758de302121b2c36782a9055e1b5c38c8de1147600ec0328d090ac20a145818dea802700846f980111bca37bc00080a900ae010415482af1bc228ec1f780091a8237bc0108df3000200446f280a900ae01041578a3b03a6365c0ca81d71aea37b40028deb00ee1584684801301fe379a02bcdef00b6379c02b81ec808337bc0108df308de00446f281bf1bda00546f480810012350400280011f4a1df436b8713007634240418041012206546cb81d301be0afc6f0837d03de158403983f51bd502460df80151bd202047d286d70efa1c4c01d8d09000a1d6c0488dea807706fc0048d41000a066c03b854b012609bc1478de0804300446f281bf1bda00546f480810012350415b81051a1200ec072807700420774084c055021100860048d41020a342407280111bca0adc0df8ded1bde00546f48081004232ac02a83e31eae379c0af81ec80430f7401041059bda041409980a7195504ce00083e507c637ac6f3843d054904160088de5056e06fc6f680151bd202040048d41020a32ac02a803701d6042677f8de2820b00446f282b71bda37bc0008c3901fe379c02d81051bd611845818807087a0fd41ad816f0aca1242082c1bf002a37a40408005000203cc2b091971ac21e7c080c193039a1dc207fc3eb212902a607980e51bd63424048d07b1be1004604881dd1bde0764000809108c2190c6ee8ded002a37a404080091a820014075801107c611646f38df3099e0ac45938d74802303ac0048d41006e37bc0ec8001012211843218ddd1bda378c36586d7002234240cd808f0eea09bc6f082bd0e49004636586ed0d923dcc7b680eb0012350401b805503b2000423086431bba0d7c00a8de9000a020c581880708822c442b7826f032637cc81e82a31bc22de423b82511b7200440dd8f1a812337b46f780151bd200246a080011bd601dc07985611a12020c2208df3012232ac01b83e51bc61b243698631009a3dcc3cf8de1039a) (q (ReplayFast.packedGroup 6 0x732010c3a5025e0024785927f01a2030c0448087010a0c0c24a805d0022225c47688e5115e2334173878f080212047db87931c2a36cc21487c31cb90046008802080bb49cc50488ad00ba23c2010c071041a3c3c33580ba802b2ed4920890709d6280a004c12f00120eb41cd8667002a162c3f28020802b0eb41cd87d70cce00544624021825e0e941d483ad07361f5c010807116da1a0c3aa880f0f4e062c333858b0cb6126c0cd822701520182113c12f1562185447b832080c3199c1d6839b0fae162c32d802100c2089c8af8b99151d089e1d28071075204bc16d82b106660aba0cdc02b03160e941d6839b0fae008403080230336089c90b82310d163952113c12f09320c820cdcab10c2a29ca011c023007d062e1d6839b0fae199c1ea85d90b0a066c56f40a9824612fc57b8f7d16a101861d6839b0fae0e9409786670b0e1f944628ba704020c82010c3ad07361f5c09783a916da0e94333835f05721f94462818b00422e9c0fd825b00e2215c74d895d16de2dec4348ad48043062c1b8866705720eb41cd87d7118a1f941af812f07522db41d280611562185410c8021053201c404582450fe220243c9875d141634ac50f80a908522d32030c3710cce0eb41cd82b90fca0e94900818b0fae23141af812f07522db4113806100e248cc42b83151d362dd4710406186e2199c1d6839b05722bbc3eb835f025e0ea45b6820d00c2127c167885704f50b3e1d48e8514061d64787866b15e5062e33382b915de0eb41cd87d7118a1f941af812f0316390416d427b8fe23a6c380827b150d062e16683a916da0e9403882db1562062c74d8b7b16ea3d2c5b342b98b4a00562d08014856311f4004847d074a01c471e40098b560ccc00440118cce0f542ec83a500260e6c1d6819b0022035c35c842701861252157cd55161a04ca155ca5b014e07844c842a5a1ae44cc14c42a3827a1bdc6a7427582d63282115c22b04e90a562c684b12196349429391f70c422ad43e482f684fb196408c927904fa2622147c4a709aa2eb4269422b845604f41ed8b65094e348213ecb0102b509d6112813c84e704648ba426ba26237f2132cd1514c9097e6528db307c236c2128c5fd0c5d08fe15f8ae6844b129c2f540d3943e288451180d3143508560958eba840f1cfc50f41f5890219846c08e9b0d8a3b4a0f7c181082214ec23a860f10e61a7430241ed8aee207a0f5c35b1ba50776924841a83ab083474241cd8cc60b047e18683059a08343b38bbd053106f63318baa837732640aac1bd122a0554396891a82ab1aac0de89150376243c4838d15122e1b1c078896b1d7a2464053861102aa1e3a0e5cd430d1219fa0ddc1bb038f246c0de872d122906ee0dd8e79122506ee3328907037a1aac0e3833b16fa06ec48441c78ab24a3a0e2c525175106f60de8d2f037a24440e2891b038e01c4106890714560d5447941c79cf206f20e2c9110cc206f409780f1038a11fc73c890e838b07540dec1bd0d5607144888913025e03c426d86610ac507160de83a9216a175c48b83af12b6241c33187630c3624641e68850837b06f40e284e9075203c20e2c91b037a241c5d181088383083408441bd923633fc0de8071041a246c8638906837b246c67f89111226241c8e188f3017a0ccc16d89051c4906ee0538fc28027006c00941b38c2233b20cfc58d153d066e2c88afc8333161469c419583a227520c7c3a91269062e3088ea882f30fdc0bc41878b0e39b20c1c11f190d05fe1ee84e282f714740c141779a6e0102078c90d01e228ac51e81e7145103c64cb80f10aaa28a2078c147200a150c7a880f103c905be6a186890cf9051e0a38a4302de083403880d482df27ec7428a42828f05bc51e80d50dd62ac40b78a3d0d5a148c521865d028e44d46b9416f9452079c486416786b22edc58f91f082bf00e46ca82a682ab1b143c987d50b3615d42da414b9cee052c2db4149a4f205ca0a3ce01145105161cf872882830ccc4a54133925a29d40958aa082373efc598410b99160cf2084c3af00e1041e19989be820b1aac8f1837105da25b2080c5230af503fe238820d00ae15a207ecbaf203903c67a986650a861ac40778f75023600b488584d081df135c49285bf225103ae0968eba81d30c4c19740e392de263a067c0530b5d033617687b08177224c7e188aa81532d4c5ab40a794de2452052c39d168902561ea903119a5024e3388bd100e102461d28070811b0124088819f027101de26f86e880eb009c043801901120894308860880cf47440cc406581da36e401c8f8e80bb40fc038405985a627e2020c0590e5a010202cc05d0bce016448582db066624540b583f71961018e6e48dc506c235c202ec90b05b60ccc7134059a482010202bc5230a4a0a2a020c2db043e215c8c383331b8500ee24689da8013002401d8001060600441ee8cbd0082347c02b8e108013004401d801500122b8c333804b13763bd410e87d71d6e0c942668b0307f5010601d849f002a00240fd8970801300ec00083030022021404380790106022468f8cbd1c2239246d680e3055a00240208d871cb2070c08589e480af413440b4009802200ec24f88670002021c70882ad197a020c68f80e3010a36b40448e4924e6016485a8041001230f488d84cf106a394c72b84eb038d010606880cf019a) (ReplayFast.packedGroup 6 0xcc40398bc102a9006e1d88025012a0124002809b003a006c17b8669094e196c2c38dc71a5e029416680d500a60a2a06acb431ae5029602680490c222ac402982a08137012412e8df90c2234bc01280051562129c33480a50a4e227427b809b08223adc029887317be3d343ec869f01c62d2a052c04904ba184455880d5241e029469e83510cae345a052c04901aa332408c8657014a0e2a08cc0d503020124558852918f2184490784a70cd205cc7098141013a017a071c25d231634f41a882f506ea056a06ac669094e01245828eb701aa146c64786e105f10356024825d004a2ac425380670d12131c7288e6323ce195c052c3890241019e12e86110d7620745a383750d4227740338d1c812b3d4c002832880930014428800504ce00142538669009202544e88cc90762103c75b817a812b02540248d2f004a02942478119017a0352052c049000a0cc42948d2f004a129c0528b43127a038c7228b7503ce2f745e98401177104666978025094e19a42478d8d1abe04d41ce878c81ab34bc01284a7059a03540a9849709a103560248d2f004a02945a18dc71ae5029600284a70c2e028c6df900a812b01242948ab118f1012669780a8804b001433483ab009232a46698a0d191a025401580250d1204646ab86c704ce02a2030cfb105410126030872d00c20124132406180920ea400284a70cda2c1c4c68b3705ca3edc091812710ea2782024c005094e38343448d430bd60fa43404047804e00940cd4043805e007e3088595003d00a6308822303fe007e12d8158802b00c43e49206800b001402984a70cd2034c2d4800581a602940238043094e19a400f83a3000a048c024813507560e640308029006234bc3838ead142209d400a8dc714ca34545ea8f4b177500a6014865a80c3007c02484a70756001409a80470cd23a8c4d34049803e001402491f7044d012600f84c5000b0e8c069804700862ac425386691a860e648a888750d260eac00289410bde072a00fc01f1f8a029402485270a5208c2024c4a7098e007e024801f0c2e034c25380470cd236f48f340498092007c30b80d3014a177c69780d5091e41c43f340498cd2011c069801f0c2e0e448f3401f81a6029402380431562129c334827b00c2007400f80490aae47a42cb82af0b920ccc735406184f60182157c27b217101865588941008e129c26a84d3070e2d94253866922a2251c398806084f72ac44a080d3008e129c334815700a23e0c1dd80311d5a2a3411340e385f2038c72240a5814a034e30a80471562129c8a88f6f0b4a25040c740a59a5e011c2538669014a47dc6a182271f0642bc8b28ea30fb23ab454691e704f61a1c33e83e909aa3ebc6739151026a251c2ba8123229218640698eb9146e281213dcab1014a19a413cc6ab0d3109d65018eb9143d089e0308138814b011c0218ab1094e19a434986890a4e14a428d84c50cfe19f48a88f8303961ee436380a51a6a2ae20e5c59705b2007455640a59d7e16f42dd80131eea033203ac7c7083a11a403a404783960bbc1788047010600c41c384a7014a13541898f52814b072c17782f1008e020c01888c71a5e0e641c39095073a0ccc24785e7162e0352023c1cb05e20bb402184a7008e15147e2862306d204e2023c4a703960bbc178804700620e1c26a831300860bb40528399091e3be459580f0808f089c17782f103962ac43738139008e350a113c2f1156218544a188c6814b2ac42938617014a0ebc7b3855683970bbc1768043156247dc3498d3480eb0bbc178803107ae09e418e8e32808f1a4c11189408087010c17782f100ea1fec021865705de0bc402380750c222ac425386690c0618240438031098a0e1c6e9869b09a101d602880479ab2011c021807504ae195c1da83b11f8a184455885670c06186402983ab009a053c14582a102de2d0c1668dc71ec9011e03a805300ea01340234159974a1812023c0750762010c12b828b03963f143088ab103660a8400c84a70756011c11384d109aa056418984c11655095e558809d111d01d602182f105de195c3088ab1094e01d44a080310ff60e1c304825704ea14a49078ed1067206c417882ed037229ec778427580860bbc1788ab10c2201d44a08031070e072c1ce8fc504630a2c05441cb894e2c240e54073a12a12dc03940758086195c118927300e908c602182ef05e2231c111419f86f24762021c0431f8a45442c985870b2a34943088ab1094e21d470e8d430d12067c0ab917312820a2c01883ab0b0e41bc054419f8086129c8a884d5033e0fac5598154833700c43738138808745440cd85870c222ac42538669008625040288e12844f05545d081e11395066e09a80608283184455884a70cd22edc69e825d022202343c68b2881a33dbc061400582ae12cc80a80050cca030a002c15720620fa4012801b096600b40ab9015005600142c740618966055c269854300c1030e0ab82f100560504949406180c2006c01580c315ea04f2061c06102ae40c41f4813d07460a2c85a80a99c72240a030c02d00c22d8487b815705e219a481884b30a4e1e8475f8005015102ee65c816304e902a625982f10b922b8a030c66702ae0bc409e83af16be330a02ec66716b22e3a010cb4f15fe0622008c12f001249fc010835f24e60e9400888bf112e22bc62a8ab10c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x140c8dc40f784fe46ea06ac00b106d031600580c51072043406a88410256206a06ac00b018a03dc41c40c581aa031470b8a0301ef47f408640c581aa01f403d8e171406031452540d583c6002c03e807b107e220c89e87650e2232bc0ce91fd11650316649913c805300a445e800b108e078c70b88ea8053002c42388bd00fa01ec471802903c623ac0ce8123018a3f1446c40c58016211c03e807b023200a645e807d010201ec03f870f0e161c0476f8cb7134200a443f404f8a42440c88c88071d3e15b41238ca28053006c46c400b90d628ac014885b00161aac13f80c5009e01f404081371111013e00586ab04fe031442c866300fa02048c8404380fa02044d087b7159500a6005835901a9002e014866500fa01fc35580432492002c02791a31d0e32b41cb80f71b46028c12a8e6f101a01f403f85f70862397c6d08d9b0abe22dc169887681470de405140f78bfe391a051c07901be0c0c03e807f101a367407b80f9062e0c54402404f808600a4005804f101a49242a6908a809f4924355866500fa01ec3718e470c0217fc8a481d92282190c283809919ea340c26485d5229a33ea005c0430d5600a4332800b1c8e17fc7439149060e4502005c043014649240148665032602b40058003016a01f403d807f180209fc027850b03a614240c881b91baa23f432d8cf1022217ec003914906be38ac0ae86f51e8a1bb438b813103d238b4637886c809f4924355866500f601fc8d18e87195a07441bd91071a1a267c1878cf10cb617ec47e90b30342001c0ae815480871aac01486650086013c08f80290d5601f4040807f1b3e391c161814904fe08220a4c08100fa047c3508db71b6a1574431411f8052010c355807d010201fc8a4811f1b3e36bc72385f90e72397c6d2837d10a5047e014804301471aac332804f834a069c0a940438d561994040807b00fe343c6518e470086468c8a485090bf21ce4685404380f6020403f8d0f19461ccc0e8802b004100a6332808100f601fc05181730052010c0278d0f1946468c7438cad169e0654015811f25be09b2027d249008600a40b980a3009e20340bc90591f7605220bcc18710190526778802d0222363420c404f808600a40b9863d1d0d010e0b980a30086036c0e981d719462b5c52e404382e600a4051866500fa01ec03f8b7d00861f1c828802d210205240dc8cf719f218f4187914880871994040807b00fe343c6518ef11baa1424015865b012a1aac0cd833f0b0e239c45d81e7106100a63788173014619940149249249632d412e8043068e2032021c2cb14ee2b8483c8a328053028c03d8029000e05cc040807f1a1e328c1a4825d00fa01fc8d191490a5e1864021882d105224a44194043810201ec69340298052028c65181a306b6199413f8278805305cc051804308ce05ec1658a77082a013c0144043883a0b2c0218a770e7505ce1ad80d58cca1aac06a40a386b6199435580d503321aac0b980a306b6199403e808100fe05e40cd8529241e374c144924b1b3d066e03e807f0336072c4538c6f1115072e03e808114da26820cdc07d00fe2294637888882f30664355807d010205e445488dd112244f413f8765241e1eec4d088d482f306640b9809701460d6c137807d010235b430a8ed5033621bc2c38b6303960a1c89285dd02f2123c6b1898b194a097c6d98d990dca364a0e5ced50336161c30a866500f201bc0ac8dc12102492431481db24f1066e355807d010201fc925833f1b3d06663558173012e0274051835b0cca01e403e808100fe06dc0e5924b1b3e307c143819b033221946d588c9167e23a20cdc0790cca05cc35581cb06b6027404b81b700fa020403f819b11ba17cc47741cb812e02741ad85531c6a33a4144855106a20dcc06f419b80f20d6c04e8097036e1aac051807d010201fc9258d9f0512483c0cd41b79a7a097417a835106ea042a0cdc65f00fa020403f880922c23b7c46b89a111bd05ce3558172830f06442b3866521c2136465a80db220d05ee3f9841e82e7069c1ad866502a709fc34c41418e0232da094c07d00f632bc0ce8129120d04de8f089a0823726843d98cae823332bc44a410d8ec244f2071c5c115f1035613f90b2814b09bc04dc67100810236046891d206619e42758906811b247450140738b320102024c11b1405007e4e68b6703c62ee200dc025000a2ac433480490c22026c0a4801b0a5201cc00f810d011a06dc12b80a3050a061c90a8b9702b1023600f8ab1003614a4024861118f219a4002809b0292129c09b8135011a066c3c6825b1651007e558801b0a52012463c8669000a026c0a484a7157e323c052813503361e344ac801e814b14a40d840739562006c294804918f219a4002809b029201cc0528abf191e010c0188135036102960398ab1003614a40248c790cd2001404d8149004a095c0c389e922a2047417b8e4104b64102039c01b0cd2129c6af80bd076216a200dc049014a349400d8005004a0254334809b02922ac4039928b0c4a336c018811d191e035430883c5052a159a06ac611242a18948fd920b0bcd029604d80490036001401280a480e7006c002809b0092009403980a58cd20524253822b15720a3c2c3827d22a101ce00d8669000a012404d8149012a18440128ab10c4a4854847858d19b60a040188273156a) (ReplayFast.packedGroup 6 0xc27288c315e1023633c86750cd6080c33a866b0012281a033c21b00270ecc038400387aa000c55886670c2a0244009839b12863902001c65d049a000a004cf510c3219743b180ff1d09000e33c86710012000c05a400992aa004402040038cf2023400486750c8a19743f88fb70d8a019c00140098ce22b4c008918c8007023433c867114961394096800311722b4c004918c8007197471687a51cfa06fc15b844f01e6217c00140b58cba016405a880b1406197429b8678816f22140048ac4816b016432e86ad016a254c1bf835f1fe21e9205ac65d101619d48e4864515a21db445886b1141240b4560400380063582059c0031f9902b60018f3e81471d7476f81711d2a2fc204ad12b054901fe0e881d3234501f6332914b0d62150c7a89005062e03bc0f2407b80f629245178a0100ea01ec03e8927042a260403f8ebb12fa088455b88f880ff197c35584db0ac501f602787d11692167a03dc01b00f62d24246407b920e34bc5e28a2e80f3079c4bf4075940201ec03a807f00fa0e9450080bd00f22e444e391c3075e2e22040c73f143901fe03d807500f201fc00d8bcf0eb22efa03fca5110f6137400d8a4880eb01d452c407b80ea29645008075028e01ec020407d83aa01c203dce85041a024203cc22d1e1d01d60788a2f02aa079c52885831b4e295468a8a52809f1f4c4f6404395d2282a006c663001712047a58eb10ec5000e00588530006013c3bb87e90ff219d433c866b10ca003403a837f06be1d3c0218a0300cf158473e40438016013c3fc88530cea19ac4328003001a1ddc03a837f06be1d3c03386790c8a01ec03f8151041a0424021407590a60b4c0064067801a002c02787f90cea19ac432867900061db40468094801b002c02787f90cea19ac4328679000600343b6887709d62082006c00b009e1fe400686750cd6219400180050eda002c02787f90cf2010e43184dd10b1003602787f900163f1c4274003801a019c464800300861fe2001c0a30005010e040807b0f2210aa001c00300ce002c133808d11d221f4469804280cf019c001400d80060034033c08100fe4582006c00b04ce019c47480a3001a1fe2033c00b04ce000c504891d10fa019c42291c30085019e0058a191769010e00288d6801b385c4588d2f0085000e033800b04ce19d433c866b10ca028c006800305da002c03a8011012901d64b08d1123510036338916f1dae12a48d440038016099c33a866b10ca19c403e807f00ea000c105800d00f202b407b800b04ce0314342810c815b020403f8ecd2646386a03cc00b04ce19d43358303010201fc03c8191018a1a140868ecd1af621846ef407980fa020403d807f19ee02cc6cf400d8016099c33a866b10ca01f4040807f01b203741bb862d047206bc06a8d9e8007002c133915f0006003406c8377035d00360c8915f04da253c0158b4f064d000e8af80750016099c33a866b10ca0c0c03c82690d66000c766863d0ba9000e137800d000602dc03e80811b2636641198d070e4d01e600582670cea19ac4328303015a02e405a80b700fa020406e83770c5a1aa406a8d9910c235bc0a684cf1b6101d600582670cea19ac432807500f207ec8af8b9d1e4646545c1828701b203740d78ca301ab3b348c785d480f3002c13386750cd6219403c808100fe035434280f9032204341eb8ecd1c36338c2dd85bf0096060c47a410d8322004c25a40f9801619c403e807f01ef0ccc6ce40d5801619d4335886500fa020403d807f071a031460e8cf71b3e0a4c77a8420818b002c33a866b10ca0e34040807f032205d408e9031005a12cc76683d518963b0470d40758146002c13386750cd6219433c86710d121a3c5eb8f2300ea06440ba895f20622bbc29483d50b0a2f0a03ac68f0016099c33a866b10ca01e403e808100f601fc67b8d9f009610dc03a8ad88147002c13386750cd6219470b86b10a9241dc29288b115220f2c0c680571e4a028a04ac83109d6239a021c7b50ebe01f40408043018a44f404a40c58f6a1d7c452913d008502564d088a6808701f4040804280cf1fe4027ccf30015010e44489a1111500a609e866922d5002e429800b00862122005c0d500f601fc0f1886300160504387400b81aa01f403d800b10b232bc425400b80521abc06a800b00fa01ec70b804e808700a404a8043001603dc02180c500ce03e452581e3116503e607c88db116a079c41640f980fa020403d811a80cf198c062800b00fa020442191911081010e6978042809f013c0ce404380521aac062800b00fa020403f80430e1a1c3c3858edd0fba3b7c3ae80f9134213f427f88890a5e191c89e8e87114a186473c80670bea235a07cc0c50016210c44588cf227a04b44538fcb1162227a021c0c5001601f403d80f90086210c4458caf119d03e6005807d00f620fc4418caf1165010e00580430252077c41540439072210440d8043025620ec08688b11079013e091804e818b03140058e1701ef20e45e68882818b0314014807d00f6035407c86ab0222228c1ab80f7116632bc0968986822303540f18e1701f2035403e807b02221d4c3888caf149647f40ce41119c2e3f2c74791fd149503e606280291c2e03e450f88a106e2375a07cc0c501f2228c0f3882281f3035413f80290d5619941ab8cbf01f2078c44c40f9a436)) (q (ReplayFast.packedGroup 6 0xf742f38c5c806700d433386690dba01ac6128033006e44c409f8c0e80cb199404580610b62016c01e80350cce1a443468065043e44c4589801d03e202bc93080bb188248dc79486c901660f742f38c80817700d493080bb0cca1a3401a86910cce087c58981f1003a44c42d880b30d923ca491b8333000102ee333866507ba179c67240b38cd201ac01b813f17ed02be045868d006a1a443338065043e2c4c0f8829d0cca01842d8805b007a2fd45f38631246e2fe45fd872f0bce16fc3c483dd015d022e04581fb00a611ea021c0f90085022e01a806518ba00d40328c2500b630d40f98be9007200f49308c5b0cca01842d886670bce0f7436e86c91e5208bc91d85bf0ae2314a032c66500b601842d8803d006a199c348868d011601945fa8be70c6248e45fc8bfb0e5e179c05d85bf0f120f7415080af97de44b494f406580c2199402d808b0b6200f401a86670d221a349308065188218c46218c450bce02ec2df83dd054230ec36e86c90efe3f446088c3e80cb018404580390b6248e479486c91eb60f74032922d023d022e2d8805b007a2f946118c2d104e18c46148c310b7e30ca030c05b007a00d433386650bc22fe462e8c81188618c4642811107ba01843608c7d011604dc618408b8cce087c7d4826f1816205c7ce8cee80c3199433385e1006a498434786910d0a19a43468c4d028e4a44181904f006e09ac60a405b807a00d433386910cca1a34114805b0bc23b6462e8c8100c2022c6188299230e27cc4f8863107fd022e01a86670d221a340fc812880c3199c137821f006a317461882711899016e030805b0175019601e86670cca0f742f3926280c3018401e85c30b9632043188c8480b7018401e805b17f217045fd863117e9016e030803d00b631cc63a85c10c6231da02dc0610b6200f401a86910d1a022c2e08c8124c6016c1508c31182200e47ad806518f9022e03085b1007a199c32786650b9a179c1ee80350d221a3402d82a11822022c6168c7b00722ccc7ad408b8c6230cc63f80391eb601967fe8fd080c316c401e80350d221a3462e8c5b17d2170c2e08c5318be016c0328c0301760a6486b8c4f1b960c646288c17056e072435f806080cb00d402d8c250cce1a4433286690d1a022c150813080c3304462b405b80a64a7201ec651007a117c073403d815e016c05980af007a018408e814107e601920a3c0350d221a3414c80bb8cce1994020406587ba00d462e8c3118ea03b401c806b0d921b2c3bf8f371e521b5c896923918fa310c88680bb00c905061f380ae81770b1c618803518ba1a443468201017603ec1508c0b1b1e40840cb8c208177021c2448745183602ec14d8c20823b02bc1f3811c826f057c1819290823f00d433386910cca1a341508040823b02cc05783dd00c200d434786910d0a1a3408e8c5d186231d4076803924a61c8c60a8c7d00a2047a08ec5b124bd039e23084d0816700f4332866717f21784057865117c640547d78bea815f018433386650bce2fe46188c830166050201ec061007a02bc1f98c30815f02bc01e83f317f102be01e83dd023a00d43338665007202bc6298c6d01da01ac36887491e7a0102057c03d07e602bc638405b87e6320a01ec11d00c2199c33280f1026e28fc03080350cce19a40a08be917da2fbc154805b076e10bc21e842317e62f84228803d01ce09dc0df8f02828303c401a86670d221994334868d07c6314c1db843d0542301c13b817e826f2f9461483e3185d047608e86670cca497208ecc8301671a3c34886850d1a047402892531829019662685e900c902be5fc8039006a3174154868f0cce1a4434286690d1a06fc059845118fa30441c4842f181633840578c1481672fe401a8c5d01da02cc1f18c8282532c4c10f411f8cce19a41c4842f077d0476333866907ce3f4a030c053006a199c34886690d1a087c31a847b077e10f40304055a3ca285201ac035023a04dc34686910cca047c333864f0ca20af480e87830b9e04a435091cc806b047409b8cc70d1a1a444a1826f1f761994195811f0d0a318435386a518ca3304260862525da407463481bf252a1e0c6028055000200d4159897b04a6319a09bc6650656199c334821f184e04c607c9186823b194c332811d057a0aec190411d823e199c3328041129a4074734826f023a16c4332866907ba0f541999259253231a4631844b06c20f3c60c878102ae1b5c55d854b17ed04a6332811d8cce179c08e411f8cce19942f08665023b0ccc635411b8cd203e208cd18718190446078904b24c504360e08ee88217006c07c40938126083474286f2816b02d4133408585e63462018c181010a0d640f7826306963e0c01840ff86b2020c04b809d036e06040be810a81f303bc05a894481ef49fc3fe40f389c225ca077ca2b1cf203bc05a82671e1e1db455e40ef83aa0a2a06ec9af1d7226e206cd055215103567d38158818b081c50140b98d2641da05bc20d0295019e1bc8b9f0d4d0026004858505da3b243338067118902d6819800281370d641a6409180fa0ca2046cfb70c9614f202bc4ab001308645ca4003800634bc00180050cf2197400483af0022015c50184e7249a02dc92a8a6880af000c00481d50211002600180050135000e33c8cff011a1db435685430ada015c1068009011a19e449089071412) (q (ReplayFast.packedGroup 6 0x10046fd8f4b1495014e53b806b04fe100482d87dd0439008e1ac8615028229dc90783b507421a7c01187d8802b083402a401394ee02f41ac81850472153c009869f069e19641078254802708e40c2835904fa014c0098089072a005213fc0bd01a90056326801484fb061411c825684f7075492281be84f3119c12f42779c9e13d46d44275a0c20542139c3a9164509c60ac8209002501a61ee806880db0f7403641d987ba0762078c3e301e109b624180f084d30f94078426789b603c2132c4f30a59097e279841c84b713cc77840138a22004a12bc5130025095628a801284a7145c00942518826004a126c4170025091e2808012830b061400942398a3e004a119c51b0025089e28c801282b312bc009409b81360562038ca8100e107460288226804307440104231858a094204fc09f076d08be32a8998845b079c0e3422b83fa08a668a82008317062c25141eb96da1e92032c481038101262ec848f03de07ac03240038092000c50142219f7e072a10ecb6d0fe1080e4db89ad1382080c615420b9406287c52d8fc28413153400942079d3606fa102c1e300f1080e3af874d0e7e2b74695400380062f22100c00314c50156001805481bb000c06e401f8006007a024c003009104ce00181328153000c05441ff80063a720fec00314c907e60018ac283e3000c57241ef80062d0a0f5c00310ad07a6001893e83cb000c10241e180064a920edc003112d076600184f083af000c5a041d580062dea0e9c0031765072e0018b1c8393000c54c41c180062baa0dfc00316cd06e60018bb8836f000c46541af8006268a0d3c0031399069600189de8347000c4d2419d80062b520cdc00315ed06660018b0e832b000c5924191800629820bac003154105460018aae828b000c543410b800629fa084c00316a103e600188ae81e7000c53e40ef8006270a073c003137103660018a2681ab000c52340d3800629d2067c00313ed033600189ae818b000c50540b5800628e2052c0031429024e00189b480fb000c52740798006275a038c3711a8e15243568e1705da42740ba80cd0d9a04744b3406b8006299a02ec0870fb1014e54b8012809f0bb4040403d894e2b3c02d80a50ba5000e0858003016a19c404980408007000c0354009810233740908b7306ae048412e8108800702d43b680b50c1a49cc03c818b01e2000c3fc87b5170a0c0c2c685b10012449406788c701e600f41cf814500ba05440738a931f4e07c411b849b0ba2004c1fe8d911c3e381427f82ad25f100f602780ef06220362004c03d00e2014c01e8071016a183403c858d001206540c880d4801301c41069273031603c400188010f961fe43a68b850012034c10c8e41018a03cc03e83d71dd6134201ec0b500f200f407c41959dea3a2a01ec39d007906462d18f9f1dea039a0c6c005008103f6308829901fa0a7a0c3c50f0025060e7af80128303198c404417f81fe0b2a02bcec905da015c7b7417b90a242d47a985430d623d4418b814f09ad0166109805882f32acc482417586ae0c2a0b9c693197500ce70b8012806300cc018416780662d720afc03303d50576019834082b300cc696415380662e2a0a8c033127105360198dd2829700cc6614149806642020a3c0330ddd05060198a70826f00cc685413180662312094c033192d049e019853a823f00cc953411d80661c2208dc0330b7104660198e0e822300cc47a40c180660302086c033110d042601991b0820300cc74c40ef80661cd2073c0330fc902ee0198ab4816f00cc39540b380663a5a057c0330fdd02960198eee813700cc1c8409180663e0a045c0330d310206019865a80fb00cc32a89aa803300642e3407b80662c2432d407981f2006c035826700f601e4306858707420ed403e802b03f607f41b6815880fb0ed410e407b875e01aa03cc06b021203e203ac51d002501ae39680a501de03e400d88e080b700cc25e404f81e2036424790551795004e5178013140100de1d083b50fad004e009807b10a2013c035805b006e2a8c0f38922806f004c01b8d6d00ea079c0aa4075949608544be406b80f22f3a02dca950025013e03a83dd00fa004e00980b514b1004e52c801300d6283c02d8a008027022c5298037002629dc52c80030ff21d3401b80bd00e208340408a00802727b40208a5900061ffc36287f90e7a28bc00980b700e1004e52c800310061dec0278a2f06fe0d7c01b804124e6000c3ff86c50ff21cf40a585b7041a18640098e8b1f022d6404d86e30641022e2cc806b8082042c52c406586562ffa030c47f01e100de0aa807500ca296401b8a01024e01ac276872d03be01842ac82b516e207048bc406b80ca03e452c403780ca26a44ec84ed00d600dc3d489ce80d701842ac806513b20ad427686730ff21d344d48fc5236e048c1138fcb13650196030914b07ba0242030ca5100c226f40f0895680c329440f1899a80b7043407c40458066040201ed273170a0ed44e24037824e04ac4e740358b0e16242c583b502cd00ce019868d0d2200d4333821f008a11ec0fd8982806b00dc929811b006600d433386910cca1a3461791870dee0a8201bc0330d1e1a4433482a30d1a00d434880370542046c3338665023100de37b803380b600f401a86670cca01842d8808b00ca2fa46238c3524c2382479486c90066) (ReplayFast.packedGroup 6 0x3f2a016c02d1b8e080401186bd0f4600c40d191bf02e900c601187f10faa060476f803121a207f2018c6890d262bb46fa8df907fa14bc1238031078e0422016c053005a06fc0ce800d03a900b6062802300a600b43318049007a0ea40f7802303c609d400f403d8046014c01680490d1200f435186a70c320d7c11d82d303c6054201ec02300a62902016c05300461a5c02a82e7207e00f41228c6f009234ec016817104650156029858724e6008c00d826500aa49d407a8121049a390202ac02300a6039c0f18a1e80a7148411380b500a6031402a8521044e015c5b680230d061d5402d800901ce04b408440098b0e002433b80f480b72db435e87a30b0e3edc1718009154e042202bc0c500aa14845b686830eaa1a2402b86a706be38b40118689034605d40858e8f237203ca02bc023044e14842978e9307fa34dc30c87a5034603ac0ba4055818a008c0d782270a422db44048053014501260d2800d034d00f62c380fc80630f1c27e817100f100b6525800d03a5008e294807d0a5208e401680c500622db40118693001602fc0b680d91d72048c738905e806300b429285290a5600c401e8215038d00f60328a0280631204525402d8a560352011c6890a5e14a4353835f16da08e435e87a30046071c01681e7145900b60e382490069008e2948b6d0a4a1a4c005869703aa287c5018e2d039a054200bc0c702fa419a008c60d0017008c02e8359028200440058049000200fc1fe86570c12021c32c811905e616043bc85e4801700041ac8141007e00441fe803d00922db400b834f0062186434e80b3045600b405a87a5001500c669b822a802f00f41ac8141000200fc00b803101220e9c1d9809e805b05443d281d4802f0d64000803d16da05040298017007e098c6c7880f0f7605b427d852f0d52186405a800106b2050401e8b6d0f4a016a00bc01107fa00040248359028200fc037822a802300b4000803d00a601241ac814116da004401f85e9101e1eec27f816d010a0d441a982430cae005c30286270d3a02cc5ad402d800200f4029835902822db401f8e93101e14bc3dd84ff02da015402b802d0b26180c30c805d01060e7c0f787628107098c04386b880bb00040204057807a2db402983591d2614bc40787bb09fe05b40438057068a1f2435386890c99015e01e8b6d0002014c1ac81411d2614bc40787bb09fe05b402a87f10d8a202402481fd002200fc1a7805701661a7469b8603040215d402e8083033219bc0ce408383fa020c052866f01a5020e2af8e7c80bb05440f68a0280af0d640a0803d0002014c5b6880f0f7613fc0b6834f1d2614bc02a803f00ae1a24351861916da1fc4362805b03d609ea02dc1e50ec5015e045869d02ed0156024800106b2050401f826304c2021c36086010d521a8c1ba83450d1202040a480571b12193402a4057881a037c04c81150369015606b80bb0361014e24e807c80930004020800106b2050401f921504c609843128aed0022482c029804925022152029c38f007e163430e83b3021900f60008359028200fc01e921515da000401f858d06b21b9c2949151094e0bd41a5864d071202da01ec3590282000401f81fd00a600f411481510cc60ebc005c00b039100f61ac814100a6004401e82010322198c36187e9016a39f41d4826c807b000401f83590dce16641098001094e00f4198805b0bbe3742029c3590282280c01ac22d0339004600882ed000245442ba8035146e0802008c3590282000401f8b6d00a6451430c80550fe21b1402b801103de18ca02bc359028200041b88053007e0f445b687f10faa07f4868820080ab0d6494182ed09f2322c50885ff0282098407b80990122402c243809e80a70d640a08b6d0002014c045921b030a2844122816d007e14bc34d805501ee080405f8175145a066c16980a080ab0dc411780bf009e05d40cd858715060802029c359243606140b686890a5246e429780bf00f9008e0c2823904e1003e0418d0480030004007896b04010006007826f06b2064c03586111bf205fc540825d01fe02542f08cd7065600047088d1f055a07dc6048ecf1979005620086630d7a203c4048edd0f761f142f68e890c8e19241228e8105f605b410683511f2e2a22009c46904bd003e1ac8615018a02f453b80130046014c00a800f05da46e4508914509f2091402a81fd0c562b2402b8091193e3b4202ac6190cc62ddc035400f865600541ac80530c2a031453b806b001e032c06d8cc705320a841228259013a017402a81fc80bf123c02f405d817a18543158ac924160e1c02e905480ab198c6d5400f802a0d6430a8055001e0a8202ac6150026008c00a805514ee02f412f835900a6050404e8097092a037c0be83750e820e6c02fc1ef04ee3912007c3590c2a0054009802300aa2a2453b80bd04be0504062806b059a39ec007810702620d7c02f41318cc6081c16084011ce6075202fc0bd0c2a1a9c354805f13621614564814a820f003c1ac801300460d141a58b810d4d01561ac814104c20dcc14c82bf0d5100561ac86150282031402a826106de005202ac21b04320d6402980c500aa161400a82ed0261015610c820d018a08f4083805480a718544a1402386b21b9c1ac86150a5e0504062866314ee01ac05e802300a607f410781b903a647740c58266841f)))) (q (q (ReplayFast.packedGroup 6 0x304c11f8e69203a0b7c64a8007165e03844ba816b0d9e1d1c3d7920d03b100a60008017003e34fc011826f0bb6004c33d8029192a03b401c89750d921b2c7b98f290e3e00b46a28ed904822da46a48315046a36e42f48966805b0a9c7df8e66805300041668017003e008c69f85db0026304c0148d4506520c0c15386f7024a001a014ced90dee0a5a011c001002e007c2ee8d67000a0b6c6a6890b043e34fc4f382d313c614c40bd91f8803f42d400040179ad2359c00b8d5b01e21be464a401b8b5634c200bc001002e004c6b4867b11fd005e00280011ad2170c6a285d70b62005c64a814f1ad60e1c60983bd23be0edc0268d3f0846001c6ae90991a9a1c9c16d86d704de1fd200bc001070e04ec065874b0bae00144c24015825e0002009cf53000100460bd8000801b0014245400b81762aea004c2db156605e40538063194d000600280010189000e12884448003002435680010006011400d40038006071c00584ad01ce077c0eb400b945a077c03c40038012071c03e80010d5a04040018663095a042c5d581d68013071c03e800b00220022005c1c700fa04ac04684df034a077c0ea400982563ae40958a1f09be0232001c12714bd000600280d5002600045b6800300120b9c7db800b09021fc4362879316fe01ac0068201125600ec34386930d2a1844769860703e1004e5b68003001612043f8879300262dfc035401380022db400186bd1dba002439f800d040200ec10986110289002e0008009001628b425681c68017000400482e7001607a47db400b8412008c0018481000200241738b6d0fe21e4c0058fb70246004c0b6825707fa39c4214401380022db435e8edd00121cfc10688090eba1fc43628e7518de0d7c76982450d5218643ab863702ea0b344f5400b8012000c21f81c6801300d4001c009000601ac0c880330016080443c80d480171ab400081c50016070475c8005002d002e35681c500660004035800b03fa004c06286150fe240fc3c98ac900c22dfa009c6630189002e01984010002186c82d87dd0f1e1fc4066863f1d2100260018191000200240058eb9000a04ca005c00900661ab403580010496198c3c78c6f16421a0c38087dd06be1d547f88e890be206dc0df840306c632dc1088efc80130674019806b03821004000833503f2034c3568e470012312400982790d4500266a5902f1c59000e0c880c50d5a000c1378005156200b40a640038006280c039820100a641da001c191016a06f406740018002006c06c400180120364002800100d6002c00181e906ae485c1228371018a326c30c82090d51000e00080c50016005400191b302b208242684003800200cc00180c50cc61a0c3aa880f0e22007c02181e103fe01e410491e5041a05640c3825306ae1a4c34481f50d4e0b341a48298803f00040628357003e00a4077819905ca056410482ff030e094c10686890d4e1a4c0b68349237a32ba014cfcb03c6024a00fcfcb0329002e000806b001600a4200801e80530004062803100520052018c35724422c2a014c00100060314331803100520314331880f0f2a2dfc2ad91dc805300a45254031901e1eec1e3800300530814516400b800203140358071001618541008879002b005c110400b800201c41ab806b0182002c06283571ea2186400a400b8062072a004c26f0c2203640628357000a002401680c08013184400580c51bf2198c54086830eaa002410080d503fa15dc06286630fe2000c2408028807734547a58b1903f900a63ea86c50b3a267431c40118022000401f40259736088a00dc01b002200fc05c800a80370314002807d03d23aea00bc1d3025a069a002c03b000a006c02040058076001419780250076071c00b8fc5075e07bc2478d5302d2393200bc01b002e16b42d285ab0b02454200bc017075e00ec0e38025000a0cc4697848f03de360c0b18e4c802f00ec0028029075e00f400d800b002e3c4201ec10f076a04e2014c3af00760ed40238d1101d200a4002810f0d16009401d803d03423c4423982250976060c497805e807b00a45588123004a00ec14880ab1a5e09cc0f7803d01ba065c6d440478076001401486951f1a043c01288d11c6100a61d783b5000a3e3408784c511a23c4406381cf0052006c832402580760ea401280408077001442840379a0232241348b92800b00dc002803b0752175c48f84a7076a0e842d08949004e424c03d8f52800b00ec01b8005094e19f40b786870d121a2c2c083a123ee011c7b7818e806f00dc1da803a806f00ec2538049009e20bc01b80d1118d013e0248fc50151012601d84a70092044c7b780c3009300ec1e68139000a24c401d8123074225240ed8eb901f100ee00284a700921a4c34485210a5208cc293818d0cfe014415586ff007615d4027808080a3012429085291515013e32b82ed00f624bc09b4049809228140028d431a5e048c18089e714b6079c0534049894e06346a18a370aea013c2bc81d100a22824426804880a328dc3248d430246063400284a70aea013c17e87510faa15e402a867f0cfa0144024807b010e02240a7860a80ab129c51b8575009e15e40c68d43000a4a24024805193ea167a024c13500a2001425389c508ea0c241c48399026e1a1c37d403d83de123c68d401180220172018c0c500462db4341875503d2) (ReplayFast.packedGroup 5 0xae0aa8011132900a64f982d31469006e54189fc802f00444f7804d14610036006801d1df1000e03a8002801b007c00685e3004600c401580c7003600a400b8315015d00c601580c7003600a400e802711a20102014c15b065206ea00dc01f005e003406380c90056009c00e8029000a178c46880230026044409f815904b600fc00d854724d200c41ae808b0886040c01b82cd05b644545948967048a0d7c18b8203156624cc6d58900807f031c015802f003a009c00680290bc62344088815904b6001409f8023002203ec24781ad009e0d7421c808a806b27fc3ed8a78806302f404c82db0205003600f8027005600744468029046e00c4009800d0baa1a847594031805208dc00e802f004e1f5c015888d064e02042658032801b032c064802f004e0074006910b007e00d43e4809a801b16fc01a802d07b20c3c04d4007801a008c0188007000a002e1c985a10015013e30985e2801b003402780050022333402a8057145a014c5184057800a013c4bb800d000e004c0c08fbf00923edc3b18edf05aa0b4432582e90c3200d4016852f04123ebc74984fb193a11540e180ac80ab333400889ff1406014e26f8154809f001402740518022285c0f38a1e809f001c860810f004600c41f89030800308fc000404d91820002024c89b0001011e03f8000808b01dc000404383ba0002020c105000100fe6a88000807b2df4000403b948a000201cc6c7000100d674380008067468c000402da2920002011c6ab0001005e7558000801b000485a8001002e001c00985db004600a40168319001a00cc0aa400d8576003411e40339c6e05946bf402d9c0605ac0aa40238002176c2ee8017004600b48669068805b281c5028a4d0285008e009803903e6008c38e871f1e521b2c4ba80b1208d008e0f98039002e00b40118216805b005c85e402384de0b6c54e4017800203b400b8023007207cc4ba86c90d963ca438f801f0bba00cc02c802c8067085c137890a804700140038155004609ac6fe85a5017500c633e800080530ca4009402382d6376a00bc005000e122c003801702aa2aec08781611af1005e0008b690002001c0098329022a0c4418a811d2291001e0008029002e007c2ed80231a8a001c1fb8c9480472dac0004007800e35340768029004609bc00f8d67002e304c01980350062352201ac1fb1b9900ce0b5806c806307dc3648f731e52093c5c39236800f0004014802304de005c00f85db0bba359c7dd8281051a3b2c6a480071a8a07dc156823f226239a40728c95165e05ac03486c90d963dcc36b8f99011e0cd40c98189172500a60148001002e3534011826f1ace)) (q (ReplayFast.packedGroup 4 0x4622000c0090046001409e800b0072000400183710082284435d82310059000e09180031d7201440aa4003800e0044002800b002a082c000813d0246007c01180170a56051c0d4800d0c1e0fcc0014017800e004400580150416002c00a8907000a28144ff8045003629aa006c90716761af43d18fb513fd001e0008005001600541358b3b004600e409e80110246184401e835b02be06ac0b981b3053e0b34663894d048a001c00b8231005a0d7c00c8a031d36003200cc30d0582287c2408b3c802f001409e803d0002008c0af82392332002c00a826b035605cc6638d890c22180c30c8005027a0004011815f0016005413581ab02e60b3459d87ec80030014005801504d6008c01c9199027a122c004859702ce0104438833f002e00f41ad829700860a7c00080190042259a00bc00b002a008c01c80051676048c0aa8017003a01244fc8a2d13ce11aa00ecb3b0d7a1f340aa802912161f6c0a18a2509be0234018400b800a002c00f4019a03a4712006c481158d00260158013000a0c5401f801f005a038c0578033023e0064245802705920f0c0068015004600bc00e8ea106320fcc1df8101001100fe011819e806f000480e81ac8033004c37b8019006e0c5432a80330a1206b42459199025100de009831502ba00b2018c2d313c5) (q (ReplayFast.packedGroup 2 0x8c55983170d6e001c01d802d006e06b430c8009001a001402884ad006900360d6828306b6003c34991928013004c18b803306260022005c0111406079c4fc40098096055c0a98024800f004c0238003062e045c6ec80328007002400f802305da0dc48dc804100ce00ec01683270caa046c118900f1422) (ReplayFast.packedGroup 0 0x9832902aa002c015801f0df2004c000882f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32228 : (runProg 6 (evenMask 217) (s32228,get4 s32228 0) p32228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h98 h107 h108 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6053,Z1879,Z1879⟩,⟨Z2764,Z7622,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5235 u96 96),Z1103,Z1103⟩,⟨(R u56 Z2044 56),(R Z6682 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u71 Z370 71),(R Z4747 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2323,(R Z6928 u108 108),Z2323,Z2323⟩,Z3443⟩,⟨⟨Z631,(R Z4879 u76 76),Z631,Z631⟩,⟨Z1659,Z5656,Z1659,Z1659⟩,⟨(R u57 Z2524 57),(R Z7251 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3983 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z5109 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,(R Z6286 u52 52),Z1923,Z1923⟩,⟨Z2838,(R Z7691 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z292,Z4343,Z292,Z292⟩,⟨Z1128,Z5275,Z1128,Z1128⟩,⟨(R u57 Z2093 57),(R Z6762 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 Z3257 127)⟩,⟨⟨Z436,(R Z4774 u76 76),Z436,Z436⟩,⟨(R Z1389 u123 123),Z5467,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2386 126),Z7003,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩,⟨⟨Z684,(R (R Z4917 u20 20) u84 84),Z684,Z684⟩,⟨(R u98 Z1746 98),Z5691,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2589 98),Z7338,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z5134 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,Z6430,Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R (R Z7750 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4485,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5327 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u34 34) u46 46),Z6863,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,Z3328⟩,⟨⟨(R Z491 u90 90),(R Z4801 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5519 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),(R Z7097 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3534⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4986 u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u98 Z1764 98),Z5766,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2646,(R Z7510 u52 52),Z2646,Z2646⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R (R Z5176 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R Z6534 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7784,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,Z4641,Z334,Z334⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5361 u90 90),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2256,Z6892,Z2256,Z2256⟩,Z3382⟩,⟨⟨(R u16 Z551 16),(R Z4839 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1554,(R Z5592 u96 96),Z1554,Z1554⟩,⟨(R u16 Z2472 16),Z7160,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3593⟩,⟨⟨(R u16 Z771 16),Z5045,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7578 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z6077,Z1895,Z1895⟩,⟨(R Z2770 u125 125),Z7637,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨Z2067,Z6715,Z2067,Z2067⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5413 u90 90),Z1359,Z1359⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,Z3449⟩,⟨⟨Z646,(R Z4885 u76 76),Z646,Z646⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5664,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2541 121),Z7259,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4007 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R (R Z5115 u20 20) u84 84) u96 96),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z6374,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),Z7699,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z296,Z4399,Z296,Z296⟩,⟨(R u7 Z1137 7),Z5292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z453,(R Z4779 u76 76),Z453,Z453⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5486,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2393 126),Z7024,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨Z695,(R Z4944 u90 90),Z695,Z695⟩,⟨(R u98 Z1752 98),Z5700,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2599,(R Z7357 u28 28),Z2599,Z2599⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4123 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R (R Z5149 u20 20) u84 84),Z1030,Z1030⟩,⟨(R u7 Z1981 7),Z6469,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4539,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5342 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2226 107),Z6871,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3351⟩,⟨⟨Z514,(R Z4807 u76 76),Z514,Z514⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨(R u127 Z2437 127),Z7113,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),Z4995,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),Z5772,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,Z7517,Z2655,Z2655⟩,Z3759⟩⟩,⟨⟨⟨Z163,(R (R Z4176 u20 20) u84 84),Z163,Z163⟩,⟨Z1073,(R Z5196 u90 90),Z1073,Z1073⟩,⟨(R u71 Z2019 71),(R Z6550 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7825 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4659,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R Z5369 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,(R Z6897 u108 108),Z2260,Z2260⟩,Z3388⟩,⟨⟨(R u16 Z559 16),(R Z4847 u76 76),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R Z1577 u63 63),(R Z5610 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2501 u108 108),(R Z7165 u52 52),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3606⟩,⟨⟨(R u16 Z779 16),(R (R Z5061 u20 20) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u98 Z1847 98),Z5986,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2719,(R Z7591 u28 28),Z2719,Z2719⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R (R Z5095 u20 20) u84 84),Z881,Z881⟩,⟨Z1903,(R Z6130 u28 28),Z1903,Z1903⟩,⟨(R u126 Z2807 126),(R (R Z7650 u28 28) u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,(R Z4291 u90 90),Z269,Z269⟩,⟨Z1118,Z5252,Z1118,Z1118⟩,⟨Z2078,(R Z6738 u28 28),Z2078,Z2078⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z5443,Z1369,Z1369⟩,⟨(R Z2344 u125 125),(R Z6980 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3456⟩,⟨⟨Z651,(R (R Z4904 u20 20) u84 84),Z651,Z651⟩,⟨(R u65 Z1700 65),Z5680,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R Z7288 u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4027 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R Z6394 u52 52),Z1954,Z1954⟩,⟨(R u56 Z2888 56),Z7720,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4427 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5315 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3317⟩,⟨⟨Z461,(R (R Z4788 u76 76) u90 90),Z461,Z461⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5492,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2403,Z7047,Z2403,Z2403⟩,Z3517⟩,⟨⟨(R Z701 u80 80),Z4956,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u98 Z1756 98),Z5713,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2613,Z7377,Z2613,Z2613⟩,Z3732⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1047,(R (R Z5165 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z6498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4561,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R (R Z5347 u90 90) u96 96),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z6879 u52 52) u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3357⟩,⟨⟨(R Z519 u43 43),(R Z4822 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1497 u125 125),Z5549,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2441 127),(R Z7131 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3568⟩,⟨⟨(R u71 Z745 71),Z5014,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),Z5818,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2663 u123 123),(R (R Z7529 u28 28) u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3776⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4213,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1077,(R Z5201 u90 90),Z1077,Z1077⟩,⟨Z2030,(R Z6594 u52 52),Z2030,Z2030⟩,⟨Z3071,(R (R Z7838 u52 52) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4716,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1277 121),(R Z5376 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u43 43),Z6905,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3417⟩,⟨⟨Z609,(R Z4860 u76 76),Z609,Z609⟩,⟨(R u127 Z1592 127),(R Z5626 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2505 u80 80) u108 108),Z7204,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3611⟩,⟨⟨Z811,(R (R Z5067 u20 20) u84 84),Z811,Z811⟩,⟨Z1854,Z6005,Z1854,Z1854⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7595 u28 28) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3903 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5103 u20 20) u84 84),Z897,Z897⟩,⟨Z1919,(R Z6194 u28 28),Z1919,Z1919⟩,⟨Z2825,Z7675,Z2825,Z2825⟩⟩,⟨⟨Z288,(R Z4319 u96 96),Z288,Z288⟩,⟨Z1124,Z5266,Z1124,Z1124⟩,⟨(R Z2082 u120 120),(R Z6754 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R Z6995 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨Z657,(R (R Z4911 u20 20) u84 84),Z657,Z657⟩,⟨(R u98 Z1740 98),Z5685,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2560,Z7326,Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R (R (R Z5125 u20 20) u84 84) u96 96),Z961,Z961⟩,⟨(R u98 Z1961 98),(R Z6410 u28 28),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7735 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4444 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R Z5320 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z6843 u28 28),Z2136,Z2136⟩,Z3322⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1464,Z5499,Z1464,Z1464⟩,⟨(R Z2425 u63 63),Z7063,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3524⟩,⟨⟨Z705,Z4977,Z705,Z705⟩,⟨(R u98 Z1760 98),Z5736,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2640,(R Z7386 u52 52),Z2640,Z2640⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4151 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5170 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6513,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5353 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6888,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3375⟩,⟨⟨(R u107 Z538 107),(R (R Z4832 u76 76) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1536 126),(R Z5587 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z7152,Z2454,Z2454⟩,Z3574⟩,⟨⟨(R u71 Z751 71),Z5034,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),Z5841,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2695,(R Z7553 u108 108),Z2695,Z2695⟩,Z3783⟩⟩,⟨⟨⟨Z194,Z4228,Z194,Z194⟩,⟨(R Z1097 u30 30),Z5214,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2036 56),Z6653,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4743 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1296,(R Z5390 u90 90),Z1296,Z1296⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6922 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z623,(R Z4864 u76 76),Z623,Z623⟩,⟨(R u127 Z1598 127),(R Z5634 u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2512 57),Z7222,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5075 u20 20) u84 84) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1863,(R Z6022 u52 52),Z1863,Z1863⟩,⟨Z2749,Z7618,Z2749,Z2749⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨(R Z2766 u125 125),(R Z7623 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4263 u90 90) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1104,(R Z5237 u96 96),Z1104,Z1104⟩,⟨(R u56 Z2047 56),(R (R Z6694 u52 52) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z386 u80 80),(R Z4749 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1341,(R Z5399 u90 90),Z1341,Z1341⟩,⟨Z2325,Z6931,Z2325,Z2325⟩,Z3445⟩,⟨⟨Z632,(R Z4881 u76 76),Z632,Z632⟩,⟨(R u1 Z1672 1),Z5658,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),(R Z7252 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3995 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5110 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R Z2851 u63 63),(R Z7692 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z293,(R Z4371 u96 96),Z293,Z293⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6767,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z440,(R Z4776 u76 76),Z440,Z440⟩,⟨(R Z1390 u123 123),Z5469,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2388 126),Z7016,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3495⟩,⟨⟨Z685,(R (R Z4919 u20 20) u84 84),Z685,Z685⟩,⟨(R u98 Z1749 98),Z5693,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2590,Z7340,Z2590,Z2590⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5136 u20 20) u84 84),Z969,Z969⟩,⟨(R u98 Z1968 98),(R Z6442 u52 52),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2940 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4487,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5338 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2171 98),(R Z6867 u52 52),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3331⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4802 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1475,Z5522,Z1475,Z1475⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7101,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z4989 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨Z2649,(R Z7512 u28 28),Z2649,Z2649⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4163 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R (R Z5181 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R Z6542 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7785 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5363 u90 90),Z1235,Z1235⟩,⟨Z2257,Z6894,Z2257,Z2257⟩,Z3384⟩,⟨⟨(R u16 Z553 16),(R Z4841 u76 76),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1555,(R Z5596 u96 96),Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7161 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3594⟩,⟨⟨(R u16 Z774 16),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1827,Z5958,Z1827,Z1827⟩,⟨(R (R Z2715 u84 84) u120 120),Z7582,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z5086 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1897,(R Z6094 u52 52),Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R Z7641 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,(R Z4283 u90 90),Z247,Z247⟩,⟨Z1113,Z5248,Z1113,Z1113⟩,⟨Z2069,Z6725,Z2069,Z2069⟩,(R u126 Z3203 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5433 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,Z3451⟩,⟨⟨Z647,(R Z4887 u76 76),Z647,Z647⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5665,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2542 121),Z7278,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4011 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R (R Z5116 u20 20) u84 84) u96 96),Z935,Z935⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6377,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u127 Z2868 127),Z7712,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z298,Z4404,Z298,Z298⟩,⟨(R u7 Z1139 7),Z5293,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6808 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z456,(R Z4780 u76 76),Z456,Z456⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5488,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2394 126),(R Z7025 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨Z696,(R Z4946 u90 90),Z696,Z696⟩,⟨(R u98 Z1753 98),Z5703,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u98 Z2602 98),(R (R Z7358 u28 28) u108 108),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5150 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z6470,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z7758 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4545,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5344 u90 90) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2228 107),Z6873,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3352⟩,⟨⟨(R Z515 u43 43),(R Z4809 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1490,Z5530,Z1490,Z1490⟩,⟨(R u107 Z2438 107),Z7122,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3563⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z5777,Z1788,Z1788⟩,⟨Z2658,(R Z7520 u52 52),Z2658,Z2658⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4183 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1074,(R Z5197 u90 90),Z1074,Z1074⟩,⟨(R u71 Z2021 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R (R Z7828 u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4667,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1248 57),(R Z5371 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6898,Z2261,Z2261⟩,Z3390⟩,⟨⟨(R u16 Z564 16),(R Z4849 u76 76),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R Z1578 u63 63),(R Z5611 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2502 u80 80) u108 108),Z7166,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3608⟩,⟨⟨(R u16 Z780 16),(R (R Z5063 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u98 Z1848 98),(R Z5990 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2735,(R Z7592 u28 28),Z2735,Z2735⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R Z5097 u20 20) u84 84),Z882,Z882⟩,⟨Z1905,Z6149,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z7654,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,(R Z4296 u90 90),Z270,Z270⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨(R Z2079 u120 120),Z6742,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5444,Z1370,Z1370⟩,⟨(R Z2345 u125 125),(R Z6982 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩,⟨⟨Z652,(R (R (R Z4905 u20 20) u84 84) u90 90),Z652,Z652⟩,⟨(R u65 Z1701 65),Z5681,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7314,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4035 u76 76),Z35,Z35⟩,⟨Z943,(R (R (R Z5121 u20 20) u84 84) u96 96),Z943,Z943⟩,⟨(R u98 Z1955 98),Z6398,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7721 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4431 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5316 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6833,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3318⟩,⟨⟨Z462,(R (R Z4789 u76 76) u90 90),Z462,Z462⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5494,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z7049 u108 108),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3519⟩,⟨⟨(R Z702 u80 80),Z4958,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u98 Z1757 98),Z5715,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2630,Z7383,Z2630,Z2630⟩,Z3733⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1049,(R (R Z5166 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4563,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1197 56),(R (R Z5348 u90 90) u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6884,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3359⟩,⟨⟨Z531,(R (R Z4826 u76 76) u96 96),Z531,Z531⟩,⟨(R Z1498 u125 125),Z5564,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2443 127),(R Z7132 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3569⟩,⟨⟨(R u71 Z746 71),Z5015,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1796 107),Z5821,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2664 u123 123),Z7533,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3778⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4215,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R Z5204 u90 90),Z1079,Z1079⟩,⟨Z2032,Z6634,Z2032,Z2032⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7844 u52 52) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1279 121),(R Z5377 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,Z3422⟩,⟨⟨Z615,(R Z4861 u76 76),Z615,Z615⟩,⟨(R u127 Z1594 127),(R Z5627 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2506 u80 80) u108 108),Z7209,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5068 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1856 98),Z6006,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7596 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R Z5104 u20 20) u84 84),Z909,Z909⟩,⟨Z1920,(R Z6226 u52 52),Z1920,Z1920⟩,⟨(R u56 Z2826 56),(R Z7676 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z289,Z4329,Z289,Z289⟩,⟨Z1125,Z5270,Z1125,Z1125⟩,⟨Z2083,Z6758,Z2083,Z2083⟩,(R u127 Z3245 127)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5454,Z1379,Z1379⟩,⟨(R u126 Z2380 126),(R Z6996 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3475⟩,⟨⟨(R u16 Z663 16),(R (R Z4913 u20 20) u84 84),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u98 Z1741 98),Z5687,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),Z7332,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z5128 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1962 98),Z6422,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2933 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4447 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5321 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z6844 u28 28) u108 108),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,Z3323⟩,⟨⟨(R Z488 u76 76),(R (R Z4794 u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5509 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7064 u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3525⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4979 u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u98 Z1761 98),Z5741,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2642,(R Z7491 u28 28),Z2642,Z2642⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4159 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z5172 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6514,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7776,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4623,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5355 u90 90),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2253,Z6889,Z2253,Z2253⟩,Z3376⟩,⟨⟨(R Z540 u76 76),(R (R Z4834 u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5588 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z7153,Z2459,Z2459⟩,Z3575⟩,⟨⟨(R Z754 u80 80),Z5036,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨Z2700,(R Z7557 u108 108),Z2700,Z2700⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5215,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2038 56),Z6654,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3115⟩,⟨⟨(R u71 Z364 71),(R Z4744 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6925,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z625,(R Z4866 u76 76),Z625,Z625⟩,⟨(R Z1600 u96 96),(R Z5636 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2515 57),Z7232,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u108 108),Z6026,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2757,(R Z7619 u108 108),Z2757,Z2757⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨(R Z2767 u125 125),(R (R Z7628 u52 52) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4264 u90 90) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5241 u96 96),Z1105,Z1105⟩,⟨Z2052,(R Z6710 u52 52),Z2052,Z2052⟩,(R u126 Z3200 126)⟩,⟨⟨Z387,(R (R (R Z4751 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨Z1352,(R Z5401 u90 90),Z1352,Z1352⟩,⟨Z2330,Z6953,Z2330,Z2330⟩,Z3446⟩,⟨⟨Z635,(R Z4883 u76 76),Z635,Z635⟩,⟨(R u1 Z1674 1),Z5659,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3997 u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z5111 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z6358,Z1928,Z1928⟩,⟨(R u127 Z2862 127),(R (R Z7693 u28 28) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z294,Z4383,Z294,Z294⟩,⟨(R u7 Z1132 7),Z5287,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z6773,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z446,(R Z4777 u76 76),Z446,Z446⟩,⟨(R Z1391 u123 123),Z5471,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2390 126),Z7022,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498⟩,⟨⟨Z686,Z4935,Z686,Z686⟩,⟨(R u98 Z1750 98),Z5694,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2596 98),Z7347,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5141 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1974,Z6446,Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R Z7754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4488,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z5340 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2180 98),Z6869,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3335⟩,⟨⟨Z493,(R Z4805 u76 76),Z493,Z493⟩,⟨Z1484,Z5525,Z1484,Z1484⟩,⟨(R u107 Z2434 107),Z7102,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),Z4991,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,Z5769,Z1766,Z1766⟩,⟨Z2651,Z7515,Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R (R Z4171 u20 20) u84 84),Z141,Z141⟩,⟨Z1070,(R (R Z5185 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R Z6545 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7786,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4644,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1239 57),(R Z5365 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6895,Z2258,Z2258⟩,Z3385⟩,⟨⟨Z555,(R Z4842 u76 76),Z555,Z555⟩,⟨Z1558,(R Z5598 u96 96),Z1558,Z1558⟩,⟨Z2482,Z7162,Z2482,Z2482⟩,Z3595⟩,⟨⟨(R u16 Z775 16),(R (R Z5059 u20 20) u84 84),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7588 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5092 u20 20) u84 84),Z864,Z864⟩,⟨Z1900,Z6114,Z1900,Z1900⟩,⟨(R u126 Z2803 126),(R Z7646 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z267,(R Z4286 u90 90),Z267,Z267⟩,⟨Z1114,Z5250,Z1114,Z1114⟩,⟨Z2074,Z6731,Z2074,Z2074⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),(R Z5437 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R Z6972 u28 28),Z2339,Z2339⟩,Z3454⟩,⟨⟨Z649,(R Z4892 u76 76),Z649,Z649⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5666,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2544 121),(R Z7279 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4019 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z6382,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z7718,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4408,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5294,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6812,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z459,(R Z4782 u76 76),Z459,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5489,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2396,Z7026,Z2396,Z2396⟩,Z3505⟩,⟨⟨(R Z699 u80 80),(R Z4947 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u98 Z1754 98),Z5709,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2605 98),(R (R Z7360 u28 28) u52 52),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3727⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1044,(R (R Z5153 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z6486 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7759 u28 28) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4548,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5345 u90 90) u96 96),Z1182,Z1182⟩,⟨(R u107 Z2230 107),(R Z6874 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3353⟩,⟨⟨(R Z517 u43 43),(R Z4818 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1495 u125 125),Z5540,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7123,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3564⟩,⟨⟨(R u7 Z725 7),Z5010,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),Z5784,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2660 u123 123),(R Z7525 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3763⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4199,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1075,(R Z5198 u90 90),Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z6574,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7833 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4668,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z5374 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2262,(R Z6899 u52 52),Z2262,Z2262⟩,Z3413⟩,⟨⟨Z599,(R Z4852 u76 76),Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z5613 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7176,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3609⟩,⟨⟨(R u16 Z782 16),(R (R Z5065 u20 20) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7593 u28 28) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z5100 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1909,(R Z6162 u52 52),Z1909,Z1909⟩,⟨(R u126 Z2816 126),Z7673,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z271,(R Z4307 u90 90),Z271,Z271⟩,⟨Z1121,Z5263,Z1121,Z1121⟩,⟨(R Z2080 u120 120),Z6743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5447,Z1372,Z1372⟩,⟨(R Z2346 u125 125),Z6986,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩,⟨⟨(R u16 Z653 16),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1703 65),Z5682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7320,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4036 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R (R Z5122 u20 20) u84 84) u96 96),Z954,Z954⟩,⟨(R u98 Z1957 98),Z6406,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7722,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4439 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z5317 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨Z473,(R (R Z4791 u76 76) u90 90),Z473,Z473⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨(R Z2423 u43 43),(R Z7058 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3521⟩,⟨⟨Z703,Z4964,Z703,Z703⟩,⟨(R u98 Z1758 98),Z5730,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2632,(R Z7384 u108 108),Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z5167 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z6509,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4567,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1202 56),(R (R Z5350 u90 90) u96 96),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6885,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3372⟩,⟨⟨(R u107 Z532 107),(R (R Z4828 u76 76) u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),Z5568,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z7133 u28 28) u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3570⟩,⟨⟨(R u71 Z748 71),Z5016,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1799 107),Z5826,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2665 u123 123),Z7546,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4226,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R Z5206 u90 90),Z1082,Z1082⟩,⟨(R u56 Z2033 56),(R Z6646 u52 52),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4739 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5378 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,Z3424⟩,⟨⟨Z620,(R Z4862 u76 76),Z620,Z620⟩,⟨(R u127 Z1595 127),(R Z5630 u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2507,(R Z7217 u28 28),Z2507,Z2507⟩,Z3614⟩,⟨⟨(R u1 Z817 1),(R (R Z5069 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1857 98),Z6010,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2745 u61 61),Z7599,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5107 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1921,Z6246,Z1921,Z1921⟩,⟨(R u56 Z2831 56),Z7677,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z290,Z4331,Z290,Z290⟩,⟨Z1126,Z5272,Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z6759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z4768 u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3488⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4914 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1743 98),Z5688,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7333 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5131 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1963 98),Z6425,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2935 57),(R Z7748 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4463 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5322 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u46 46),(R (R Z6846 u28 28) u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3325⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4795 u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5510 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7089,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3528⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4983 u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u98 Z1762 98),Z5761,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2643,Z7495,Z2643,Z2643⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R (R Z5173 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R Z6526 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7782,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4627,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5356 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,Z3378⟩,⟨⟨(R u16 Z547 16),(R (R Z4836 u76 76) u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5590 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u16 Z2461 16),Z7158,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3589⟩,⟨⟨(R u16 Z761 16),Z5037,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1818,Z5848,Z1818,Z1818⟩,⟨Z2706,(R Z7568 u28 28),Z2706,Z2706⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4239,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5220,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2041,(R Z6666 u52 52),Z2041,Z2041⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨(R u71 Z366 71),(R Z4745 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6926,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3430⟩,⟨⟨Z628,(R Z4876 u76 76),Z628,Z628⟩,⟨(R u16 Z1614 16),(R Z5648 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2518 57),Z7242,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6029,Z1871,Z1871⟩,⟨Z2758,Z7620,Z2758,Z2758⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6074,Z1894,Z1894⟩,⟨(R Z2769 u125 125),(R Z7633 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4265 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5245 u96 96),Z1108,Z1108⟩,⟨Z2057,Z6713,Z2057,Z2057⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5406 u90 90),Z1358,Z1358⟩,⟨Z2332,(R Z6957 u52 52),Z2332,Z2332⟩,Z3447⟩,⟨⟨Z644,(R Z4884 u76 76),Z644,Z644⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5661,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2538 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4004 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5113 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z6362 u28 28),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u127 Z2865 127),(R (R Z7695 u28 28) u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z295,Z4391,Z295,Z295⟩,⟨(R u7 Z1135 7),Z5290,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6795,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z452,(R Z4778 u76 76),Z452,Z452⟩,⟨(R Z1393 u123 123),Z5481,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2391 126),(R Z7023 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩,⟨⟨Z687,(R Z4940 u90 90),Z687,Z687⟩,⟨(R u98 Z1751 98),Z5696,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u98 Z2598 98),(R Z7356 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3713⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4115,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1025,(R (R Z5146 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1977,Z6450,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R (R Z7755 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4531,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5341 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u108 108),(R Z6870 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3337⟩,⟨⟨Z499,(R Z4806 u76 76),Z499,Z499⟩,⟨Z1485,Z5526,Z1485,Z1485⟩,⟨(R u127 Z2435 127),Z7112,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),Z4994,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,Z5770,Z1771,Z1771⟩,⟨Z2652,Z7516,Z2652,Z2652⟩,Z3758⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4172 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,(R (R Z5188 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R Z6546 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7822,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4651,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6896,Z2259,Z2259⟩,Z3386⟩,⟨⟨(R u16 Z557 16),(R Z4843 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1574,(R Z5606 u96 96),Z1574,Z1574⟩,⟨Z2488,(R Z7163 u108 108),Z2488,Z2488⟩,Z3596⟩,⟨⟨(R u16 Z777 16),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u98 Z1845 98),Z5978,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7590 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,(R (R Z5094 u20 20) u84 84),Z869,Z869⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R u126 Z2806 126),(R (R Z7648 u28 28) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z268,(R Z4288 u90 90),Z268,Z268⟩,⟨Z1116,Z5251,Z1116,Z1116⟩,⟨(R Z2077 u120 120),Z6732,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R Z5441 u96 96),Z1368,Z1368⟩,⟨(R Z2342 u125 125),Z6976,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3455⟩,⟨⟨Z650,(R Z4899 u76 76),Z650,Z650⟩,⟨(R u65 Z1698 65),Z5670,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z7281 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4024 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1951 98),(R Z6386 u108 108),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2874 u120 120),(R Z7719 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4416,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6823,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z460,(R (R Z4787 u76 76) u90 90),Z460,Z460⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5490,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z7043 u28 28),Z2401,Z2401⟩,Z3506⟩,⟨⟨(R Z700 u80 80),(R Z4950 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u98 Z1755 98),Z5710,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2608,Z7364,Z2608,Z2608⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4131 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5155 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z6494 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7760 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R (R Z5346 u90 90) u96 96),Z1184,Z1184⟩,⟨(R u107 Z2233 107),(R Z6876 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3355⟩,⟨⟨(R Z518 u43 43),(R Z4819 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1496 u125 125),Z5544,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2440 107),(R Z7124 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3566⟩,⟨⟨(R u71 Z742 71),Z5013,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),Z5817,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u123 123),(R (R Z7527 u28 28) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4211,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,(R Z5200 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6577,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7837 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4679,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5375 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u43 43),Z6900,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3415⟩,⟨⟨Z606,(R Z4857 u76 76),Z606,Z606⟩,⟨Z1590,(R Z5615 u96 96),Z1590,Z1590⟩,⟨(R Z2504 u80 80),Z7182,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3610⟩,⟨⟨(R u16 Z783 16),(R (R Z5066 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1851,Z6002,Z1851,Z1851⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5102 u20 20) u84 84) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z6190,Z1914,Z1914⟩,⟨(R u126 Z2818 126),(R Z7674 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4308 u90 90),Z287,Z287⟩,⟨Z1123,Z5264,Z1123,Z1123⟩,⟨(R Z2081 u120 120),(R Z6744 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5450,Z1373,Z1373⟩,⟨(R Z2347 u125 125),(R Z6990 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩,⟨⟨(R u16 Z654 16),(R (R Z4909 u20 20) u84 84),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1704 65),Z5683,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,(R Z7322 u28 28),Z2556,Z2556⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4051 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R (R Z5123 u20 20) u84 84) u96 96),Z958,Z958⟩,⟨Z1959,(R Z6409 u28 28),Z1959,Z1959⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7723 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4443 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5319 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6842 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨Z484,(R (R Z4792 u76 76) u90 90),Z484,Z484⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨(R (R Z2424 u43 43) u63 63),Z7062,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3522⟩,⟨⟨(R Z704 u80 80),Z4974,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u98 Z1759 98),Z5734,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R Z2635 u52 52),Z7385,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4147 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R (R Z5168 u20 20) u84 84),Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z6510,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R (R Z7766 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4575,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),(R Z5352 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6887,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3373⟩,⟨⟨(R u107 Z535 107),(R (R Z4830 u76 76) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1535 126),Z5582,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7139,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3572⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),Z5833,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2694,Z7552,Z2694,Z2694⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4227,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,Z5212,Z1088,Z1088⟩,⟨Z2035,Z6650,Z2035,Z2035⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4741 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1282 u90 90),(R Z5380 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2313,Z6920,Z2313,Z2313⟩,Z3425⟩,⟨⟨Z621,(R Z4863 u76 76),Z621,Z621⟩,⟨(R u127 Z1597 127),(R Z5632 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2509 57),Z7221,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),(R (R Z5071 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1860 98),(R Z6014 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2748,Z7612,Z2748,Z2748⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5108 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1922,Z6269,Z1922,Z1922⟩,⟨(R u56 Z2832 56),(R (R Z7683 u52 52) u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z291,Z4339,Z291,Z291⟩,⟨Z1127,Z5273,Z1127,Z1127⟩,⟨(R u57 Z2091 57),(R Z6760 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u65 Z431 65),(R Z4772 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R u126 Z2384 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨Z683,(R (R Z4915 u20 20) u84 84),Z683,Z683⟩,⟨(R u98 Z1744 98),Z5689,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z7337,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4071 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z5132 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1965,Z6426,Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R Z7749 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4464 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5323 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6850,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,Z3326⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4797 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5517 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z7090,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3531⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4985 u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u98 Z1763 98),Z5762,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2645,Z7506,Z2645,Z2645⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4161 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R (R Z5174 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u71 Z2010 71),Z6530,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7783 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4635,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5357 u90 90),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2255,(R Z6891 u28 28),Z2255,Z2255⟩,Z3380⟩,⟨⟨Z550,(R Z4838 u76 76),Z550,Z550⟩,⟨Z1553,(R Z5591 u96 96),Z1553,Z1553⟩,⟨(R u16 Z2463 16),(R Z7159 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3591⟩,⟨⟨(R u16 Z770 16),Z5040,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1823,Z5858,Z1823,Z1823⟩,⟨(R Z2713 u120 120),Z7572,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5233,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),Z6670,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u71 Z367 71),(R Z4746 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),(R Z5397 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6927,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3441⟩,⟨⟨Z629,(R Z4877 u76 76),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z7243,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3642⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,Z6030,Z1874,Z1874⟩,⟨Z2761,(R Z7621 u52 52),Z2761,Z2761⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32228 ok32228)
