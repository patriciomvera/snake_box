import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749699509993516) (lf 90117) (lf 90117)) (node (lf 100066766635142) (lf 8265096202707324796972) (lf 100066766635142) (lf 100066766635142)) (node (lf 113263389532298) (lf 1130500273828397082) (lf 113263389532298) (lf 113263389532298)) (node (lf 111830139851395718072385586) (lf 747678907909849108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 109960827576452) (lf 1035933476740448320) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 900819987072614454) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 138003608961118) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 855768597501820954) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 1812127763) (lf 1812127763)) (node (lf 105565801250972) (lf 1116998268757950528) (lf 105565801250972) (lf 105565801250972)) (node (lf 1576312652513886238) (lf 828747002958528520) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3506491) (lf 792726998811541546) (lf 3506491) (lf 3506491))) (node (node (lf 12684861589) (lf 136347495383080) (lf 12684861589) (lf 12684861589)) (node (lf 7822338331541218279556) (lf 1130484879457419272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408241))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331913224) (lf 918834384642424884) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082829) (lf 1130507971080994852) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7674728321559367811092) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1117004866834595916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 100062672404534) (lf 3557187603) (lf 3557187603)) (node (lf 102762974708232082422267924) (lf 1130517868967493702) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227927) (lf 828759099465662500) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 8486421093999130017820) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475369008) (lf 8486511190180933402696) (lf 21475369008) (lf 21475369008)) (node (lf 15101305041) (lf 7010510420318724866056) (lf 15101305041) (lf 15101305041)) (node (lf 3162439) (lf 936845485422542896) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 116555346772008) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084331) (lf 6125012663782550487052) (lf 61030211084331) (lf 61030211084331)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1138740) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 12885426228) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130534359494672422) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315186360) (lf 6493992586751244533782) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 1035937872303685690) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716375) (lf 138004682096728) (lf 16577716375) (lf 16577716375)) (node (lf 3178789) (lf 8781415882289246978086) (lf 3178789) (lf 3178789))) (node (node (lf 5972877333) (lf 900814488306286632) (lf 5972877333) (lf 5972877333)) (node (lf 5033730115) (lf 1008918473831350348) (lf 5033730115) (lf 5033730115)) (node (lf 15906414757) (lf 792708307113869320) (lf 15906414757) (lf 15906414757)) (node (lf 3490125) (lf 114361558040656) (lf 3490125) (lf 3490125))) (node (node (lf 123158188490896) (lf 16643981352) (lf 123158188490896) (lf 123158188490896)) (node (lf 57729796874249) (lf 1130485979774369812) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941677) (lf 792710506137124876) (lf 1941677) (lf 1941677)) (lf 819740903416971292))) (node (node (node (lf 73735) (lf 112159514787898) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 14227767348) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1130507971886301232) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 891795195497594902) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 10469310492) (lf 3288473609) (lf 3288473609)) (node (lf 12886417590) (lf 15435874362) (lf 12886417590) (lf 12886417590)) (node (lf 8120901705) (lf 7231790284410349322248) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 426024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953832472922519257092) (lf 15033172058) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777123) (lf 7674728314962298044424) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342687) (lf 999907975236354118) (lf 3342687) (lf 3342687))) (node (node (lf 8338730055520019054755) (lf 918828887084318764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560226109437932765320) (lf 1130493676490096662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726385) (lf 7453160227091591118868) (lf 7315726385) (lf 7315726385)) (lf 109960491499560)))) (node (node (node (node (lf 286727) (lf 900814492802809900) (lf 286727) (lf 286727)) (node (lf 26940786663461) (lf 1008900880974168108) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 1130511268944838682) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 765693306419363860) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 12886040640) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 7822338321638029361206) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1130512370872401982) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 918820090991296540) (lf 14161191059) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 126456722931776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 6125057697579801018376) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 1071957877793341482) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 12885426216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736542807803314182) (lf 1130494775062216712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274569) (lf 7231790286609372577804) (lf 7047274569) (lf 7047274569)) (lf 3506545))) (node (node (node (lf 1597575) (lf 112159246352436) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 1035927976698888244) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1130525563267301412) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 7674755343157132083220) (lf 2040055) (lf 2040055))) (node (node (lf 112711552868493) (lf 116557561544788) (lf 112711552868493) (lf 112711552868493)) (node (lf 100067571941522) (lf 123157516910646) (lf 100067571941522) (lf 100067571941522)) (node (lf 117112149942421) (lf 1130517869235929162) (lf 117112149942421) (lf 117112149942421)) (node (lf 3424537) (lf 7674638258362913259556) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747794) (lf 8486457122796149047324) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953575601) (lf 126457259802696) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 7674593206973476683784) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 104465953390654) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 126450683035688) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 1130493675819008012) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 918834388870463542) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1035937872303685684) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1130507971483648042) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 8781397859094644441110) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 868363) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 112157300195386) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254024700054) (lf 6051162634893771505672) (lf 135254024700054) (lf 135254024700054)) (node (lf 3211559) (lf 7453277330577507614758) (lf 3211559) (lf 3211559))) (node (node (lf 153937533648916) (lf 1008900880973791272) (lf 153937533648916) (lf 153937533648916)) (node (lf 13624713411) (lf 126457528238156) (lf 13624713411) (lf 13624713411)) (node (lf 129757540286628) (lf 882806691161735176) (lf 129757540286628) (lf 129757540286628)) (node (lf 3342673) (lf 1071984267011932264) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 954857684640104492) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 1130496974890811412) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960527) (lf 909828289194442764) (lf 7449960527) (lf 7449960527)) (lf 954848891969896476))) (node (node (node (lf 1122439) (lf 6040272907) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 15033172020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 936845487771353136) (lf 5436448841) (lf 5436448841)) (node (lf 17249018049) (lf 999881586957287446) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187981) (lf 7822194192156302082076) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 900825484630753344) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 666607517547266056) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375413) (lf 882796792335859750) (lf 3375413) (lf 3375413))) (node (node (lf 86871821664394) (lf 954863182198259752) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490495683) (lf 868442) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777063) (lf 891787498916200456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 1044949469739286608) (lf 3514795) (lf 3514795))) (node (node (lf 10773096719422698307588) (lf 11543199788) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 101165137092630) (lf 1663051) (lf 1663051)) (node (lf 1657385142991847472) (lf 828747003763834900) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 123154631229480)))) (node (node (node (node (lf 286739) (lf 954857688331354156) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 1008900881645305900) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 137999044771866) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859795) (lf 8781442893991406600212) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 109960223342664) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 918834386655871030) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 1130525565012131902) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 747687704002871332) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 7379562406379015110684) (lf 14161240211) (lf 14161240211)) (node (lf 105565935550622) (lf 918844282260521032) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018385) (lf 7010501413119470108680) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 882806693846089776) (lf 3473729) (lf 3473729))) (node (node (lf 6375596059) (lf 112156226453544) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 1130507969201946632) (lf 13893181639) (lf 13893181639)) (node (lf 8121032745) (lf 666609716570521612) (lf 8121032745) (lf 8121032745)) (lf 3375481))) (node (node (node (lf 1335443) (lf 9328869428) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 112155286782004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 138001058676774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023607) (lf 8781587009179482718228) (lf 2023607) (lf 2023607))) (node (node (lf 6346382602072256233604) (lf 1106010) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716796102272647188) (lf 136351656640566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 117112082825364) (lf 1071967769841221706) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 10469720092) (lf 1237015) (lf 1237015)) (node (lf 12953559217) (lf 8486457149184428113996) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 6494019600652427411464) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))) (node (node (lf 12953297041) (lf 1035951066443415592) (lf 12953297041) (lf 12953297041)) (node (lf 57729259986953) (lf 138001058463756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 738667310608580620) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1008906381418037302) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1035940071326974004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1130517867088445482) (lf 14027448519) (lf 14027448519)) (node (lf 2105595) (lf 792716003695263766) (lf 2105595) (lf 2105595))) (node (node (lf 1302663) (lf 85765396955164) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 116555346772026) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 630578720528236552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 855785095410728998) (lf 3326247) (lf 3326247))) (node (node (lf 50029725442067) (lf 11543085096) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 116555346821204) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 101164197281800) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 8560181070686570725444) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 11543150636) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 1130507970007253012) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958094) (lf 5682272796012252938260) (lf 1958094) (lf 1958094)) (lf 85771235967004))) (node (node (node (lf 1122313) (lf 9329000506) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 16643981364) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 1130531061630828592) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 1035913683047710748) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 109964048269376) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 6124994647185017716744) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 891803991590617126) (lf 3506485) (lf 3506485))) (node (node (lf 156132597514260) (lf 100062672109608) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (node (lf 127008828350631) (lf 8560226073697495678984) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1130514567211335702) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 7010501419716539875348) (lf 974947) (lf 974947)) (lf 136348502523944)))) (node (node (node (node (lf 1106053) (lf 94567060553772) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1116987273641803820) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 1130496975964553252) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 991349) (lf 101165002588180) (lf 991349) (lf 991349))) (node (node (lf 42333143932933) (lf 954875280517398604) (lf 42333143932933) (lf 42333143932933)) (node (lf 12886352016) (lf 8265096208204882935862) (lf 12886352016) (lf 12886352016)) (node (lf 48933972369429) (lf 138001863344196) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244303) (lf 7010528450110397169700) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 7822320292945868685340) (lf 3557007381) (lf 3557007381)) (node (lf 12819284126) (lf 116561655005256) (lf 12819284126) (lf 12819284126)) (node (lf 15101321437) (lf 8781388844198808289288) (lf 15101321437) (lf 15101321437)) (node (lf 3178821) (lf 101166881636400) (lf 3178821) (lf 3178821))) (node (node (lf 1302683) (lf 13690830888) (lf 1302683) (lf 1302683)) (node (lf 15503843527) (lf 1130517864806744072) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 6051207673089068548108) (lf 15638257865) (lf 15638257865)) (lf 3473785))) (node (node (node (lf 1089541) (lf 136348502523956) (lf 1089541) (lf 1089541)) (node (lf 94569476931722) (lf 475188) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1130517866820010022) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 8781695095570539806740) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 15033171979) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 105560230330426) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 1044949470611832912) (lf 14967005335) (lf 14967005335)) (node (lf 3375389) (lf 8781695104366632828964) (lf 3375389) (lf 3375389))) (node (node (lf 12282159251) (lf 126454307012636) (lf 12282159251) (lf 12282159251)) (node (lf 17248559281) (lf 112157300310092) (lf 17248559281) (lf 17248559281)) (node (lf 15235326117) (lf 828759097586614280) (lf 15235326117) (lf 15235326117)) (node (lf 3342667) (lf 1044943977549987910) (lf 3342667) (lf 3342667))) (node (node (lf 123155906789520) (lf 126450951569448) (lf 123155906789520) (lf 123155906789520)) (node (lf 48933166948361) (lf 936825696159399948) (lf 48933166948361) (lf 48933166948361)) (node (lf 893005) (lf 828755799320117260) (lf 893005) (lf 893005)) (lf 774704906874748956))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1008922871206674484) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1130534359763107882) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 101165136805910) (lf 2105581) (lf 2105581))) (node (node (lf 1187857) (lf 1008892084880736284) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 7114276922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 6272559592575707807752) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 116553870114856) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 126458065109076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780423) (lf 7453340364479616499720) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490139) (lf 8781560015069509140550) (lf 3490139) (lf 3490139))) (node (node (lf 12013854883) (lf 8264961094718503436332) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 81372115566612) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976881) (lf 6493929535256949604372) (lf 7449976881) (lf 7449976881)) (lf 94567328481320))) (node (node (node (lf 79174032212100) (lf 1105978) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 12214288438) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 138002266783818) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 7379517370382741323804) (lf 14027202705) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 8265096213702441074752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832803997) (lf 7010438362724686807048) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 1071947978161979430) (lf 3359035) (lf 3359035))) (node (node (lf 10537361549) (lf 6040272936) (lf 10537361549) (lf 10537361549)) (node (lf 13490495621) (lf 138001460928574) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506539)) (node (node (lf 88859811084653856798556166) (lf 918828888023990316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1130493676758532122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 7231871355800711905300) (lf 1007699) (lf 1007699)) (lf 1138728))))) (node (node (node (node (node (lf 155653) (lf 94561892663303) (lf 155653) (lf 155653)) (node (lf 126455045701766) (lf 954857686116761644) (lf 126455045701766) (lf 126455045701766)) (node (lf 112163810721930) (lf 101165405528090) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056439) (lf 8191102047635353419796) (lf 2056439) (lf 2056439))) (node (node (lf 1138699) (lf 1116998270033264704) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 8265042165009354391606) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 138004280049768) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 936833390794637338) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 8486322014807327686684) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 12885639232) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 7010456377123196321800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 8560081977201117233194) (lf 3522875) (lf 3522875))) (node (node (lf 14832345237) (lf 475176) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 1130485978969063432) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009))) (node (node (node (lf 1138823) (lf 100064886702132) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 954863182198259764) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130512369127571492) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 882786896731209748) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017453136398098442) (lf 13690830859) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 12214550582) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 138001997561926) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277079) (lf 7010555471708161441828) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 918820093004709916) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421873) (lf 1008916274808094792) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821457) (lf 7231871349203642138632) (lf 17248821457) (lf 17248821457)) (node (lf 3211591) (lf 1071953475720118320) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 1117009263874179112) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 6272586616372495335436) (lf 61030076801099) (lf 61030076801099)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 100059450884103) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 918844280247222324) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130500274902138922) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477880) (lf 6494001593950499291158) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 81605370723245044590002182) (lf 15436177510) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1117002666804314170) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104774) (lf 1130534363252768862) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195173) (lf 828759099599880230) (lf 3195173) (lf 3195173))) (node (node (lf 5972877321) (lf 918828887084204072) (lf 5972877321) (lf 5972877321)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 129757943185604) (lf 8560081958509419560968) (lf 129757943185604) (lf 129757943185604)) (node (lf 3178833) (lf 1044949475108126800) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 819749693805723692) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1130488178797658132) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 8560081960708442816524) (lf 15906480301) (lf 15906480301)) (lf 85770967138332))) (node (node (node (lf 188423) (lf 116557292929082) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 126450683035700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1130511270421233712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1810621) (lf 8191246163922941165590) (lf 1810621) (lf 1810621))) (node (node (lf 5435957257) (lf 774704901304713244) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 868410) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905947) (lf 7305577260705321746440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457325) (lf 8560145025396877279270) (lf 3457325) (lf 3457325))) (node (node (lf 711654513434574986) (lf 100059450884136) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11953868501719538221060) (lf 126450951569498) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643271) (lf 882780299661443080) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 1044943972181147718) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 94564040261676) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 1130494776001740822) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047094321) (lf 675621313871790100) (lf 7047094321) (lf 7047094321)) (lf 116557561364520)))) (node (node (node (node (lf 548871) (lf 918828891312324652) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 1035922479141044268) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 1130512368456482842) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 828759098391920660) (lf 2056419) (lf 2056419))) (node (node (lf 614411) (lf 918844284475113544) (lf 614411) (lf 614411)) (node (lf 4362477609) (lf 918834385582129206) (lf 4362477609) (lf 4362477609)) (node (lf 6107603027) (lf 1130514569895690302) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 7010510435711887654948) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 954848888547131420) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893935505438) (lf 12885770304) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321375) (lf 6272631650169745866760) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 8781541985277836836906) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 918844280247222312) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 1130496974085505032) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274537) (lf 7305577262904345001996) (lf 7047274537) (lf 7047274537)) (lf 3359091))) (node (node (node (lf 1204363) (lf 112159514787892) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 100062672109620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 1130534359360454692) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130743) (lf 909808494495481876) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 14227767307) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 1035927976967716918) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 138002265997386) (lf 121510330671253) (lf 121510330671253)) (node (lf 3490073) (lf 792723700276658212) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 954848890023739420) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197744817) (lf 13422641224) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892579) (lf 747672310840082440) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 1044939579503476798) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 7114276904) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 1130494775330652172) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 8781343810401557757964) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 954863185889493046) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 1117002666804314164) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1130511270018580522) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 6494019608349008805910) (lf 1007707) (lf 1007707))) (node (node (lf 1695889) (lf 1138794) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 1117004865827602490) (lf 105015642841239) (lf 105015642841239)) (node (lf 135254830006422) (lf 6272523563778688778248) (lf 135254830006422) (lf 135254830006422)) (node (lf 3227943) (lf 792724799788285990) (lf 3227943) (lf 3227943))) (node (node (lf 153937533632520) (lf 1035922479140667432) (lf 153937533632520) (lf 153937533632520)) (node (lf 14161584323) (lf 1117004865827848268) (lf 14161584323) (lf 14161584323)) (node (lf 129757942939812) (lf 891813890416492552) (lf 129757942939812) (lf 129757942939812)) (node (lf 3391829) (lf 7674737355146901635140) (lf 3391829) (lf 3391829))) (node (node (lf 6644097059) (lf 1008900880973856812) (lf 6644097059) (lf 6644097059)) (node (lf 128106595147973) (lf 1130500273425743892) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040902862) (lf 936849886958714892) (lf 16040902862) (lf 16040902862)) (lf 954848892238331932))) (node (node (node (lf 1237127) (lf 9328869434) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 15435874356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 1130517867491098672) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 1071939182068957206) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456909) (lf 819740897712701468) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 8265042170506912530496) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002650) (lf 8191020976244990836744) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391797) (lf 8781532975879558823974) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 100061598367784) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 16643981402) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 8560181037701221892104) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)) (node (node (lf 11611185315) (lf 864785693569187884) (lf 11611185315) (lf 11611185315)) (node (lf 50032947060803) (lf 138001058545686) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657384043480219696) (lf 693635712381304852) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 126450682626059)))) (node (node (node (node (lf 548883) (lf 94567328858156) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 9150593961442522431532) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 1130525562596212762) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 855785094202769428) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 1117002668079775816) (lf 1663115) (lf 1663115)) (node (lf 12886352044) (lf 9150503894947532996662) (lf 12886352044) (lf 12886352044)) (node (lf 1728707) (lf 1130531062570352702) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886466742) (lf 9150503904843137646664) (lf 12886466742) (lf 12886466742)) (node (lf 193520556818520) (lf 7305649318299359805448) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506497) (lf 891813893100847152) (lf 3506497) (lf 3506497))) (node (node (lf 4228112407) (lf 1008918473160097832) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1130511267736879112) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047028777) (lf 8191020978444014092300) (lf 7047028777) (lf 7047028777)) (lf 3408249))) (node (node (node (lf 1597587) (lf 123154631229492) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 116553870164020) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 1130507971215212582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 999880487445659668) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 737291) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461588500) (lf 900825483422728250) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 990909030104334484) (lf 1130534361910591562) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277083) (lf 101166076330020) (lf 3277083) (lf 3277083))) (node (node (lf 3691241495) (lf 8486511165991677591580) (lf 3691241495) (lf 3691241495)) (node (lf 12953526449) (lf 954875278302806092) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 7010528434717234380808) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 1044942878038360132) (lf 3195211) (lf 3195211))) (node (node (lf 15100780689) (lf 123152416636968) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852101) (lf 1130507969470382092) (lf 48933703852101) (lf 48933703852101)) (node (lf 893035) (lf 8560027917512914272268) (lf 893035) (lf 893035)) (lf 9328607239))) (node (node (node (lf 10000375941) (lf 1035927979182309430) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 112157300195380) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 138000118513706) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 855785094336987158) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 819740897712603164) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 1117009263874179130) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 5534689829625983565832) (lf 6510288981) (lf 6510288981)) (node (lf 3408169) (lf 882806693175001126) (lf 3408169) (lf 3408169))) (node (node (lf 50031738724379) (lf 100059182432296) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 14227816532) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1044936277747367944) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 936856480538820676) (lf 3539285) (lf 3539285))) (node (node (lf 12013838499) (lf 7379517379178834346028) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 1130512368053829652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040902862) (lf 6051207677487115059220) (lf 16040902862) (lf 16040902862)) (lf 1116978478555529244))) (node (node (node (lf 2751602697) (lf 136348502523962) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 864791188308705334) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1130534360165761072) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7305658335394219212826) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 85769020932124) (lf 14026940553) (lf 14026940553)) (node (lf 32439015923739) (lf 7822338327135587500096) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 6272568599774962565128) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 8781541983078813581350) (lf 3522869) (lf 3522869))) (node (node (lf 156132597514252) (lf 1116992771199516712) (lf 156132597514252) (lf 156132597514252)) (node (lf 13758963909) (lf 15435907174) (lf 13758963909) (lf 13758963909)) (node (lf 135805726941383) (lf 1044909887320686600) (lf 135805726941383) (lf 135805726941383)) (lf 3391851)) (node (node (lf 30239724216359) (lf 8265042159511796252716) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 1130517865746268182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931)) (lf 136348770959400)))) (node (node (node (node (lf 1138821) (lf 94567328989228) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 11543593004) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 792723702625468452) (lf 114912724082885) (lf 114912724082885)) (node (lf 958549) (lf 1044936278552674324) (lf 958549) (lf 958549))) (node (node (lf 42334217805837) (lf 112159514902604) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 954863183674900534) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130525565414785092) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 7674611236765148987428) (lf 3260687) (lf 3260687))) (node (node (lf 5704491029) (lf 900805694495195164) (lf 5704491029) (lf 5704491029)) (node (lf 1581121) (lf 109958277054536) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 6272640657369000624136) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 1044936280431722544) (lf 3195205) (lf 3195205))) (node (node (lf 1302679) (lf 116554273030184) (lf 1302679) (lf 1302679)) (node (lf 8486430125394151096454) (lf 137997836812296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 6272568601973985820684) (lf 136904835915977) (lf 136904835915977)) (lf 3506553))) (node (node (node (lf 872488965) (lf 136348770959412) (lf 872488965) (lf 872488965)) (node (lf 11476942986) (lf 900825483422728244) (lf 11476942986) (lf 11476942986)) (node (lf 5436465227) (lf 137999850078246) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988130267224) (lf 828747003898052630) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 253969) (lf 15033524320) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 1116998268757737530) (lf 65425170161703) (lf 65425170161703)) (node (lf 14161600663) (lf 1130534362313244752) (lf 14161600663) (lf 14161600663)) (node (lf 3391773) (lf 6494019617145101828134) (lf 3391773) (lf 3391773))) (node (node (lf 12282224791) (lf 10469851164) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933595545776) (lf 1117004865827717196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709701) (lf 7010555456314998652936) (lf 15906709701) (lf 15906709701)) (node (lf 3375437) (lf 1071965575314260038) (lf 3375437) (lf 3375437))) (node (node (lf 123158188507292) (lf 15435874344) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259970569) (lf 1130517865075179532) (lf 57729259970569) (lf 57729259970569)) (node (lf 892973) (lf 7453250294686092181516) (lf 892973) (lf 892973)) (lf 774704907143184412))) (node (node (node (lf 13221666949) (lf 12214255627) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1035944469373550644) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 101166881873968) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 1044936278686892054) (lf 2105565) (lf 2105565))) (node (node (lf 1140957193) (lf 1035913683047612444) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 737338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 6493920521460625080328) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 101166210547750) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 123151745187880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 14227947604) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 855758701897170952) (lf 65428391780391) (lf 65428391780391)) (node (lf 3277151) (lf 936857580050448454) (lf 3277151) (lf 3277151))) (node (node (lf 15235080355) (lf 819749697295401004) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 137998642118676) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944145) (lf 828744804740546580) (lf 7449944145) (lf 7449944145)) (lf 9328558120))) (node (node (node (lf 900799099506311300) (lf 475147) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 105565330604086) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 114361558278224) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 7527091322972686172188) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 954868681233039424) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 7305586267904576503816) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 8781695105466144456742) (lf 3391803) (lf 3391803))) (node (node (lf 12684861595) (lf 123151745237032) (lf 12684861595) (lf 12684861595)) (node (lf 14295867589) (lf 138002266234954) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539307)) (node (node (lf 88859811120685952419553286) (lf 8265060173910305767468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263389532354) (lf 1130494776270176282) (lf 113263389532354) (lf 113263389532354)) (node (lf 1007667) (lf 7305658332095684329492) (lf 1007667) (lf 1007667)) (lf 94567060111404))))) (node (node (node (node (node (lf 286725) (lf 94567328596012) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 9150539918246993887276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 138001058578458) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 8781397857995132813332) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 900819988146356278) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 138004682702958) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 6272640672762163413028) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 819740901202378780) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 9150593972437638709312) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312652513787934) (lf 7305604282303086018568) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277119) (lf 909828291207708714) (lf 3277119) (lf 3277119))) (node (node (lf 12684861581) (lf 105560230330408) (lf 12684861581) (lf 12684861581)) (node (lf 12027628456416746422278) (lf 1130488177992351752) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1908841) (lf 828743704692031500) (lf 1908841) (lf 1908841)) (lf 3457393))) (node (node (node (lf 1204359) (lf 9060171828) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 100061598367796) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1130514568150859812) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 8781532965983954173972) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 116557561413716) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 1130525565549002822) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326231) (lf 7305703376888051138596) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 9150503880653881835548) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389105) (lf 9150593976835685220424) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 7305658325498614562824) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227975) (lf 8781695110963702595632) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1130485979237498892) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 828747003226963980) (lf 61030076801067) (lf 61030076801067)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 100064886734902) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 954873077803057204) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 101166479269930) (lf 6375989323) (lf 6375989323)) (node (lf 136905708339384) (lf 828753600967917590) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 13422362682) (lf 105015777091735) (lf 105015777091735)) (node (lf 122059885166742) (lf 1130534363923857512) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227941) (lf 7010555472807673069606) (lf 3227941) (lf 3227941))) (node (node (lf 5972860937) (lf 954857684640038952) (lf 5972860937) (lf 5972860937)) (node (lf 5570617411) (lf 123158993305676) (lf 5570617411) (lf 5570617411)) (node (lf 129757943185572) (lf 8781442887394336833544) (lf 129757943185572) (lf 129757943185572)) (node (lf 3211601) (lf 127555697705048) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 900814488306352172) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485877828) (lf 1130493676355878932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 882806691430170636) (lf 1957999) (lf 1957999)) (lf 85771235573788))) (node (node (node (lf 319495) (lf 116553870163979) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 737332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1130512369932877872) (lf 1712209) (lf 1712209)) (node (lf 1153058959399813308) (lf 909809594007109654) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 5436219409) (lf 6715389547731715719196) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 16643981370) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 7453151213295266594824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 7305793449980110340134) (lf 3178801) (lf 3178801))) (node (node (lf 86871888846986) (lf 900819985864507432) (lf 86871888846986) (lf 86871888846986)) (node (lf 11953868503918762827780) (lf 15435874394) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 135805726957799) (lf 8560172030501967134728) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440993) (lf 8560226109981379395658) (lf 3440993) (lf 3440993))) (node (node (lf 29140078370853) (lf 94565114003500) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747592) (lf 1130496975025029142) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657385143260479568) (lf 8781325800401094754324) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 9328869416)))) (node (node (node (node (lf 286731) (lf 954857688062918700) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 94565114265644) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1130514567479771162) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 792714904183635988) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 1008916277022687304) (lf 1155211) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 8265060179407863906358) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745107) (lf 1130517868430622782) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1116978477548388380) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893667069982) (lf 136352327729216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269275294) (lf 6493992579054663139336) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 8560226092389193351210) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 13422362664) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 1130500272620437512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273269289) (lf 7453151215494289850380) (lf 57731273269289) (lf 57731273269289)) (lf 3391859))) (node (node (node (lf 1335435) (lf 116557292929076) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1116992771199516724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 1130496976098770982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023655) (lf 8781559987581718446100) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093893) (lf 9329000538) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460461703204) (lf 126456051843126) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120960574963908) (lf 1130525565817438282) (lf 120960574963908) (lf 120960574963908)) (node (lf 3162395) (lf 8560081973902582349860) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 9150539909450900865052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 136352864600136) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 8560036922513145774088) (lf 1859779) (lf 1859779)) (node (lf 3408201) (lf 891820490707484740) (lf 3408201) (lf 3408201))) (node (node (lf 12953313437) (lf 136347495645224) (lf 12953313437) (lf 12953313437)) (node (lf 57730333745223) (lf 1130496974353940492) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261412394) (lf 6493992581253686394892) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 100064886997046) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 13422362676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 1130512369530224682) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 765694405930991638) (lf 1007675) (lf 1007675))) (node (node (lf 1302667) (lf 16643981323) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 13690830906) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 6493884492663606050824) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 94565113888808) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 13691076684) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 909828288926007304) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 891820484265033796) (lf 3424597) (lf 3424597))) (node (node (lf 3422904355) (lf 94565113954348) (lf 3422904355) (lf 3422904355)) (node (lf 110514274869385) (lf 101165002874900) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958118) (lf 1044936278015803404) (lf 1958118) (lf 1958118)) (lf 85771235835932))) (node (node (node (lf 1368199) (lf 123154631229498) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 136347495776308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 138000521166896) (lf 6510223433) (lf 6510223433)) (node (lf 141303889002688) (lf 6272631660065350516762) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14026940557) (lf 900805692213329948) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115755) (lf 900825485704495168) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844702937114) (lf 8781316786604770230280) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3424565) (lf 7453376409769309945894) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 1008906378532012072) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 126458870415456) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 8781541966586139164680) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 11611185285) (lf 105564659515436) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 1130507970141470742) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 6125057704176870785044) (lf 958563) (lf 958563)) (lf 126453166161960)))) (node (node (node (node (lf 548899) (lf 1008900883859898412) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 123156845821996) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531386380) (lf 1130534358689366042) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1728691) (lf 909828289731313684) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 13422878792) (lf 1155085) (lf 1155085)) (node (lf 11879678096) (lf 112162400469046) (lf 11879678096) (lf 11879678096)) (node (lf 1728659) (lf 1130534361105285182) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 8781397866791225835556) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 9150449837458353291292) (lf 1220629) (lf 1220629)) (node (lf 12886466718) (lf 112163608428616) (lf 12886466718) (lf 12886466718)) (node (lf 193520556769360) (lf 738665111585325064) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522881) (lf 909828291610361904) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 112157300195368) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 1130512367248523272) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 8559955859918876213260) (lf 66527500509225) (lf 66527500509225)) (lf 3424633))) (node (node (node (lf 1597603) (lf 126453166161972) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 7114014772) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 1130512369261789222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13872496543863466164312) (lf 1044916484390453268) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7527046280383705464964) (lf 1138778) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 954868679756480570) (lf 1499191) (lf 1499191)) (node (lf 120960574849172) (lf 114357464399952) (lf 120960574849172) (lf 120960574849172)) (node (lf 3293467) (lf 1044936279626416164) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 1008892085552283676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197695665) (lf 9150539935839179931724) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638225093) (lf 7305676339897124077576) (lf 15638225093) (lf 15638225093)) (node (lf 3244363) (lf 936857586492899398) (lf 3244363) (lf 3244363))) (node (node (lf 15101075613) (lf 1117015860944044072) (lf 15101075613) (lf 15101075613)) (node (lf 57729796874309) (lf 1130512367516958732) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 828753600296828940) (lf 7315742797) (lf 7315742797)) (lf 136348770959367))) (node (node (node (lf 11074117765) (lf 100064887128118) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 1117004865827602484) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 1130525563669954602) (lf 16040730831) (lf 16040730831)) (node (lf 2056413) (lf 909828289865531414) (lf 2056413) (lf 2056413))) (node (node (lf 1695903) (lf 918820090991149084) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 14227767354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 6051198663690790535176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424553) (lf 891813892429758502) (lf 3424553) (lf 3424553))) (node (node (lf 50029859659795) (lf 109955995041832) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 1071957875511640072) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 8560226106682844512324) (lf 3359067) (lf 3359067))) (node (node (lf 15235063971) (lf 7527091331768779194412) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 1130514567077117972) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040902862) (lf 6124994653782087483412) (lf 16040902862) (lf 16040902862)) (lf 10469212171))) (node (node (node (lf 4899282953) (lf 136348770959418) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 100061598400566) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 138001461477438) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 828755800259641370) (lf 3252619) (lf 3252619))) (node (node (lf 1450129) (lf 1116978477548339228) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957909034) (lf 918839884214009920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 6493929528659879837704) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 8781559997477323096102) (lf 3359031) (lf 3359031))) (node (node (lf 156132597465100) (lf 12214255656) (lf 156132597465100) (lf 156132597465100)) (node (lf 14295834821) (lf 136354877866086) (lf 14295834821) (lf 14295834821)) (node (lf 131407143297191) (lf 1071931485487562760) (lf 131407143297191) (lf 131407143297191)) (lf 3441003)) (node (node (lf 56628540153895) (lf 9150485875051465343020) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1130525562327777302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899)) (lf 1105960)))) (node (node (node (node (lf 1204357) (lf 1116987274648551468) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331929636) (lf 136350985551916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510062301387) (lf 1130500274499485732) (lf 121510062301387) (lf 121510062301387)) (node (lf 958517) (lf 1071957876316946452) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 1035940073810214988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623812) (lf 1130534361507938372) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293455) (lf 765702102512386084) (lf 3293455) (lf 3293455))) (node (node (lf 5704687637) (lf 9150485866255372320796) (lf 5704687637) (lf 5704687637)) (node (lf 175926223028272) (lf 1117002666804461640) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 6494001586253917896712) (lf 15101321425) (lf 15101321425)) (node (lf 3227973) (lf 1071957878195994672) (lf 3227973) (lf 3227973))) (node (node (lf 1564831) (lf 1008922871206674472) (lf 1564831) (lf 1564831)) (node (lf 1646665) (lf 1130525561388253192) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 6493929530858903093260) (lf 16712016073) (lf 16712016073)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 1105972) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 954868679756480564) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130525563401519142) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 693636811892932630) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253959) (lf 126453166194790) (lf 253959) (lf 253959)) (node (lf 11437512784544503578662) (lf 12885426234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 138003608223832) (lf 16577716423) (lf 16577716423)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 819742003734659206) (lf 136349911810076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 13690945612) (lf 1597507) (lf 1597507)) (node (lf 15906709669) (lf 7305703361494888349704) (lf 15906709669) (lf 15906709669)) (node (lf 3391821) (lf 936859785516154954) (lf 3391821) (lf 3391821))) (node (node (lf 1008911880251736208) (lf 136347495776296) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57730333810761) (lf 1130525561656688652) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 765688908372852748) (lf 7315497005) (lf 7315497005)) (lf 85770967089180))) (node (node (node (lf 13221798021) (lf 109955995090955) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 116555346772020) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 101166881923120) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 855766398478565398) (lf 2105533) (lf 2105533))) (node (node (lf 3288473613) (lf 85769020833820) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 15033172026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 828743704423596040) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 126450682724392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 8560145008904202862600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293535) (lf 8191291226307494019142) (lf 3293535) (lf 3293535))) (node (node (lf 12013887651) (lf 9150404810258172526636) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747652) (lf 1130534358286712852) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449944113) (lf 7010438369321756573716) (lf 7449944113) (lf 7449944113)) (lf 9328607272))) (node (node (node (lf 900799099506311300) (lf 1138746) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 7527172402059630149686) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 114361558327376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3449251) (lf 101165405241370) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 7822239228152575868956) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 9150539929242110165056) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7453277332776530870314) (lf 3440955) (lf 3440955))) (node (node (lf 14832345243) (lf 126450682773544) (lf 14832345243) (lf 14832345243)) (node (lf 13758931077) (lf 138003608412254) (lf 13758931077) (lf 13758931077)) (node (lf 8781695141208057757862) (lf 6051198665889813790732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391)) (node (node (lf 88859811120685952352403462) (lf 918828889097732140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 765696606900404250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059)) (lf 94561490010123))))) (node (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 126456052375686) (lf 116559775957036) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 1130507970409906202) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 828755799856988180) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 109963377180726) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229187940496) (lf 1130511271360757822) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227913) (lf 6494001601647080685604) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 123158187999296) (lf 35738356244511) (lf 35738356244511)) (node (lf 1576312102422429726) (lf 693629115311538184) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309887) (lf 1044936280029069354) (lf 3309887) (lf 3309887))) (node (node (lf 14832345229) (lf 1116998268757737512) (lf 14832345229) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 1130493675550572552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 7010429357724455305228) (lf 8121032807) (lf 8121032807)) (lf 3482023))) (node (node (node (lf 1335431) (lf 9328607284) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1008906378532012084) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 1130517866685792292) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130791) (lf 891794095985967124) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 1008922874092453972) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 1008906379203444790) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 1130534361642156102) (lf 121510330785989) (lf 121510330785989)) (node (lf 3408153) (lf 7453277329477995986980) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 112160655638556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575609) (lf 123158724870216) (lf 12953575609) (lf 12953575609)) (node (lf 1859683) (lf 7453232278088559411208) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 909831590682116158) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 123151745499176) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1130488178260787212) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 900819990092513334) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 1008916274136809524) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 138001058709546) (lf 7449731147) (lf 7449731147)) (node (lf 2056315) (lf 747680007421476886) (lf 2056315) (lf 2056315))) (node (node (lf 1187975) (lf 1106026) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 112156226453562) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830104726) (lf 5460866824533992112136) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162407) (lf 7305703377987562766374) (lf 3162407) (lf 3162407))) (node (node (lf 153933104447496) (lf 94564040146984) (lf 153933104447496) (lf 153933104447496)) (node (lf 13356277955) (lf 1035940071595622476) (lf 13356277955) (lf 13356277955)) (node (lf 127558517031076) (lf 855785093397463048) (lf 127558517031076) (lf 127558517031076)) (node (lf 3244369) (lf 1044957171689521246) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485861384) (lf 1130494775867523092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960551) (lf 891813890684928012) (lf 7449960551) (lf 7449960551)) (lf 918820095219302428))) (node (node (node (lf 581639) (lf 116557561364538) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 1035951066443415604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1130514568956166192) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 936831191771381782) (lf 17249018081) (lf 17249018081))) (node (node (lf 9731940489) (lf 7527046286976412385308) (lf 9731940489) (lf 9731940489)) (node (lf 16644513974) (lf 7822320312737077985344) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 7674512142180183867400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 7674728331454972461094) (lf 3211569) (lf 3211569))) (node (node (lf 85772310036618) (lf 918834384642424872) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111478853827) (lf 136347495776346) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777095) (lf 7674737322161552801800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 999913472794493008) (lf 3490145) (lf 3490145))) (node (node (lf 88253503491431971867082756) (lf 1116987273641410604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044949476249731208) (lf 1130500273559961622) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657385143260479536) (lf 6125012668180596998164) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 954857684640038923) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 11543461932) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1130517866014703642) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 8560081965106489327636) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 1035937874518523976) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8486421108292781178934) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 138001460691006) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 10469457948) (lf 14161207443) (lf 14161207443)) (node (lf 11732412989545260630046) (lf 8486421118188385828936) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 828752500516749320) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 855785096081817648) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 954875276826345512) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 138001058430984) (lf 13490512067) (lf 13490512067)) (node (lf 8121032777) (lf 7674512144379207122956) (lf 8121032777) (lf 8121032777)) (lf 3252619))) (node (node (node (lf 1597579) (lf 116557561364532) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 12214255668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 1130500274633703462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781943) (lf 936830092259754004) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552966797) (lf 737287) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460461703188) (lf 12214681654) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120960574963860) (lf 1130531063375659082) (lf 120960574963860) (lf 120960574963860)) (node (lf 3195163) (lf 8781442902787499622436) (lf 3195163) (lf 3195163))) (node (node (lf 116558702747780) (lf 116558702215196) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953559225) (lf 8265096220299510841420) (lf 12953559225) (lf 12953559225)) (node (lf 1859747) (lf 8781397851398063046664) (lf 1859747) (lf 1859747)) (node (lf 3457353) (lf 909834889216999492) (lf 3457353) (lf 3457353))) (node (node (lf 15100797085) (lf 737320) (lf 15100797085) (lf 15100797085)) (node (lf 48933166964745) (lf 1130500272888872972) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 7674584201973245181964) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 1008918473160097844) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448523) (lf 1130514568553513002) (lf 14027448523) (lf 14027448523)) (node (lf 208915397509228) (lf 828759098526138390) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 116554273030202) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 7010393326728413020168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 8781442903887011250214) (lf 3309863) (lf 3309863))) (node (node (lf 50029859676187) (lf 1116987273641295912) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624729795) (lf 136353133035596) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 936849886690279432) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 8191246189211708604484) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 1116987273641361452) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 138001058529300) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 855760900920426508) (lf 16040902862) (lf 16040902862)) (lf 1008892087766876188))) (node (node (node (lf 1630343) (lf 126453166161978) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 868404) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1130525564072607792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 6493992588950267789338) (lf 3162371) (lf 3162371))) (node (node (lf 1187977) (lf 918820090991247388) (lf 1187977) (lf 1187977)) (node (lf 34638576115739) (lf 9150485886046581620800) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388194831515674) (lf 6051207670890045292552) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473717) (lf 7674737338654227218470) (lf 3473717) (lf 3473717))) (node (node (lf 1279038238836817932) (lf 1035927976698888232) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295802051) (lf 15033253984) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 936823495189987336) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 94569074278532) (lf 7527172396562072010796) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 1130512368188047382) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007735) (lf 6493992585651732906004) (lf 1007735) (lf 1007735)) (lf 9329000488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922481355735084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 126455380754476) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124496039062568972) (lf 1130494776941264932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1126035161941164210) (lf 936849887495585812) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 24740152582149) (lf 954875280248963148) (lf 24740152582149) (lf 24740152582149)) (node (lf 105564995944592) (lf 954863182601158710) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 1130512371275055172) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 6494019616045590200356) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565935550622) (lf 954873079279550536) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212113) (lf 8560027915313891016712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 936849889374634032) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1117004865827602472) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1130514566271811592) (lf 15503777987) (lf 15503777987)) (node (lf 16712016103) (lf 8781316788803793485836) (lf 16712016103) (lf 16712016103)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 9329000500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11544125578) (lf 136347495383092) (lf 11544125578) (lf 11544125578)) (node (lf 8707854109071898083468) (lf 1130514568285077542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583272) (lf 1071938082557329428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046286980976582794) (lf 1035951068926492768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 105559156588602) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005383) (lf 1130525566220091472) (lf 14967005383) (lf 14967005383)) (node (lf 3326235) (lf 1071946878650351652) (lf 3326235) (lf 3326235))) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (node (lf 17248559289) (lf 116561923440716) (lf 17248559289) (lf 17248559289)) (node (lf 15638225061) (lf 765686709349597192) (lf 15638225061) (lf 15638225061)) (node (lf 3293515) (lf 108863999901766) (lf 3293515) (lf 3293515))) (node (node (lf 105563720745104) (lf 15033172008) (lf 105563720745104) (lf 105563720745104)) (node (lf 44535120437257) (lf 1130514566540247052) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 7305658327697637818380) (lf 7315742765) (lf 7315742765)) (lf 85771235426332))) (node (node (node (lf 13221601413) (lf 1116992772475125814) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 13690830900) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130531061228175402) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 936849887629803542) (lf 2056381) (lf 2056381))) (node (node (lf 927828394321723526) (lf 954848888546983964) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651925142) (lf 126450683035706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 6124985639985762959368) (lf 5973385289) (lf 5973385289)) (node (lf 3457321) (lf 909828290939273254) (lf 3457321) (lf 3457321))) (node (node (lf 50031738740763) (lf 112155286732840) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 123159530176596) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 7305766411889671651336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 999906875724726340) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 819749696221659180) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1130517865612050452) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976913) (lf 6272568606372032331796) (lf 7449976913) (lf 7449976913)) (lf 94560953106443))) (node (node (node (lf 79791760605864921497911300) (lf 475143) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 100062672142390) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 138001998348358) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260675) (lf 792718202718519322) (lf 3260675) (lf 3260675))) (node (node (lf 1712273) (lf 10469408796) (lf 1712273) (lf 1712273)) (node (lf 11585104751532957909018) (lf 954868680159297600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 828744803935240200) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 936839987864404006) (lf 3408183) (lf 3408183))) (node (node (lf 10537361557) (lf 112155286781992) (lf 10537361557) (lf 10537361557)) (node (lf 117111478853765) (lf 16643981418) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 8781695088973470040072) (lf 135805189808295) (lf 135805189808295)) (lf 3457387)) (node (node (lf 88858040197222780681601030) (lf 109962706092076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 1130534358420930582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715)) (lf 327691)))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331929608) (lf 900819985864507444) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 130306155323595) (lf 138001058660388) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 855765298966937620) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 112159515033676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1035927976699183158) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 1130514570432561222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326223) (lf 8560054952304818077732) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369022) (lf 13422510152) (lf 21475369022) (lf 21475369022)) (node (lf 17248821471) (lf 828753600028393480) (lf 17248821471) (lf 17248821471)) (node (lf 3342661) (lf 8560145030894435418160) (lf 3342661) (lf 3342661))) (node (node (lf 1826975) (lf 1035944469373550632) (lf 1826975) (lf 1826975)) (node (lf 44535120453701) (lf 1130531058946473992) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 6051225687487578062860) (lf 136355080093896) (lf 136355080093896)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 425995) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1116998268757737524) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130531060959739942) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477928) (lf 6272631657866327261206) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 385055) (lf 1117019160754192486) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 109957203165242) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 130850138996824) (lf 14966907031) (lf 14966907031)) (node (lf 3490077) (lf 7305676356389798494246) (lf 3490077) (lf 3490077))) (node (node (lf 1543675913) (lf 819749693805658152) (lf 1543675913) (lf 1543675913)) (node (lf 4765294659) (lf 8486511192379956658252) (lf 4765294659) (lf 4765294659)) (node (lf 15637979301) (lf 7674638242969750470664) (lf 15637979301) (lf 15637979301)) (node (lf 3457357) (lf 1044946176573243466) (lf 3457357) (lf 3457357))) (node (node (lf 123158188507280) (lf 868392) (lf 123158188507280) (lf 123158188507280)) (node (lf 48933703852041) (lf 1130534357749841932) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941709) (lf 8560054939110678544396) (lf 1941709) (lf 1941709)) (lf 85771235524636))) (node (node (node (lf 1105927) (lf 109960491499578) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 1117009263874179124) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 138001058758704) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 7674737329858134196246) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 1116978477548240924) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 126450951569466) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 7010429355525432049672) (lf 8120967257) (lf 8120967257)) (node (lf 3260715) (lf 1044936279760633894) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 136347495333928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926090784102505085681668) (lf 123152416637018) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 7305793433487435923464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 8560226107782356140102) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 100067101294636) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 1130488178931875862) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449747505) (lf 7305586274501646270484) (lf 7449747505) (lf 7449747505)) (lf 109960223064104))) (node (node (node (lf 109960827576454) (lf 954868679756480523) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 7822320307239519846454) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 138002669437008) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 1044936278955327514) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 819740900128636956) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 675614716802023432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 7674638261661448142890) (lf 3473723) (lf 3473723))) (node (node (lf 10537312397) (lf 7114014760) (lf 10537312397) (lf 10537312397)) (node (lf 14295801989) (lf 1130480481410842632) (lf 14295801989) (lf 14295801989)) (node (lf 9076843046387410583718) (lf 6124985642184786214924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375473)) (node (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 1130496975293464602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 7674593213570546450452) (lf 679987) (lf 679987)) (lf 94567328546860))))))
set_option maxRecDepth 524288 in
private def p31717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x317e15a8313064e317a836cc671fb23192373cfd9194900260049059206e401c3738c46976303ec080903f17fd1b9e83a8c850012401c82c819d062a0c6415a82cf0dce2ec27d2c04f1f491b9e5f5824104f6022403686e7031a040403180dd048209ec044906d210a035c21c908aa10b03dc83ec5df18fd41b6049881b0b4e31e2373c31b00da30148049043003a00c40b581b100f207bc60f80dd008641b404e828d0d1a1e843735075a00e317a1acc093089e035a004c06d06b2073c83a819d001141a63c78698801303a41ac81cf00aa0234833806d190a0c5418c80d706360ad4167905f20d208f48388009040642146028c5f00da182c301907d0af211441c9807d210e086c641507d84ea10e4036856d20fa2fac031810121120384845c0c30d3219d43508134a1131834301908708a61332843c5df173142165f5818d18090026004907b20fe3e4c840818d2107177c5f950818bbe303a83fd079182606545ef5079831a06445fa40098012317a7d3c007070d00268388439039e01b43058603001203940708fa7171631447d284510af2080a7d3c0e51f4e3f64228845d1952303c83c8cb69f4f03840e7806d0c16180c101857920fa2e14837844f1f4e2e5c2d389aaa0fb166403e400984ea0a3481286e50012018c033867117ca2fbc36c8fd9045a169c5f85071810e02245ff506f81ca03845cc5069839e01540f74359811a419c0368c850cae194c307860d04ca41a40ce831506320c6c16182cf01d2035c82f906f2042044c8388c4717d6317c602827b031a021c21c808d0c1a182c031902501ca038463f8b8f0096113c22880b51f7e10a41ac507b980206345f3507198be41c460f5021811a05fc8105071847e311a837c319058641c4025906ea0f3169c27289aaa0ef01b483ac2c3040141a600f9069033a41c2839c77d0d6541c60368319058603a403c906f983e41b662f8215171d41a632b8653011a419c1329069058625444df8c4720d708944c15069833a0c62833c1d70475419619282c30625418e15a831b1fa9418613880650186409434c831b0cea0c4c36582b503ed40ee81d86c6a0bf05e48214fd5851a3f540fb505d8f3e1b1a82dd04520b3195c329905784d209b4829c09120a54156136905383a208ea265c4071fb2108c2108ca7193a32ec033843d067e0e7c8278cc308b2143428784caa0a31e7c390504f887a019c0c8904d81861a64825c6750e4a0e12824c6af208f1e8434b5045833a0ca418a4c85a00e3212821c08f02c9401e0ce9006a083039c03c503f8346402281ec103027940ee3cf8682a07301ec1e884c2a06f024411b5035884210027dcc0931f7140ce33c86cea0633f64266502f809601e23b9c7a70ee540b6162813ca0571b3c06186790d39409e0479026817b02fc05e9029839207da813c10b02d1409614680c30dca1e7c34a502381ca0a3437286710d2a030c21d843d2039408602980b0a03f1124222901d994e3f646595015a02a01e280dc0c9063140660369017839e08023c2c5e70cff19fc3c250158ca6182c02780510a91404e010803503dd40460288f8e8f471e8c327500f8caa1834805500d81de01e2805c375095940260478168a00f0c9c18a50058c1a180c1cd845d098d400e3068603099140061b88fff89ee12b27f9cff30df107660ec81db0c2d3ff62cd863e8d031a043cd40a7814e10da7fdc15302e13fe63c986eb8f4e1baa33ec7950cfa1c3c18e4ff78c5619a416f86429feb075401b470b8e161bd63d886f49fe71ec43744fbd855e1bb63278fbd0dd918e630c86389fe31af43a6c7970e991d563aa87b10d711aae34086aa9fdf1ec43aa4fed8d7a3fae3cb86ec9fd30bf4332448789ee16fc1bd842c88fb11f406584869fcf150c7f2c65f09593f8e00e8033070108d604881d104693f8625f84b702253f7e03480f100f13f7632d866309e206ec0dc819d06753f6e083812487fb0d3c1fe4fd98126115c1a784049faf040c0924fcb9f9635bc1d48d689f973f2c6b883ad1acd3f56363879f0dc93f4e06480cb0a193f4631486449f9f0bec3324fcd819603540dc4fcb877a0e9c6b54fc980de18b41cd4fc780d203bc03d4fc58e4e3f0e3be86a29f830e6c2b5c5630ad6185a7dfc0cf01a600da7dec7970f5107560e981d50c2d3eee0498b9d1f7311642024fb78c5218fa7dac0ef033606da7d9c46101ad3ec63028611098d3ebe0778fad833606e27d5c0ef1f5301a403c4fa79f263e620e0c4f3086d06ee0e080c903753e9603483db00f93e8e28e845309093e8603483d900f93e7e07a8f9d86660a62265c38508de1c843cf874287fb024c22b83fc898b132c30384c49f37148c29086649f332e5c2728b9c8a33067c0db81b90cd614643324f97898e13143168f949f1b024c1a48f8c9f2b114403783c9068e0e6a7c9c19f0a3a114c2864f9180d211441e8839a9f1f01a407983d700f53e3620d844f07f93e2e31184df0c713e262e1860d1f0f13ec17f86649f0b13a432787551f071ec43d1423383ae08ca7c0c64b0b6a0fb42d64f7f8c9e1b8c3c387aa9efb18347bdc5c309e619927bcc64b07da13ba7bbc6190b2a136c31d4f758c32188c31c4491891e124401b4f738b760a242f54f718c9a0a8c18282f49edf16e42094f6d83ea087231ac6190c693dae234846d1685) (ReplayFast.packedGroup 6 0x1b9e3738caca2d71a0c8b5517b89ca141a8bccc4f09ca2d928bbc5a716d145d615d82b71f0545ce2d38ad8a23f066c0cf911ea05740ac0fc517185e229e28b7cc4704a2307a8b6c5a7189145ae1cd839d00ed1e363d3878d0c0145a60e482f1047a08aa8b3c19f182545965519163860a2b6a8b0c059024917262e48aa0a21b03340e181c92219457e62c8251185540c6301860d0112022c8188c4ea2bb09e41378c60a2b715d42ea5159850231628abc54d04050c36186915586360a628a9c5690ba9407e226901ea0d341a40fd51518efa1c12823c0170186411c339514f8d3a08ac370c75f0dc1414e60e9053188545368a68c1484a30744128514d85e2316235ac18f010e1ad238ec78f0e39452e384872aa293023412982368e0f05fc7eb46b58612056c383875f0d69451e85080c2a28b015412b81d103dd450e34b80c2a0930bc4061904902b5450662182f118c144fe048906684a302441288238a0ef073c83b4bcf827e2f3a89ec6870d1d44ee178822aa273068c18a4bc5811208aa0b2c6f912560594813808f0cae183c30186530332417c82d913b05ad05964959027227244f45f0808f033205940bb813f178944f649586f9227a07bc813860f0c0600c40e7903f05b944f6047801d033205a289dc2dd20ce3e7c13451399256023c4df81e30332402482f8031226e29bc0f28a1aa26f195c329823b04d51bee3d386faa24b1df436f511981920a62495c92b1786449489b8c010df226fc1078c0517f60b1c88c8bdea26f429c88490a70df2183c301913706660b5a89bd0a70df2183c301913706660b5289bc6f9058e301289ac74922671c2434950a781ea0a62348c6e10ebe1a4212dc08d01d6096c8535131a08a3002495c92b17f244b45c2912f809e3eaa896c145182124ae37c89bf14de30144958b8504162fec163813f17bd24ae08a86550c1a2974257892a94bb01a432b86550312427482048f39256297408d88f29257046408e892aa24f0e9460451178c6e2f0632787930f4e1e92463c6ef0daf1e1c36b46f9955e449c37c88c7222e2f0c813819920122f0401882b904022f1a88bd1270caa183488b811d14dd449e893912b811e04140bb8166a2531df434d5127946a2f7c88c9125970a4486034804d201944660a18c10946b01ac0818a2b833604f2340c6810ea11be64df86f91456301c63a82e1066628d432b865318c244840cc905f184209b40f289e494570c4c87f832718091be637c8a2b0c06183486383190356131a515c6f921fe301237cd11914562de48898647053e0bdc37c87b10dd20abc0a08c8ea2470674822903f20be00c400e905903dd448604786570ca60a0c0cc816920be00c400e81ef047609a2860d0c1185d447e301860d098d44762cb8544a2370f3c2405119854629bc30e864705ee1be43d886e90caa183453782af022a047488bc4af16b544563118637057a084418e47958f2e1e52889cc07204e2fb25f5cbeb2223409c602474b8f4e1d2a887c61d053e0aba886c23b1891441e18d910715c5442e7c99080a2130c946025107955e0c145855105a11e172e2a685caa2070a7c1565101811e08da87fc1a3063143f60cc905ea04f0684813502181d2408287dc4550ba1320e6418950a0fb2ffc2d38c0c99070a0c87d8009190a401c6188209041e084460f8b8f190603bc7d2907ca1f7401c87d8951186208241078c1f171e013c8754f999f322e1287dc19d06320b3c2e686030c1a15d487cc4cd21ef11842e850f588aa035a879c26f04e230b25d8c06318aa2ec40ca8134a1e30d0c00b50ef820a40fa876c1cf03dd43ae034807921d3032c2e8502d80d6069c81650e781aa1742872c4390ba142ee00e900c8db31e7c36c4c19983242ec5d650e38c1a1322870c5df1951437e6278fd9189941860e4906120d626fa86ec091046e08ec11e81c320c1436e0e4855d03f9436606190d7a0d240a286ac78f0d95434e07080dd16fd4346104820f170d3066124824118311a1e3c78686a19b2e5c7ec8b94a1834304863c1a7058a0c62860c009219a431c6428be32182065461e8f93219f177c61c50cd8106021c0448bfb185a068c84250c781b203845c48069218d43060048be3218232148648275064e0c4c15a908aa197169c61b50c9888e112c61b8fd91869422e031908aa18f038406e8b89205e2eaa860c0fb02024302862c0e50185430e3d886f8a18340fc5fd50bf81aa0c62210c0931fb210045da8421194142f630e82ad1ff218da85dc23f175142e60268fc6a16f183c301819d200e0b6418c50b5986e157464f50b38f421a32858c2b5205142be5fd8c0d0aba3f646054f838c02193c7c1878aa15b328425f8cb6a157171c5b450a981da429e02a80b0a14b1e8436d5069a0d21b2a851c065211d428634a879f0d15427e046804b0161427632b8655009601340c44671807619e403b81f90d0600543388721070d40d622790349f4f111c2258c9e8cf71cac061867b0d3d19e636386cf0ce219e434187291f4d19d633a909b8d32030a84cc5df18a1425e06186950d3219c433a86830e4a3e9e7d38076a12b1e3c392509380ca019c61a509184ea177c61c8ca1211e112c36786790e520e2a847c1c903f142362ae9088a06b023481a508986860e32842d009006208ea83ac06503ee40a40e1823b1885)) (q (ReplayFast.packedGroup 6 0x24ec2e38938a2af2eec5d58bb517520eac2ae820b212d21e60aa901f010e0644181917f00c2030c34c878f0e4a1a543cf868b0c0616947ec860b0b06024c8d58c2d0aba2b840a991eb18a2470c227803b234e027a265c093010e447c62c8237047608f401a81d1080630ac20384cb007a02845df41cb81861a643c786cb205607ec0e582bb0bb23e0a2d2d1e702aa139465984e3203e0644043911f00c245ac627827b23f621e4645915701861a5c34c869b0f421e3c3be86db0d961c148f985a4a2af03848ab4879989e0bc443e887923fb03dc06b51fba3ce47e622891f78c06183426151e381960a628b5c15509ca32cc80f8191010e47dc8f1916aa3ef038406d8c6722922eda8fac20f20c147c685a8ae0a3cf139465480e302aa32cc271901f0322021c88f806123ce45ac627827b01861a5c34c869b0f421e3c3be86db0d961c142d2806d23e2322c8f9d045001147c66548cb305e221f406b80f522eb177c63345a584f6447c61b85a519160c6418a82b523dd169661b81c904f62dec0c880870c8e0bc41158231061e16dc2d29174a2d701840489067047630dc01380350386074413f8c250186082c01e869520561e7c2a6916b2169479e2728ca901c60554659901f0322021c88f80610196118c1c191e3189e09ec06186990d361e3c3be86cb0e0a479c8d68319062a0ad48f78c37058631e28f7c0612052083c63c832518cd479e2728cb304f632a40c882f106160c6c2ef829918cd478e06980cf02aa1394659901f0322021c88f806120ce08ec61b80310386074413f8c250186082c34c878f0d9607dc15a813d063246d415c8c8a82ab477c87d8154a3bb0384221918c82ab05542e84159887601841a181588cdf01840acc3ab070d05560ac8cad196e033c22f8ca506860eac8ee8c9102aa315433791dba3c641e286cd02923a219e2337c3ab02b232b41a1843b00c219bc8ed4c81864a3202337ccad0876038c04380610e4a1e3c34c80c304de47820aad11f06320ad465b80e3010e0184833823b187a070c0e88c29041600f403b86830f3e19bc00b815521b147760ac845f194a0eac1a180cf0876038c0438061031e472c62a827901861a643c7872523b70e1c8e8c54d0b99472e0309067047630f40e8827d239630a28e4c0e101b62eba827c405067a413a8cad1c9018505662e8815909ca180c306845f08b647742665157a08a319a0acd0fb02b143c6048823b004e476a0acd1df21e209e48f384e5032205640438061236a32a408080e3087e030c34b86990f421e3c35786db0e4a1b2c0ad91570baa15348f68c9f22b630dc15c81c903f9455e654843f019e034c065845f193e0eac8ab91d1045543c62728191010e43c48ca809308b600a420251e7a1f6479a8edc6570ca6024411b823b01ae07448ed51e780d605648ca827923be13940c8808700c232a4071843f01861a643c787250d96479c2ea854d23da327c8ad8567186e32bc109908ea3db10fc8f5c06123d30eac1c551e7810e139465480e30322018421f80c30d321e3c39286970f421b6c357806b019e032c22f8c9f0756455c11591d102b6475e0098384a2af01840e1801503920e1c8ab8c36a3a305ac32a8653047a474405880b700ae10b28e8c6550ca610cc5db809b159946562728191010e43c48ec91d121bd43c66548c4f087e0244833823b239a070c0e891d682b3055c0ac919521e232448038c80a3cb00a406b5195a3be46528e9c23f190546568ca84e51916401c63c519589ca0bc48e98027004600a4069823b2329478e8638c80a1b332dc043843b23c6315413b90d8a3c732dc21d808721ba47868228c6ea1e3021c1788c550122419c8ec823b187a32b40e181d104fa30a4105803d21e243ec65b50f180c2038c21d902b0186153434b85d50f42117c33990f11949477e22d85d0a3bb322c8638c78a3a713940ab808705e2474c8d5809120ce08ec0e181d123b2327c8eb84510ba1476e076826ca3b3024411d803508b610128ebc061193e32a461b8c2508be038c21f827d041647562ea854d2055474e178815721f6474622484e5010e447c32a8653239a024c22d8401080a0d2421b91cf81d2035a8e6c061189e32a4048906701c64732827c08701c60eac82751cd84760eac61b81d104fa30948e5c0c3041600f48e4c6990d0e01da8e3cbbd206a32da8e2cbbf206a32ea8c2cc91191a2ecc2729184a38731545d68c5109ca40d462751c1a2ee322a8dfc2f102c146f65f68bf1231e0fe28ddd065188d46e61788ada8d3f1a7c06151b785e246428dacbf509ca2fc28d9ccc309ca40728d8cbf7088e2fc28d7d13f189a456c86f844718b146a68ac91a8a35b32246488fd909ca322a8d5d0df09ca31528d4cc4904f632528d3c407080146960648294a347081c14882b506360c228d0c165233f41f460a43f98b4e0fe28acc27922b1467627e919b87064666301860d0999465e34c878f0e4a0cf401a8061074a455c1c35195880a313a8c9d065190146462d38ae2a31f09e41788013002a05841f88230a31b086c1d8909780c2425a8c5c67b0715449e19e8349224e0e128c4cfd919592626143828913113e9e7d38ca7088632ca8c3c6950185461681a8c8aa30745741398c48a30341c45ff81c9205545fe8bf827f050230ca8bfcc4104fa32528bec03d03d1) (ReplayFast.packedGroup 6 0x1a643c78725189e30b44c18c4d097e139a4c1c061211919d60aa90f7196619d421d88799f2632ea33acc590122419c620830322fe063c043806101861a643c787250bae329c25f82b717ed175e1a185d70bb30ebc66045d780c20e122d2c6990f1e1b2c62c809120ce3104181917f223e01848af820b038a08ec0fb802700620ad415c813d17ed168e629814317c9156e2ad8c9f087643ec650455b888610f487d8ca88ab309cc13e8c2e89cf0adc5f2430f80c230d46268c65012208ec10781c303f10bce87d91cc856f04040e5c2b9211505560aa82f303963f6465282b7061e0aec64891db05df330c273827b0896021c03081c905de15742ad902a85770c3c043818f05e20aea187c0db01c6471a15dccc304f63f64652844b0126018406186950f3e1a2c15d8c6f0bbe32dc81a844f0aaa2ef215dcfd90ab2330c652844b04f6018406186990f1e1c9415d806d0d361df4382911f23ca32dc2d1866f0a9a081c15a830e8b47024c19e84050196455215dccc3194a112c0308c3d0aba0e2a15bc15505e6330c0e58fd9194a112c049808718aa419c61e827f0aba168c15d8c91031e0ada2d1c87903950ade0499067187a15647ec8ca5056e425c2adc20f18dd15667ec8ca5074a0eac64d8f8d196d0ade7ec8ca50126447c8e591e5075632da0e5c15505e6330c65681cb01c2036c6378bbd208a32448a482b68aaf160c186c55d15bd072e0aa82f3198632b40e58c91057631542d3830d09cf30f48c98008861b0bcc1778c6f041e26fa177d11f19020c5215dd11f00c202448339037187a08ec18c8315047a09fc0e181d1056a0c6c614820b03ee1b1c3cf86e5051a47820e5c15505e6330c0e5913f056f46dc62a41cb82aa0bcc6618447010e063c030828101861a5c3d086db187a072c62a85a705e2072411841cb85e630f40aa8cc3088e021c0c780610502030c34d877d0e0a139c5be8647061a31bc10785d903960c3c57182bb056e168c7c141cb8bb2021c0c7828105de072c2ad85571f050fae2ae838c861b024434b87a10ce61a543cf868b05e6021c0309149046e08ec5de823d038600ec185d1fb013a0fac0a8c151002d0bce0aa85a5061a19d418582f301b6038c8f9918485e70c340aa85a50cea0c2c5d8827b0126407c0c8808700c2030c34a879f0d160bcc0048c610bbe32348e191848aab09048d342f382aa407c0438191061a169433a830b176209ec03080c30d321e3c392911f23ca0bcc2ac8fd915c6465c271c5c723d50bce88f91e5010e064413d84e305e615542accc8d20ca31fa2aacfd9232e413c2ac85550c06191c32885c70bae3e0c30c8b7916ee4194321430b8322021c178830b00e6260a185c27900da088c7ec8093203e447c03086570ca6030c34c869b0f1e1df43928705202e47d418591e923da40d47c6844f04d2100406b89e908f20a246318ac5074a31928f6d1ed18d547a65718fd9203e01842e385df23d231928fad01f04f20184061869b0efa1c14639830b23db0a2c4c151c38482113c8d3d1a723f5405e80f806101861a6c3be8705061e0c2c15a831b00da195c329829901d6405c1358292a09f018406186990f1e1c948f646758b4a19d48e180e101b6038c8c29045209d470e18681550cea2ec413d85a51fb2024c80f8191010e447c03080c30d321e3c36591ff23ea480c8e1844f080a00a48fe5203a03e021c0c88bb104f6018406186990f1e1c94901855d23d9480e61990c1a18230c28facc89186a47d463251ff82aa407c0438191061a19d45d8827b00c2030c34c878f0d9616947ec911f23ca480c043819104f6018406191ff240148166448315064a31da901d1c3194147fe8ff9196a403447c64ecc33193a0c528ffc6990f1e1c942ae91eaa3cf0ad418c51e58126455a8e1c27b223e018461c8c8d0392157418c82b503f9465e8228c888ceb055430185a51fb2182c2c1830d0322021c17891ff0ce945ae1a480eb086d19d633a80db01c6471233acc4104f2180c7ec860b0b06407c03080c30d361df43828674a2af113c07c91e5080919d6570830f03ea260a186c5a51fb2447c301860d061a19d489f8c49192b0c6416784cc8ceb19d40aa830d1762169488f8879192a45fc13a827f062a30bc64ec32518613256049823b006a100c2038405089e074411b823d0c063f643058583203e0644043806101861a543cf868b23f6455c2118c9c9763321464a4675861a16940aa901f0322021c0308c59185a312413f88790cea1a8488f8319056a2ec45f290c7188d1c663cf871906c1413e8e4903518d5327632a8653086e02bc900916a899701846208ca718e63274107803f074a01da186c5a50126055480f8191010e018443c84cb00da44fc8d5915901860c347c6844f1896465c202430da27e45640498c51061a032c8275155a27e45648aa830a861b44fc628901f010e0644030915901861a6c3be87050d321e3c3928c5923d6153418685df18850c360368207056a0c3243cc093223e036407080db01c6470c11d802701ae113c63591491775132e0aa830322fe180c2d28fd90c16160c049901f0322021c03080c30d2a1e7c34584cb10f208dc11d803503a21014201844f23ce48060a991ff95c6171c57051fb807602828f3c407047a018406186950f3e1a2c301860b0b06028c8ab80af22d7))) (q (q (ReplayFast.packedGroup 6 0xe2a848c093080930ee2258061070a0e341d7855d187507f61a281510ba22ec40fe855d240107f6030815102aa447c286850f068a0e0c2e88bb1075642441fd844b0c06182c2c1808703fa2b821fdc44b07061a5434c879f0f1e1d0c392846f070a0e2c203833d07f642d2848c3ab068a05442e88bb10896055488f850d0a1e021c0308343070a1c84392879f0f1e1d0c34c846f07da2b8c0fec157018609fc9004151868a055422e84611762054433a81fd20cb177c63241fda23e0d140aa845d240a05461a2815508c22ec422e84530c16180c0a88c8d03fa31ac0048c390b06157410789ba83fb447c1a2815508a605446468315064a31fa0a8c34502aa11845d881fd02a2412e0048c9d8bbe31820a8c15508c2114c0fe83451762054413d83ab08b2117421c808700c231e42d38acd0186055c5714c7980c2319c61b90b5041e4242566c6990f1e1c9436ec3ab00c22b320fec34502aa11640fe86dd1916419463c46dd993a07f41a2815508c22ec40a8827b075610e406580d3010e01841a185a722ea080c0e1823120961b728bac54d02b21c8c14a87a1047a1b6c1174c9d82aa11641a28c9d213341146454c9d8872021c1a2815508c22ec40a8827b00c2055c614c0c30d321e3c39283ab159b0d0c1c241fd868a05540a88459223e07f45668c8b062a0c9463c4acd82aa1184301845d0c16160c1a28bb1223e169c56f855d193907f61a2815508c22ec40a8827b08b210e4043911f00c2055c06186990f1e1c943659201039215740ac81fd23ce322a0a8c15508c20d140a88acd227e00246244acd82aa11840a883451762116422e84390c16180c2c183eb02ae2b06570855d0bbe30ba1f5c55707d645d22abc27504fe30ba210d099188505461a28151227e46ec6244151868a05542308bb108b21174229860b0c06160c0a891f10842155c8a490451891155e1a290451765108632a8653012a102c2198acc82a30d1421c8087223e055c0a98557084205448a48c49062a0c946234151868a05542308bb108b210e45d681511755155e1a2815508c22ec422c8439189e30dc0a8c27f02a1108601d83430816027c347878f0e4a30a21a2c155223e0d1406c80e101b6038c8c9918505e2465c04685570cea469c2108f93158142b615c85a714ed2b0633a830309fa183c3018ca9215a3e1461c82dd0572174453b85a7197519d6229845d1941155e0aa834501b6038c8cb808d01c2464c8c282f101b2447c038860b0c060e0c33a91a70ba2155c8e28583206a100461c84230aba32641ef8ac0a34f01b406b467582aa116433a51979f262eea2abc5d11f2632a465d85a70aad464e7c98c6aa30b3e4c8aacbbb2292314243ccc5922922efa33ac34501c6036c070815508a6314c6548c6b177645248db8c508aaf0e0c30586030aae30e21a2c3450cea21e48aa517d8ba240728aac15508b217448aa515f8d0a1e8438d8360a2ab3f641f4901d088232ae7c98ca090f319d40aa8345089610f443c84590ba121e643c81548ceb055488f834508b214342878093080a0d2419e8401080e3f6433a8279031e021c03080c30d2a1a643cf878f0d161d0c3928cab192e00fc8278c65211a108412080a0a11b0edc237504f812610141a480290802194c8f280d701d60702655c061070a32661d783a519310d160aa8345209e32ac0aa8345209e10e4223908ca09f110c21e904e868b19d40aa834522aa46dc655cc9f097e2fc40a18caaa2ab0d140aa8647211b17445bdcb7b028633027c2d0ad17e52dee65384bf17ed0ade0c78087056d191e22e8461194d0d1633a8279010e063c03080c30d321e3c39286970f420bc40aa84fd0c8e42348db8b7b0b420d141c245a1875e32aa1a2c6db010e00541a282310b423e1286fc0cb052942360aa908d21ee32ca846c67504f2021c0c7806101861a643c787250d2e1e8436d86af02aa463c6148c8180c2314c1c2838d075e15342ea8cc098a7114c2308cba985301846404675831e05540438675012611642028035185208ec1f490df0896477c62c4c2988b2024c2028035047611640498405067a0fa403090df18a61c943c786990186477c8ac467582aa19d46148441088e413e7c98ca8985319d4140818f02aa021c03080c30d321e3c3928c29227e313c80b85a3989a12fc2d15017a27e0d0c629c061070a0ebc6294c8187560e12614c6750502063c0aa84e702a230a40aa818f010e32047c1cc35097e2f8c0a18c3a99030a040308c810185326e636814317cd3206048911f0cae194c11b823b047a009c0e181d104da320422e91ce99031a543cf86c118ca308c107917c98530a04043818f00c2030c34c878f0d961c941c183eb186e42d4633820f03f200541c643eb810e018406186990f1e1c941a1830b07d60e125d4c0910d2a1e7c34180610476074460b803d042a01dc1f5c3af18750c2e1a1806101861a643c7872507d50546048808700c2030c0aa911f04a2452411b823b047a009c0e1815116fa0c2c64f4b7d88ba260e07a80d686171a5c3d086730d2a1e7c345808700c2308c5da803d06150546043806101861a5c3d086730d2a1e7c3458983007a2de461b8bab068605425bcc0610aba082c81549838d2e1e8433986950f3e1a2c0438061184a2ea41a1803b02a3054404e44e78502021c0c780610186) (ReplayFast.packedGroup 6 0x112c223918922dd0fee0c782f3010e01841fd84e70ba245fc06186990f1e1c942ec8c3b1f060fec17984e7031e021c03085d122fe030c34c878f0e4a176461d84fd056e3e4c7c245d980c22dec2ec872a89cf0544305860308a611742308c530cea328c61c43fb85e6054488f83fb09ce30e407c88b10d8322d406b44e7831e021c03082f307f617448bf80c30d361df43ad815109ce46e4037911f0d8232dc62a80f915c11b060c785a582a2141a273c1510c16180c2c1916f192e05448dc85a487f7063c1798151010e018406783fb22fe030c34a879f0d161b042738c2308a230e456d82f118a24554128823b046e00ec613801f0062070c11e820b03ce027408c816b024a2f5a273c18f010e0184061869b0efa1d6c0a8860b0c060e0c2c1913302a2139c64bc55d16c9139e8fc8cba87f7063c179808700c2116c22a845f195230e4650834304fa030c34c878f0e4a47441c642f38dba139c61982f302a2325c2e88bb107f645f630586030706328e2ae858316c9325e0a8808708ba118422c8c891762322c2ae834302b232f439187438f421cca273c4e70dbb10e421e8441087645f2273c18f05e60544043911f00c21b742e8917f01861a5c34c87a10f1e1abc36d87330e4a317c3a18b7b1f0601bc7ec84bf056e46f427380f515c3024406b4743a23e1744043818f00c2030c34c878f0e4a317c34b87a10e661b6c35786950f3e1d0c341850d0a1e30d46538ca3077e11bc2038ae1193e2ed6049840095c305440438ae108160fe45da91491899317e03083ab0e551b760c782f3010e018422e846108b245fc06186990f1e1c9462f8c350dba30da62fc087031e018406186970f421ccc36d86950f3e1a2c22c845d019e05448c583ab0c8e327c62f83f707e6169c0038c96a317021c0c7806101861a5c3d087330db61abc34a879f0d06118422e845902a2462c64f8c5f15c20fca8c5c087031e018406186990f1e1c9434b87a10d5e05448c582f12327475c0b0518b810e063c03080c30d321e3c39285a509ce1574128909702b2082c6124abf887e10ec37342f3957e0bcc0a8911f0ba245bc0379177916a260a8b7c60b0c06329c2c190ab16c945a603080c30d2a1e7c3418077000a40aa830c0f503712afe1798151010e01840678439157e324464481911fb2117c645917f1762030c34a86970f3e1e843458733197a001c8309177189141868a48237176608f420580a0997b0fe41f98c49081645245d94abf85e601840a890610872021c0c7917f0186308c34d877d0eb645a455f83bf031e10e42838cbca2d3063c21c91338a0e30f255fd1331fb21a6c3be875b0d2e1e84399815122d216941788391157d45a60c78439019e05440438507239632b41fc8c54a2671a5c3d086af0d2a1e7c341818f01960544043911f00c2001c009807702c2057410582f102d645bc19981b69847054461a8adb05e231341288c23041626ba830c18f0872033c043845b08be327c61a827d01861a5434b879f0f421a2c35786db0e66317c1f98007231e325e6269149046e2ed411e80a098bf09f406580cf010e101c204840b192e2ed48a48057189a45a405a4ae1831e021c0308007231e01dc626820b04a2308a179c08700c210f41d582f30ba245fc62f8c9103222b8262fc2f30ba245fc1d5843d010e01840c78ae181861a643c787250e570e0c1c2838b067a0d0c84890b519650bce1d5843d010e01841798c91186606443958bb122fe15748c5472b887a0544043806108b6322c1a1872b159b47440ac472b8e461c943d0878f0e661a641f980c3081609dc1a2cbb322923122179c43d070611940438061031e0bcc8bf846301861a643c787250d2e1e8435786950f3e1d0c0c780cb019e0eac21e8151010e447c0308385067a004c201815d080e05ac237850f03710bce22d818f019e0eac21e808700c207f4061827904fa0bcc6168343229208dc1c28bab047a1cac205913323f507f603086970d321e843c786af0e4a0e140aac18f02a2021c009834302c20bc4179415182aa0d140a880e101c62b04822919282a305540a88c5f15c243dc0044151959a07f40aa84fd02a22b8462f8f93010e30e46358ca11f0a083c7ec818d1952111c83090dd18a105460a88345209717445d84acd82a22b342e88c5f00122b8262fd04515c12b360fe8155068a2b345d8844115c241142ab9065097e177c043814d20f62f9c0808c5f21152b860fe8155068a0fee64484bf17da050c64741fd82aa05441a281fd07f62b842e8800915812b861fd81fd02a20d140aa808700c22b345d8844b1876155c392878f0d32030c0ab8f930c060e0c3058583187215745704acd82a21742560cf9319190fee0fe8151068a0fec2e8904b17610fee1d5843d03fa055488f81510a1a143c1a2808700c217445d885571582055c0618acd07f52b0630183830c16160c56051978e521d7c36785cb03f107f60aa834503fa45d284cc2cf0631232e89f86030c1a312418c82cf099107f688f815502a21434827834521320d14030815102aa447c286850f03fa0eac2e88bb1087a021c1a183850e421c943cf878f0e861a64237840b07da232c061815710e2461607a91a6919744fc13d8bad119603ac8d341fd868a05540fe91759f2641146464c3b88960e0c0308c3b067a0d0c84890b50b42)) (q (ReplayFast.packedGroup 6 0x45fc46580c3031e32745d848cb8d321e3c3928c5e8d830e0c301860b0b0630bc64b8c728baf05542e841fd810e0184177915d01861a643c787250d2e1e84357822302a245048c9415585de05440fe913f02aa00241f585d70cdf063c2ab45d782a20bbc0fe913f02aa0024179c3eb23520eac043806101861a5434b879f0f421a0c35786db05e6132c17885578bbe2ec2265c151010e01840b08003002201dc143822a87d7450456d42f39886177c62c415583fa447c2308155115a426483c415588c207f41c1911f0c06183464a845b05de021c030815508b607f489f83ab05e507f61d5838308ca0bbc0a8860b0c0607f42c1842107d6063c0c88bb10bbe31846178c6f0996157422c8b630b4e31e2265c061185e414c337855d041619e21f5c2ef03fa1084043911f00c2030c1f586990f1e1b2c2658319190a0ad486d90c089970bbc0fe842107d60eac11182ef084205442658557237230ca2abc08700c2030c34b87a10d5e1a543cf868302a20534107916900ee15740018bb1229a0582265d1b918c110868bf855719090fae329865705de033c23281fd084208dc11d81d104da00d4043806101861a5434c879f0f1e1a0c39286c109960fac2eb8cb289970e0c20184230bbe132a210c42118b11b06617905318e607145bc41fd87560bbc88f806108c207f405f8191115a30f463783150632083c18d82b50bb2436462a45d9819e08ec11b81c3047a3f520fec2ef0bb2088c0fe90f304ee30ba0fec5d9223e07f418c82b5062a116c043806101861a643c786cb0d8247bc61b46c1810e018461445d983fa116c06783ab05de021c03085d90476074436088cb04e230dc60b803d042a01dc341879f0e422b32465c2ef00c230bc6339053068600f4105872b80ee1a0c3cf872107091b0606783ab223e0c5418d85d9046e08f422d806101861a643c787250d9619bc2e690250a9a083c0ac8c368cdf447c18c82b5019e30bc829820b20e917666218c2d04e2083c8e891688b430bc44bc41fd88b6033c1d582ef010e01842ec85a1047607440fe8c3318c23084138820f007a46520fec3ab05de021c030855903f9176622d82ef010e01840aad15d02aa030a2d0c45b05e70bbc04380611886312413981fd83fa030a177c151223e0bcc036913f05de10e42d086c1235e174480f872b1762111c33785d88e57407c0a8911f197a0bc4655886b16f91b062d084390706110c22485d923ca17447d345d9996e32a4827850c8b4310e421e844108762afc80e850d22b6413c64f42ef8bb20bbc0c7904522ea22b2177d04505de1764179913f00da054488f85a10ba21cac8dc86c08e5732345d880f923ca1caa360cc510cdf03e436045a18b4246e4646845119111686628845118990bbe1798087223e0e0c2d0830306320ad417785d1190a31dc08088cb04f6422a177c5a105e6447c18c82cf0bb244fc0a8808700c219bc642919d05de114c22c8c51195209ec6234c3b9876030a63bc5a105e6447c18c82cf0bb244fc0a8808700c22fcc5f291e504f62fc4623c0c30e0a30ee3a186968cdf0e0c301860d0cdd16862ec82f3227e0544043911f00c230ec2e891a901861a5c34c87a10f1e1ccc3929017194631dc15d850d209e311c2d083430e0a3202651c08700c20bcc89f8c3b0ba246a42d24c3b8bb20bcc89f808700c230ec7c291a90186328c64684531921328e34b87a10e6617647c282f3227e05440438ca30576114c22c8c530e0a32a27c2c46108aa32da61dc5d905e644fc0a88f85235230ea80bcc49191a2ec48f2870519153e1622a8c8d2372314265ecca518aa330c7ec82f122e632b263bc6990f1e1c9434b87a10e661abc179913f02a2021c88f8061057614348278385188e004c8df42bb82a2021c6618c5505761c1465645d98bb20bcc0368151223e45da44dc40b1135176682285d89847117c63b470586860fe2177c2ef18a919be23084cc8bb319bc2ec818f115a117464445d98cde0bcc89f85d902a21c146248c8917623f648e0470585e644fc2ec91a9010e0184061869b0efa1d6c33781510a0e46e462a845d189919be2ec82f302a2021c03083ab0cde063c0c688ad17622fb422c8c8b068632f439a878f0e4a308a337c2f3227e17648d48151010e01840618c3b0d2e1e84399866f19222ec422c8c8b068632f2337c2f3227e17648d4808700c2030c34d877d0e0a1a643c787250d2e1e8436d86af1876032c036815119460bc40b08013002219bc115854d047a468a651d13f18aa1164623c6990f1e1c9489f9017189d308e6118c749877021c03085a581861a6c3be875b0b49308e03682c7040e15341c545d985e644fc0a8846108be22b42ec8b7b991246e462648ad831e064464845d9810e018445680c30bb22dec13c8c7496f70bcc89f85d9188d22b62ec845b075607f463a45d981963e720aad1d10d321e3c39286970f421abc0ac866f02aa322a179d04505e5172683480c287f709dc81442f385e60fec64680f902a2447c2e485d117621764644806f1fb21cae64580d70ceb02448b688ac8bb32ec48be8c328b930bcc1fd8c8d18660544305860308a21154644858309cf325c5d843fb85e60544307860307f610e427385d10bb232ac7ec84bf05ba46c45bd90c9057217222ecd11f0706112c7d391e51975139e872901f1986) (ReplayFast.packedGroup 6 0x116c21c80cf21f6155488f85a1186e0c3c606827d0112072a2d0c00308c20bbc21c80cf223e16840b480310476168c13c85a584fa30b22d1c34301160eac87d855500c241322d0c00308c20bbc21c90fb0aaa2fec13e82ba8aaf023c0b4802513051556001911f01b6038c5dd905f181d072e813816917e203ec0e54421827e2f221fcd0510d050fae001911f18164214626430f8006447c6069085189d0bbe0c9819717ea409c60942bba3a20546030808b0cf60562039cc331762182c3018583191215745b1400382a2000c03989ae802709044f14011a2ca2c0a001c0110026407c00181fd0896111c7c986e683fb3e4c66140038022407c0018cbb196e112c2238cab1fb232a2009d0e500230bbc0a881fd0022004c004830f135d0556030820f0bb1004e0088003223e0c640fe801304de055487d82b5010e30e41678bf302bf04040c6908a82ab07f4009826f223e004418c82b50006021c030820f20521b3c3af869d018606447c285d0802707f4001801121f6447c18c82b5062a0c6c0308c510122419c81b823b187208f40e1820f04e23f52008c1fd00060bbc0a8808700c210840aa913f2306030c34b87a10d5e1b6c399801102be0aec8dc8c8d176232247ec8c8b0cea169c1fc83f700260054203815d045a05ac11e8241176603b405b42bb82be00440018421010e01840fe82ef02aa44fc8c180c30d2e1e8439986950f3e1a2c0a882bb191a2ec43828c8b012640d4227855517650aee1f5815f8022000c210808700c207f41778155227e460c061869b0efa1d6c624815f02a2168c2838cbc82bf055489f800318a231240088421010e01840fe82ef2306030c34d877d0eb61a5c3d0873302a23e4c28382ba8023000c210808700c207f41778155227e460c06186970f421b6c35785570022323422a85d522b615342b48c89231a324a008c00302a2021c178886b02c2057c00880ff02d608ac11e8241047e43ec5eb8bbb184e174402c80cb0161155e89f8c5108aa17548ad854d0ad231348c68c5689cf432c62043eb82a246e20aac3eb00061084043806102aa45fc061869b0efa1d6c0a884e71f0644ca273c1fd02a2083c4d7428d8122030c34a879f0dca172481582b50386459411c823d05190fae0018421010e01840aa917f01861a643c786cb03fa0fac27382f118662ec4107855d211d139e0a88ada87d7180c0aa860b0706160c0a883eb09ce30ca1f5c00302aa1084043806122fe030c0fe83eb175230b21f5c15105de000c0aa85570c06182c1c18583223e0fac8788c9718b10fae0a8800302aa155c301860b0706160c210808700c245fc06186970f421ccc0fe80cf08a6113c2d0823b07d608da2d0cc59057615748bc45578c06182c1c185831872325c65d415580060554210c18f158222b20aac42102aa0bbc8ae81fd02a2021c03080c30d2e1e8435786db0aae30cc178886b02c2057c008816b045608f4120823f175642a460b45578d321e3c365845500c2083c882415583fa000c0a88c3902aa3232210d0fb0841132e2038480884307f40018c3918a2323413e8091047608dc0c783eb838608f446541fd80060bbc0a8911f18d607f41f58c73001230bc2108c6520da11448788c430b4e26ac1098c71079e01d458d4421801230bc63986570c16180c32983830aba160c5b18ad71352082c82982230b4e08946338a0b206a09a21f5c1fd0606000c1778c6b0b8a115482541fd85de021c0308c61031e0fac639828101861a6c3be875b03fa3194630818f02a216942838c6e83fb0bbc630818f07d60544360913f03f90fae00182ef21f631aa0fecc4303fa0ebc63640038dba000a179c2f1057229d20aac20f0b41000e1798003190a177c0aa430f841e43020aac15505de0bcc0018009190a41942108087029a0184617830f0186064483d84bf18dd0c3e88f80610d2e1a643d0878f0e661b2c1878c43012208ec18c905303860ad410581f6861f3f646338151010e169c1fc83f713560d04109846918c631c41e58b1a80070c3c2ef82f3000644fc8d4808700c205440aa830f0aae063c06186970f421ccc36d86af0d2a1e7c341814d0995000e18782f302aa175c001818f031a0fac456400385e60c3c2ab830f0bbe19bc04882f322fe021c03080c30d2a1e7c3418155061e4074620820f000601dc1df8cc08007021c03080c30d2e1e8439986af02a200e40038003000a00ec1f9815d11962efc203816b047a02e2337c2f322fe19bc18748cb810e018406186990f1e1b2c0a8820f204a458c0fb466f810e018406186970f421ccc36d86af0d2a1e7c34182f302aa05440a685df0997407462c914d231e132c23483f28baf177c653430f85de0bcc0aa8c6118ca31cc2d2830f18dd169625f8c9a861f063c043806105021692179c155223e0c3c18c82f30ba20b0c61142f385de0bcc2e8911f06320ad4043806108c2117c61a8ca5041e09c40c890dd0186435c626430f82aa0544187913f0ba2117c5bd43eb897e2fb2187c15507d61744177808700c2118422f88ad186a322413e820f01861a643c786cb23a230d4030908f061d0fae17782f398ca117c2e8415585de054430586030706175c0aa8009190a160c2ef8c97185d055617785d702a2055489f83eb0cde175c0aa913f02a20bbc179415585de175c0aa808700c2)))) (q (q (q (ReplayFast.packedGroup 6 0x180c18a8319064a444416c4105800619bc0a88003223e04147ec81fd227e0fac8ef830b05de11642869003204e300460a851d21010c2e7ec80930006447c301860d06160c3c605430b9fb2024c88f86030c1a139c185800300c21082273c00300c2409c210cc0120e23054070844b01861a643c787250842449c848442180063054600844f210107f60828fd902a2000c03081fd0176030417784592122400c19e8349204e30246008c0b17f6326401f820f0e5507f60828fd90126000c88f85a302a204147ec8093223e180c30681fd061f409c185c1690066101422c84cc83fb15640e583e90006018460a8c0117f642bc22580e1041e07f4848834918120e948b48679001a07e20fec003089e116433a8c0e83973f64001911f00c2116c8ec909100660d248048c091802302c5fd8bff007e0e94070820f00ee1a0c3cf86c7220904160e581fd227e0aec047911f02d2041481386c1039607f489f82bb011e447c0b48105204e000c0b2913f084107f618581cb02a2000c8bf85c9204e07f40c982ef17ce2fdc7c9908283fb05440e5830b22fe1724047911f02d2041481386c1039645fc0a8830b0b92409c307860305ba0c3c2738445088e10ec0fe8cba89cf4404047911f02d204142aa90270dca155c273808b00c2030c34c878f0d961a543cf868b047a000c0b2820f204a171c8b2902b03f60fb400281c5057202845f0825717490c3e18786468b93000c60a8c01181a302c5fd808b088e17240c982ef097e2f7a2e4c20f01c2000c0b2806101861a5434c869b0f3e1e3c3be86830d961d6c34e8bdf0572171c2e4469d841e0384001869d020644b45e1469d8006447c25f8c1300de018409e82b503ee1414608800509ba01da185c1cb061644fc34e82ba8843176421085a70db917663738bf68b43319c62185a718e50c2e0a881cb22fe0c2c30190270706438a185c3831f4e000c60a8c01181a2fec185910b05dd0c2e045800318020384185455797ce04fc5e54555a23e417c8e444e797c604fc5e341cb83961742200d19707090fae8ae91831885072e0a884610396409c301860d08be13320e5c00308c20bbc22a855508be10e40308c01181a303c6058273011630a20a8c003223e05446039113011e17620a8c1cb223e1954329815109ce44fc2ab83eb057611940498401080a45ac8d344e782a2000c88f84e70b42024c7ec8405181600cc0b445a189ce072c8bf8151223e155c2d0469d811e447c0b48105204e191c360830f811e447c0b48105204e000c0b285a7061d191e047911f02d2041481386e48b43000c0b2911f00c2302c60a8bfb181a0aec037808b088e0244128914916fa2fe45d382ef038a082c06d85c72055139e0e581510006447c03084e707d2024c2008405080e00cc19e83492012302460a90af007e0e94225838d0e321c82273c383039645fc301860d09ce409c26444e787063e9c0018061182a2fec60682bb0aba0d0c128838d17f21ca40e2820b0ebe1b3c0fc42bb800646820a8c1510576034c0e5913f07d6409c06784e3a23e05a4018860f0c0608047cf82d687d7000c0b2911f181e30548f2907c8577000c0a883eb019e072c88f82bb09c6409c0b48031020a08ec2738fd923ca3282271cc0f08a2302a1f5c0cf0006059488f845318a611646078ca902d2169c018823b18a10aee301838302a2000c88f860d07d6479415d43eb80060bbc0e5917f019e447c1f5902702d200c4082823b09cd0fae21c80cf0006059460a8bfb181a41f40458251229208ec5fc8ba70386036c5bc415181a6033c0e58003223e05441f582ef0c8e44fc8ac84e3204e05a401881050406168489f800308ca0594231856d0d3a1b942d385db195d1a7662c85db18ad191e001815107d60bbc0e5917f0d390fae06980cf0006059488f864716fa11641f585a7193d1a76067911f09c6409c0b48031020a08ec27385a19fb216845f744e78006059418786e50b4e1b02271c0e30872033c001816500c2302c60a8fd920fa30341289149046e022c5fc8ba7047a030c01e840b214202820a8c0d3019e072c0018165223e138c81381690062041411d915909ce080c2a6869d08b21c140a8469d83961a7427144e7819e447c0b4803104760414813800302ca1a7422c84e70e0b064c5fb8bf10dcf169c5f244e7a2b2000c0b281510ce2139c2ae86e597ee1b7609f8bdc82a3038c21c81510d832fc409f8bd48d3b409c8cd467198b2157461644e381c610e4001816500c230541408671227e41c483e845905de030c34c878f0e4a138a338c003182a0a041d580e3087205945fd855d0ce241f422c86748ce3000c030825122922fe45d3820b0ce119d60018c1517f615741c186030c16160c14080e30872018417788c101861a643c7872523d5072e0e580030cdf444c603808f223e17660b48105027e2f420e5c1cb0ba1175e32a8653011e02340498ba70866226c60641cba1f6000c301860d08c2117c2eb81cb05770aec60745d78006117c067911f0b47302c813816917de04142d0c13f17a5072e001846108be116c301860d0396303415dd0270999072e0e5913f00061184177843901a6033c87d8555223e0aec813816900620414101854d02a209e4187c42117c90aee0e5913f00061184177843921f615545ff82790575072e001846105de) (ReplayFast.packedGroup 6 0x1ce06a85d100e613940cf8c9082ab180c04b80d50ba2182c2c1860f02aa30dc65990b503360b745f882b91559055604b819f2332025c06a85d1019a06a41f8830b05de02f60aa8c54812f02f4001809717090bbe202823a817b02f4177430d802e19cc3d0872321110bbe0018b91012f03c404b809105de08ea05ec087017a025c048823b004e08dc11e914904a2063c186855b0aae168a1f5c6530caa10cc1f585a508420ae461c85db187d108621085c7155d169662082b90b4917260788027003e0f4c03e45a5997621e48d9840b1515168e00181cb172d156e07c845101ad155e04b80910476009c186801f01e2035c1c8807c8397000c5d08447171201940e54421953e2aac1f68a8e861b021c0c780bd1f4e424c04b80910476009c11b823d229209442108555080a0c322aac0f909cf114c06b4421817a025c048823b07e2101607882ee87e3180c305858300062e245d08b951f32325a05ec097012208ec00185d1019602f41778b84817b025c2e8845f0196024411d8003017a0bbc5c840bd810e02f487d8097012208dc11e823b2292094484985d10ab6032c177830c87d7194c32a8433236a2fcc5d2840b16790c3600181cb172d0bbe013801f00f1072e0018b8917322e1c5bf827d0086102c06f8165a28e028204bc60b0c06025c05e82bb031e06344568c8b186631245d88bed097e169c2c18c8900e615740ab8ade817b02f460390f705dd02f687b88ac812f41c400180bd02ca0aec0e5840500de025c5c88c7501e20ccc05dc30d036d025e307860305ba0bc404b8c3717e20ae453c40978c1e180c16e80bb05e20fac078809707e231042d3910718620ccc55c43f1857246dc5fb42b7a37213948da82b91879025e1788843108a29d453b83ef0bb2169c1f881011882072415b81350d461a843be878f0cee1b7c35880170456056c01c8097047a05ac0588bbe880b02f480143eb80062e245c190ad1741072e0b282bb0c1e180c05e82dd017631246278c2d17ca316415c844703960e0c18782b71f26000c5c580f100d219543298c5101be2eb402583eb085a0f3403e43eb8096023407880b302fe2972187d1ab1545072e3058603189a160c3388aac82cb183c30180bd05ba000c32a865321f60c3c4958c07181a2e145fd8bdf181e01a407882b902ca117c06b808d0396175a187d0fb017a1954329830f02ca01bc1c1845f0baa159c1f58b7d011a0e54219840519162b046498bb3191e102c1de888a880b0bc443e43eba1f6183c30182dd0caa194c17980f101ae023421983eb191646b4646889b17650fae178884510d621c443091b507da0ae461b42f38c1e180c16e800317122e0c5c88f9905e50c3e87d860f0c060b7400186550ca62e2c6248c4f185a2f9403480f10572059422f80d7011a215442681cb88660fb442441658c06183487c40bd817a059415d81fd00d6072c0acc1591f69072e035860f0c06072a186d09d00f10c2e1789191198613948dc42bba33e24aa0fec0030c16180c5c48b91172e2e8417885a715b23e6425f8583061a2e520b2c1650ba1072e19982d5038742ec09e416588be11848fb4159a13a4032082c4e5000646e45c840bd80d602ec83880031716313c6168065017a31642238151018604140018b8b01e22ffc03586550ca231540aa900d00fe42741e885251f5d05466278c59088e30b403286990d361e3c3be87250eb605640a88c5482b3313c62c844722f62ffa082cf93020a31420aac60b0c0631342c1867122f1054625f8c4d068619c41c6408180a2020205ec06b0ba2313c87d8c51087630b40328003171602ec838846108be02f4061810581be2eb405fc04b208102f66278c4d06862ffc62a84e50876000c5c590710d2e1e8439983f30812102c6258bad00a2410205dc0bb04f209dc61940bb8b4a3122001c105208a02ec0018421020902ee0828003223e44fc05d84e720be416405e8c832246306205ec003020a139c004911f0176023c0369043062a0c640d880d708c20b3c0e58be7032a31ba05dc1050006447c18c82cf227e072c83f90f70575000e08283eb017a024c0a881cb017602fc0828003223e2fec600815917fe0c5418c823b06360ad401a8155080905660a8800318022fec10780bd1fb2302c1f481cb018202ec05f810502ca0184305860323be32142c190af20d6252c84790590cf240d41d58c0e817b0c2c0a881cb017602fc0828003223e01845fd8c01041e02f40489037047608f418a83190386418a05ec20f000630340e58105223e0aec5ff8319056a02f436785d10b9a1d7c22a845f0a9a1ca460781591815072e08281fd061e072c2738421a3be0022187c105061e41142aa41cb861607f40a88fd9020a000c030860b0c062fec6058c01041e09c40e58c850b06112c2ae91810fd643720fec10503fa10848778105223e0c641618bcf020a447c18c82c300062faa273d0450209108608281fd223e0c641618003180907f6082860f0c0607f418790270aaa44e487f832505b10c3e0708105000644c20fec10503fa0c3c1f5d027216d0c3e082911f062a000c5fd8271221230020fec1fd0617409c85b810483fb05440828303000630046068bfb03fa10e4223904a83fb083c0018c0d0116041488f80610186437434c8bff0f1e1b2c858831882a30414001911f0c1e)) (q (ReplayFast.packedGroup 6 0x9047c989e513c610cc18741cb80e644fc0a8806d00062e2c0778c4f1886195c32a8653225e01e4132804d009642740288bc9175a30646258155886a05b420688e682a301cc89f806d0cae194c07a81510177055405d815b81ea0a520a8c0f502a20a620acc19b01ad0556036804f201905460018333171d02fe22f915a817740bc135407b809e3f7a039c07b00e62fec6008003170a195c329912f02aa2fe45ff8265041208fc4a8407b80e601ec6458c61017e2ec405d85df158102fe6198c6100062e4405d8ac1191e02fc8978c20817f118421d827100ca021c0e28209017e06345f684bf19120d0c1d38400817f08240e280e5087609c403291d4817730cc64884e518c2000c5c8912f184208240aa8c611842195c3298c4904ca08fc4a3409780d2013c03e407b80e6025c03d8f930176319c8708cb2817701cc04b807b1f2602fc0a880ba817b3e4c08240bb80e6025c03d80bd03963e4c0cf80bf020a03bc03480ba817f15640c7808718e6310465d80650876039406186970f421abc36d80bf000605545d040bf80062e84077818f010e31648a681c9045608f41208bbf213e40840b5815b17b902f67c98559031e021c05e80bf02a307f42108104817f021c0c78559017a3e4c0e590cf1f2604148978069088e0c6c0c78087017e01942ef8bbb184e08241f841058006421a05ec31b1f26067c0018ba118e6310465d80ef225e10ec0728c2b0616095c5df823d047e427c62c81b5046e143203dc073000601ec5cb81550006041203dc151012e01cc001840500f602f45ce815581de01a4048912f05de01e205ec447031e183c30184e5002222c416e819b02b2021c00182f301d206dc0df816b02fe143c5c0850301fe1d840ae87090d6d01ee039807b09fe02f40aa8c54817b0544307860309ca46e40088c2d017a066c16e44ff80062e2c7cc91b880f707f403d44058ab2063c001860f0c062e846398c41198603bc032901f09ca004489782b505ba30ac0cd81c5041206fc0fb850f0d9e1d7c3ae84fe82a3025c0398559031e021c001831b02a22e5c61b8c67195a01a48978065203e309410483f1017e2eda0a8c073000605442028b89084301a405f82f2880b07f417982b700063e644d7914521a10fc612480dd20490c36061869b0efa1d6c283430b98560374124825683fb02440018b8d01de44bc0fe82ef803e012c89b823883fb000c7d48b8c82a301cc001807b02a202f45c48c2d02ab0c34202830a82a301cc32b860f0c06194c064819b035a0b740aa82ef225e099484f40bd80e6025c03d83f1088e183c3018151017a0b7415b82ee817b111c0a880e9011a025c039806b01ae02f40fe8405061902f60018b8b017a1144186415180ca01cc03d80970ab2063c043815506162eb406e815101850fc600186570ca62e8462c914d198644bc2728265185608fc4f1407b80062e34621807b0619095e6208c2b00ca0824812423780ca02446298237047a095c811820918550bce04886570ca6415411b428d8a06030c894875a839716848a08ae2812f439c329865700e6025c04882370476074413680e9004e007c2ac818f010e439406b845508c2117c84981cb2082024411d81d100062e247cc906f21a2474414641cb800641045c64097a1ce025a0aac07302aa0c2c179807b0395055632b865304d2183c30182dd00062e2c6218c2d18aa2f9427282b902aa275a04bc0730006025c082cb97189e0bc415b8c4f18ce195c3298269176e09044f4409780e6025c7c983f100f60c2c15b8104880b012c03480f71f26180c3069038820b3e4c001810517390c2e17880730ab2063c04386570ca609a4009830b048203744f1880313ca13941f78c3d018607248a7401380063e640098b7e80f70bc407b8f930006195c329860d171a31bc03484e510d644bc1328c1d13c6090c5d7804b016a408403d8f8f20022f2c6318c6d09362b3a1f8cf930ab2063c0018b8b188630b462a8065088a139415b800317163e4c62a80f7010e2eb406e80c30d361df43ad83f10372143c27f43f1a13a3eaa1f5c69b0185025e039809721ee0c321a2c43b21890c3e1f689e0861b0adc0e5415b81fe056a15bc04b00d241020e5c6570caa194c134843303960bc418582b718d632dc12084e513c50c2e32b865304d22ebc5de84e502aa278a15bc40b13c22b1c12084e518dd072e32b865304d2310c5d68c5518a2139420589f902ab44bc60c40978ab2063c043800317122e645c58b8d00ca039421d82f10392030c34b87a10d5e1b6c115823d048208fc5bf8b87011a015481080e9170202c407f816b02b501ce301860d012e01cc8b384fd0336131a039c073012e183c301819b05ba31d419982e080e701cc04b80cd0006183c305860302aa072c5cb8c3719660c2c16e8bf1057245c4627823b006a17242bd8caf1f22176c65441cb812e067c307860306160b740aa80730706025c0c580cd0c160adc1118251229208dc11d823d006a072c17785c90af63e42177c00317122e0c7cc82b91545072e1c180870c16180c0e585c90af60faa15bc30d05e20adc177430d985a2f9415c830e8617066c04b42ef94ee29d42d391b282ab439c04b4073810e025c06a90930ba23e9c0aa8c8b18662ec4644910d068615740cd8bed020201cc2d38c49068a094461080430619) (ReplayFast.packedGroup 6 0x7e24fcc08b088e1b924f4c08d239d278e00e81ee93c3015c05949d7976a42441a481c0935342cc3914719870e0fe61fc807689cf067c07b84e680c7018c38c8fc50269260e22a85ce92f3042c15d494b8b8610d24a3c0f1125701447d048e78a5a00da465c17702c522c606f8045081e0282456c19b065206fa2b9c0f9052915be2b785730c2d226e27c866491170d4c1a8861690f3452c1c24849811209e48244843a07607e20b4c1691e4d200e19c83310cc91fae228839a8f63123425647af81ea0ca414847ad81f20a623d5c3cb07351ea603581a701ad1e9e28e81be8f4b1c0c3d0c03102490cb61968664835306a409e470b8e160c720acc06b02b11e7e27b86648f2f1a143c7c69703d11e2e0d58fb28f0f1234800477d867e0e123bbc29f05e91dc6207809e8edf0ad4188476d87b23f1a130c0e9036d097e130825f0cc91dae29b86168ed3430c3d1476783f21b448a583888ec305ac092475f804e07ba3add03b07f508ae3ad813f04551d7634380768eb737840a18e2a8eb30d1c1cd4751809e3ea2133c1a7061d098e133866104c51d260c280b08e830f2c395473f81da10a405a473d869a0d2c30b4739809a3ea2399c6c30d291cc6081916085b718c416a42d385a6182416d46df820204d2184c6df22a20c220b2c08502c91cbe032902a8e5701bc7e047258116477233cc0670cf11c86044913a8e3f038c846471b89fa40c2283c44d0a0d1c6622290888e2f01bc80247158b0a3f2a384c4f91fb91c1604291fa8e0701640f7407780c201da2d6c6490b5916be32485ae8b5719242d545a98c9216a2276c64b09d913a632584e883ef01940fb40a1810a0282116c08904590576043815c82c3021c0b0438980ce0e221c3c067070d0276042809c87eb022c1fa438580ce0e121c6c06707190e2e033838a83f301940fc41fb80ca07ea09ac06302690fce04583f287ef022c1fb409f810a027a051c08501451be62358f6e8563187415842af8c3a0aba159c61d0565128630d84a0894b186c25244a38c36128a24fc61b093d0ab630e82ac8463022411846378c3218da17ac64d05e913be32584ee89d7192c27542f98c9a0be217bc64d05ed18ee30c863a893b186c24e422f811208ba379c7970ed91b563cb86d48d531e5c354468d8f4e1a32373c7a70e791aee3d386ba8dcb1e7c8c346e38f3e1cc236ec7170e291b6e38b87028d9f1c5c37946cb8ed21d9a363c7690eb11b163b487508d871da43a046bf8ed21afa360c7870eed1ade3c3876e8d671e1c39f46b18f0e1cba300c7b10c011abe3d887708d5b1ec43b546a38e121d82350c7090e911a76384871e8d371df43ad40178f42005a34cc7a10e351a5e3d086c28c9f1ebc32746958f5a193a346c7a50c9d19de3d5864e8ce71ea432746018f16180200bc673002d0fee03283fa8ceb187488146718c52190a337c0591fb5191e07b8fa28173023405c40b5811a02d2100c06d04010ffe04983fe8807024c201420580da0812101c06d0405081e0368206846702441194239812208e21cdc06f073504f6035813c80ff01a403f40b3811a02ca058c08d016102de04680b680fb01a403e4163811e058a0b3c08f02cd08ee048823a8bb7000c86645d981e63e922ebc003174117260018b9c8b4b000c5cd45a380062e622d0c003172d156e0018b948ab3000c5c9455780062e32281c003171513fe0018b8889c7000c5c3442180062e02202c00316fd10060018b8487e3000c5c8434580062e7a187c06b20790c2e37782f38f0e1b8a177c5bf0cc90aee0358a2a84af170c13241c380d6066c0e142378cd60bec7bd41fd810e07f2115c1451cc907f60b08231224a1aca0e5cf15041e35320b4ced7057239520aad045002105463848738829b01cc008832522320c52061c68b0f3e1ab205fc0250062080205dc08501ba0924021809c80271e3c36281e880230044009808f000606640b48025003a40345cb8b9101160664821817702d6417c8138003171a2e0c8698b7f170209cc0318193008202ec04e868d0f421a5c1a280c3173211147c98b9c8177000c11e824122022e2a008c01100da004c813808f09c501e613580eb05310046009808f033205a4018823b0026023c0cc8169003a009407a90270c1e180c16e8003002201e45c84011811e06640b4801d004a03d482f814d0df2409c008807900e7000c5c7401181ea0ccc03c8011000619543298b89172e2e0c5c582b907da169c54a8ba121f610ca009c073227e004c60682bb017e302c033844302a230046038c0500062e14077913f17fe09e4838806d225e01e45fc801d0072012c028823f017a2e9c6048bdf01ba10340c981648027004c03980bb18c2000c5c880ef227e3124645806d0cae1954329912f00f23084132804d00964274028823f17a22ecc0aa8c868177000c5c880ef227e01b432b8653017502f6036819b058e04f2009c01300e601b407790148027072c178815100e644fc00186570ca62e3405e8013045625e455b828513c62e3c13281cf03f908ae00190f71f31004e03986570ca20cec0fe801f002502f60018b8d174202f427f4013a27e004c074808d00062e3403686570ca607f40e78b8704ca08fc05889e3035a3ecc7cc41fd817e01b4301860d04020b1c87c401380062e345cb86570caa194c1348b7f0026))) (q (q (ReplayFast.packedGroup 6 0x91430c864d07e23e2c3c9868d0d2b16dc3e843f18a1e1864326874109f2033c0628093011a16c42de83f1086a304421942458f8a0914287864d0f96134434a47cb8fc616dc45446958c321934049808d0d2a1b2c28a84651eea1e4c34685b10b7a0fc4125c4fb086509160a387c50c461864326808d01221f2c26887bf0c721e4c375868d0cea092c1228db88f8b1f0417e87c48f7705ac28788148d2b1864326879b0d2a3dd45ee43d790022044400814717a60f5c27c84f110290f5e4098093011a023c3ff87bb02a6369473c8e3b091a20540978e7d09c2050c4048d0120020f5c405840b1cf5205606680c503711ffe30c808d011e0bf40da8189102a04547c587ff18271e4c375910e90231ffc151881109b2047415786f10d8a127c245881298230dc42424c0f855e3026367879d0c71301e04680910b8209a25fcc82b0fb92b0614e8119055d229e14e82ae914b16dc438489f89e22b8a3e2c64d0c322f7441187c517a9226608c883090a7188c310885290db1bb433a47b78f6e1efc31181e50cea1b3c3ce882a828f051c173484b8c4620be30c882e906f1e544154833819a024c18c8010905f2f04415c5910c6d1f9630c84d10d2a19cc3628ac08fc7186442588a70e832f047c543f18b6e227a0a3cbd3018a024c046801b012200b43348fa904021d0417e8333064e06d4008882f028e209c3ed83f103de1ffc3f18837044a1f9433284fb105620c41f68dbb04923bf23f2c833019e031404885bf1056120c23582871dfd1f8e04887e487e30c9c19982fd012217041f8414781260bf41938011036a0ccc334808d011e051c27c8665031204542d8829d0c3a0abc3678feb0fc6192c32747e987da16a23f2cbf90fca0bc47458d11041e3a8a3f2ce991c7e0ae474247e38b621874435864d0ce5051e046802b00360244016808f0256062432f84fb04d207bc0a387e5114a204c08e81e51ba637b415c8df0828f0a740a3886710da1aae08e82af0ea630120a3c29d018a006c7d487e30de2226435586c50fd2229c40a811d091607940a3849f0286374a3f1d10f055a04743f181e510212266325861d0d9e301c08e8899102216f43274c07818a006c7d486f10d8a1aac0a38c050fc620440f28c091ba5301626988518916127a417c8451046214430e829f0f8a0abc37886cf0d8a20bc42584d3180e127a417c64d0126004427c86650b62193a3e2c08d011e045408e818909f2212a3a0c02d00560aa43348bd30f8a00ac00d8125019e00bc2468ae30c522d8c26486550e8218fa3e2c82f0f8a2114411829f055e1bc435f8c04980f122c4264c058f8205c40a9884c905f301408d8119105d30163df811d0f951f16016820117a6301c3e282a30f7e0abc37886ab0056006c09280c51f5202440478327028e30246024c078056006c092802d040203147d48bd3180e209c3ee829d055e1bc43558333064e051c6048dd5041e3762604cc0902860ae47004147828e337c15c8cd6980f00ac00d8125005a0804062801b1f522f4c0668091011e0c646038c05980a3772603c08f18120ae460388b49813337c0a18e1e980f054c6f34c059bae0bc46e84c01893e2ff615787538d9e1d4a5fcc08d0122023c6cf8e6d048239ba5fbc01b005a07ba5fac29904c515862b0861697e719dc5f8c67f0bc91da63268091011e0be45fe87688f0b1e1433b4bef84d22fb6062829897d714ac30b4be7955616aa5f1c5b30b72227a5f0c64d0d19206e2d985bb10350bd632682f497bf387c0b68dce97931b3c5e44bdd8b6e21525ebc48508652f5614f8fbc97a700ac066813c97a31a0424f4bcf818a0a52563cac70ce52f2e5c0849c97931e7431b4bc783ae080a17ac5b7044a1e8c86182f483bb07740ef86169787073c1014bbf81f2120a3d5c3470f552ef622383430aba0e321c5c55d07152eee10d8ede8a0b14442824bb781ea067406b4bb381ea067c06b4bb1871e00da5cfc06b173d2ebe20584091b112eae30c8bc11ee929d653a85aa9753179c5d3c67f0f3108ae1158ba7027e051473585a71c992e9e5d381431bae169c6f24ba79c12169c71b4ba59b22050c6bc4ba18cce18a41708642973f01bc2624b9d81ee03a46c743f9887a0eac1fc838a973700ec205809e93f313941f9427b80b204aa005c4470b4e09ec06f840b013e1a2c36c86e307ea0fdc005801513f2055c1184b998d961a525cbc05d006d02e62a485bf0b8202e25c3c457170d0c460d18310972b3fac3874b93830619921f8c26504d244bc0c3817904be100428182f107e12e463348664825f13c42564129825e00740944b8f8b3a3eda5c6c4ad171718442a14b898c3619da5c3c34f07352e162e0866495af187433b441795ae105a5c1c6770cfe17aa5c0c6c50d292dfe1bd84b28b5b16dc3d186af0b592df631884cc96f718c416b4b7986ea2d8e24684b096370dd425a4ae3891a12ba56fc37b0a911bf637e8feb221d2b6635f869495af1abc39d4acf86ea3f9a566c087011628ac24587578eae2b1e3a6849e95831e5424f85f30c712afe23585b908292ae655c82ae91cf14bc4734ab98bea18e20d7c1b3035e035a55bc289049d2aae3608676953f430c35c4a8f8c9e17bc31c4a8b978218d253bc29f05f129d63ca877494bb2f0431c4a2b891613ba505c0650e524254819909b001a) (ReplayFast.packedGroup 6 0x10961ce87e7108a1c5421283ab074a0ebc28d8c3d1eae145c7a9451b8fce211438a8425187e146a40dc1c90e5d146e28d8c03075e0e94001839d0cca206c28e8f5698070ebc1d883a50756000c7b48c031ea510963f388450e2a146c037806b084a30841df81431cbd30860378c2100060e747ad83b718823d32212c7e7108a1c5428e842490e309dc851481b81a6031c61544258a36000c1ce80d3018e01bc7b083b9077e3d3c7ae8425187e30b228dc51b07560ebc28f85231ecd146e28d806f0286206a28dc06f00d6398473183bf0a36397a40dc51f1ec11c5642287e7073a01bc0348c2f186e1c546218d6910e2359c6b583b31abe14fc6898c410cd6206c69e82090fe9310e03780690e2a2e7c617839d188a35bc6b9839f1886358a622c06f00d21c545cf8c2f073a0e9c1d08d711ac2310e28f8c41987a300c61fc025003206040924c3d805200642558c3989e60e0261bc845186b14745cf4c33891a04ba617c06f00d6400a212c029003210942558380985b1994615c427090130a68e98502981330248874c27805200642df8380984b13dc3d84c238bea0aba438c06f00da3bc44388eee984330841df83c11ec530867ad83c31ebd1f9e3f3806900de338c0358ddf0286389a3f3cc2307620ebc71a8c2318420e7461287cf074a0eac71087e70a7e37ca3f3c06d1bfe082c3f34c2598460ebc1d58e330a3a38ba611c06919d62114034851d19d20e9c6734c218a1e21121d1c3a31ac13076354814a983314ac2a24c178c2218142644831906234b2609c59f0a5615222c0c6eb056515f62c086050af930461d28f30980714ec3324b7f891a13dc5bf4c018b8602bc21b4bf98cf60e325f4c7930dd60ab25eecc130c7526a645f8d4a909f11b44274719802a001438c48bf87560edc79648bb9352027a0e5c62b05be072a454c11d09492296145832091333a3410a8ec690e301bc0368069074e0efc692486f8412082c6a0486d841e05146f7486799ea050466d485f8c52214a42ac06d00d601a442a8cf1028a375242ac06d00d2050c0a08cd690a701bc035884d891a1322423c5d10b0121165cf80d301a21432421c0d1018e20d60df82fd037120c61048d42904f1bac15748238cca13e427d83809037031c14c48158ea6443a409c20f04163a82408c7df108e07d4447480b8b82152a404c20f1e251f3e06980c7090919e633c81f88187037c0c8816d09ca1dc406187ce900b0cfc1d08384900304ac092875d89f212b2073c46f0eba1d1a025c04b01cd1ffe7df839a8fc7117c1cd47dd81aa032c0df47db8196174a3e8c34907fd1f3e07f816d02b9058627281608dbf063436f40e781ce01f23e6c37f00b215223e5c7cb0f7a04743e447cb82360464416475580da080c01680d682e71d540b947c7891a18c430b47c58cd63f3a3e0c5f30bea30021f8c52b07e11efe2de809b0cee1acc20c47bb8c62130a399c7330df11ece2e385290b511b4e17f85c3015e09a21f7c36906f200da0fec61d10d905a60a381690cd2190c314816983fa05a409382fb028e033c04680910b82173c134826b0506078c016820107de22fc42b87f3118a07d42e38ee087df214c31b87930f321bac36b8675104620d47b687da83fb051c2c281fd07de072c3698769917e162c3f943ef83fa0fbc369c5910b0e1fb21f7c1fd07de18a43f943ef8b0a162c45f83d78cd23eda0fec1fd0c4e233c158c5910ff1087629583950afd07f60b4864d024e0bec046809103fa18642c885c10fde09ac3ed85b303c621b20fec1470b0a072c0b4864d024e0bec046809110ae0a8c2e088c504d620ec2d981e30c3a07f20b4c14702d216143ee858b0b2221bc43a81f38c4e072e334864082d30f5c0f18845024e0bec11e814710662f4c0628093011a00ac00d8091005a08043ee8fa902d20aa4413829d0b8221c41348283039607cc0fa886f0a56087467b8e5b00ea166442f421d904e1ecc046802b003604cc3168617091a219c095886b023a36141f683ef19ba036c01d81648397391410e8d1f027e1b4c37582b082d33b5c0b4832903950f5e09382fb011a02442e0826a83fb19cc7f582ac824f049c1eb8875028e21143118bd30ed20c0c5fc86230c3220144528091011e1e4c3c886f50d1a192c2fd8649188a2fa460182bd04ee07240c6810103f91da60938147108a20145e980c5005a1da43ee47b7908601da3b4c28704020a5434ace4f1d860ae478743d7824e21140a38669048e18a4320859710de201406780c5012602443ee8295050e07d47648ebb10e2173c2d38ece824f049c1eb88ce87e316642a143d7828e0912123c02d040109163348670824f051c1eb824507e2049c3e0884d02a602440478e75044a2152093cbd3028e0f5c12283f1024e1a5412385bb10621864326864f0d9e226488742478c320234048802d011e054c151864d1cea369471d82470c9e1b6c17b82b9040239c234ac7cf0f9a1a540a38093012216fc3e387bb0fa11a5627887bf0d2a0a8c31186190c9a193c34686cf0f2619d4157863703c604542c284af0c221512093c3d7048a051c1f887b70f8a08942db82a3011a00ac00d80910ed236e40b681271c0d1f16454864d0c46186440d868d0f26136431c47bb844a0fb47824741811a00ac00d808f025606221f8c1b5117509161eb87bb0f8a)) (q (ReplayFast.packedGroup 6 0x19245a8437d9fb2130a056c4fb0b7e0084056837d19551a063408e7589be2d5a501c5b314051a0626884d5164d128634084a09cdb0a7431182bc9cd728d47cb4af995f2136c5734bd7811a024c06280cf17ad39a62ff8c0e9ccf188c3108aac9ccb11ac2368a429cc714a42e385aa9cc311ac2f24c158c323052529c5bd14a5397e06280cd037d395630e8fbc9c9f062407481be96cf192c3248b66951f1e745474cab995610d2726c43501da121271dc7a31fde3de26ebc5b31bad30fe61f84ea9bbf16cc6ef4a19943216d42db89fe943328642de8b4a9c6f165c32249fd8b6627f271ac5bb13b538860f282ac9c1314bc29587fe9c0f13e43d84c9f8b7e327a6f9c64b16d137c60f28cf4996f188c65b4de58d1a1c341904de199d624ea6efc5bb1431375e2dd8a1a9ba716fc2a44dd186f612b26e7c349080527f62dc85bb13f936ee3118aae98df31bc2f785fb181d30961bd8c248b03160431d4db9822a2b8a6d2c62f0a66185a637c61918dd367e30c8a5c951718645454d4d822a229a637ccb70ce617d46374d438c422d2269bc5b70d1919f633e86369a5b0a0c19040a789f6029a683c6cf1a0d34467f58d078bea0ab264ec11d1939340607480b097fb2ff42524cff8d5a1e4260ecc1d0e1d33f63188bea9797186c5e54be997d23dd267dc62d072a130a67ac29d05591f9e3f3864e938f16dc2da89c699d71344668c11f1939330e02a80b2993b1f0464e4cbd8bfe128a65dc6f10d9e1b1432785f9094532de30e8a5c99670f7402883e48d771aec3864be9853a2fa2657c52b195b18b430b4c6398c61312655d091089e10da654c0d5062d2e4617d8b90912b017c44a489180be2242653cc130a953296018823a906f00cc010812a8eeb20dc3ba447988f2035a651c11d055d328633386649927124c01b435786ae42423c6c6490a5218843c68c9297ab193430e8bd483bf077c0e88544993f0dcc1f841a186b6150a0b1c1a10216058a64ec63919371e4c629c6eb0e96314a64cc5ff093d325e07b8484992b047424f4c938f2618da648c68d0ce61e4c7f58c230c6d32362cb852b19191a8e2cb86a2991f2e042514c8d8c4e15e22c0c5810f25322e24a8616991304e424a8112990f2e541904c81804e08ea63cc28f04d929de53b8ff30ce931de2e38b5898eb0dcc2a44c7386fa31c60f6854898df3fac15745fd8c32186c52f42f98bfa0be2629c49f187f17fc1574c15978218ea606c64914dd039e07180e69093063c4244c0b81de01fa282c43f0a090fe607183f880c7065403148ad88ca314a3b8c0f511591a9602186a487470ec41d14161832205821c5c44b07151c8606f87708e3709e4390413182621c6a283c1970a0d300621d8c3e97ff13ec6004bfb834e42623d9c5b30f651c1606d87048007000c7dd4583810e022c6068fd9181602245ff913f17f6476460a860b0c06160a0d1c1670066410c06a909103460042636c6670ce131ae00f823898cf157433c45ad810e022453b45838aba160c460424f907e093c46444158f2a18da127c5b118ce093c2e08820849f192430e808b011216b4045808501123dfc12785df0cee1acc20a4c678b7e228a632cf7f049d318e3dd8a348e9303a43a44c61839e081262fc5eb174e18ea38cc45b0ba919e638c867898b306ac2864c579e7e3d242d38f06940716ec5014bdf97be3a02629c3ab1885314659485c716553136317852b0af1312e06f844102c931262998036987f0d0420483f2987b159c3f148999132083c61f4c39821640b261bc0210692200261ac62d0af1309e302860b0c222e660ec8202909f015c058435f8766103c02280df087a0cfc4028723212a1a643a3835f09a611ba421c0870202063482347cf867e10f4458868f212a0e1238ac1b90f8a06da02fc06b073a30f402f8843075e0eac73387cf00d6017c61e8843075e0eac73387150a3a39a2421c06b00d233fc1d38c3719f9004e009868e904705e4059476f89161272212c7630a290bbe27d82ee830b045444f415f865a0baa07ecb990a29017e02f813f0849017e212814100bd030e19085150d961c4a02fc069187a10941ce80d1018e017c6b1839f1ade030c61a81be818704543e78521096a311202fc069084a01b469585a5189604541ce80d1018e00a400c8c491ade017c0dc81bf10860cdc1938d5b0572208c1ce806d00d6197c61384af109e181c30a82dc80bf0e742128115189601a42d280c300be0cdc197815f0cc9017e1ce80c3187a01a42128115189235bc06880c7036e017c07e815f95c6309a07ec0690b4a30e4332405f82d610f403680691a5603f4068805f004e06140bd82ff19a2341c11c808501be063469b82771092057c3b78d5a989710940348c4b027e05046a84c4b987a01ac0348cf7075e3962624cc350f9d30f62128c3d027e01bc03581451cc1300e27c8c02988f0a241904c45836a1f2a621cc43076e0eec7af4c439e960f047a84c41830a199261fc20b1d491d7e00c875e987b109403780691ad201a4037806b028233ea61cc51f173d30b627c8ae2818700a400c84f11871012602480c29857150c610c6110965300e24684b287470ea41d146a584920282351c52b0a850cd635186a4865b0cd419646818d0218ea3f3c6cf05651096212871589fa2e7a28dc6371ff20aba28bc3bf1e69) (q (ReplayFast.packedGroup 6 0x3a841088e889eb303dc2924ef58c361a32776cf591dda153c77a4f598aa615447ac50dd804201f25d3cba70bd5004e021824900261a92123c24701ad436e2e087c48593081c10182c903b143660188238a1af075c2b48202a1a7016c09250d19fba0492200c1a30801433e1a18443070d433606480d509010bde15182f68d3b1a7434950cb81de066c0df50c98a564472862c1d70401430607781be801f003c00a872ea17712342635005a3c6174a764c3491d913ee63338fb69427185430484c6940b28142698a12978b137c26c8a008613124425642ed892a13220e6c2ed039a0c245e2437d9f720df2620c05d1b791b8e333863e8db301c47e090048d3f15742a88f3889cf16cc2dc899487e7139c22884c282a3061c62040a38686110c033808b031a1a7c8a18151214a42cc1f98bc502a6028a117c5a704ea111c205822f0482001c00283f5045a1b8439b422f881609042d3827501ca111c00580a10d161b64371822f02a60fda85bc061232942d60ec82048fb3024404682630fb142c62b687aaa15f112440250ad887a2012854c44306860e1209ac1950269428e0708076a1431c741b047338b721cca84fcfed02e142760728320a133047c4534d4d9a9a12c2849c4df1fe13d561d28f54a11f13e47f44ba7974e18da846c6130c0a0b62844cd1f0aba352a5e8cbd10c690af6151830505793f6e295806f00da3f6a843c5c118421522842c37507e1420e0ee823a9fab02bc7ea4c738b8631ca56fc5bf15bd1a9606e86a4a0bf170482f4c379fb200425c9c355186d21b630c911488630bf45c9442f841621b21b1c4310cbe10ba023c047075a0cfc24d8362990f321c8875081851e035a83fc11f221d0e0602d8380a0fb3fec83dcfed221d3fc608c8c0e893f122c08d849f1fe23fea72cc5b30b722d2a70cce191aa204fc72c5079847609aa63cc0a518f141d60288fc6886b02340498434a0e304e460b506f827241b62649029098d41ae09c82d8a04b3b8c81250698c2a2dea833c52d06de150a832c54b0a8a14b41c0488d89be138444642d78c26181416b506383560c522bfc62f0afd417e29781eb0a89077e0ef823aa0ab06648044ab195622c327b1c6311ec53e061128f80965f137c597424d844a0932825c95509b6256a641c55719061012780c23f06393a761b7848f0965322e3168c8a9b83067481681be9b7b024c8254db19b623c046e082431d5536c66d8823f049236f26d8cdb104823a72614c557002230a42715053818a0a42827c305145d320e81b8c830482140a390c0450e413dee30981d31ef5278e01889e2a0970d2401b5049880614b41a4854894db29b44e74c29a06e30a281fc0350062402481f80d520834244008503d9aa23c641078eda8bfb18742fe40ff84f203fa81dcb871d92130a07fc2f101fd40a622e839a943b40a450e4ab195ca0c145584d5b9ab6387a81cc62f1dc6185a78fc1e514ed204e78f8d0f10263a22818c1e50ce940be0d584c4a05b032418a502b85821322536ca37044a29b2814cb77044a2b92812c6311915405e4f984d113e13b8e1528ee29f9f01b47e7473f80ae1cfa4fac9f51426133c5024ffd81aa0e6a3c6c6190f193c7e80b8ffc9dc70a9c01b4d5d9e3e35741078ee2a047017c3ef502185d601ca80fc19f1c9d40762338514a02f08541048d1ea02b139c262500d9aa6401678d820f1dbd400e3188495054e185a72ec4f9092200dc09084ae96e31a045b84b05815e092a57cc7bb15df18c430a82d495d72bac5778afd099e2c12575caf909aa13445754b71965a2d742678b709ab7397409f8d5a9ffb3b0c4098d389ff3016c0954ff382762df27efc4f519413f7608381090c2d3f6e2cb86270afd3f067e08ec3042634e27eac4fb12953ef62338fbc9f9f01ac068831505a53f2e2dc8b829f83084410d8d1e9f7b0d742678f529f77135c58f441f883e19927dac62d0af506a626481a9098532ce1f28cb31f51201e02f88069f4f0e541f144eb89d61e8a7d2c7430e8938ee31386671ff91ad627c84ae81ff03fc35a4c498c9238ea298c62d0c2e14c46244fa386d612ca7d0c39507b93e66371868a9f1f34443394f8b89d61ba2651c29d19453266269811d0ce639543a68c989ca304fc7284eff853a192477f4a0d8c9619245064b95863e2e54157455f8a5218942e3847983ea157a238c47108f13e1626384c908ba1432209c46908253e0e029812a9eff0a743554f7b8a8601740f74f7989ae291a3bac6210eea1eca7b7c0f7037e03542414f6d8b3a0f5a7b4c2870bcd3d9e1ad8c129ec7124c30b4f618b220a1c62f4f5d85121e12275cfef09d53d5e00f803102553d46325864916711e263658788942f26ec1438a169e9f39ec796c05703113c9e0f289ae9e2b0fbc2a1477f86f2151a356c55f0d5a1dfa787c6290b2e18fa782c29d1dff047472a4efd8b9a3c8a767c28712bd3b2622c83fe9d7719243464c358a5630d2602c11d18093a661ca83e49d1b0a7472a4e8b89b23272742c52b0a8d27364e68548986b0e5461a4e7d893a1acc3a74a538c9232da4e6c65f1cf5271e4e38a53139939ee0c480e9016937ce00f803507012d7e325864916bd2a3e3248df294bb2a3c36782ad0bf617d452e4e799cf216d42db89fa9cf32d042de8a10964f2d141ae8b2694eb29d431b4b518c96) (ReplayFast.packedGroup 6 0xe60ed8d8b067e00e46ca802300d20f746c78d851f56007405e90148ecf0f4486e8f9083b70cfc07781db04060e5403f433f9afe00e46ca80ef191a360c19f8d8b00fe0f442f18d8e867f00e46ca82111b220f746c790111b120cfc1d6855304e244bc6be81c50ecd00e668e8d8b199a364401c8449087a364c6c783db0c8d00e6077892b1b12333c6bf8843100a00e43948d792066070c15a912f1a3635f268ec3d31815346e0e281f704123332687c07d198d34365d28cc68aeb35e41678d8683d315a46ca80cb019203140f48cc701e6340c65e8d8e83d3071c2ba8d8b0ad2365406c803d0762086403b868501ea1a5c6c1823f03d1342e09e8d789a1306540c88d7912f235ea682cd8520ee35f2681c06901e2035a679c3af1b213366044827921352e5e39e8b96908709bc13882751b0235fc86b8d968623177c6c141db839e03bc00f807d07a6076c1e685468073333c6bf827101de019c4958d911b120cfc6c2912f1f5601fc6be803907b607141048d8f087a039485688430e5235ec81981f7056a0ae46c383270621333e6678d970ad2080c00f8faa999f332c6c180ef00fe0f6c2ef8d8e999b360c665d0a719930ccc6c24cbd8bc6360a656c0e300ed32366c280ef1f390f762c280ef0706119464683dd00fd32360288faa98df0e9c6c84c67858e3612161c2c31b09206e044881a989317746ca4c39842208241078d951afa331c2ef85d91b1d22de072827f041e0eac63340018aa2000445b47b79af212fc6c9400d98723612000c001001a1eda621c5df1b2d15962ae833f08960e322b0c5650ac12fb62cc85c118252f5e1e58c3c978b2f146b183ab1ea52f161cf83a51add2e2e57f8abd1606127c48b41d9896e12f40ec4b7b99b205046794b1b9636090c11f8d9c963736641208e40940b2f1450249c9827623a631884c691c72724474811d11c5272608c811b139124a64948e29081a363a494c40f08123632478c0210735233e3a2874307e922de13f821322d122761758b7a841b083475a8edf0416354a106c89d04260834687489d9d12086468f48839252047447848819f824032418c11d023623da3abc20d04263462274c48b0eae13a20aec831110605744408831110605746864893953a2b541828afe910720c410b8219041a3472440c2111a1121ae1d5839f1ac9215e07880808ff303c403f47ed823e32f472a47b58b6a31223b4c48d19591b661e4854285eb0a8c18282f48cf7120c1f3457d8b660ac608f8e5480470ac4011422f8b7e08ba1ebc37507e2197c3d84387823231ba123c375171604ba117c4f706f610d2114c4f11635089e325864d10d5008e01188ce83e7123480540238046397c2c283d6804716147dc8022837b170c7c340238ed2008c1ca88930b261fca0a3c09b083102662c283b11885008e04c80c5119e051c0f980230532301a011c7f90046051c06282910432086c0308093011a020c00d8091005a023c0f781bd1d423a9c7378ea51b5a3a5c10182c70586110c1a183b101b615347208ea3070e063413c867a83e719742c28fb68397033418a4023828e0b8401141bd818a006c016829103de0572011c023019a033c0628247028e161406282990db21fe20a3c5850396051c0f9816882bb084c10d82191d0d02660ae8227013216143b4862b0dc6161468d81cb019e173c06680c5045208bc27d81bc845f16fc2be4229805a080c06780c5090608a43f68881116e2274145846b1a7d08a611782291a5d15f65eb8373086908be048857d01263bb4046808f0aa2153c1178e728afb15f42a8854f1d7d15f678585531d8108a62a98d6c844f057404c80c50b0a0a640e5876882bb02642c28c4d019e174204cc5850afa05a45f68099019a0c62051cccb0146332411f8ccc814709041218d0c8133024c04680830122023c6938d1b191a1ed442b88c511062f4c43a8d05060a340c6998ccf1ab234ec67c8227044a08a406e84430686063408080a307d6411c1f6907301320572646cd1b191a230c06785d5005a0814685911c991b033c2e88c8c9a0b02440478d351aae3412685c5531a15349e0468091024e170417d82688afb031401180cd019e091c2e8857c9a37031400d8fa89a17033c2e9802d040a024c69380911a1634bc2a788bc9a17346c2d38d2e9997332c68582491a61355e1788d56a23b35b42a88d24a2332e1c3f58432a22b00d401982a8a22716fc2a14c2189ee0dec6108adea22319242da868c990332045704c718b820dfc638510d84d603ac059510b8a5e07ac56f51098c9216cc6cf5107833a2dea879c16b117540963118bc919e922ee06f90a9081622ea5aac4df16a924b6496811d11e9189631782dc88f3189423c4a758a52171c2c38a7491370bfc44d4ef3a1e62b8a777c5c120253b3632586729d8f17042a24e9381de06e26e8c4f71ba136de81280369a2f11845d948319b6e20c468b4db79b6e083c1058eac9b6f3a4c10a8ecc845f3bbc7798ec7045e36da882c6570ca60994614430989f20c22881d0410692004287fc48d15c612b487cc05b1fad43de44f84f121e7016c256482b8c4620aa3c7c249002a001c3c786c8a1e316fc2a550ef89f212ca633c44b18cd439601f8341081a457c871c0db00ed0af631281f5057943868708eb51e36082476f50e1a1c2085c1068ec2a1c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c19e80c11b1a365c402806f15c236042d3800f09960fd20abc0c11b1a365c0028d8b08a2201403781d900022b846c085a7001a35fc0e4800f0aee09c401c8cc7041e018c43886c9214a1d0c1188481080e0fdc0ab8318800300146c58451001e01bc2bb800d1afe09c401c8cc7041e03844028001103607a2000c577001a35fc13880e1018236340458039198e003c6cb80051b1611441078001058636542a683eb1b210b0e6cb85dd0aed065e0c981970f6d07666cb80051b1615dc1e78c4883af018c402813d05823612060c0051b1611440378039198e15dc0068d7f041e2014570833f1b0236541e78b870a9a1a6c4388d8920ba00fc3418d3307723642007c039198e2e940028d8b00de201425f8d93087e11146c783591b19001600280c1001d001601c8cc70aee00346bf820f04e200146c7816101c233cc33c4133856a018c40281331a1505862ae81d8801f0584035800f0886075c6c6400f800a363c2bb800d1afe09c401c8cc7041e038400782c303b3154c1ee8d9683af00146c7880506b100160068d7f0072331c2bb820f04e210f407083ab0cf2153445b8d97070600142e9400d80da15dc0708039198e018440281d71b1e0d646c6808b03b2362c00684430686086c10a83dd1afa36146cb8bc320ee406416382750a9a361c6bc819317f107660eb8d8f00da201422880d7005e008c6ca856d079e1faa006c1d71b1e01b4402800d1b26114c57080d71b02008c1ee86cc801b00e46638cf30886022c0eb8d8f00da15dc0708039198e00341ee8d9704ea155484b90b70a9a00f42b2400d8aee00e466388050046035c22a8d970a9e09d4006872483af15dc14181d7197a36520ebc57703ae15a462141d783b2362c2bb8283100a0c4410181d70ea907662b681d90ada201422f87548d9b365c2d387ee8aef15dc6c1438b89020e2c24285c30f891a6e1ea8d1a8d1300e46798cc68b970eac656457799920a622bac20b038a00f43cb8cac8adf171c4df4565978635f22b0c0511f5111c60798766832b01443b640059b1635fc1388067199e10e42ef8d9708b611846c68d9301160d0c637904d00c620140ca8d790072331c8548729229640cc34484710009075e6cb845b1b1a11846c98c6f0686022c0338ccf0872075c6c0826f209a15566848195032e15d20ecc1d91999141e01e80d900ee085407a8d828a0b09c403188050d0e435405f8ba508e30ad409e444d868e178c6ca85df17ae365a225c689170e233c6c984bf17490fae1d783b91b16362422887aa87bb36546658d8308aa201401c80f7198e0f741078d7f0ad21d521eecd9101c211541f583dd1b021a0c22591531afd0f7601c8cc708aa113403b803f007a0f72226c3b9075e36246c585670f55112e82e85cb10e10fae01c8cc701ee1154048815917490e361a38bd6871712042798484863340246bd42d181f243d2161c55d1872003e505800f071907a65708d8082c300e468640638072018a002c00500ed02fe1078d33000b00140fb4063998e018c5d24001a2d242dc000854d007e36543d58d8880c720140318d8702720c62031c10b1af603ec01881e9071641cc031846108b6364c6c6816105e20b42031c1e90586042c6bd80bf1afe043c086802b00622e8c1f5854d0ade15846c58d9508960b440c780630066206c22190911b19112e40282110426360c6818cc687d7174c0f4438b83d20b0c0858d7b031e02fc6bf8065010e018c012802b100a0fac21c80d70716364c225843d097e362a225c1e9021635ec0c7808700c602fc6bf806505860fac0158025100a10e406b838b1b261b340188d8f0aaa03cc6c18cc7041e174c2a6887105a10e2e21f8b9c85870094015880501b2333c06b84551b1d07a60858d7b017e35fc012802b100a365c0f480d9199e035c6c7845108a6113c6c58d931b1a139416142d184763602161cbbd1086141a0f4cd97021635ec0c780bf1afe01940438063058607a41f5909b0d3642541688d8b0aba15941c5838d1b120e7400a872f20ea01d466342d1821635ec0c78033004a00ac40284bf1b263644283850509ca363c6c687eb08e20ff2161c62d021e04345d18bea83d30434085844d0896364c7f08d8a817f319c05f41358ae215dc30b40639a1e00c41008d0f00c6365c14082c280c7343c07d803103d2115422f846108b6363c6c58d931b1a018c10282b518de0b446bc81351f8a42a2168c0311a1e018c1028ba3021e0b441678d87210634d2031c1e90a9a116c6c684611b26117c6c58d0f01f600c4402823b1b0209e46c3831917f60ad40318d7883d3343c012802b0062201406b823b1b0209e46c3820303d23412687cd7f04ee32946c04929974a431c6c248cf873a144421f8ccf0d423472006c1950322065c6bc8d7b001a361a0eccba303b2364c6c885111b2e075c6c08035003e343c1cd90b1073a36247ec844108ca36344948d310b4e0d044674d0f9b2e032c1c88d0f077e314269ac2791b0134ce10790a29a63333c2328d8d125210ec2374d2781e601fa1eec3dd1af9333e0718cce9a3b11bc20383fc8efb0e7c3be4001842609fc0004d1b88361202070c0e1199f00e466342c38586361a666c56d0405201601c8805198d32360d3902e90871a6c393480583362e921eec53f1b110cfe03781db8046035a05ec0e3216d) (ReplayFast.packedGroup 6 0x21342b8820284c70bec2858315114e0acc53c81e30c620b7489f826282e305c435e86b91fd63fbc61f40e18a160c5428e8a8f208614240708b030383054c08c8b1a81c30a7c24f8129023238bc000907d16a63954070841106b6070459e449f891a04bc40d889f024a04547eb8107093e3a040a98ab916d613b63148fb91252158c30b449f913e0454246812f053e143c182907d154618c416e884d21623edc5b58231181d0c1e40a82ff05f6198c32b8661172e13f42858509208629045328841147220fc41e849f02a6298440d889f0a3a1c5409281151fae2ecc18a8e8301b203ec2bb8ffb1c7a39dc74086b904e60c1c7f7908b087613b25cbc81505fe0bec33186570cba2cbc487819b033a284c7d88a4114ca28e424f815314c23a043e38b04902b0bfc40a88f6921f3d640db481585fe0bec33186570cba24c4487829f172e142440a892f091a04bc40d889f022a04941578103020e1b3c3ce8b9d0c2e21342b18fb7127a3dd460789070c4233f449c45638ac61eaa5cec61f0c5218e449e4b978a4a3d640db819b102a24bc5aac48d1f2e04ba40ac83110292ae618f870d0e1e1bac3ca8ab8902b20544284b2f85fe198c32b865d0cc23d640cc87149637427c887492d925a046c08c8a5e960b413c51c49c193820a2c58649f18cae27c2570c6130bb92b6630d861d12b12b3e2d98b32958f184c1538f14953f13645974a5d8cae04d416e41e7a0f6079a505c5b3127528162a483cb0a8927e62d98a6e93e304d416c49a985f60baa494c62921fe132213ec27d04f23af2474c4db143d233e304860f0c2a420a435c3a910d509362db824c8f4f067c3d348b785fa31e2441c20f17751df621e877c90f3143c118487189ee3e8a421d0591905072e33481ca904700ec871438982fe0e2240dc48d21ed1f3e1cf87ce900b0bec83c47ef8c3a29723f1c61b19751ede2dd8f608f2f14b4704478f854a36921a8c34706a212ca3bfc0e913c11db60748822865701647fa432386460cac332415782ae2f141d783a7074235820abc1570eda0ee41d98d668edb3d2c1df8d5e82af055c7a6476793523cd23abc37308591d0e1018bc30a5e151239ac5b91cc107860ff81e089d7054c275472f975218da394c52b15bd076e30d81da8d371ec434d8ae28e4b0e54316848d09851bce08d8bd08d37123434d46c989e2149234bc5bb0ce5055e0ab8f5a85433d64240852483cf047c0b8411796d6054c49e40bb96ea171c5bb401784120714032824900860214364878f21661a5c00b80bb0d4a079c15085b9022e3952368c62d09911b3616d813c8893112458d8d9a8d3739ac292468981ea06fa33cd1151115181e26481030351157e2c5855e8bbb2e6416c457782a60c147fd8a9f05ed15a608c8e8c8acf186c56345658c46155630c91168a0b134c28245078de611e2282c4dd13e216742878a048997187464c44a58232047448544538cd6199c172444d86e643c2225c8e90f7604e45d84449812a2c6c71f82491c9510ce441811b0232296a1efc3fd07be108e22783fe87f711144fc43f780b201540c440c1844a03021fac10919250fae22884c487bb2b647fd438981d20e1602980b2867f013c7e3431986323bec75c820b1aed0c663ab8d2f04323a52188c52b0b321dfa11fc119190d08c6118823f16c10b0e2498397099108fe532862116ca14ac30f82c30af20e5411f42c38c422d942cc823f963e138411f423196c229942e289af0b2208fc26c8b53091a04bc612837504622cf458f86ef08d216e45f8423f935e164431d87930dd608c45a9811d184508c644f8115221e2b6a0fcc43708660d2484841e98bde30520edc11b158d076601980210249075e26c8b54800f001c6e18db3047e36fa0cbc1991d25058670c81611bb6051467b41618286050466e4157978a0edc6b4400580da0012099c29d1fe1038608f8815094903062d98e62817f17042a440778c0a181c5674063842a0f1a01fc0ed016100e62e18b04801f184c30282d4801b108c6e74007800e3c0c1218eac800f09241208e9e800b073c5cb40018072331c5d2800101ea364401c8cc7000a0efc0068d8e800b001c6c584bf1b26364401c8cc71b0600146bf820f000203642828747001a363c21f851108de11342f18baf0bbe36246ca8d8d1b2e03042b3844a801b03dc00040079b0600146bf82710072331c10780070d06414482e8689001a05840fc801507110036003868320a21a246c180051afe09c401c8cc7041e41740318d8f087a0e1400a81f7056a0aea003c063100a04f401c8cc71b0600146bf820f0002036406380c500c62e8c15a8631000e364c25c8d91075e141c03b8d7d007e075c0ea8b971b11001e1388039198e083c0008449173a31bc2e580bf000e21e4368400580c62014633813c800300046c380391252331a000c001000a065c6c54001801a360404880051b1601bc40280d70aee00146c580011b1e117c621400d8002363c00780051b1615dc0068d7f04e200e4663820f01c20184044881b2136153434380c11b120d1c09987e3188504ce01c8cc70aee00346bf839d0a09030601f83b7195900060028d8b00de2014228800103b60f72000c0051b1611440378039198e15dc0068d7f041e20140008ae11b02030439a90d502660fea060c1d9000a362c22881570a9a)) (q (ReplayFast.packedGroup 6 0x2214068806d00d60c5c42c87f505161a52436c5b30b8e1792435c2151a55214e2ce8fb890a3016c7964831906235c47aa8f5e907b1884311896e906322b44358d6a904f31a45c148158b7e0dec27b8c2a8fc7078c22642af8fc60abc2fd85ff191d04460888e7a8ea716741ba863f0cb2196c5c6472b9fba12a419547158a5e073c2a2470b88161c1237bc085011636a2374c6310992305c30686150d891b6e21d840b08de44d405046d9892212ca362cf631b6d1af60cf8524885710ac4f0422d8c4229d20e4c1c904ee08b235dc61d023e1f9a35cc59d1fa1189622d83fe8c033ec47da45e181223eca223c4471f6115de26a84d113e515b64b6897309a225a22b1c8c70441142e0d28459201200cc84845018c12184c2bd44ed9ba2184456f449f8ea6214223cc4791ef2296215ec3050e160af223cc4dd09a629120b1c1672086058c088803301aa0e6c2664445868e40aa0fcc6630cc207e2208c1a520850d3623680c2866b188c28d431d88d617aa183c61919210bde1a3902885c717d441342a38b32306214dceb31e32082476d41a18a5602fa0c5c0df0315038607082fb05fe06ea08bc5b31829038e294847881c30bfc14d8335069a038408b8115113e0b8c0718831125d038e08a889f03420c1415180e3023e1bdc386879310da26920d0c30511ee29940a982f70df60682171c115113e24b208bc34d0536038418282a3066a0bfc1718a71055e1ba4861811705ed0b8e1a6829b01c22a3c17f861905c60c1c18288f714ca054c17b86db0df6193c386831c860f188c18286370f261bec17b88f702a62992171c30505462e520d0c70d063d03861a68663066a0c1c572862301c228e414e851b03e6163c56240e185360d3417f833505f603841838ae50cc217f40d0812905c506863118a8f160a224c56d829d0916229c28d86e90de2161430086c50a4e068425142e3866a0c1c17d80e106260b8c709430785fe045444f8306869b038417f834d14f10c762f0831c869b2a8c4838a2f20fa045444f828c81c70a8c37586fb055e0bdc08a8153113e038a19ac0e105f62e8211fc5b31de9079e28589c8829f337c0a18ddc81c72d4c08f8a6481c3038c14d80e105fe0bec331865d029e08fc208834d09fa079c49784d91279079e19a84d916d6079c538433594c20cd45a9441185fe0f76418892f023229821a6c90f02760674509889c847f206c44f8125054e040c08a864d047e29c447b8a650c32138452683dd0f0e16e452b423f8c62213444f81150a1e443c30e848d0c9a18c411f893d09c2247c3c389270b721bb211fc6eb0e1a1b3c3ce86f10d7e3fec18f8b6b04620c0c31b8a5d0b0e2d920a7c2ff0cc6195c0a7881b113e0d340b8c02b0249053e17f865d0cae198c17d80e1082213f4071829b029e29844b088f714ca20c41458ffb0d760c820a7c65d029e135c0b88b8f123d05c611f828b03ce26ba0a7cb5302e224ba071c65d0cae198c17f80e101c6053c1a68ad509ae2e3c5624411888a14921a6cfb90c62123440d889f1866214c87f84c7125207641e585091dc61caa172c129103604920a7c2ff0cc6195c33080c5019a1c52071c87d1352038c285813b1426441a071c63105fe0bec32b8fcf01c6123440d889f03b2049424f8ee3020641c44f885dc81c7197433182fb05fe038448785092086195c330823d02520d340a78de905ca3374030851d1c2e1c54071902d01d203d470980011c16063c139803b0316275c70a434d9216136448642e585fe198c32b866101de1c5214dc65705f60b94208834d05360bfc44f8115157a0abc37886bf122e3fec581429b85360a7414f87c714e5127e8018124869b14ac1728c33069a198c17d889f103622243028853091a07cc4738103098e111e8148c1688230bec52042e585fe0bec33186570cba104429282e5088b18a47dc8445098a284c1e7888b0b2e1faa222c19b121d0b9617d82e515ee0bfc4898a3d01c21044331865d0a4a2bf422284e115cd111655a861d0c9611dc57985b902320f72172c0e10822198c32e852505fe0bec32b8661093e04a4597890f033606742628a131f62111c27684a5088a054c08d889d05ca37a2276c6291f7231b444583cf0fd615b431282e0888f136426b8abb088e2aca0f3c153023e079a274d05f1e2912961e786d8893f198c32e8525121e066c26c84d7098a2c045748447879e3ee2208c0e105fe0bec32e84fd08222bdc26c84d716022e3c574441188222ad451e891302e3054c08c81708823245c2458831157a29040a98410888b245426a891088233e2c887433582a605c2183c4a514710a365178907023e2a72131c08709ca111414641db888e422a0c5c40b093d053e08c811b1465038640a850f05fe0bec331865d060e03845978525121e062c0cd819d098a04645aa8129171637ac70f8de31c66053c56d84e51fb238aa0a7c30502a61b7c19a850081c32a3c17f850b208613f4183881505f6198c32b865d0cc208f428e8715062a036407780e901ea038443b8adb023205c40a78263113e38bc6748bdf0002383456a803b04e6122c0ed84e90822127e21d816484c72054330865d0cae198c17d82ff060e142c38a80e901ea038408c83150a1204a4246812f103604947eb8031020e098c367879d093e3dd42768ae4893f29e431887c705ba) (ReplayFast.packedGroup 6 0x13445b74ab989f22ad63168395091a181c5714a79806629d624981a894e72aa42688a9c94bb1924557421d8c5a087240ac37b102921ce439826494b3047c5fe4a3d853a0ac2519c2e7067e01ca4f8c0e904d127a62c785911319170e2e1879e874714ac489409981320e8c6af83b51acd071e0e387ee9393078c4e441c783c6071c4e4c35b1d0926a609480009087210c88149418c460a7408e84d9181d24f617f8b8492530db4889492781d60e1248fc5b9159d1ba624680230a561e3c80186e89217164448549178b0e231a43ec59110f9245624a88848dd31ba4456c36f11591ba629585851d0a150c77786e892270dec889489583c6151a40ac4f90b0a16fc40a90f102422252487c4f50cd63fa2463c5b30b722d1a3f2c11d0fc920463248b728e2b204400843938b220e4c46344e98b0e267a1c9c5850726243c2748541225e3e9a274c90f072614ac31780230b0a1c542748395092a04e4264471587e2017438a491182123fe21c9c5851d0a3064329852b0046243c18883690d221b140ff8392921f163c4c6490b8b0e2572447c035111d151e2a3854b0c223f92412c5910b0e20944d848f78b8213a2473c649137d223e019802120261704447487d8b0e21f44d848c78b0e26ea374c0230b0a150c329865f0dd122b6295837f1019115622884551899228607b8482913b00741bf889790aa22562c290670046150c308860b0c0a1ba2448c8850249079e24681e6835706ac263488f804616141f7875f0a85222e09c82dc835706ac7c247158c5e07bc38a821c910b18c4837487d92ba236c675899e90e7330c13448638d221f1a42fc631091a205a3a1c6130e85215601185850a961514422c37f0ebd20e630988388e8718143a148399ef615123a1c74305b120b62968446905344bc1f1436786ce1c0a412c4d1133d20768348b98903312343d88ae31f2a318a40bc6170caa12ba408c14d10851ed60a987b4901b0a143c5437786ee0f9c02684b4900f038413546e9865612ca2bfc1390dd115ee0ff857e872718bc2bd857f072617423fdc4930a611fd61418ba68f7f11ac58746f388d61efa34dc4d90de513be278869a80db1364036423983ba08e20b9c17309dd1fa606580d5036d1f4e3e987e9081610246e247e99e5e103c6e447d39b963cf42068f308f9741540c447c999ea078c6968876813b0bfc04e407980f209923e1c2890e5d1cae1248940816f03ac05b401980321caa36cc0190db1178600c85e08dd3006437446c580321b12195c019065513a600c84e88f7b006456343f580320fd2298c0190a61112e00c844a86b300641ac47b980323102168c01905a11e2e00c90388ebf0064473430980320c223abc01921010fce00c83f28e93006468b471b803236f2381c0191cb91a4600c8ee287df00641f7458180322eca248c019176d0c5e00c89e8835f00640d742df80321e2a06bc01901ad00de00c8036850b00642484243805230520e3cbcb0be6367a0b0c5c3172102762e180af04d5017e3108554805319245954027871205fc092812902124002012c0430486071c04e86910e350066013805f003200947ed888e804b00a47b68026803300640138845005231b4334854d171e058200cc0190052009c012885f02562114622828482c3017c014802705be2042063c29d022a146a013c7f5004e2252036c11d181101ae2da87e8804f009c42240698b7e1d5a013c06902c201b4013811500d60c5a013c0c7052a00a40da8027003207bc01287b9024a1ef40f2870282c313c427a87d30f7a1f0c3e487cb0b2213645ee406d805230bc86d406b836a00a2034c06900da01ac00c816b00520bec61780c70b821f1427980b3066609b2035c019005200940b5812500da30bc0f185c104521f143e584f300d621cc431882509b23342035c64d00d620e441688290b2213642dc8c1480d719340fe85b91142225c2c884d90b0101a60b5801900d601a4012812502c101b6063829502d6009400c802703de04940368703062f08a43e5406d80320c5c012816b024a01b403480c7052a009c0f7815d03ca20742cc8229102e2064406862109b24422381c06d00d237b466a820f1bdd0c5e0b583170d2a1f2a18bc16b018e0a540368069004a006401381ef062e04942e7cdf519b6082c6f743ff8c462e9a18bc2870ff50a1603688551c0108ae7288e0c81a333c41048cee80df05140a18dd8805300a443e83170b3a0baa014c0d1018e06fc0148c2f01a2031c0db84f505fe2e7c28f8b84805301bc4428807050a031c14880d100d2009c0db80290e0605fc1158239014508ae037806d0456050c755820b1d9508ae036806b1c82082c721402981a2031c0db8807052201ac0348019004e1d7c014874901a708e40518db102861122014c75f062e201c0638291185e034c03580690052006401382eb1fb63f7c2df80b507fe08e42e788910456028a43ec027003221f4037806d00d2031c14881ef02b921f618b82eb185e034406381bf10b206da3f8c58710f91f7e2e0889a80df222c02f806f0fbe16743f8406f91161fc4811806f00d20f8c1b983e5018e034c7dc848291270c147808f7091170c5c31982ea90fb188443e48898b8e29ba43ec5b30b8e1cba19ac29d066921de17f80af0b8609b242cc2ff0b823f7a34ac4f103e50c5e7e780c70532))) (q (q (ReplayFast.packedGroup 6 0xe7e45f839f1a91218e79d8ee10aa63d223cfc20305b10eee7a18d4f07763cc22d8c5b10f3e27f236cc75f10c5121e610822f06f613dc2df8e9d1956015436c910b0162032c0769091090d098635e8260929b18840eb409da10602724a4c8770da62ffc01c81d1194a1ee24a3c5b91521251653e84db1519250608a8b789253024448bc08d17dd22762a48611096122561ae802891272d442aa48718122023413547ed8b322b9a3e4c6330b3d1e46025894704d91cce2cf905e8deb192469b44af8b661552182c5bf182643c2063c3050dea031c27084d909be2a1454d8695154d031e37a830509b22d6c063830509be138437a84af0d2a2caa257c623038e18dc3c986eb0e6624d2063c30509b21bd45ad86f50c46071c24684f9095e031c53746f58dea0c1426c8a9d060a137c27086f5038e1e4427881f3150d1e46612864915062a341ba85b5040215543108aa48deb071c33ec6490b661592182c871155e0c1443881c70c4618d43c986eb0fda29ba182c7c9112a071c31186350f3a1b743c886f50f261bec375887114de33d40e388930cfa37c41824893929a224c4bf47c990e229bc0e386230c6a1e4c375887119462d6c31981c70c4618d444a87930dd61e7436e82e9113a071c43886230c6a22543c986eb0f3a1b743e487950c3226542dc89119d9a26aa44ac1c70c4618d43c986eb10e2261444a89eb1be229ba44ac871130a071c31186350f321ac43c986eb14de328c4538cf515f604540f184f9210e30841ad837515ea2254576490b8b663aea476c6490c3219ca3b4c52b0ed1236e29f8bfe8cfb188c67a867d041239b246cd0a710ed227667a88a703c6045427c82ff0b82421c1ba907506420a0c40990c504c9225603a8469078d21f677a895890e3071c08bc649022d20b66108adf104b048c090875e9023308456f8123024208bc3af47ed958224ea3f2c46d13f51f8e2e387348f4f0e946a947a3823604744764733958229ba37bc52b10591bce30e9110845b16cc116469b8b3230d210ec599043912a6254891080ef167403b463981ee1e9a2f8c52d1251171604386f6891f123c43845878cae194c83c44eb8c9a13aa2bec64917cd0fce0198b9284f3033c1f941338c4604ca0e6c279039907f632681fc8adb15b44fa4305860a27922bbc4691ee515b680b857709b62802274c6170e7a12a41c043d78bf219245a8869b12750e1e5478c14845300cc1cb8a7484030e54316848d0c0e2d8a088c65f0ca6185c7ee8110838f161c2c88201072625bc1c98201045229744f485910b0a161c3798695070e25a40e38952870f08a44f486950af908a62c3859104020e4c4b78393040208a453983870c922a6c64e8a6e870f18641c98201045227a464f83870b0e164437984e90ce61d341eb8aa11536301453744e995121f9451043d78b0a27a461a85c5072608a410085870b221bcc53986190f461abc34687930726161431c85f10b520fb451281c7152d0e1e5398a27193a2a62114c9e9056208a2100c20113d20f5c1c342018b22239c4f48387193e16142c385910de613a41c986190f461abc399821d186a2ba42e28201039e3a141ad87e309a226844c7856d13351f8e4c98949136625ec7c089a68e6716444f485870de62eaa1c3c58513d2161c2c886f309d20e4c4dc8649121620441c346f38b6626e464f84e689d308a42c889e9072613a44738ab90afa2eaa274c22909ea16444f486f303e613a2379c941121515f62c889e90b0a091c26c84e8870f188c4f48585104a0e1c5f487e3122d0e1e4128d9e86ef196432e8264856313e40f94247986a0e5457e90e9196508a6158890b070e091c4f485850a5615f42788229201e01dc1bb90d08afb0ac453785b30c920e4c2c8895312b213645d542b1856227a41c985850b0e164439982b1070e27a4278839315690ac6158859109d216442c3839311b626e44b7829d0c9215f2158c9e9193e0e4c319812905ce164427387ed0562235c77f88dc85630a7415889a102321bca158c11f179a0ac23f6c9e9193e164427383930c321614469896912e219245c087ec8de719247464387870e1bcc4854387870e16442c389e90726161437987338f0e231c40846f393d20e1c842865f03e627a22b6c3ed0e650e1e1c3856d070e16444ad84d112b115b6537859107262bdc4a9438790fa0e1c64f89e8870f21f42c8824713d20e4c2c284e7070e0a7444a8fa115d20d6c2b6899d11b22d7c158456d8c32134446b8945131e2d44379438789ce18cc469856d070d225651e8cb690230dd44b789b90c9222523f6c6bb13921fb2123c9e910220dcc2c291130a5e11342df8247133e13dc44e499f93d2204423b8af29023091c4fe88110b0e2a3c4f483750b0a2ab444a8afd14d5225630c864f053a1b3c44a82ac902327a42c2881115fa242a408c5910b0e091c4fe89e90c32161457e8aad1022193c36789392132267a556c58513d22bf42c3839315592bf687d8c3495ef188c8844a3d8c922d446f08b6e848f27a457b85850b82091c23b83930b0e164427388e715fa2ba44cf88db147a25ba57ec59112c12bde4f483930b0a2ba443e848d0f0e2de403b860707222282579cc9f10f92ba682f8ae784020872572ce530286351a1b8c371086d2b3e26c8b58958f137c5b6489d913a07ba55ec64916a2) (ReplayFast.packedGroup 6 0x188c4fe88e70aa90f064ad89011325090e078826c8417186454689cb154e1fd431b415d8efe0e2444e40718de62a9a031c57707fe17040a380c7038e018c038894505f618cc30c85b91552136c23580290cee2e0c359882680e3018c0a38071160a071c311863713de1e4a038c3ff0aee16e40e386230c6e1e4c37385c1018e0bec0388469005220ba038c6330831018e1ff85c1018e0bec3198ca706fe27d4862835b028e11f42bb81c70c761e64358806300e22a3453e820b0b662a42038c063038e18ec3cc86b107fe170406382fb0c66329c1bf89f5218a0d6c0a3847d0f3615dc0ae80711222082e23683c718be08541078e8e80e301c42d98b1080e3071c31d87930dd633d43cc86b10c661704653835b08fa11b41e283c7070601c410583c082bb188c031814722122d02031c1c70c761e4c37383ff0b82031c17d8577028e018c46a85b9048618ec3cc867f0f261b9c319846702ba0a0c2f548d58c662a0c23488d480c716e43cd8063122300a465b40638c660ffc3cd85c1194e071c31d87930b721e6435886eb06b615dc3118cf508d2018c5d3479b8aee031c1ff82fb028e1e6c5108a27143e3ddc26d84670f261b9c2e081c70c6623562dc882718bd1e6e0a38577018e0ffc17d81c70c4618dc3c986e70f36290c2e081c70c66291c2dc8418904f0a0c0ae47f58b6a2bda3cdc827038e188c31b879b0d96399428a44198fea05761368265012a012c86284191ece0572413c1c70c4618dc0a3857707fe031c17d8a4f0f3219fc3c986e70b82071c319899b148e317c1418a6f04da0994436809500964314533841902ba0d6c5f64577904e25540a381c71222136c31d88d50f3615dc4b349118052262c2dc896491ab188c413829d12aa139c488909311a924460e386230c6e1e4c3ca86190de624424aac147038e25b44c986230c6e1e4c480c6f31365209e0a381c72096256c4aa89570c761e6c2bbc6cb20390ffe0a389c5104e0a0c0e3861907fe136c014857714fa25bc7e5457789b600a42bb856487ff051c23e898f138a209c05b8283038e0ffc4e989d9151a240454181e508d2026c6d749d38c4618dc3c986eb1be239e44e943ff9486266c5138a4707fd27160e3814713fa263c4e28b0e939718843118aa4904f263c0a381c713fa209c4e289cb13a727cc26d80290aca274a4f9c9d90aca192c50449cb828e11f40e3828703ca306c75489cb09b615944b749cb9836272c2b28a829397306c2348afa938b11f43f789c5048611b465a8c14938b27644f989fb196e11a465a482788fa071c30c8b0f1486291c4138287138a136c4e54a4788d2399452347ef83ca1fba587c1c7138f271c587499b8b72293a4b2cc150aca25b426d8964931f071c0a389430c660b9c4cd898f005215944b2499b928611f460a8243133631f258cc125113d241e2e0826c828f13c40f9863305ce13c4063866b028e0bec5c2860d00e641d42564147838e27f45478147120d295e526846914ad2c3e6068c14960b16cc2dc8b1109b62d02580c5b30b7229d24efc5651539241e2b28a94828f2a3c2b28a8708d218642b286770d66241c4ef8c3306b6051a57dc5651519290e52784db14852bde75d879294eb29bc4918ac1152127be30c8f510d1915de2dc85bb14ea27ba13fc27f189510562f78414893b12742bb4079978e01e257ac6310c2e1324162801095e708ec4fa422d89b208b22bbcaff140e2cdc2bb8b18845b2b3c1168b5a95d3166457e8e9889d3167c85c834509d11f6629a87d90ebd2b9e27084d916311d561bf836f0f8e1b6429a80cd20a61d52572c5b31c692ae626c892e92fb25f43e580551449017e02f8c148fb303343aac091018a033c3aa8fa90fb12ad604887d9804602343ec405f80be075a556c091011a03145fa47d9800e05743ec48df91be265c04d894e92ff226469282091a7925f61fb8e7a92f72d0c2698b348f0b18643c2482b905633fc2af497792f625fc4be87e312ed250e2dd85b912852a8623b842295131f2c5448f4e953316ec7ae47898f1217a22e5c5c70af90fd601b83f50206131a1abc3e70722120a01fccab00a600fc058842d01960d5a01ec03d0b952a5e02f8ace9513015c5124a7589b627ea51ec09b18c928963e580b501924022500cc7716b527d6886826490eb207c1128874930b3dac4c249eb95ca3ca24f4c6670c850d3e1a784cc93cb399c31b49c989760b624dcc46301ad25be4b78a7c933b40a41cd8831933a131a3b3c8310ecd0df67ec81a900660df24d6c5cd063126ae0d284c48ff7322c3fd8036933f08ec882464799aa082466b43eb8c8e0fac240499d81aa0c3a4cdc46d08d2264a4cac4ad0cbe15224c7c4e109ba26d24c2cb1308d62c924b7c46b15050eae1d58d1e8f8b13c43e2486f9db6050c722486b9a4a0e8469140bd817a42dc06d8dca8a9f153c2a885531e75153e76a854f1dc120c64188d2907723b9a418c3bf0766348a1d5ced507563b62115c22b10de34541078eaa84573b2c4358e90827f04fc107822a827f380409f8e468ecf34ac77483b71ded0eee1dd8d2a878334ac77883ab1ded0eee77483a51de1026604c8830876b0eec3b383c1076a35223b3cd53076e3cca1cfc767073e30446a745178a2e353c1d38d4a8a2f0ebc28b496986f611f24a9c99707da26b245fc2250af9)) (q (ReplayFast.packedGroup 6 0x82e2f783d683d32a3c2aa8621127229ac1058b58822330542f7811083bf280426a8c50822318d43c98a8b13de22545a84081913225fc689406d80c602040ef806d0a5617ac2cc831105463b1c32f865306d20dd4317852b05fa1d043c58691095204445128f4e80db020403683751c0e077a0ebc611104a43ba036c1df038e075c14181b500d9075e0ef831d03ae0c0c2e082fd04da099415b8223178e06d411681c70c7608ac3c987990df619fc4bb877712c1075e0ef831d0b8212bc1918283038e01b63bf894d03ae07a43f8872f14de247c0368412895f1f0448743238102077c18e85c105fa0994603826d01562f1c03185cd0b8222dc3188323017e15141b48dcf07960f5434882dd0276004430b84b913710c8e3188613111612ba18ec1df036a017e54781c713fa017a0f0c6110c162b820efc1e1050602040ef83750bd60c8c0e3831d070b170405f828f0c2214bc258838510090c764fe85730f021e4c18e863683c3077c04083750d3617ac19181c703c21e4c31b86c98c422b1a34dc08103be071c1ba863b0f2607843fa85c1017e0a3c2978805070a2de20f0c08103be0dd42b985c105f607841324573951e18642b941df810205740ef45479e9207a626c8a0083bf0c8c0ef8abd038e151a0efc1c703be247c64e89f883bf07a40ef457393fa1a32191c0810d2a0c8c0ae808086470c8c0e38a8f0a8f2a5c196c4d9123d0c9654789fd038e2a5a191c0810d2a1dfa0f0c0bf0a5e08ea0efc3d71829057634d8ae9062243aa040c08100c618cc0ae832505fa06d40f085c1194e2dc41bf836f03be0234129870300620c8a192c15d03c20a3c31985c1194e278417d806303be0c920f0c15d0102018c3198325065a223481b81e0872f12341b78885094d0786318848d234a437c7c2850d02721eec2a3852b03c20e5c4ca837f006d151e2cf839b06de151a253c37f06de1b62196c32502ba19ac5e7857321be1604364415d864a057417e84f9065a1704136817f15c50cb627c808100c606d444687b115c60dfc1b781210db2194c824907518510576192832d0b820bec0ae826c865b0c9404080630c660cb4446848d094e15de295882b1329129e24687750b3e197c2a3854520ce0dfc44287d8865b018c192889f103630cc3cd8125005620aa192cae70103129c17e86e700c6071c319877f09f21fd42e0828f194e02041bf836f2092077c04682530d220c8c09c832d064a1da2196c59f068a0cb42bb4323895e00dc76381e10b3d077e2e08ca7051e020413583230b3e077a192c011064a01ca3bfc1c710790c76310831d1a85129e37380630efe14ac3fa828f017e278404088910647170417d826b012214ac05f862f18e20dbc3488805227e41240a681dd094e0c8a448c7f50b820bec3bf852b017e1b9c14789e10ff609aa41eca8f182a247c74589f88eff1b9c31987f50b820bec1478ca70b3e27840ef826a863b0c745b646e780c61b9c295877f05fa1fd42e0826504da02fc60380ab00961fec1b786911b9e20f403987c6907b0cdc19380110fbd20ae83a852b1b9e30a4456903703c11dfe373852b0fea170417d826d0efe02fa3fdcdf30475078615281e0899b1fec01b8615072e1332373c6330dce1fd2413c46916911fd60e387ef93fa0e1a3f1c5450c1619923bac48d15c63bcc3ba47c1a09200423cdc89f103612343bac1d911211d0e2cf8ca700ae4192373c5c105f609942cf86b3a0be08ea2bbc7430a890c8e191832d05a911164d5900886970d2c222441985ce01ca031c41900c61acc09984f9038e15dc52e8c150dce36e418346e7944e0ac447446b3883204cc2bb81c714ba29cc60a44138b66104a33bc4f9017e2094843457780c606d406344198c46071c30c86370f2a2a3c33985b3083112be2e0852f0ebe02ac40244198b722d32209c5b915910ffe1ba85ea8783047c3e08c9b0c69051e2fc8c1480e3071c60a406380c601c454e8a5d0266051c0e38a2f0417047c183414794ba04cc0e38619120a23ac47d88d3028e2394339855503ca34420a3c8ff09160fb40a387751205051e2e0852b054602fc47c835b09aa39f420941338b66251a038c1c70c46018c038891f112501c60e386230c6e1e4c37583c1213201c408bc5b30b72248a038c3c1038e188c31b87930dd642643ca88ed1275018e03183750bd6051c0e38071022e137c10541178c4604cc0318375038e18dc3c986eb0782045c31186370f261bac6f889fd141a15521e0c623038e29bc60684ae8267018c1ba85eb028e071c41e86370f261e641e0867f0cee1b9c3758375038e0ffc08bc0bf0c223532038c06306ea17ac0a381c70c6615dc05f86110c16181485a86b308320a0c31d87930f321bac33f81330f3601c408b8a9116020c72038c07115191e6e51487f114dd04ce31d87990cfe1e4c37586f30f361f8c2d9882b063a04cc49047e394ea16e418e479b826624cc41589348de7045c53746b380c60dd42f58147038e18ec3c98799078219fc33b86b30dcf259c37989708d67071c03183750bd6051c31d879307821e6433f86770dd62c04529813311b919de4ab8a6f0fc625722bbc1c70aee0ffc4fe89c70fde283460a45eb8b323a122bbc9fd0c3218ec3c985770bd61fbc4ed86f313a917ae4e186f514dd15de49f86f512e11066173829a87ff) (q (ReplayFast.packedGroup 6 0xd0c1fd8191187500263058c730cae00e42e0800904d602e412b800d02a9002632b86550b8214fc21a80ad001209a44a59157086d002629f8039080e08f412d80af206a17647c980110ab2100428185a10b9243ec004834107f6321427f87370b4e0722057c5c10caa14fc21680af015200e412d860b18e63ea40828556815f477c89785d6815b03540568033033a4102056c5c10caa14fc21a8725033a067c0cd860d0c060d3c0084039815e13ec17f8039006600841b68fd506aa113a01cc039015e0bfc2e080ad08e63e6c82d9040815b02bc2e0824b007202b406b91e3129102b62e089d68073035c3ee803909f602bc17f82970cda06f47c48dc1212202b48818033089f20043e5429781ae1f7401c82970be2113a01cc03901ee1212227c0d70fba424214bc0d70b3a325c46d88d881af115c14b849d0a7e3f545ff844f036206b406b449d88ae13ec0578877093a0bfc2e088030c1a180c305860f0b0e40fc3de80311ff2062214bc457015e170482f82971009115e04980c5019e06d4242429789f617040d6912f0d661b4c401833906661d5c14b86030c160d142eb81550c82115c2bc8776890b00e47ea837309090abe30d82ae82eb04640ba8ac08f7b152432986168f4316cc2dc8b108f37130c26284950575027e1a0840d07f63e6404f41138c22184c089477f803e1e823bbc1c701751dd630c8f8f105d1d563138e368e8716ec7b447418c9e341c2aa430b891a18a470386b506de2674303424d850e0794126830b20610c060c083008e5f3b247c685248e4b07b40f5803685af1814309806d05ad08466ae82110436084c76242119a76084469041c581d2330a00bc1c50412005c13881f68e073f4c26246fb8b2e3b1a374c5bf18e91b9e30e87e686e311dc1b846e1872a18b430346db897a12dc0ea440988123e9460046c58dee374a20fcfdd04f5102621d84090e3d107620e841e885f051421781431ba9053e6ad814f028a050467c4243856e090c03f463d8cb218f42a546ad80c2019c6a5469b8cba196c0c4819921811a0623487e48cef0dec878400f9842003a31ac875118918be01180930122315c46245f78a3a06e22bec4e9050a04ba2bbc5cd0bad151e2a383ee8aeb170483c45738c22182c29681a68adb0bec19484ae834f18c434881a7006d151e101831c8a2f17040f6837f194d13a62e0852f03d61522142c61118e20a12257c9f110e50c76318831c893b0dec33b4459854e322220ac375025d0ffe31589e887b32f843c043d596ee28745ba85290af90d9e1bd830486772fcc2f285f70bde1ab2196c84503ad01762a1854500ba1b120bacfed02e90c96830833a864718ac40e82d2863b0a9c835431588fa38ba188c13b033e41a45be430983b2123a183c4f90246214487742d589ae22a2168c4d114c10b36048808d04d103ce07984368593124c01b429d86ce0c2214cc4d91ce90a5e87382d123be00e20e4c6e10391098e26d8c1483d30c4483c41e78c321c3438784150d190786019891480ef01dc3a941df9fb205520d5c48d0355057622c8bb4828f166457e41378b3220a2088c19104c502fe3928818814b18b4374402780a6009a03cc2a50f7901b616482dc80c70a7414f896280bf2f8451840578c66018c036800f00be015c2958c71017e0dbc2e08aad0d220a8c763876901c21e448104057801e14ac02f80bf0b820a8c03680e11be641e402b87fb13ea0994052829880bf003c02f83ff00da071c031800f00be27f43fa8a8f052612342bb888d113e0454183884080bf003c0ae806d038e2b9c4fe81110c761e4c3cc874b0cfe051c24e400f83d201b4007813700be01e41ba8e5f0ced01e60f4805f05fe170403680630c6601e405f8aad0c0a14bc0f0813904761d7c055826a80f307a402f82ff00da018c09b837906d22ab4348877f038e18cc2e682eb00f2151a02fc13703d20ac4007805e834f04e42ee4137801e07a403686330cda04dc0ef863300c607a4007813709f2071c3fa87b1111a2b8c318837f06de04840d341df89f2170417f859f0fc504de319800f00da071c09b86810c761e4c3a58a8f0b823054463862103be0d6c65341df923e1dbc88485b9167104de4fe8a8f182a18cc2b68aeb03be25343e1400f83d213d400781f30c66018c0f4800f00da071c09b8aad0cee0dbc1bf848d113e221416a41378c66018c0f4800f00da071c3188c3303ce227c40d836f1b9e048409b82d5005a031406787ff062a01f414b8481109a00443aa82c1059a145c40987e085ab0dbc31881a78d221d7c27441378c66071c18e400f83d213d403680630c660c8c09b82ff0e82069c1b483790d22003c03cc6310b820f2c03c82eb05aa323418a4137864a01b403186330fea04dc0d3c0bf0a5e0bac0d3413783d21fd417f806d0c660c8c27a806306f21d04196800f9d8e1d7c76386050b820bac0f08079001e04dc18a432d8b8208f41ce83d907aa0bac19643d781be1b6a196ceb31e8235442ba80791db50c8e57381e9038e18cc3f785c1194e170417f84f51fc63fe43a187ca863b167c1758f448623014c57941e983d201b40dd41e983d213c40f981e90f36018a0f0c2eb03c108b6305854883d308b40e3832d03d108b60e3822d03d1069e101863103c2003c0d38314845b247c4fc88c7078218842dc91091245) (ReplayFast.packedGroup 6 0x1a64890912f1bee011c744403d807a44846fb40418252049408484ac807b3b6c0058ed920223b4c0508115028239140cd8faf180600f432d84fb00820d6476b40419db6004c6da840d153e19c44bd403d822a3b6c0a08e451f5e02840cd88350026062408587ca80270adc009400b80160adc00580139a3e02e46fb886f00a61c1a005c01300160552009c0131da602842b0400b8336004c76980a1001604f4187801d1bee00f476d81451a3e0f3403e403d9b6a066c005803d027a00ac07280df1daa019c0cd830f1bee25e4738816d027a03ec01880411da221240244041833604f4015832919521242005c03d208a02b476f80231b6a004c769803d001601340b58df700820c740cd86cd054a02bc1a380091db601440a28d1e815f3b7c01180a11daa0ea445d8ed70e361ee4028820d1a3e0fe42a7845b02b102b60098ed3001637dc050892b017101366fb831d056a066c05081b706360ca476886cd02ce0a94738816d01fe012611d8ebc80170c7401e80131da636d4050805b009a24ac0568049011e02440498e711d7a3b5c3b08d1f0076037c2328b9b00161a3c7709095071a3b541d590a8815b347c01d805b08ca0d241a38ed71daa0eac8798fd6809b004c769805b063a00f46da8edf00460e4c024803506920d1c76b8ed51fae3fe420583a91fa20a741b58b128093016c8228008807b004c7698db501423b0c2b08d1f007601240b58edb077e05146fb804d007a03c2026c3f3068e3b5c45d8ed4807b012405080131da6158468f8edb028a37dc4378a350c62060408183bf02d636d401d804d07963b5445d8ed70952024c76a8c3109860cac01e84071d9101367618db50a7e14ec744881304da1caa024c0131da602842b08d1f1db621bc0a290f91bed004e0508013073a0edc03f8d1e802736d4207835b08ca004c0268049208a02b2024c0e51a3e01842079045015e08f445886930d421c7c28790a7009241840cd886e80930cc419c823d11621a2c76880e5186206b43ab80d904fa0a0412a8ee10cca10c43a4845b02fa37dc76e8ed7009239c206cced101be02143728193031e39148138e70815f028414a40ad9da2023c04880931ce23af41b182f110c101360098d1f1d8636d4026840f0d1e1c14352823d048202bc744404d9a3e0d6c84a86871046204c0568df700b201343be8ed510de12ec400404d9bee040c43740139b6a103c02280d90036013c0268e891bee03bc0828ec321c21a94009868f002a4282082c40f008a0394082871d06ca126c76d4105881e037c34787470e4211bc0b5816d0a1e065c73840ef814201fc1e98edb06be3b52073c6a702950396220843f1dc21d2476e40d981423ea205ec07f014302846fb80ef0173347c056c1451db5028606480cb062e36d40778d1f007603d40568edd0172182430a80e501ee3b640628c31020e44ac738819101ce02840e9832b067a02f444081ef0a7e08f4769840f11621a741b040bd8172032406583171b6a02140778d1f007603d476180f71db202b476e843f01ca02f413788cf1d79028606480cb062e36d404280ef1a3e00ec07a8ec301ee3b640568edd087e039406c88131d12208c05e82490d0a09d48598ee10e1602840a68ed681cf03d476180c901960c5c6da80ef1a3e039407b8ed900b2016c4098e891da6208c124913d1161035e0828eda815b03bc0568ed301ee3b6468f80d71daa3b6c1af80e681af12fc43740ad81ee3b640568441087a3b8476a838d097e3b7c06b815590de347a06bc0f701ae3b62056cedb015a02e40aa8d1f10de05141658a351bed055605c86090c2a0314028815509920d1c348901a82ab02e430486150596043425f81a8815b032c0628ed101d236d407785811a3e3b0c1398edb015a063c7388105828a44ac6fb40ad9a3e00ec761808501ca036405690b6817302e4073c0e91b6902e60778d1f1db6039c07b8ed9020a3b4c437835f0171041608280c50196039c2c080ef1a3e3b6c07b8ed9186221bc0a28df70206130425f84b90e7a0cac01e8ed4820b101c08280e6807b3b0c744803d227a1a92082c0f71db2102c76b840f1d923b4a073c0f71db23b7407385111db503c62f18ede81cf3b740748db501de03d407380f11dad039e0778d1f007603d476180f71db210fc07280d9020a11bc0738745102642cc382823d048202ba082c0f71db2032c203840f02090536203840f0c4a0d24769403d9a3e204c01e8e88820b1f4476940f19a3e00ec76180f71db210fc072840b07ae039c11e8241015e204a072c0f71db23b6c1df83b3074e0ef468f8ed31daa3b7c078838d1d86177c77040d781e2178c76140b9897e3b52057c2351d7902b6441853f102502ae274905f0b3a37ca054c0ab04d9010e3d1891902322912006c8d702322562004c69105b5000e30580390b82000c2f88ec70a860dcc004825b0852012c2ab85a30bc60d12004c6570012215c82b40098c16180c1a2871507d23f6420d90910bb6168c22d83a90af231442eb40038012000c0f5823a8007002489f80390346160c32b860f0c16180c30684070b8208f43de837306da1e4420084e309fe0194006826d080a0534021841b23b2000c2d185d7032209fa006d13f09fe01940488407001a02a42148253002216842d185570876039413885df0bae30f416f855b0b92))))) (q (q (q (ReplayFast.packedGroup 6 0x173478440158c62074c4e481d480130094034800b056a01841ce8d53001200546e6807d1e0d0096030807300d2001c036831d0c6201543af88f7202607bc34881d505b212ec1f2873f07c5005600480611aa601a410e800700da002c15a839d03a245142a38dcd1e6600ec411825121ca1a0c3428f1b1e7e417434c827103f607dc00a8361080e0ff438c8024801301e40348061110201b40398631000e023400f803520be075400490df09761ea407c83e4811b01b4034831d043a001c04681ed0ae623da046c069043a01b42a38f3300c2220400381ef21be01642e98b791c363d24500849b1e8901e60348061110201b418e908d05a623dc3d7406d80d2002c15a8061011e0244041808d0126008c6e68d531e0e3cfc73f80db04ee01b403c8e5b1e92063408081da80fb1d6c411406d80c201a410e806d001602440118f0704ee354c0468dcd01b6023c73f80931e7e01940028079004a18bc25f8f451e8e137c0884079819e01a410e85d280db024c01180cf012222f42e98c5680d3001c030839d039e01a42a683950fda0ad4356806d011e02440468093004637346a98f071e7e3ce473f80db219e110c39390951f861b7c72d82cf1e56063c66c406d80d214ac00381cf0fda01840399003072a0fbc0a383e080d32f0c00340678d822e22003c44d00ae001400380690a96197c0f989a30c3626f41238b750b8e14a4033894f1cb222fc4c04069800a113402b8007048e2dd4033899706b626f4294894f00da254c46f87b30ef61de436e86c30df226d40da8c47130d001e123844d00ae001405d8061000e17340344007889a015c0028067000e01848d290df0ba6461418c406980d201e46bb82151d7101e610d82171a3101a67928d4504323aba033c005089a015c030905f10163b1c1ad83750a4e14ac5ba820300d20254033806d9cb226f44cb89530b8e105c2d440698b82417c0708ec70a56080c02b85271cb209ac11180671346186c4de85cb16e9019e05d89ac800f024404680070b82201a003c023011a02445e78007103d018603083791f550186897854b0cbe07cc226880b000a015c2f58e590bfa02ec1ea405181c2241a024c02b006215fa01ec00b004b1a7c4314005800a3ee47db8659004a00f460b87030ac2150a01ecfb91f6e009433490ca804b00147db86691f720f8c1f283731edd001601e8fb70cba196431486691fa200141818025098e284c7d884950a8a150c033837905c243b416e402580c212ec7db865d0ca2196433486291fa20b1c09c82c10c2e14bc01280910036031448b8fa9052207bc55a40258a5e3f447db803d1f72197432d866907de18f403681ba800b3edc33480511f6e19647ec803d0cba196c32886290ea619a401280050626072c03684a5083e400c034806712f90016012803d1f6e197432d86510cb219a43148fb900c2397c03c806d0a86400c002804880db18447d8852f0896409c1fb40619f6e19a41708fd080930094030803d1f6e197432c86690c520f3429c80490422131c149849500cd018601e8fb70cba196c32c86691fa23ee4027802500da150c3088fb10a5e409c1fb806080db00940f186290ea62b647db8669151e196401e865d0cb60d6c1b985390092131c244849500ce2a244a181150ce63fac3a682b309462982033c92911ed01261c78fb70cba194432c86690c523f4425d8048804b00f47db86590cd23f447dc854b004a28141bc861100c30b8472f844a80a33ee40dd404f9f723edc33481ba809b045c47781fd121100f601e84b7071e18a47e88fb70cba194432c866900920134027863907cd01367e886291f6e19a432c86510cba0e3c25b803d00920e4432d8fb900a2013402080391fa61ce433d404d9f6e19a47e8803d0cb218a4328865d071e12dc02485430db612fc7dc804d1f0901467db8651007a1b6c0f7404d819a0694089803680930de429c86171ef60b84023c9290d2100f67db86590cd23ee42a581bb07963edc32886590cd23f4425e84b7097e0f241e68e9908ba00f41ba8047140a0b843098c5900d9011e29c841e807b0f2c7db86690cba196c25e84b7097e407c0d28f84804b14bc502401388a2446a005c0a100163b6401e8d1f1db621bc0a2819b1bee28d43188025002606fc7fb8b71091a09e464b40139862002c76c803d1a3e21bc76d81451bee28d431880250336040c17281811f36011c0b588cb0a3a3b742918e71002636d401d80db106e3fe4769809f1dae107421140478a42148c28e8c33091a109c13c82a0804b00f468f886f1db605146fb81030336232c0128ec3007a347c437819b00163b6402384750142320475e826f0a3a3b742878edb028a37dc0098db501b6018473881111dae0fcc5504047807a347c76d81451bee0284437819b037205dc738818302d6040c0098db50076036c0058ed906b23b5c7c98edd017e027c7fc8ed2804b00f468f886f0336002c76c80a1004a11dc23a8c81208a002c76c851d1dba143c01e8d1f10de3b6c0a28df7146a004c6da80db00c23b4457c827d01ae0ff473881111dad009601e8d1f10de3b6c0a28df7146a18c4081819b002636d406d800b1db202840dc877102d605dc7688aef1ce209e464088a11d7a1e1c012827b1d1100f60058ed9007a147476e8edb20223b4c05e83db07a23b7c76a90af0e46) (ReplayFast.packedGroup 6 0x1e6c07fc32f0a3101be0ab81bf08420324037813d092a0192037c1bf000214fc03780f7041e33846718ce906be339a022c629004a3fdc02a80ff008901560ec8129073640a42468830808b00943148ff7008a12ec08780e100aa3fdc334863f021e108408d8031021a185c29b857482373fdc15d410f8842043c09e80d50cf20e6a087c03313c60e6c86f81be80ab3fdc02a824481bb3ff409e4065821a1daa02ac4210666066c15d80e9037e06e400e89e3046e02ca022c421004a043c5b180d900ca19a41228ff706360c9c199814f037e01bc139820f19d2334c15c8193008a015468081c5228a08f412f8b7b09e6073408d8479150629fc3558a80808b2e1c6728ce100020374022840d0256404c3f5836319ce0ecc53e412b884208f40b2818b0872339c07b838a821f19a4314863f048a1eac1a380cf08ba043c3bf805b07e90366314802501b241d427f812b068e061c0ed90d2830f091483a86690c52043c31f412b848a41d433486290c7e3fdc0ab810f866614fc0df40d98c5200947fb80d9021e055c66b8e010256050c6ea819b0f3603dc2fb4157836e04a2095c4ff0cd218a431f82451fee37e47008dff1bf60d7c0008333065e1e6c07481bf0a7a1462087c7f9009642e419f8d271bea00040fd82491bd9036606c80ff80fe3f1c06588f081b32e1c06c87eb073640a406a80ff02520c3c85d40ff9bf2335c7008dff1bfa380c0a185111baa10244bc84e51bcd036601981d919ae38040a182bb1ba9034e29a881681a341d485c84b4804b02ac01240b581a208aa012c0251eda3fdc18580d3016a06d423e80d9021e2d6408e80fe821f11b43df40ff89a606ac03a8b2881b32cfc06c847d16ae11a403a811d023606aa069c66905fa034c30682ee816b19a417e8ff701562e3c314863f0b0a292403a830b14b6135c0e882ef14a211a41ae83c70e5a1d2c3b78a62815719a478740259eda043c2a68ff70c520c2c01282090156034c05a88370c0e06b4814830f098d034e17e866903ee0bba05ac1b5048a3fdc2a68629041a42d419981ad036203fc069813d003a278c05a81bf045608e4051c1450145034e0d686291f0902ae0878f6d004a08247fb854d048a19a418582fd0c1a184424a82ef01560ccc82a80ff01a604ac1028c61003e37cc4e6412b850e01ba069c629083e04ac7c1801f01a502ae24a8ff7035a04f2012c02501530ccc12240258a9a00e47fb830b01560bf460380250b82124c24a8725015200da012c6690c5218fc106893d1fee0bf401284c7035a170409e810d0c2e14dc0c3826c804b0bf42a686690c5218fc10680390b8200940da847d1fee0c2c05582050422035422e84611f0a06a4303810d1fc6185c0ab8537150e314411581bf03ea05146974211833e1432106c60d03ed08264fb8ff70a9a0c2c50380750cd20bf426b811d03a20bbc0da847d0d0206aa0fdcdff000237ec3e78df883ef09147fb860306fa0c9c00841db8206111c7ee41d198161692087ca6f048a171c2a685cd03963fdc19981ad036206d40878ef91e4608241078eb7225e35d2087ca6909a6074415d810f061e1ad453041d194d2134c2a685cd03b6280451181f51c92288c0fa854d140217340a0814303a21ce470241db8c5212347c241d18a9a17345008a2303ea34ba0e5cff7040d07261dd886b07720ebc77241bd94aa2cec0e08aca827f443c56e406f80de219c6a0406f80de04fa068c1bf085e06f40a080d0837f173c3238215041e37b20dec42f10cd06de2468606832b065485c8b62835735bc85c8e2e834b047415741a38cea2b720bcccb1155505b60b681790fd106662a190030c6201741a5803680830dec24384ed00b201020cbc55700060a4a0c8c5f5031f0e4c31b4041808212d208dc4dd09ae2d5a006c00d02360474468418d80b6049429a8fdc825f199c278860d0c0604bc321872f200e004205cc62701710626571865b0ce1060e03b8e07026e0c2a0c0c4ed00ad05f624f88a682db066418b4049803a01220b5c3750af9059e0ce831082c714ac613415989ba40720aac5330af5053629586fa828f18b4266413786ea0e5a08bc0f707d5044e61981aa822310440b1410b8b762ada084c7b116e1041609b85ea8203165c74240ff836201fa07dcae30cb63eda079c5b501e318643a0406b8a5201aa077c5b3109503961b483f081bf012c03f907501e5036e14381e50ac6388206cc0051641035e2c58f1a817f0bac3cf40bd95be015a05cc5970eaa14ac31f8fe70ca219a41bf836f0f160b82002c59d000902be0fa85e506761e0c2f68506815b047c15740a780b21e92050c0a120261faa050c7eb1f2a0d4c2a4409f8a5a152204ac0cf0ba9024e2de86728123244c1bd822f03ad023e49689a8811b046c08c8a2280fb427428a407988f6029a036c1f5001501a62798ca0807735541078f1c806b42246aa4025867e090a00ac5b30b762842004c069043a001c0308005063a01cc005806d004a00241c9888f16ea154c03c803b12be00d46e38015006e01645bc8001023a268a01dc00900d2002c002821d07262dd42a9855100c2084c01d407980d20c74003806d0012223c3928234806b01a4030821d00120e4c002800b16ea154c2a880350077352c6aa83910ba500d600480690016001410e839316ea154415a839d00fa)) (q (ReplayFast.packedGroup 6 0x17e04a80c50aa901365b180991c0e19bc0f1811500121234619900f0f0e01ec49380b7004a0a3c17380b10b0a14dc30b81d90c3e2a3c1ef8fcd177e1f4c02681bd0c3218dc3c986eb018a03c402f40c5856627e205bce07016730cc0dd40999c0e30cc0dd80991c0e1e1c1c240b186ae0f8a04cc0e10f62197c3c38b63071209b204ac92514aa2b04549406d932e01b4549403da25e01ca017c33f06890026064803d001217040708871005e04e42538094805f00bc06487c7007a1bda04ac0b7194d002601780c90f8e14e4619853703da00f4004852d0a5e123465785c1016e038419f80b1012a2dfc06987251f7e1e5c0628023044e0b3423f809905062f8c0598c510f09034e318811108b102c629c85c109f2075c0af82cc812b00f401780c90f8e1cc437b403d805e03243e3848d195e18c45bc83751c0e00f4398811305ad00f61ba8e0716f21e1c01780c90f8e14bc2e080e103d1002601780c90f8e14bc2e080e1007a1e1c5bc83751c0e02c4004403d8c6200bc24680c9195e177409c87c70a5e14b405b859f0a2e069c0b187971186025401e40c98caa07cc3058c71000600bc246885f095a373c0648af503be0e2482c40c99f8e01ca05fc0110c16032205bc02f091a02dc1bd836f06ea02fc328860b0ce23c3c6e7801101932bd41628716817f170405b802f01c212343e38caf0a7221c409b40b9803a049205bc02f0c62038424687b11c0e3ffc5b1865f0cb6195431f87c70efe02c629b81e8808f381c092402f805e184c638402f854e183c023802f094e30ca017c5c10162183c017889b037502c630985c1008e0a9c30784a70a92038401785c30fbe071482b80f50a3202dc5094047805e183c07080cd008e17043ef90610599011e30780e1005e13c45c2402f81c2123432c802f186619ac28f87bb068e011a017c65901c200bc34882cd0672397a017c65b0cb2183c070802f100602c418488cf095d02c632d8e9d0cb61964307802f100618c4070848d02fe420c134402f854a00bc05f8659054e184c30780e10376032405c817f016204ec0cf819d05a6051c5e140b98cb606ec05f865901c2123424783510172059c3b680b18d1202c2064c65b054a06ec32c860f0c62038424680c8817f0a9c15283371cbe02fc01b40c9a0f202741c4816d06a202e205fc02f054e183c253865b0f6102e680f8ff31c9d02de09d82cb05820c9205ace5f006d02ce58e8a4b1586070448e4043995e00ce09c82a7006218c405f401d803a0dd4094401d8086078431880330056007401883f502720bb422e80b5025202cc11d89e30a820dec2b640b5892a0a9c0199041195d02ce09c863105da07840948495016a012c059802b01720baa05ac04302520dec09c863105da078415383fd0ed20cfc38a40b3892a0a9c18e80730269010e00e8fc7027218c417686f7008502c6467826881572fdc00340a98c9e3954367829f056626040f289e681473a2c50140a1872a04142cc8c9f00920da41bc815500c23efc1f78e99018a120a046ce590072377a037c39105da0b2426440658c5a08a2022c4f310a616fc06f4025804a0114032806f011a2dfc4d286690c5218fc2ce898d0b2e01bc7fb808d16fe003447080a109e6135c051896b134e229c23686f10d961452051c17d12e902864c684d717b616fc7fb816101be33a40318a59076e0e9471780a11c4d0236612812880df01bc28786690c5218fc2ce898d08fa13742368cb50119015602a8156811b3fdc27389750ad22382037c6690c5218fc03789b7134a18a4619889f025e0632037c4970252047433486290c7e3fdc2ce898d09ae2f64037896709ce3c12037c4d7092e11a41ae8e2f1c4643347f1813d022d0196012806500d306d44db40658cd218a431f859d0cd218a431f80251fee01942cb830b1349019617e8025131a13740e880450cd20bbc0328ff712ce3dfc4c84065823a125c4c684dd0a1e19a4314863f0b0a3fdc203846706ba22a43a786b1078a0e0c53c806507020c52032c98d080e143c23e8fbc808b2584012c0ab0049010e3bf81251fba3f640ef899e804b3db401286691fee18a431f8045022a072c032833f0a7e2d8c2198043051a07d427f8767039211443f5901311e60e2c2e387db1df234bc1dc8eea80cb0454037806501d60f74571842b16c5019603781150cd218a431f8ff7015201945718b630856032409e810d01a5019605481cb00de0adc11580a31fee10cc021806509ae023447e4065856e3fdc0fa84ff01c203a415d8fad003a0194059825900d102a603782b7039602a2051c06f056e072c08a8ff7014602d4680801d0575028e7fb80eb016e02c4427801d0d8a469409e406f848a0ccc02881cb022a01bc05180b518d63f1a054c1150169028e0378ff721b20aea037c1cb0cd218a431f8ff700de02a415d81150c5200747e3822b01a6028c47140d3892a034c5b140a98c2a043488a80dd035101be08a862900de238c6d88141089101be2468b6309920bdc26340459fee081c0224065816202cc0708256808b19a4314863f004a3fdc06c804502ae302c210806f015214f407f81a900ca132207fc4951fee0aec7fb82450c52055c21084c501d203fa054cff70c52055c60580a9037d01be12283331fee18a40ab8c0b084219a431f81bf00de14f431482451fee) (ReplayFast.packedGroup 6 0x17e464a8b508157078c34689f90cea104a049c1a314d1021e2dc809a80f727e45f48ae480c3001c4f240499caa17fc2b3400389e6000c86d4001800e1e4c30c868d0c960002003c0070092002434a818103c601ec4fb8061149901ee1c984e10c7501860c785ef0c3202c434b4049800e00241c98049142a06042dd81e3013629a2024c3930c76136c02480070012063c2f78619184a06040508b1503c627dc0498a4c80930e4c31d86c9031d001e0c78621072618ec56783930c762b9c1ca806101c2001c2e0852b010e012407289290e4901861c98dd7031e188431d8061159e0e4c0c785ef0bea001c31d809b03c618643398feb00fa2e0c295808700f613541df8a0701b6269203dc9f71c422632030c3931bae079c00389d1188e2902003c00707260a6431d4007872618ec0c78621016a2b9c567839500f601842cc852b020a001c1bc80ab02aa0d142a0819880c31664030407b8726063c310863b159e2b9c0228395036a02cc55c815302520f7403d8de8816b0e4c31d80b30726063c310863b159e0bec33585f3036a2b9c022861909b22d6c49785b309d61ed427e8b371efa33ea049c0b1012502ce26c8ad4807b00f460f40b19fd61e540c882ac813b078c04dc0f10bde17ec85e408b969627fc1128aca80fb26244f6828b12a100fe5268029131a27dc0f285bb0ee9003e79987a71e71000601f8b6b001e2c7c0008f6d160500060008a65007e2dac315800f163e22bc2ce80770dc62d4c5b0811d09a60254353870d0ec60524190831f00fa1454289819304e610fc1864045807e2dac0078005163d00fe53280451262003c58f803f038e022c5a98941007e071c8128aa3001e2c7c15986cf0f3a18dc310887901422d92022c03f038e011201fc03f1e4e283a022c03f141e011443c86370f261bac3ca85bb0c320ab42fd8672808b00fc50785bb001e2c7c5b0804505622d4a022c4d1070d00fe01f8591135d00fe01f8b53008a00e4498809989b20f02045c11f19d60acc1188bc8808b015c0f18b3d151e03cc5b4403f801e009c58f400f935e01145b58595011618ec3c986eb001e00fc0f18cf514c900fe00789af008a2dac2ca808b0c761e4c375805714ca37c45078039158224c2007c9af008a2dac2ca808b15460264532809b00ae16fc04e893107822d4c05e800f06f613dc2968009007d02760228b6b0136015c04c8b65135e1654045863b0f3219fc01c8a0f21561d0a04dca65135e01145b58595011618ec3c986eb0135026653289af008a2dac2ca808b0c761e4c37580990137078c33a8ada813314ac4d7804516d61654045863b0f260e7402b80bd060a2d4c1ad811d09420b8c7344045808a165c7dc8099008a165c4d780750c4e022c1d186e3167a2d840ac87650d52052c08a80fa808b26bc5b2858d008a16fc2e08b3d16d2283c23485c7050e17a43c0877301822b6a022c02514ca2c0c4d7828b00ea2d942c6808b069a2d84333809b08ca11a459e804509e6065c3328d410526478c12e81f881372c0c4d7828b0c3a026c5478b82813716cc5b4409994ca2d4c0458b6108da109404ac11d18a5022e4d7839d116a3eec27084dd16a62dac5b080250cce13c42468c6d103630cc5818f0f184a0dbc5b2872f05162b6c15e8aa30d2202fc09b40898b8e26f2043c6e900ad021630d864e8107295447a809b139d01ee81380490889000641f887b010e02242d687010d8e29dc0f18001010e022c0c088b3145622aa000c07b110e000404a87fd012a020c0008087010a04640b786bf0e2622943eb4095810a0224144810b05e61c44190400180021f54043808b010a22cc41f8173091622ac004817510b5020e3ea8001919a0004041882110f6021c044883f1e3e1fda041c0391172228c464808b010a2afc39d86af218616e404380890b5e0be443d400180020bfc04c8583207e08ec2c19027011602245f28c4f0262142c62a4001810a02240008583220243f45d6400180f6093c00080951c76027423a8083035d02767ef88c109ea199c04380850112149435e81b302a205ec6d185c50bc208cc6d58da10aba0ff46d34001849e20fc333809509ea02147ef815106020dc4000811d1155025641f8099013a047404a885d09ae2b34434409d810a0224058887f101e027443240b189ea0c04571409d8b5a1bfc179810a8133093c7ef40958dfa16b203dc0251199006e00d8170806f187407e4013827e29a2008c48d0d6a009c85c807b0012004417480c706262ac451a89ea802312343ae836f0012026404a84f903622a3c2468011024201ec0708307004e00dc05886070656077404e85c120be436c02b885504ca004c046898505ce0a0c63d8b82816318b424680e1012a0c1c0908009013200dc013807b0e65026624680cd036a2f4c0b4862d1f090046004848d0c060df40088267062642fc26381b518b101ee27c8009091a18a457180250c0e01ec1898c3680f7381c27c8ae3001212343148607068e0484012807b0cce397c195814d030502560bb8c2c80f703845c2406d9cae353c02fc1431e8101361738f42804f0dd4013402b805a00ac05a40279c0e02cc012804d1c0e2d8c04c866f03c604543d8800904021234807878703b20b9c103912f0e12009c1ef80f707ce1f4c2c285370c2e187c547805f0d9e1e7431b806d16e9))) (q (q (ReplayFast.packedGroup 6 0x227c28e852309de1e3c1fa414d829a40446a98f45028a14742918e1b09de3d1c02d8f8d02ee3cfc02284e51cfd05367a190751aa604bc7a24029874e00a20a5c3af005105261d88028828f0ee4014413f877a00a209ec3ad005101d603a802882771634014413589ae00a2099c46d005104c61d08028825f0efc014412b878600a208dc4cf005102e62c9802880b7016c05c41198c5a0b0a075c46b01dd020e30e80831771005e00b800a81d30754154408781ca03a404382f501d502761c884628003000404e40978002025a045c0010115020e00080828113000404440a9800202a2047c001011d045e0008b748227000431a411180022612087c00113810436000892c8177000405d410b80022ac2082c00116cd03fe0008dde81fb000450c40f7800220ea07ac001157503ce0008b3481e300044ff40ef80022952075c001147d03a60008a3681cb000451640e380021fca063c001103d03060008b0c817f00045a740b180022d72055c0011595028e00089e681370004569409980022772049c001121902360008996810f00044e740718002257a031c00112e5018600180011cb1015e0008b76802b00040464013800229c2006c5bf06da027a003c28b14f500060008007151e002404c40078002005401380071cce000400a878700ae078c4fe8012800f000400a878700c2015a000c001000e003403880870c92071c03189f914d20b4460a4063800e003403880870b82018c0f181c70b66026a043c5c100c6078c0e38dbb14de18dc3c986eb013640941598a9b0266047c01c890480c70a8c07440618fda073c10e400d838e01843c9800d0c32242c7458a6e8027071c2aa809b181900360e3861900c21e4c0068b5101e500360e3800100c21e6433f86b716ae001c0068a01153a004c01c87351662038c59940138b9a2804003863302520b9c1ee8e1c800f021c00080070f261bac0e380630156028c27084d10052024c56e801301420aac83f849912661e3449a40ab800e1e4c04380630dd618644858ad111e6443a051c0070f26021c03181c70c320f045478a0b0d19021e05580b10156021c05140ab80020a6204cc0070f2618646eb868c810f2a3c00387930dd6186401c80ab00ad018e4fc80c080030004612806300e3375c000800d0c3201c43c986eb0d1a17ec3248a1b1c423032038c1c7000e018431b863b193e17bc07540638002000c06380070f26018c01c81c7017e000400180c7000e1e4c0318039038e186450589f9013201a64858b5a8003015c0f1800d151e000403885b900d2212c51740698b7201a2038ca9501de2d32034c1c701e1000600387930c3200044858b4c800316e400040638f0e018a006c00d038e186447389bf12a216dc37a85550f26188c0038974801b00340138062801b00344d288e7137e13442d9807080c7002400a400d801a018c0048c2512860002031c063001a001c3c9861912162682031ce8b11ce0034003879313f221f2006c0c700d2258403180e5010e1e1c0064087810e015a072c02901d2163c072400d993e399c0e3800d0a35021e0f18087133103960f1902512e903761fe8b7c81831864606868c817f1864105868c8167048c877409d94322d9c4e78a6d11ea29547678a3c812f2b4c5ea8a5e80f7192406040418c6240ac30b400f8052150c1da800f0a5a14ac3f5401581d20cfc00a80e9012e278c0208c3306fe2c62020c097008227f431982e7038e186423e80dd00f618ec63e8bc0812f18cc1738073018e010400a80e9005202fc23e80970a7e167c1cf809d0ed21854258409d83d6006c33782850ad5025e23e81c70052354c7a183bf00f5010600a84f7008101ee07481e30166071c31d87930dd62fa40728a5d0266155203ccbf703de167c0e98530802b004400a802900f213844e88a570f6e258203cc01513fa03a40e3809c802b0dec2df80e903c618cc01480c7002a243c03c80970831005601c8815002a29a48128aa8802b00545478262802b01ec26d801481e7280c34640eb8052135450189de81d3015c07487290f9219da074c0570b7e071c3198029194e0d6c07480eb0c92135431d823f0f2503ae54e8029038e18cc02b85bf194e0d6c33e80e994de2d6c0e38dbb0c6e1e4c3a582d481cb17d431182ad145d03762708028817b02f401440db8c56190206cc36f06fe1a42069c5890051032626e8028818b11a40144087838e021a060c5b3009102fe2e087c5106605ac51940bd8b12163c5ba403f876600a601f80250052030401f80bf2192078c5598a3b03fa16cc5764029949a00a42d98b2a80531874014868d0e1a02f2060cb29149a2cac2d980c1150e00a456b86b70abe2632060cb2b0a9a00fc526861d131a31442c585b312161e042f3828b1fee2bc205fc65f0cc2194c32c8b85131a2cac5268ac5049a27da059ce6514d100fe59686190052071c05f803f0d1a15943c98007155d00fe59680b3007e02fc3d08003018e001c3ce86dd15da02f6452898c81672cb401f8b2d0c3200a405f8b2301822a1400387930d1a1e8401c891b016602f2060ca6f038e00a42b29025066a1e840f181150072308448d80b3162d02fe0e38619005216cc48585550f26188c0038a86817b002458b40b5904e2ca2059c1c709a233ac37940b1838e1bca051c0070f261d2c1c980a3182a) (ReplayFast.packedGroup 6 0x8603a8c1d1149007603a8ce8801b006c00189a5000a2bfc14580b9003e00846368023018a229438787110daa19fc00e8075043e08840f881e3166e006c00184650cce165c2df84f3001a3e7c13091191a8200a404040238006006c0028aff051602e400f8597114a1c4433f8a010bd1008600d8aff05162d5c09980c90185007e0278002803b006c001800501722bfc145812920ea01fc02587f9067e04048748051140238443a188e280370094001401998da000a009c0d301722572008ce4d08f9003e08e809501cd002669c81471e21000e0008013003600640338011001e007400180ed003600640048093013602b4082835b0dce078c0d0401d820a003c076861d001202a200dc019001204345ea4019803204740584019801e06d4008c00917aa2b7404b810509a60122007c0090162043c0608105010a1b7419040098b66015a000c00900020b9c0048019001e227c5bf811108fa385c0088d4f002b05147a040118032302a007cc250012005400d801900220484010800f0046225c1968653003a02f2007c00900320084619811108fa12340088121001e005402c801f1e8631fc03c40218022002400a8019000214fc2a08021004e053c052813d08a600bc0a84027809a42e41738d4f02563d02010c0090032000408881b505d20c4c085814d027e3ca2008c015014e003e00480150032000424685c1002219bc01090b905ce01cc65781170b3e034c007814d0055005600c800906ce006400a801b00120004246802d1866206c09280d105ce041c0398caf022e167c013402d80120064010801f005711f40888030802b204400480190022000402b8015005600b4174847d1022044408a8c7b0c920234043402d8012006401580110002049c416811108fa008400d802c8063395c7a081432172353a016c0d105ce01b2015c1b500120064010800106260ba408590b913d5009e069814c8043000451a401f80020024173401b8032000424684f90956006c4ca86050a56015200dc01b00b2040c2558046803b0004246862d0ed23f74074401b8012006437b84ab0cbe150c2a484f10caa12342cf862d0da204642638fdd06560e64066850c80331a545bc8001091a1b84004811716f2045401387870002011400d861d00320acc453809903ca018a00dc0fd00c201c4072858b111202ba00cc64b0012009c3c380fd0dd9002600480770c520004246801900aa06dc3ae875906de0354187906c8033009400082e103110026314802500023c3c2cb852b00ca1964328866701f61f342a1854500560062000c001004a02dc000801b00ee06542cb81e1001200941498c250c6212341bf836f0a6a14fc81d8c290db200b43ff804107fe00aa00dc001004a18c4004848d1f7218fc32c86510cb620e483387b11de600ac67e813680030024246800100360dd483a801f0036007444f81b500b5007e1bd80fd06de0dd40a781110b46007c295878f206e20340f780f7018e044c07181e51d35007e08880570c92045c2cf80d31ae232e403a808917e5006e7038c33000218c4004848d004200c400d865f0b7e07cc08484b3024a434409c852b011e08e400f80448037123400486310002381c0108549013e14bc2958b631c0e30cc0008631024a006c09c81e107ea01bc10840318ca608b2010c9e303de04940ea865509650006246837f0166206c010800900021e1c0f980a10cb619543318045022e04142d8840300ae02ec2e6803100d60fb40bc400186fe00cc02c83051036002407f811500a6015c324847d0222020c0548000803f015c32480ff0b3e00dc00f401d803a206c01e8123037500f600e803386fe2d8a00ec48d0116007444f8b7f006643bc72f847d022203647e385a30086129a019c01d113e06ea00ec6310012123401e8121020e0074019852b13c61ef2019c0330079023e246815d01b900f60458009091a0494047822f105a02440f182eb007a01e2047c11500ae192400480fd0026023630e8bd50c9e028c07a86dd188d022e246841501422de41ba80331001019e049811f013501860758a68806303c404680ef049a02aa00fc057022211f47868f6507da022a001c5c1011e052417d809d10e205ac01882650446011400181b501da018408b80570a52192c2e085cd0176007c2d5806701e500c60a485c105f60274438816b008a023c0da8003022e03b414180610ba6007c05d808d01e602ac2c585e70c360f6200fc2fb00ae2ed405d83ed1c5a07a400f803102590276076801303c60acc00180450176015c08b86ef0d8201ac05f408f81da142404e80cb029211d43a880cf02d606d409480450006330c0478bc300ae10e411e850f017617347188e0519da054c712853f06d203e420182131c5a0fb40464153881e22c489a871e813b052423a80030b9a054c29684030139054e23a85c10a9228141b4840308c5052608b859f01a603e62e081b501da02ec2e68cc50f8a04a471c40ed830a06d4012810c806f034c05c89b112ba04cc01b40a58b0a052405286270dc6053a052c375202202940a7858505ce04f2052c37b06ea05242c28455090203e407688430149054684782e8829f0dd44b4414986ea034c05c89ba827b4044039814d004604f46a88149029e3cda09ed01100e60534011812b027a352c0a7c451068e1d647e4848d1036)) (q (ReplayFast.packedGroup 5 0xcc001804f00b2015c03086510cb2002c00882bf03fe15c402e4011809e016402b805b001600442e8804f0a02180403382dc8023000c02780590ca20b0425d8cae8017000c027805900ae016c04282c7108d002615b912100dd001e000804c8007018c0018019004a01b4041400380e2001400380410006018c1458f1900163c4c5c38009009611c401b8363016a0052005c0290262052c00a8f11202234e2003c007010e081c02a806b008e173403b8f1d1e3200f4012800102362802003c005001607d4008804700aa001c06b4011802200f4002804b005a0a6c2c2800100320144011808900ee04cc28285bb18b62e0a016c5d9002a006403c4011800a220481e8011130600b400a803d00fd0046002903d1102002c0fa803b006a004401e800981020024228875880230014003805500d6011432c865b0bbe00541e78f95002100d6005803b006a1574404408982b601dc62e4087978e081c5e1805506ee0112008c451170e0042042c2110989020e0998014810300540978d3880ff04bc0148d4a80fb0f7467440798266009200dc075002e35ba003c01b000d01de00d807c80e7006c85340039fa2000a038c755000501be00d869a80db006c3d6406b87fe000a033c01b20c5019642c800280c71ae400140618036397a02fc01b2009016e00d87dc80b318fc00140578cce000a02ac62b0005014e3148002809f189c001404d80362bfa024c01b1481011e3228002808b190c001404380362c2a020c01b161100fe00d8b06807b16740014037800624ac06585970f5500ce00d82e080633bd43c0402f9f72000a016c45f0ba5009e2cb8002802b000c00a800118da3d0400bc13501922d5a00ac01b0006009c6a78015056a31f4016819b000231b47e881390fba429c7a0859b062e3c5c0a28dcb1c2e3d5c13d8203002e3ac2016c06d004f31fc01380190036000c6059121056e06ec86090cb0d36067406d859b0645009e89081c31c2e395c0a08f40802b017c72b8a35002a385a002c027000a26dc4738961137e16cc26540058006001401380030cce3c3c4dd802d133216e401788e7171100be06980c50cfe21b44df402d8006006c3338f0f137600ac2df84f301be17342b785d7194200044d280e1026a01f41498f2280570014001402780022692012c0010047000c0118a6916ae00941ad8b27007216fc50a86a316da034c5af801b160e187454c85c716dd0096011802516ae069453440258b7616e450a80391689008e53489370002003408f8023055e009c1ad81e30049009e5af86ba804b000c30e810116de2db432485c70b6601ec06982af007e2fca011c5b316dd) (q (ReplayFast.packedGroup 4 0x2c08e800f000a302c2d2801d00ca0002007c0250006009c00480410016001414580110192003a008c133019200140ad8f211a4e0042000c001025100360008b588013000400a800d0056153409a8017181600240328a010aed00260158135001100560008005001a00ac03a801518161694032812900f90056002800b001a003e000802b00ea00940078009026600e4605847d0035003600080050016056c03b800d140e00ac08e813500270064706400d8016001403b81e50b76003400586ef055a17ec56b400d8056000c2c286d700ea0882005c0050016000c0138a6a80172224024828b0a9a002c77e8001111201242c5828b002629a42a6800b02b6017c65f8cc100ca003453785b30062179a009c889005604ec0058049051604cc3c4851480170004001803d026a2982004c0010019000e000800300160474026861d134a0a2c19080690e19000e01580010012256400f802f002e01d400140098c3601240028a39051619344fc8de4800700240018012801700ac005400980a601640048d728017002c02480530042001403980148043000400b805700b100561458015003342e40084015851602e400e87f91c1d004603a8d408017002c01780050056000400b802080170004017804d007e134c000804d00f6010a001c0270006) (ReplayFast.packedGroup 1 0x158003004e002400280070002285c0054005800a0a2c0058003004e0024006400b8016001408e81350002056c0094001826a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31717 : (runProg 6 (evenMask 217) (s31717,get4 s31717 0) p31717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h93 h107 h108 h109 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s31717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4196,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5270,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6252,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2948 57),(R Z7103 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4452,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5446 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R Z6560 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3337,(R Z7366 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),Z4959,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5630 u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6769 u28 28),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3595,(R Z7639 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5113 u84 84) u93 93),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨Z2664,Z6889,Z2664,Z2664⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4251 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z996 u28 28),(R Z5316 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1954,Z6368,Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z7147,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4546,Z270,Z270⟩,⟨(R u57 Z1245 57),(R (R Z5484 u109 109) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2160,Z6636,Z2160,Z2160⟩,⟨Z3425,(R Z7512 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z473,Z5007,Z473,Z473⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5688,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2495 80),Z6809,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3642,(R Z7723 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5153 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6028,Z1820,Z1820⟩,⟨Z2723,Z6919,Z2723,Z2723⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6448,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u122 122),Z7204,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4707 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,(R Z5527 u93 93),Z1370,Z1370⟩,⟨(R u107 Z2234 107),(R Z6700 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3488,Z7577,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z550 12),(R Z5061 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1666 1),(R Z5734 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2605 114),(R Z6835 u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3677,(R (R Z7759 u28 28) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6988 u108 108),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6500,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),(R Z7274 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),Z6740,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z625,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z625,Z625⟩,⟨(R Z1735 u50 50),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2640,Z6858,Z2640,Z2640⟩,⟨Z3757,(R Z7827 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z859,(R Z5224 u93 93),Z859,Z859⟩,⟨Z1867,Z6180,Z1867,Z1867⟩,⟨(R u56 Z2891 56),Z7047,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4208,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z971,(R Z5285 u109 109),Z971,Z971⟩,⟨Z1925,Z6264,Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R Z7114 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4468 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1197 56),Z5454,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R Z4968 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1574,(R (R Z5646 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u107 Z2432 107),Z6793,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,(R Z7651 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z703,(R (R (R Z5126 u63 63) u84 84) u127 127),Z703,Z703⟩,⟨(R Z1789 u43 43),Z5980,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2672 56),Z6893,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4270 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,(R Z5322 u90 90),Z1041,Z1041⟩,⟨Z1963,Z6392,Z1963,Z1963⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7158,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z289,(R Z4576 u117 117),Z289,Z289⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5493 u63 63) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2171,Z6656,Z2171,Z2171⟩,⟨Z3434,Z7517,Z3434,Z3434⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5016,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u80 Z1640 80),(R (R Z5701 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),Z6813,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R (R Z7737 u28 28) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5167 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z6048,Z1824,Z1824⟩,⟨Z2740,Z6926,Z2740,Z2740⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5358 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6460,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7226,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5538 u93 93) u117 117),Z1376,Z1376⟩,⟨(R (R u107 Z2239 107) u108 108),Z6717,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3500,Z7582,Z3500,Z3500⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5066 u84 84),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6840 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3696,(R Z7768 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),(R Z5198 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z6124,Z1845,Z1845⟩,⟨(R u56 Z2828 56),(R Z6995 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4391 u93 93) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z6515,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3303 126),(R Z7287 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4927,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5590 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2316 u46 46),(R Z6744 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3563,(R Z7608 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5092 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u114 Z1741 114),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2646,(R Z6865 u108 108),Z2646,Z2646⟩,⟨Z3763,(R Z7844 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z887 u50 50),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1871,(R Z6195 u28 28),Z1871,Z1871⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7058 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4216,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R Z5294 u117 117),Z977,Z977⟩,⟨Z1940,(R Z6280 u108 108),Z1940,Z1940⟩,⟨(R u121 Z2961 121),Z7127,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4498 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5460 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z6592,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R Z7497 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),Z4979,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5659 u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2459,Z6797,Z2459,Z2459⟩,⟨Z3617,(R Z7689 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5140 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),Z5996,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2684 56),(R Z6897 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4284 u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R (R Z5329 u90 90) u93 93),Z1049,Z1049⟩,⟨Z1973,(R Z6412 u28 28),Z1973,Z1973⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7166,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z294,(R (R (R Z4646 u63 63) u109 109) u127 127),Z294,Z294⟩,⟨(R Z1312 u28 28),(R (R Z5508 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6669,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z493,(R (R (R Z5035 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R u80 Z1646 80),Z5712,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),Z6818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u80 Z798 80),(R Z5173 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1828,(R Z6064 u28 28),Z1828,Z1828⟩,⟨Z2772,(R Z6955 u108 108),Z2772,Z2772⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4344,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5368 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6476,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3195 126),(R Z7244 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4905 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,(R (R Z5547 u93 93) u117 117),Z1387,Z1387⟩,⟨Z2254,(R Z6727 u108 108),Z2254,Z2254⟩,⟨Z3506,(R Z7588 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z606,(R (R (R Z5072 u63 63) u84 84) u127 127),Z606,Z606⟩,⟨(R u65 Z1700 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R (R Z6844 u28 28) u108 108),Z2620,Z2620⟩,⟨Z3713,Z7801,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z6136,Z1851,Z1851⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7037,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u93 93) u117 117),Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,Z6528,Z2057,Z2057⟩,⟨Z3318,(R Z7322 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R Z4947 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R Z5597 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6751,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R Z7614 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5098 u84 84) u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1749,(R (R Z5852 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2655,Z6876,Z2655,Z2655⟩,Z3801⟩,⟨⟨Z917,Z5248,Z917,Z917⟩,⟨Z1888,Z6212,Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z7086,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4238 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5308 u117 117),Z986,Z986⟩,⟨(R Z1950 u46 46),Z6356,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z265,Z4516,Z265,Z265⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5466,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2140,(R Z6616 u108 108),Z2140,Z2140⟩,⟨Z3385,Z7503,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z452 12),Z4992,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5671 u63 63) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u80 Z2484 80),Z6805,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3632,(R (R Z7693 u28 28) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 Z1808 107),Z6012,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u114 Z2695 114),Z6903,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3862⟩⟩,⟨⟨⟨Z35,(R Z4306 u90 90),Z35,Z35⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,Z6432,Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),Z7172,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4671 u63 63) u127 127),Z298,Z298⟩,⟨Z1358,(R (R Z5517 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2228 107),Z6681,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3451,Z7566,Z3451,Z3451⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5050 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u80 Z1652 80),(R (R Z5728 u109 109) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u114 Z2596 114),(R Z6829 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3670,(R Z7752 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5183 u84 84) u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1833,Z6081,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6972 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4366 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R Z5375 u90 90),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z334,(R Z4914 u84 84),Z334,Z334⟩,⟨Z1391,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1391,Z1391⟩,⟨(R u12 Z2258 12),Z6736,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3517,(R Z7592 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z618,(R (R Z5078 u84 84) u90 90),Z618,Z618⟩,⟨Z1706,(R (R Z5782 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2630,Z6850,Z2630,Z2630⟩,⟨Z3739,Z7822,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z851 65),Z5215,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,(R Z6155 u108 108),Z1860,Z1860⟩,⟨(R u56 Z2882 56),Z7042,(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R Z6548 u28 28),Z2069,Z2069⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),Z4954,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1472 u30 30),Z5610,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2393 126),Z6755,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,(R Z7629 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u114 Z1754 114),Z5918,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2660,Z6884,Z2660,Z2660⟩,Z3808⟩,⟨⟨Z940,(R Z5260 u109 109),Z940,Z940⟩,⟨Z1897,Z6240,Z1897,Z1897⟩,⟨(R u57 Z2943 57),Z7099,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4197 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5273 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6255 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z7104,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z194,Z4464,Z194,Z194⟩,⟨Z1182,Z5447,Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R Z6564 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3351,(R Z7388 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),Z4961,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1553,Z1553⟩,⟨(R Z2425 u63 63),Z6770,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3596,Z7641,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1765,Z5964,Z1765,Z1765⟩,⟨Z2665,Z6890,Z2665,Z2665⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4256 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5317 u90 90),Z1023,Z1023⟩,⟨Z1957,Z6376,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z7148 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z271,(R (R Z4551 u63 63) u127 127),Z271,Z271⟩,⟨(R u57 Z1248 57),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),(R Z6640 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3427,Z7513,Z3427,Z3427⟩⟩,⟨⟨Z484,(R Z5008 u117 117),Z484,Z484⟩,⟨Z1634,(R Z5689 u117 117),Z1634,Z1634⟩,⟨(R u80 Z2500 80),Z6810,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3644,(R Z7729 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R Z5155 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,Z6032,Z1821,Z1821⟩,⟨Z2731,Z6920,Z2731,Z2731⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4313 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5352 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6452,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7216,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4708 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5530 u93 93),Z1372,Z1372⟩,⟨(R (R u107 Z2236 107) u108 108),Z6708,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z555 12),(R Z5062 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6837,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3689,(R Z7761 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z811,(R Z5193 u90 90),Z811,Z811⟩,⟨Z1838,Z6108,Z1838,Z1838⟩,⟨(R u126 Z2818 126),Z6990,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4382 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R (R Z5392 u90 90) u109 109),Z1123,Z1123⟩,⟨Z2024,Z6504,Z2024,Z2024⟩,⟨(R u126 Z3209 126),Z7275,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4921 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2308,Z6741,Z2308,Z2308⟩,⟨Z3531,Z7603,Z3531,Z3531⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5088 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1736 u50 50),(R (R Z5828 u109 109) u117 117),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2642,(R Z6859 u108 108),Z2642,Z2642⟩,⟨Z3759,(R Z7828 u108 108),Z3759,Z3759⟩⟩,⟨⟨Z864,(R (R Z5227 u93 93) u109 109),Z864,Z864⟩,⟨(R Z1868 u108 108),Z6184,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2897 56),(R Z7049 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4212,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,(R Z5287 u109 109),Z973,Z973⟩,⟨Z1928,Z6268,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z7118 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5456 u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2089 57),Z6580,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z7492,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R Z4969 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1577 u63 63),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u107 Z2434 107),Z6794,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3614,Z7672,Z3614,Z3614⟩⟩,⟨⟨Z705,(R Z5127 u84 84),Z705,Z705⟩,⟨(R Z1790 u43 43),Z5984,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2673 56),Z6894,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4272 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5323 u90 90) u117 117),Z1044,Z1044⟩,⟨Z1968,Z6400,Z1968,Z1968⟩,⟨(R u121 Z3048 121),(R Z7159 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,(R (R Z4587 u63 63) u127 127),Z290,Z290⟩,⟨Z1296,(R Z5499 u117 117),Z1296,Z1296⟩,⟨Z2180,(R Z6660 u108 108),Z2180,Z2180⟩,⟨Z3437,(R Z7518 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5017 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1641,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1641,Z1641⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6814 u108 108),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3651,(R Z7739 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,Z6052,Z1825,Z1825⟩,⟨Z2741,Z6931,Z2741,Z2741⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4332,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5361 u90 90),Z1095,Z1095⟩,⟨(R u7 Z1996 7),Z6464,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7227,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z5540 u93 93),Z1379,Z1379⟩,⟨(R (R u107 Z2240 107) u108 108),Z6719,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3501,(R Z7584 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5068 u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u65 Z1694 65),(R Z5748 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6841 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3708,Z7798,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z827 1),(R Z5201 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1847,Z6128,Z1847,Z1847⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6996 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z6516,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3306 126),(R Z7289 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4937 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5591,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),Z6745,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3564,Z7611,Z3564,Z3564⟩⟩,⟨⟨Z652,(R (R Z5094 u84 84) u109 109),Z652,Z652⟩,⟨Z1743,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1743,Z1743⟩,⟨Z2647,Z6867,Z2647,Z2647⟩,Z3784⟩,⟨⟨(R u114 Z897 114),(R Z5243 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1876,(R Z6196 u28 28),Z1876,Z1876⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7064 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4224 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,Z5296,Z980,Z980⟩,⟨(R Z1945 u46 46),Z6284,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2962 121),(R Z7128 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4508,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5462,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6596,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩,⟨⟨Z436,Z4981,Z436,Z436⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5661,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6799,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3618,(R Z7690 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z722 7),(R Z5141 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z6000,Z1797,Z1797⟩,⟨(R u56 Z2685 56),Z6898,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4288 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5330 u90 90) u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1974,Z6416,Z1974,Z1974⟩,⟨Z3071,(R Z7167 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z295,(R (R (R Z4647 u63 63) u109 109) u127 127),Z295,Z295⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5509 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2187 u122 122),Z6672,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3446,(R (R Z7527 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z499 12),Z5037,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u80 Z1649 80),(R Z5713 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),Z6820,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7746 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5174 u84 84) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1829,Z6068,Z1829,Z1829⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6957,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5369 u90 90) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z6480 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),(R Z7248 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4906 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R Z5549 u93 93),Z1388,Z1388⟩,⟨(R u12 Z2255 12),Z6731,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3509,(R Z7589 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z609,(R (R Z5073 u84 84) u90 90),Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6846 u28 28),Z2623,Z2623⟩,⟨Z3715,(R Z7808 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z845 65),Z5210,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,Z6144,Z1854,Z1854⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7039,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4414 u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),(R Z5418 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6532,Z2058,Z2058⟩,⟨Z3319,Z7325,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4948 u90 90) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1464,Z5598,Z1464,Z1464⟩,⟨(R u126 Z2388 126),Z6752,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,Z7617,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5100 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u114 Z1750 114),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2656,(R Z6879 u108 108),Z2656,Z2656⟩,Z3803⟩,⟨⟨Z922,Z5251,Z922,Z922⟩,⟨Z1893,Z6216,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7090,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R (R (R Z5309 u63 63) u117 117) u127 127),Z989,Z989⟩,⟨Z1951,Z6359,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z267,(R Z4524 u109 109),Z267,Z267⟩,⟨Z1235,(R Z5469 u117 117),Z1235,Z1235⟩,⟨Z2151,Z6620,Z2151,Z2151⟩,⟨Z3386,Z7507,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z453 12),(R Z4998 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1606,(R (R Z5683 u109 109) u117 117),Z1606,Z1606⟩,⟨Z2488,Z6806,Z2488,Z2488⟩,⟨Z3633,(R Z7695 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5149 u84 84) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1814,(R Z6016 u108 108),Z1814,Z1814⟩,⟨Z2700,Z6905,Z2700,Z2700⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4308 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5340 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z6436 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7178 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4672 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,(R Z5519 u93 93),Z1359,Z1359⟩,⟨(R u107 Z2230 107),Z6688,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1654,(R Z5730 u109 109),Z1654,Z1654⟩,⟨(R u114 Z2598 114),Z6830,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3671,(R Z7753 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1834,Z6084,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6976,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4367 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5377 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z6493 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),(R Z7255 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4916 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1392,Z1392⟩,⟨Z2259,Z6737,Z2259,Z2259⟩,⟨Z3519,(R (R Z7593 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z620,(R (R Z5081 u84 84) u90 90),Z620,Z620⟩,⟨Z1712,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1712,Z1712⟩,⟨Z2631,(R Z6852 u108 108),Z2631,Z2631⟩,⟨Z3754,(R Z7823 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z853 65),(R Z5218 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,(R Z6156 u108 108),Z1863,Z1863⟩,⟨(R u56 Z2884 56),(R Z7043 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z6549 u28 28),Z2071,Z2071⟩,⟨Z3328,(R Z7357 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,Z4955,Z387,Z387⟩,⟨(R u126 Z1541 126),(R Z5613 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),Z6757,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5108 u84 84) u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u114 Z1755 114),Z5930,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2661,Z6885,Z2661,Z2661⟩,Z3809⟩,⟨⟨Z942,Z5261,Z942,Z942⟩,⟨(R (R Z1918 u109 109) u117 117),Z6244,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u57 Z2944 57),Z7100,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4190 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4200 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5275,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6256 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z7106,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5450 u117 117),Z1193,Z1193⟩,⟨(R Z2081 u120 120),(R Z6568 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3352,Z7489,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R Z4962 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,Z5636,Z1554,Z1554⟩,⟨(R (R Z2426 u43 43) u63 63),Z6772,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3610,(R Z7646 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5123 u84 84) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1787 u43 43),Z5968,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2666,(R Z6891 u28 28),Z2666,Z2666⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4258 u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5319 u90 90) u109 109),Z1032,Z1032⟩,⟨Z1961,Z6380,Z1961,Z1961⟩,⟨(R u57 Z3033 57),Z7151,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,(R Z4560 u109 109),Z287,Z287⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),Z6644,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3430,Z7515,Z3430,Z3430⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5010,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1637,Z5691,Z1637,Z1637⟩,⟨(R Z2501 u108 108),Z6811,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3645,Z7732,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6036,Z1822,Z1822⟩,⟨Z2732,(R Z6922 u28 28),Z2732,Z2732⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4316 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5353 u90 90),Z1083,Z1083⟩,⟨(R u7 Z1992 7),(R Z6455 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7217 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1373,Z1373⟩,⟨(R (R u107 Z2237 107) u108 108),Z6712,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3491,Z7579,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z561 12),(R Z5063 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1674 1),(R (R Z5737 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6838,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3690,(R (R Z7764 u28 28) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R Z5196 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1839,Z6116,Z1839,Z1839⟩,⟨Z2825,(R Z6993 u28 28),Z2825,Z2825⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1124,Z1124⟩,⟨Z2030,Z6508,Z2030,Z2030⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z7279 u108 108),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4922,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,Z6742,Z2310,Z2310⟩,⟨Z3545,Z7605,Z3545,Z3545⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5090 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1738 u50 50),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2644,Z6861,Z2644,Z2644⟩,⟨Z3760,Z7835,Z3760,Z3760⟩⟩,⟨⟨Z875,(R (R Z5231 u93 93) u117 117),Z875,Z875⟩,⟨(R Z1869 u108 108),Z6188,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7052,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4214,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R (R Z5288 u109 109) u117 117),Z974,Z974⟩,⟨Z1931,Z6272,Z1931,Z1931⟩,⟨(R u121 Z2959 121),(R Z7124 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4488,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,Z5457,Z1203,Z1203⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6584,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4977 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u63 63),(R (R Z5652 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6795,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,Z7680,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z5988,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2676,Z6895,Z2676,Z2676⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4274 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5325 u90 90),Z1046,Z1046⟩,⟨Z1971,Z6404,Z1971,Z1971⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7162,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z291,(R (R Z4636 u109 109) u117 117),Z291,Z291⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5502 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6664,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3441,Z7520,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),Z5019,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,(R (R Z5707 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6816,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3653,(R Z7741 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5170 u84 84) u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1826,Z6056,Z1826,Z1826⟩,⟨Z2743,Z6948,Z2743,Z2743⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4340 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),Z6468,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7234 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4731 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z6720,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩,⟨⟨Z599,(R (R Z5069 u84 84) u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6842 u28 28),Z2613,Z2613⟩,⟨Z3710,(R Z7799 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5204 u90 90) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1848,(R Z6131 u28 28),Z1848,Z1848⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6999 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R (R Z5413 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u56 Z2047 56),(R Z6520 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7308,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4940 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1458,(R Z5594 u117 117),Z1458,Z1458⟩,⟨(R Z2319 u46 46),Z6747,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3566,Z7612,Z3566,Z3566⟩⟩,⟨⟨Z657,(R Z5095 u84 84),Z657,Z657⟩,⟨(R u114 Z1744 114),(R (R Z5846 u63 63) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,Z6868,Z2649,Z2649⟩,Z3787⟩,⟨⟨(R u114 Z909 114),(R (R Z5246 u63 63) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1879,Z6200,Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z7082,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4228,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5297 u63 63) u127 127),Z982,Z982⟩,⟨(R Z1948 u46 46),Z6292,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2963 121),(R Z7131 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R (R Z4510 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5463 u63 63) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6600,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,Z7500,Z3382,Z3382⟩⟩,⟨⟨Z440,Z4989,Z440,Z440⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5662 u63 63) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6802 u108 108),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3619,(R Z7691 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5144 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),Z6004,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2686,Z6899,Z2686,Z2686⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4296 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1975,Z6424,Z1975,Z1975⟩,⟨(R Z3092 u64 64),(R Z7168 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4648 u63 63) u109 109) u127 127),Z296,Z296⟩,⟨Z1341,(R Z5511 u93 93),Z1341,Z1341⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6675 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3447,(R Z7529 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z519 u43 43),(R Z5038 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1650,Z5715,Z1650,Z1650⟩,⟨(R u114 Z2589 114),Z6822,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3665,(R Z7749 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u80 Z800 80),(R Z5176 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1830,Z6076,Z1830,Z1830⟩,⟨(R u62 Z2780 62),(R Z6961 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z5371 u90 90),Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z6484,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3198 126),(R Z7251 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4910 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1389,Z1389⟩,⟨Z2256,Z6734,Z2256,Z2256⟩,⟨Z3510,(R Z7590 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z612,(R (R Z5076 u84 84) u90 90),Z612,Z612⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,(R Z6847 u28 28),Z2625,Z2625⟩,⟨Z3733,Z7810,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z847 65),Z5211,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7040,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4416 u93 93),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z6536 u28 28),Z2061,Z2061⟩,⟨Z3322,(R Z7333 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4950 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1469 u30 30),(R Z5604 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),Z6753,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z7622,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u114 Z1752 114),(R (R Z5868 u63 63) u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2658,(R Z6880 u108 108),Z2658,Z2658⟩,Z3805⟩,⟨⟨Z926,Z5256,Z926,Z926⟩,⟨Z1894,Z6224,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R (R Z5312 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1952,Z6360,Z1952,Z1952⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,Z4536,Z268,Z268⟩,⟨(R u57 Z1239 57),(R (R Z5472 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2157 u46 46),Z6628,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3388,(R Z7508 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z456 12),Z5000,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5685 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2489 80),Z6807,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3635,(R Z7696 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5150 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨(R u114 Z2706 114),Z6906,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5342 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6440,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,(R Z7184 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z311 7),(R Z4696 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6692 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5056 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1659,Z1659⟩,⟨(R u114 Z2599 114),Z6832,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3672,(R Z7754 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5188 u84 84) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1835,Z6092,Z1835,Z1835⟩,⟨(R u62 Z2792 62),(R Z6978 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4375 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,(R (R Z5378 u90 90) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R Z6495 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),(R Z7261 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4917 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1393,Z1393⟩,⟨(R u12 Z2260 12),(R Z6738 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z621,(R (R Z5083 u84 84) u90 90),Z621,Z621⟩,⟨Z1723,(R (R Z5788 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2632,Z6854,Z2632,Z2632⟩,⟨Z3755,Z7824,Z3755,Z3755⟩⟩,⟨⟨(R u65 Z854 65),Z5220,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1865 u108 108),Z6168,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2885 56),Z7044,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),Z5443,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R Z6551 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3333,(R (R Z7358 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),Z4956,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),Z5615,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6759,Z2401,Z2401⟩,⟨Z3593,Z7637,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5110 u84 84) u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u114 Z1757 114),Z5942,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2662,Z6887,Z2662,Z2662⟩,Z3823⟩,⟨⟨Z943,(R Z5264 u117 117),Z943,Z943⟩,⟨(R Z1919 u109 109),Z6245,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5276 u63 63) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z7108 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1195 56),(R (R Z5453 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2082 u120 120),Z6572,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4965 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,(R (R Z5637 u63 63) u127 127),Z1556,Z1556⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6775 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3611,(R Z7650 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z693 80),(R Z5125 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1788,Z5976,Z1788,Z1788⟩,⟨(R u56 Z2671 56),Z6892,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4260 u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5320 u90 90),Z1038,Z1038⟩,⟨Z1962,Z6384,Z1962,Z1962⟩,⟨(R u121 Z3046 121),(R Z7154 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z288,Z4564,Z288,Z288⟩,⟨(R u121 Z1277 121),(R Z5490 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,Z6652,Z2167,Z2167⟩,⟨Z3433,Z7516,Z3433,Z3433⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5011 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u80 Z1638 80),(R (R Z5692 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2507,Z6812,Z2507,Z2507⟩,⟨Z3647,(R Z7735 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5165 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z6040,Z1823,Z1823⟩,⟨Z2735,Z6925,Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1086,(R Z5356 u90 90),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R Z6456 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3124,(R Z7223 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R (R Z5534 u93 93) u109 109),Z1375,Z1375⟩,⟨(R (R u107 Z2238 107) u108 108),Z6713,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3498,Z7581,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),(R (R Z5065 u84 84) u109 109),(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨(R u65 Z1689 65),(R Z5743 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6839 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3691,(R Z7766 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1844,Z6120,Z1844,Z1844⟩,⟨(R u56 Z2826 56),(R Z6994 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R Z5398 u90 90),Z1125,Z1125⟩,⟨Z2041,Z6512,Z2041,Z2041⟩,⟨(R u126 Z3302 126),(R Z7283 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4926,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5588,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6743,Z2313,Z2313⟩,⟨Z3546,Z7607,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5091 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1740,(R (R Z5833 u109 109) u117 117),Z1740,Z1740⟩,⟨Z2645,Z6864,Z2645,Z2645⟩,⟨Z3762,(R Z7843 u108 108),Z3762,Z3762⟩⟩,⟨⟨Z885,(R Z5233 u93 93),Z885,Z885⟩,⟨(R Z1870 u108 108),Z6192,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7055,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4215,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R (R (R Z5291 u63 63) u109 109) u127 127),Z976,Z976⟩,⟨Z1937,Z6276,Z1937,Z1937⟩,⟨(R u121 Z2960 121),Z7126,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4494,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5459,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z6588 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7496,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u63 63),Z5658,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,(R Z6796 u28 28),Z2454,Z2454⟩,⟨Z3616,(R Z7688 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R Z5138 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1793 107),(R Z5992 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2683 56),Z6896,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1047,Z1047⟩,⟨Z1972,Z6408,Z1972,Z1972⟩,⟨(R u121 Z3059 121),(R Z7163 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z293,(R (R (R Z4645 u63 63) u109 109) u127 127),Z293,Z293⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6668,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3443,Z7521,Z3443,Z3443⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5020 u63 63) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u80 Z1644 80),Z5710,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6817,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3656,(R Z7742 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1827,Z6060,Z1827,Z1827⟩,⟨Z2744,Z6954,Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u30 30),(R Z5366 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2007 71),Z6472,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7238 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4732 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R (R Z5543 u93 93) u109 109),Z1384,Z1384⟩,⟨Z2253,Z6722,Z2253,Z2253⟩,⟨Z3505,Z7587,Z3505,Z3505⟩⟩,⟨⟨Z603,(R Z5071 u84 84),Z603,Z603⟩,⟨(R u65 Z1698 65),(R (R Z5752 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6843 u28 28),Z2619,Z2619⟩,⟨Z3712,Z7800,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R Z5206 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,(R Z6132 u28 28),Z1850,Z1850⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7005 u108 108),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6524,Z2052,Z2052⟩,⟨Z3317,Z7309,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4941 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1459,Z5596,Z1459,Z1459⟩,⟨(R Z2320 u46 46),Z6750,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3568,Z7613,Z3568,Z3568⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5097 u84 84),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u114 Z1746 114),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2651,(R Z6874 u108 108),Z2651,Z2651⟩,Z3789⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5247,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,Z6208,Z1885,Z1885⟩,⟨(R u57 Z2938 57),Z7084,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R (R Z5306 u63 63) u127 127),Z983,Z983⟩,⟨(R Z1949 u46 46),Z6352,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7132 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z259,Z4514,Z259,Z259⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5465 u109 109),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2136,Z6604,Z2136,Z2136⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩,⟨⟨Z446,(R (R Z4990 u63 63) u127 127),Z446,Z446⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5668 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2482,Z6804,Z2482,Z2482⟩,⟨Z3620,(R Z7692 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R Z5146 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z6008,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u114 Z2694 114),Z6900,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4300 u90 90) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5338 u90 90) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1976,Z6428,Z1976,Z1976⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7169 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z297,Z4656,Z297,Z297⟩,⟨Z1352,(R (R Z5513 u93 93) u109 109),Z1352,Z1352⟩,⟨(R u107 Z2226 107),Z6680,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3449,(R Z7563 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z531,(R (R Z5041 u63 63) u127 127),Z531,Z531⟩,⟨(R u80 Z1651 80),(R (R Z5716 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u114 Z2590 114),(R Z6825 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3668,(R (R Z7750 u28 28) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1831,Z6080,Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6964,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6488,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),(R Z7252 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4911 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1390,(R (R Z5561 u93 93) u109 109),Z1390,Z1390⟩,⟨(R u12 Z2257 12),Z6735,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3512,(R Z7591 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z615,(R (R Z5077 u84 84) u90 90),Z615,Z615⟩,⟨(R u65 Z1704 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z6849,Z2626,Z2626⟩,⟨Z3737,(R Z7812 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),(R Z5214 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z6152,Z1857,Z1857⟩,⟨(R u56 Z2881 56),Z7041,(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4417 u63 63) u93 93) u127 127),Z164,Z164⟩,⟨(R u7 Z1141 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,(R Z6544 u28 28),Z2067,Z2067⟩,⟨Z3323,(R Z7349 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1470 u30 30),(R Z5609 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2391 126),(R Z6754 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z7623 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5104 u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1753,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1753,Z1753⟩,⟨Z2659,Z6883,Z2659,Z2659⟩,Z3806⟩,⟨⟨Z938,(R (R Z5257 u63 63) u127 127),Z938,Z938⟩,⟨Z1895,Z6232,Z1895,Z1895⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u28 28),(R Z5315 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1953,(R Z6364 u28 28),Z1953,Z1953⟩,⟨Z3018,(R Z7141 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z269,(R Z4540 u117 117),Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z5483 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),Z6632,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3390,Z7510,Z3390,Z3390⟩⟩,⟨⟨Z459,(R (R Z5001 u63 63) u127 127),Z459,Z459⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),(R Z6808 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3641,Z7703,Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5152 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1819,Z6024,Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),Z6918,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5350 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6444,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7203,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z4704,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,(R (R Z5524 u93 93) u109 109),Z1369,Z1369⟩,⟨(R u107 Z2233 107),(R Z6699 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z548 12),(R Z5058 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1663 1),Z5733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2602 114),Z6834,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3675,(R Z7757 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1836,Z6100,Z1836,Z1836⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6980,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4376 u93 93),Z88,Z88⟩,⟨Z1119,(R Z5380 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z6496 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z7273,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4919 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R (R Z5577 u93 93) u117 117),Z1427,Z1427⟩,⟨(R u12 Z2261 12),Z6739,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3522,(R Z7595 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z623,(R (R Z5086 u84 84) u90 90),Z623,Z623⟩,⟨Z1734,(R (R Z5819 u109 109) u117 117),Z1734,Z1734⟩,⟨Z2635,Z6856,Z2635,Z2635⟩,⟨Z3756,Z7825,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5221 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u108 108),Z6172,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2888 56),Z7046,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4431,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5444,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z6552 u28 28),Z2078,Z2078⟩,⟨Z3335,(R Z7360 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4958 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R (R Z5616 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u43 43),(R Z6760 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,Z7638,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u114 Z1758 114),Z5956,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2663,Z6888,Z2663,Z2663⟩,Z3826⟩,⟨⟨Z958,Z5266,Z958,Z958⟩,⟨(R Z1920 u117 117),Z6248,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z7102,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4192 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31717 ok31717)
