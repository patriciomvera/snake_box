import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 909831590145245232) (lf 57349)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 127557845983430) (lf 1130496975696117792) (lf 127557845983430) (lf 127557845983430)) (node (lf 135805189808295) (lf 855780695619272716) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017453136398098442) (lf 900805696709787676) (lf 999907981678854214) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 8043699250522946633782) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223439) (lf 16845881424) (lf 6510223439) (lf 6510223439)) (node (lf 13651122103079349665842) (lf 7231871356900223533078) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 7822338331533634011208) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 104464342319112) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3285391) (lf 1044925284241145888) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397525) (lf 13422641224) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336097181763) (lf 1035951066711900256) (lf 42336097181763) (lf 42336097181763)) (node (lf 12986944728738600517664) (lf 130849266335752) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391803) (lf 1044953871812329508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3482023) (lf 999895880608383024) (lf 1204359)) (node (lf 1035927981061849222) (lf 837764092986343468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 1130525563267301412) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355938164705535279146) (lf 1071961174314958860) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 253963) (lf 981879286095626284) (lf 972885277557784644) (lf 253963)) (node (lf 16040452263) (lf 900822184887844922) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 999910175803162698) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974935) (lf 104463671623702) (lf 974935) (lf 974935))) (node (node (lf 14295408773) (lf 10469851164) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272303001626) (lf 109958277021768) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510321755) (lf 882796790993436680) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 127555698163744) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 15301640278) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 138003608223752) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 909834889216999492) (lf 4630618117)) (node (lf 102816082665643) (lf 7822338316140471222316) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114897932) (lf 1130511270018580522) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 855768601528057876) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 112155286831115) (lf 8781623067663315697738) (lf 1433735)) (node (lf 11879678096) (lf 1035930175990972474) (lf 11879678096) (lf 11879678096)) (node (lf 121510599237781) (lf 792710503452475400) (lf 121510599237781) (lf 121510599237781)) (node (lf 15638143161) (lf 6494019610548032061466) (lf 15638143161) (lf 15638143161))) (node (node (lf 50031738740763) (lf 12214517814) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 981896876067078220) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 999895880608120840) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 53328528793629) (lf 7379472334386467536924) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 1130491477332590612) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 6493947545257412608012) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260753) (lf 8191246172719034187814) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4899086345) (lf 13422878792) (lf 122058139484240) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 8486484153190006341676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 1130525564072607792) (lf 5436465223) (lf 5436465223)) (node (lf 7449976913) (lf 7969885233938512265236) (lf 7449976913) (lf 7449976913))) (node (node (lf 5436219409) (lf 112155958018059) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 1035944469373550656) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348821) (lf 792716001010696200) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105565) (lf 101165405175834) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 13422362688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 1008922871877861460) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 122058542137352) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 891813892295540772) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 954848888547180572) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1130534358420930582) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 855775198061051916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473755) (lf 909831589742592042) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548871) (lf 3457383) (lf 127556100948016) (lf 548871)) (node (lf 125905692565637) (lf 8265123215508996046876) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 87968782614560) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 792710505600253964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 118760007204944) (lf 95118293049477)) (node (lf 7449485359) (lf 8043735279319965663286) (lf 7449485359) (lf 7449485359)) (node (lf 6510223433) (lf 130854635348078) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 855780696290361366) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8486421118188385828936) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287405265141786) (lf 999887084514967560) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 747685504442744864) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 123158993305676) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 137999044263944) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490649) (lf 127558247759880) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 828755801064947750) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3506547) (lf 8781623053369664536624) (lf 1335435)) (node (lf 2617548809) (lf 954857684640202796) (lf 2617548809) (lf 2617548809)) (node (lf 51132727140427) (lf 101166210785318) (lf 51132727140427) (lf 51132727140427)) (node (lf 893035) (lf 7969885229540465754124) (lf 893035) (lf 893035))) (node (node (lf 647199) (lf 837769590141796363) (lf 1044953873959813188) (lf 647199)) (node (lf 4362477615) (lf 1035930175722225722) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 138003608223824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 1071961174986047510) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 112161729380396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 1008916274808094792) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 999890383049900040) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 999903581619077152) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 125358956118106) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 1130485979237498892) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 7969660049559096819724) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 127555698212902) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 1071964475802632260) (lf 13221601413)) (node (lf 837765199746654346) (lf 8486421102795223040044) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793849485) (lf 1130525563669954602) (lf 121509793849485) (lf 121509793849485)) (node (lf 909419) (lf 855771900062990356) (lf 909419) (lf 909419))) (node (node (lf 1695919) (lf 123154362794048) (lf 1071975465952673872) (lf 1695919)) (node (lf 11289668611578869858322) (lf 1008916274136809536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 990910679573217428) (lf 127552744161288) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 135255501242552) (lf 7305676349792728727578) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 85232590957989897410068490) (lf 126456051843126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 1026932872340865100) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 107764488110088) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 7969741127546529169444) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 1130491477466808342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 7305604284502109274124) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424597) (lf 127554489548838) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 1106006) (lf 1071975470918910040) (lf 221195)) (node (lf 130304007577771) (lf 1035922479409578028) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 12752191605) (lf 6375989323) (lf 6375989323)) (node (lf 202317522370608) (lf 127553281589268) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 96767761850508) (lf 116554004594699) (lf 96767761850508) (lf 96767761850508)) (node (lf 101167016476820) (lf 125351037157440) (lf 101167016476820) (lf 101167016476820)) (node (lf 12691792317210438565960) (lf 891795194289242120) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 210014640652382) (lf 127556100767770) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 14630469696) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 1035947767908483158) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708908190) (lf 107757508788232) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 104464611147812) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 85769021030428) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1130496975293464602) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 7969741114352389636108) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 1071961176328224810) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7969876242132420296752) (lf 548883)) (node (lf 3691307043) (lf 8412724189696705167388) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 1130494776941264932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 101164465651724) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 6346382602072256233604) (lf 837764092583575563) (lf 999917877283504216) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1008906378532274230) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1130514570432561222) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8781442895090918227990) (lf 1859795) (lf 1859795))) (node (node (lf 1243039678052057092) (lf 109961632350236) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 8265096218100487585864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 891802890870751240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 855780696961450016) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 14227783764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926090784102505085681668) (lf 138000520839176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 5682263784414951669772) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 7305703377987562766374) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3219847) (lf 108864403341382) (lf 1597603)) (node (lf 162730942447624) (lf 1035922479140831276) (lf 162730942447624) (lf 162730942447624)) (node (lf 51132727140421) (lf 1130512369261789222) (lf 51132727140421) (lf 51132727140421)) (node (lf 893029) (lf 8191264172823892541452) (lf 893029) (lf 893029))) (node (node (lf 1187975) (lf 102258876825611) (lf 1071965570347958342) (lf 1187975)) (node (lf 401453) (lf 918836585679126586) (lf 401453) (lf 401453)) (node (lf 102762974726248130400518164) (lf 138004280361054) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249001705) (lf 6125039693076896153626) (lf 17249001705) (lf 17249001705))) (node (node (lf 819742003734659206) (lf 123156845821996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998078618) (lf 8412670172889455689804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820701) (lf 1071950177184858120) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 891800692518862880) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1130496974353940492) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 5682272791614206427148) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 999903582021730342) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10469212171) (lf 999907981276201030) (lf 1105927)) (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 138001058758704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909359) (lf 792714903646765076) (lf 909359) (lf 909359))) (node (node (lf 2214731789) (lf 918844280247222283) (lf 8781650096957661364312) (lf 2214731789)) (node (lf 1466515) (lf 1008918473160097856) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 101165002031112) (lf 52232775721031) (lf 52232775721031)) (node (lf 893021) (lf 8191120065332397817882) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 112162668904506) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 1035944469373567060) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338135) (lf 118759604551688) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 8781415881189735350308) (lf 3522845) (lf 3522845))) (node (node (lf 88521290514576) (lf 7822239228152575868956) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007083520195) (lf 1130500273559961622) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062977070778040484) (lf 6125039685380314759180) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490135) (lf 1044957170481479718) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1269899) (lf 15301927012) (lf 891820491110137924) (lf 1269899)) (node (lf 97318390243469) (lf 954863182198341686) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 16845832272) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 7305631311597431685142) (lf 958563) (lf 958563))) (node (node (lf 3422724115) (lf 123154362794070) (lf 3422724115) (lf 3422724115)) (node (lf 1396180759362289702) (lf 1026940568519524416) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101272277) (lf 720660604922314760) (lf 15101272277) (lf 15101272277)) (node (lf 2105569) (lf 909811792493494298) (lf 2105569) (lf 2105569))) (node (node (lf 18143888187405) (lf 868416) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 126450951569494) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051153) (lf 972886377069330440) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391789) (lf 1071961175925571620) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 7822338307344378200092) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1130511268944838682) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805324288167) (lf 855777397084340236) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 891813893100847152) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1044943977012838448) (lf 1138821)) (node (lf 127005875298467) (lf 819749694476828716) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 138001461313572) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030211084331) (lf 104463000535052) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046286980775231620) (lf 954857684640038923) (lf 130857454518382) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 981884781439172662) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 138004280164422) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 101165136740374) (lf 958565) (lf 958565))) (node (node (lf 14295408787) (lf 119857237147676) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 981894675970048072) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 999889283538255880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1044931881311010848) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489035404) (lf 126458065109076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111478853827) (lf 138001997414408) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564909216) (lf 6272559594774731063308) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195205) (lf 8781442903887011250214) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 122058542874718) (lf 2483101701)) (node (lf 58827831894059) (lf 8043681230626878980140) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 1130534359494672422) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 7231799298206673846292) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 981886979388424203) (lf 1044957172628963398) (lf 1302667)) (node (lf 11879694508) (lf 981886979388653626) (lf 11879694508) (lf 11879694508)) (node (lf 121510330785989) (lf 666609712007053320) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577667257) (lf 1044923084815204378) (lf 16577667257) (lf 16577667257))) (node (node (lf 819742003734659206) (lf 12214337590) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124077) (lf 1008918473160179788) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 891809487940616200) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 8191327234213792120864) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 15435907174) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 1130514566540247052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426148) (lf 8781325796003048243212) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490125) (lf 882796791798988838) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 12214919222) (lf 999910180299456586) (lf 581639)) (node (lf 24741897609229) (lf 981879282807259180) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1130512369932877872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 104463537405972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 116554004594752) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 972858889278226440) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105595) (lf 7305703371390492999706) (lf 2105595) (lf 2105595))) (node (node (lf 120409073868947) (lf 123157785346106) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 8486484175180238897236) (lf 175926222913568) (lf 175926222913568)) (node (lf 6376054863) (lf 107764890763272) (lf 6376054863) (lf 6376054863)) (node (lf 3277089) (lf 7453277329477995986980) (lf 3277089) (lf 3277089))) (node (node (lf 123156108132496) (lf 7379535384781250838556) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035937878814244998) (lf 1130512368188047382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 855774098549407756) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 855780697632538666) (lf 3342681) (lf 3342681)))) (node (node (node (lf 42334217805837) (lf 1106026) (lf 127556503715908) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1026920777310011446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 138001864179780) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7231862349700968775702) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1008926172358901850) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 123152416636992) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 738678302235164680) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 1044957169676173338) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521677) (lf 119860189937736) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161633475) (lf 8486529214475047567450) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 972888576092618760) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277107) (lf 8191246171619522560036) (lf 3277107) (lf 3277107))) (node (node (lf 8338730055520019054755) (lf 954848888681562140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 1130525562596212762) (lf 128107668906183) (lf 128107668906183)) (node (lf 127008828350631) (lf 765688907835981836) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 999900284157935664) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 104465416454192) (lf 90117)) (node (lf 15369281699) (lf 954848890023739420) (lf 15369281699) (lf 15369281699)) (node (lf 127557845983428) (lf 1130500274231050272) (lf 127557845983428) (lf 127557845983428)) (node (lf 9076870068535266394310) (lf 7231916387398939181068) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293082253) (lf 918820090991050763) (lf 127556637933638) (lf 95118293082253)) (node (lf 1433647) (lf 8265060179407863906358) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 138003609010270) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 7305658333195195957270) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 123154362876000) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 8043699260418551283784) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955625000986) (lf 891800691847462920) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 6494001599448057430048) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 116561923440716) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530236715075) (lf 137998776573974) (lf 55530236715075) (lf 55530236715075)) (node (lf 12986944728738600452128) (lf 999917870841004040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473723) (lf 8781623046772594769956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3539313) (lf 127555160637488) (lf 1335431)) (node (lf 1035927981531652230) (lf 8043618180232095678508) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982089117834) (lf 1130534359360454692) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355929156955920744490) (lf 7453367388276404027404) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 385035) (lf 1008900880973791243) (lf 999906875724660804) (lf 385035)) (node (lf 16040583343) (lf 954865381221597242) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130525565817438282) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 972881983183716374) (lf 974903) (lf 974903))) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414163272302936090) (lf 8265123239698251857992) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241869909) (lf 891803990382395400) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 1071957877122252832) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 15435874390) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 16846225416) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806339) (lf 7305577262904345001996) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 101166210482214) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 107764488208452) (lf 4630683653)) (node (lf 102815948431523) (lf 8043699245025388494892) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 1130512369530224682) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307430383788) (lf 7453178241490100633620) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695879) (lf 116553870213131) (lf 8781650089261079969866) (lf 1695879)) (node (lf 1466419) (lf 918844280247222336) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 909804095508938760) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753999036632) (lf 828755800259641370) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 85231410240267290920763402) (lf 119858981978166) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 8412724216084984234060) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 127555160375304) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 855775199671664676) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777233) (lf 7822194192156302082076) (lf 53328528777233) (lf 53328528777233)) (node (lf 47834058006599) (lf 138001461182484) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497681061) (lf 828747003226963980) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342673) (lf 1044943976341749798) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 13422362635) (lf 15570763856) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 981879283881033772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 127555160940592) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 1044943975133790228) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805715085) (lf 981896874993221643) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 116555346772032) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603593) (lf 101165136265224) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941725) (lf 127555698114586) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 13690830912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373646) (lf 15570812936) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424553) (lf 101166076264484) (lf 3424553) (lf 3424553))) (node (node (lf 2886000675) (lf 981870486714056732) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1130491477735243802) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777123) (lf 7231871351402665394188) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490139) (lf 972881984525893674) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 1071961176730878000) (lf 155659)) (node (lf 15369281669) (lf 8412697168098940895260) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 137999447359520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 1044931879968833548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 1026906483658555403) (lf 122058542137424) (lf 112710479093893)) (node (lf 3154468903) (lf 8265096208204882935862) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 138004682752110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7305703369191469744150) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 918844282260521032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 127554086502408) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 1044926383752790048) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 125358016593996) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042054213) (lf 137999446966280) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179297) (lf 1071978764487606280) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 855777398829170726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1044957171152568368) (lf 1597579)) (node (lf 3288653833) (lf 981879282807078956) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162635) (lf 138001058676774) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742821) (lf 8191246158425383026700) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 100059853537291) (lf 972886377069412422) (lf 647215)) (node (lf 401455) (lf 8043699252721969889338) (lf 401455) (lf 401455)) (node (lf 102762974726248130400632852) (lf 130849736343632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 972859988790345750) (lf 2023655) (lf 2023655))) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 1035937872572366920) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 127554489204744) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 127556100816928) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 126458467762266) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 1130491476795719692) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 909835988728627270) (lf 11074183301)) (node (lf 837764100167843978) (lf 918828889097732140) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 138004279935018) (lf 130305886871693) (lf 130305886871693)) (node (lf 909415) (lf 828753600833699860) (lf 909415) (lf 909415))) (node (node (lf 7600842271574581133446) (lf 123151745286155) (lf 127558247759952) (lf 7600842271574581133446)) (node (lf 1499315) (lf 109958276907072) (lf 1499315) (lf 1499315)) (node (lf 972894631594852500) (lf 675621309442588680) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140753059381432) (lf 7453250302382673575962) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 102815008792731) (lf 12214681654) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192414) (lf 1035940071595622476) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 108863999754248) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1044926384021225508) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207516225552) (lf 774704904928591900) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 1130493676490096662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 7453178237092054122508) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 8191327237512327004198) (lf 3473749) (lf 3473749)))) (node (node (node (lf 352267) (lf 14630871130) (lf 127558248497246) (lf 352267)) (node (lf 95119232770189) (lf 7822257256844736544822) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 16845881528) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260282928) (lf 6125012669280108625942) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1204243) (lf 1008922871206674443) (lf 1204243) (lf 1204243)) (node (lf 11946721428) (lf 126450683002944) (lf 11946721428) (lf 11946721428)) (node (lf 1549291054346977352) (lf 82468740972552) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 25636552814) (lf 1071961175254482970) (lf 25636552814) (lf 25636552814))) (node (node (lf 33537319477275) (lf 15033172032) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 119853881704534) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 972885277557686280) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 972881984123240484) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 7527172387765978988572) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1130500273828397082) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777095) (lf 8191102043237306908684) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342687) (lf 8781559999676346351658) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 7453376415266868084784) (lf 548899)) (node (lf 6912663591) (lf 8486511165991677591580) (lf 6912663591) (lf 6912663591)) (node (lf 113813212455107) (lf 1130496975964553252) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257865) (lf 127555697999884) (lf 15638257865) (lf 15638257865))) (node (node (lf 7526974222789667537028) (lf 94562295316491) (lf 127557845893208) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 8265123229802647207990) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 108859503542342) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 104465953898518) (lf 1859763) (lf 1859763))) (node (node (lf 1243039678521843716) (lf 112160655638556) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653869361651826838) (lf 8412670170690432434248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 909817289648668680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7305703374689027883040) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 119860995244116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681079912863791333380) (lf 16845832200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 5903624713299868942348) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522881) (lf 792724799251415078) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 111063426596938) (lf 7158066364012550996100)) (node (lf 162730942431240) (lf 94565114052652) (lf 162730942431240) (lf 162730942431240)) (node (lf 59928820162629) (lf 1130514568285077542) (lf 59928820162629) (lf 59928820162629)) (node (lf 893005) (lf 8781559983183671934988) (lf 893005) (lf 893005))) (node (node (lf 1302673) (lf 900822189384204346) (lf 8191327255104513048646) (lf 1302673)) (node (lf 4362477613) (lf 8043735281518988918842) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237843) (lf 1071978764957499486) (lf 121510599237843) (lf 121510599237843)) (node (lf 17249001657) (lf 6272613645666841002010) (lf 17249001657) (lf 17249001657))) (node (node (lf 86871553228934) (lf 126455380754476) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998013082) (lf 8486457149184428113996) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 101166881308680) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1044943975939096608) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 15033253984) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1130500272888872972) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 6124994649384040972300) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 127556100866086) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 10470121500) (lf 127556637884486) (lf 73735)) (node (lf 33538393350187) (lf 8412670155297269645356) (lf 33538393350187) (lf 33538393350187)) (node (lf 990904631520952460) (lf 104465416757296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960551) (lf 1044931880505704468) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 918844284475113544) (lf 1071984269159415896) (lf 3288473613)) (node (lf 12550856883) (lf 1026932871938015296) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 104463536914440) (lf 52232775720983) (lf 52232775720983)) (node (lf 892989) (lf 1044928582373425178) (lf 892989) (lf 892989))) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223011888) (lf 116555346788436) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690001951) (lf 122058139484168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821505680) (lf 8043600157037493141532) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 138001058545686) (lf 127007486189767) (lf 127007486189767)) (node (lf 1044961022799544484) (lf 6272613637970259607564) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178841) (lf 8781650069469870669862) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1400971) (lf 15301959780) (lf 107764890861636) (lf 1400971)) (node (lf 130304007577765) (lf 100061330014262) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 138003608961118) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 6125057705276382412822) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 123151745466379) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091763) (lf 1035947767908483136) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 765696601867108360) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 7969903251635556663322) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477269) (lf 112163608428616) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624729795) (lf 8412724223781565628506) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051105) (lf 999907975236206600) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440941) (lf 7305793448880598712356) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 8043699236229295472668) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1130512368456482842) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608413863) (lf 7231889365801174908940) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 909828291610361904) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 8781541988576371720240) (lf 1204357)) (node (lf 127005875364007) (lf 7822239236948668891180) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1130511269615927332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 972881982512627724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 94563771711499) (lf 891820483728162884) (lf 139275)) (node (lf 12819226795) (lf 8412724203990356328502) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130534361642156102) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 127555698081814) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 123155772080156) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 1008916274136924232) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224362949183415074970) (lf 127554354970632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 104465953980448) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 14227947604) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 138002265882632) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214430691488) (lf 6493920523659648335884) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227973) (lf 104465954029606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 15570813112) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8265042159511796252716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 1130500274902138922) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 6051225691885624573972) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 102261695397899) (lf 1071984267951456326) (lf 1433739)) (node (lf 97318457409680) (lf 8265123232001670463546) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330785941) (lf 693631310173929480) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248887001) (lf 828753601236353050) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 8265123241897275113548) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 909823886718533640) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 1044953871543894048) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 6715389547731715719196) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 137998105182220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076771388835266596) (lf 6051225687487578062860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 7969876236634862157862) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 12214255627) (lf 127556906319946) (lf 1237127)) (node (lf 33538393350181) (lf 1008900880974135340) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472097415308) (lf 1130514568956166192) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040706222) (lf 127556100718612) (lf 16040706222) (lf 16040706222))) (node (node (lf 5435957257) (lf 1026930672914726923) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 981901273039798336) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 127553281097736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056429) (lf 104465953931290) (lf 2056429) (lf 2056429))) (node (node (lf 6862900449933387776138) (lf 125356808634426) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187618913386528) (lf 981901274113589332) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376054815) (lf 108864402407432) (lf 6376054815) (lf 6376054815)) (node (lf 3326241) (lf 7969786163542802956324) (lf 3326241) (lf 3326241))) (node (node (lf 123156108116112) (lf 8043618171436002656284) (lf 123156108116112) (lf 123156108116112)) (node (lf 1035941177416278150) (lf 1130514567211335702) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029808365639) (lf 7453223273088327909388) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 7305703380186586021930) (lf 3359067) (lf 3359067)))) (node (node (node (lf 80999653353768227677749252) (lf 819740897712504843) (lf 1071964476205285444) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 7527172402059630149686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 138001998397510) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 738672807629848598) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1008926169741606923) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1035953265466703936) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189259) (lf 747685501624123400) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 6125057710773940551712) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 123158724870216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235375299) (lf 1026940568922259546) (lf 15235375299) (lf 15235375299)) (node (lf 53332555735073) (lf 118753162035208) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359031) (lf 972867685371740196) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1130534358689366042) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726941383) (lf 7969759128750899150860) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 127555698294832) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 972881984928546864) (lf 155653)) (node (lf 11611185285) (lf 981870486714236956) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 138001461280800) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7305703363693911605260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479126669) (lf 85767678558219) (lf 972888582937837642) (lf 112710479126669)) (node (lf 3288719403) (lf 8412634131997808754742) (lf 3288719403) (lf 3288719403)) (node (lf 5436448841) (lf 15570813045) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 747680006884605974) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 123152416636939) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 8265060189303468556360) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955624935450) (lf 87966299193352) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 13690912844) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021443) (lf 16845881461) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944727638820388896) (lf 127557845057544) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 1044957170347261988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3359091) (lf 1071953475720052784) (lf 1597575)) (node (lf 8486322024707295297670) (lf 900814488306450476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1130496976098770982) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 7453376395475658784780) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647179) (lf 1026915279751708683) (lf 127556502814788) (lf 647179)) (node (lf 1450033) (lf 981886979388473402) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 1130534361910591562) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 999903580947988502) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 11543248940) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 981894677043822664) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241869901) (lf 91264834125832) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 104464342712352) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 868438) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 138004682096648) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 7453151215494289850380) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 972878685722574886) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 999906881764573252) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 8265060173910305767468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871749) (lf 1130514568553513002) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 6051252713483388846100) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 5771886603) (lf 999917870841004112) (lf 1433759)) (node (lf 3959873587) (lf 954873077803057216) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 76971182751752) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999036600) (lf 855777398023864346) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 85232590831888008332066826) (lf 123157516910646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 8486511192379956658252) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 1071953475719790600) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 8043555121041219354652) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 1130534358286712852) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 855768600991186956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 972868784883367974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 13691314252) (lf 130854232637520) (lf 1138699)) (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 138004279984176) (lf 7449747535) (lf 7449747535)) (node (lf 7315529777) (lf 909808493958610964) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456909) (lf 1008918473160097803) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 119852807929920) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348809) (lf 104463671148552) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754267504860) (lf 891817190159335450) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1286173) (lf 14227767360) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 1035944469642133588) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708908190) (lf 130854635290632) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 127555698196516) (lf 3522857) (lf 3522857))) (node (node (lf 3422904355) (lf 1008892084880932892) (lf 3422904355) (lf 3422904355)) (node (lf 40136939708425) (lf 1130493676758532122) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 7305658327697637818380) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539291) (lf 999903582290165802) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 7305793455477668479024) (lf 286731)) (node (lf 1026915284114751620) (lf 8486484144393913319452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1130525562998865952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 882806691430170636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 85769020735499) (lf 15570813008) (lf 112711552835717)) (node (lf 7449468971) (lf 8412670160794827784246) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130512371275055172) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 792716003158392854) (lf 2056403) (lf 2056403))) (node (node (lf 1243008891726479364) (lf 102265050841116) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 954873077937373256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 101166075904008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 7305676353091263610912) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 126457528238156) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 137999715434504) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 130857453862920) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 8781415882289246978086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3449251) (lf 8781650074967428808752) (lf 1335443)) (node (lf 3288637449) (lf 1008900880973955116) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 138001461329958) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 909804095912099852) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 999907975236288582) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 8265060181606887161914) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 138004682096720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023607) (lf 999881586957221910) (lf 2023607) (lf 2023607))) (node (node (lf 10256777044239291965446) (lf 11543429164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 102816351084699) (lf 8043735291414593568844) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1071947978161569800) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 7305793446681575456800) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 14630600794) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 1130493675819008012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1044916486805815308) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 104464745365542) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 108863999836230) (lf 13221666949)) (node (lf 837765199679471754) (lf 954857684774584364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 1130534359763107882) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 747678907372978196) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 125351036977163) (lf 1071978764487606352) (lf 1187857)) (node (lf 1532083) (lf 954875276826345536) (lf 1532083) (lf 1532083)) (node (lf 990909030104334484) (lf 693635708220506120) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056411) (lf 765696604417376282) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 12482773050) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 981901273039814740) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034775) (lf 111063023042568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 855777398694952996) (lf 3473693) (lf 3473693))) (node (node (lf 123705863954589) (lf 819740898383806492) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 1130494776001740822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497435301) (lf 7969687071156861091852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 1044953871946547238) (lf 3490133) (lf 3490133)))) (node (node (node (lf 614411) (lf 15033491552) (lf 1071978769453793374) (lf 614411)) (node (lf 130303739125925) (lf 8043618185729653817398) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 138001998348358) (lf 6375989319) (lf 6375989319)) (node (lf 202317387923504) (lf 6272586621870053474326) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1543675923) (lf 116555346771979) (lf 1543675923) (lf 1543675923)) (node (lf 12349374612) (lf 7114244160) (lf 12349374612) (lf 12349374612)) (node (lf 1549291054346960968) (lf 972859988789870600) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 25636552798) (lf 7453367395972985421850) (lf 25636552798) (lf 25636552798))) (node (node (lf 51129505521691) (lf 15301640256) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624713411) (lf 1026943867054456918) (lf 13624713411) (lf 13624713411)) (node (lf 122610177917086) (lf 127556502716424) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309867) (lf 999903581887512612) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 7822320292945868685340) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 138001058578458) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 1044926382410612748) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375457) (lf 104465954111536) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 891809488611885104) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1008892085552283676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1130500274499485732) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241481) (lf 891817189219811340) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046280383705464964) (lf 900814488306286603) (lf 1071975471321563224) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 8412697182392592056374) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 138001997496390) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 882806692101259286) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 116558702215196) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 8486457146985404858440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 90165322481672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 792721500716531744) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 123159530176596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 16845881352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 6051198665889813790732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3547567) (lf 7969786164642314584102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3391869) (lf 12752191568) (lf 872488965)) (node (lf 1400875) (lf 7822320301741961707564) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 137999850012710) (lf 44535388872717) (lf 44535388872717)) (node (lf 892973) (lf 8781623033578455236620) (lf 892973) (lf 892973))) (node (node (lf 1433745) (lf 918836583665713163) (lf 1044953874094030918) (lf 1433745)) (node (lf 532529) (lf 8265096210403906191418) (lf 532529) (lf 532529)) (node (lf 119311307530437) (lf 1130534363252768862) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577798361) (lf 855771900465643546) (lf 16577798361) (lf 16577798361))) (node (node (lf 100065692762246) (lf 11543593004) (lf 100065692762246) (lf 100065692762246)) (node (lf 1126002723126591642) (lf 954875278302806092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105180088500219139439820828) (lf 104465416192008) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326229) (lf 972865486348484640) (lf 3326229) (lf 3326229))) (node (node (lf 14966579355) (lf 126459138850916) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 138001461116940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 6272568601973985820684) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391821) (lf 1071961176059789350) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 11543085067) (lf 1071965575314260038) (lf 188423)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 138001461411888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040902862) (lf 891813891221798932) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957261) (lf 954873077803057163) (lf 1071984269562069086) (lf 5435957261)) (node (lf 12282388643) (lf 1035940071326974016) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 891794094777597960) (lf 48934106488855) (lf 48934106488855)) (node (lf 761917) (lf 8781415875692177211418) (lf 761917) (lf 761917))) (node (node (lf 102815008776339) (lf 12482953274) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223011872) (lf 8265123246295321624660) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510338127) (lf 15570763784) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 855780697229885476) (lf 3211553) (lf 3211553))) (node (node (lf 123156108132508) (lf 8264961085922410414108) (lf 123156108132508) (lf 123156108132508)) (node (lf 927851487757353094) (lf 138001461198870) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1062975421309026468) (lf 855771899526119436) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227993) (lf 1071984265803972646) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1663115) (lf 15436144742) (lf 972885284402954308) (lf 1663115)) (node (lf 130304007577741) (lf 981884780365217846) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 16846225592) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 6493992586751244533782) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 125351037157387) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 119853881704512) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 101165404733448) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 127553684242458) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521685) (lf 116561655005256) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161600707) (lf 8486511200076538052698) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 127556636950536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 882795692287361060) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 8265060165114212745244) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 909811794976522266) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526599) (lf 7305676342096147333132) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539297) (lf 101166881570864) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1044946176036126768) (lf 1335429)) (node (lf 819750800901554310) (lf 8043600165833586163756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 1130512369127571492) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 999903580276899852) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 253969) (lf 981879282806915079) (lf 7969885260326791331908) (lf 253969)) (node (lf 16040452267) (lf 1008906379203444790) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 111058526797898) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1071957876451164182) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 1026930672914841672) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 101166210138120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 891813892027105312) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 14630469718) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 16844980232) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (node (lf 3260741) (lf 882806693175001126) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 130854635896942) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8412616112101741101100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 138001058709546) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 6125012668180596998164) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 102263910383674) (lf 999910174259544138) (lf 1695883)) (node (lf 97318457409680) (lf 981886980462428218) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 720652908340805640) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248886969) (lf 855775199000576026) (lf 17248886969) (lf 17248886969))) (node (node (lf 50029725442067) (lf 112162400469046) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575917) (lf 8412697194487219961932) (lf 4362575917) (lf 4362575917)) (node (lf 14832853149) (lf 96762392346632) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1044957170078826528) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 6862963500321660567580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 1130534357749841932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382180388) (lf 6125012663782550487052) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211601) (lf 891803991053746214) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 1105984) (lf 1071967774337515594) (lf 1368199)) (node (lf 26941055082509) (lf 94565114232876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 96764875636784) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1071961174851829780) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 109958276907019) (lf 3288604689) (lf 3288604689)) (node (lf 12416606373) (lf 1008922871206674496) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151126) (lf 738672804676943880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056413) (lf 882806692369694746) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 126456320278586) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 8412724220483030745172) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 12751339528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 1044931881579446308) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 900805692213428252) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 137998776270870) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 1044925282898968588) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 1044931881982099498) (lf 3391835) (lf 3391835)))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 108864402489414) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 900819986804178998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 138002266832970) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 6494001593950499291158) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 1026940568519524363) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 125351439925312) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 792721498568917000) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 6493992592248802672672) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 125357748158536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8338874188302428700867) (lf 1035947768177016922) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 122052099571720) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 999889283538616356) (lf 3424567) (lf 3424567))) (node (node (lf 6778363941) (lf 8265096193911231774748) (lf 6778363941) (lf 6778363941)) (node (lf 118760746303684) (lf 1130493677161185312) (lf 118760746303684) (lf 118760746303684)) (node (lf 135805726941351) (lf 8191120057635816423436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457381) (lf 1071957878195994672) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 999903582692818992) (lf 548869)) (node (lf 15369347237) (lf 1008892084881113116) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 1130512368859136032) (lf 50032947060803) (lf 50032947060803)) (node (lf 8781695141208057757862) (lf 7453277316283856453644) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552868493) (lf 981870486713761803) (lf 127556906369098) (lf 112711552868493)) (node (lf 3288719399) (lf 954863182332723254) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 16846225598) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 1044926383081701398) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 125351439925259) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8412634141893413404744) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 972865486348091400) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3482023) (lf 7305658338692754096160) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230805) (lf 119860458373196) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 137998775795720) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212121) (lf 1071975465952673800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 1071984265669754916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3391859) (lf 1044953872617635888) (lf 1204363)) (node (lf 3288653861) (lf 918828887084367916) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 1130500274633703462) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 891789697402585100) (lf 1941613) (lf 1941613))) (node (node (lf 385031) (lf 94565113888779) (lf 8191327254005001420868) (lf 385031)) (node (lf 3288719405) (lf 1008908577555349562) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 122053643190352) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 127556100734998) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836371475) (lf 109962706092076) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015911276715) (lf 8486511190180933402696) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869853) (lf 972868784883023880) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 972881983854805024) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 1130484879725854732) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 127556503666756) (lf 11074117765)) (node (lf 783720904639398026) (lf 8412634126500250615852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 138000118448170) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960551) (lf 6125039689778361270292) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695903) (lf 119852807749643) (lf 127557845057616) (lf 1695903)) (node (lf 3691405347) (lf 981894675969933376) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573217476) (lf 972854491231649800) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753998905528) (lf 7231889373497756303386) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 85232590957989897477251082) (lf 125356540198966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 860289795624386718) (lf 1008918473831350348) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832803997) (lf 12752191496) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 747687703466000420) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 8264916049926136627228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 1130488178931875862) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132933) (lf 7231817308207136849932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 999890383050244134) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 14228185172) (lf 999917876880851032) (lf 106507)) (node (lf 97318390292621) (lf 1026915280154820652) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1130534360165761072) (lf 5302214727) (lf 5302214727)) (node (lf 202317522370640) (lf 972858889278717972) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11879587985) (lf 112157300195339) (lf 11879587985) (lf 11879587985)) (node (lf 12349489300) (lf 123151745466432) (lf 12349489300) (lf 12349489300)) (node (lf 53332287332425) (lf 882787994900283400) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986864223) (lf 104463940059162) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143888236565) (lf 704576) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570650179) (lf 1026940568519524438) (lf 5570650179) (lf 5570650179)) (node (lf 123160269373598) (lf 891820483057057800) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162411) (lf 1071957877390688292) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 1035913683047809052) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 1130494776270176282) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643239) (lf 7453232280287582666764) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178845) (lf 127556100898858) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 882802289357127728) (lf 548875)) (node (lf 1368103) (lf 981870487788011548) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1130534359092019232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15638257893) (lf 909828289194442764) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552966797) (lf 819749693805658123) (lf 130854635290704) (lf 112711552966797)) (node (lf 7449468967) (lf 954863183674900534) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 138001863278660) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 1044931880639922198) (lf 2056371) (lf 2056371))) (node (node (lf 10182981046450943836164) (lf 10469507100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 8043735289215570313288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 104464610787336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 828759099197227040) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 13691076684) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 137999849668616) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345441441) (lf 5534689831825006821388) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473729) (lf 828759099599880230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3187075) (lf 107764891713604) (lf 1597587)) (node (lf 162730942447652) (lf 1026915279751872556) (lf 162730942447652) (lf 162730942447652)) (node (lf 42336231399437) (lf 1130511269750145062) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 7969903243938975268876) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187979) (lf 100062672109579) (lf 127556637032518) (lf 1187979)) (node (lf 4362477613) (lf 8486421110491804434490) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726246480931749908) (lf 127558247948382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 6051252716781923729434) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 119858310889516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998078634) (lf 8265096220299510841420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 101166478606344) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 7969876233336327274528) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 125359358771296) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 1130494775330652172) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 972881984257458214) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 1105931) (lf 972886383511928902) (lf 13221798021)) (node (lf 1417261) (lf 8043735273822407524396) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 101166881873968) (lf 130305886822541) (lf 130305886822541)) (node (lf 909391) (lf 1044926382947483668) (lf 909391) (lf 909391))) (node (node (lf 1140957193) (lf 7114063883) (lf 1044957173836922968) (lf 1140957193)) (node (lf 1466531) (lf 981896874993221696) (lf 1466531) (lf 1466531)) (node (lf 990910679573102740) (lf 720657306387382280) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056379) (lf 7969759136447480545306) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 109963645616186) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015575691422) (lf 1008922871206690900) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338139) (lf 12348686344) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 1044928583044513828) (lf 3490077) (lf 3490077))) (node (node (lf 123705863938193) (lf 7527091322972686172188) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 1130496975025029142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062977070778040516) (lf 6051252709085342334988) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3424599) (lf 8781623047872106397734) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155211) (lf 15033171979) (lf 130857454469230) (lf 1155211)) (node (lf 130303739125901) (lf 8264979114614571089974) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 138002266783818) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 6125039690877872898070) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 119855827861590) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1008926169741606976) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 127553415331848) (lf 123709622493385) (lf 123709622493385)) (node (lf 25636487262) (lf 891797393983979546) (lf 25636487262) (lf 25636487262))) (node (node (lf 15944730714125) (lf 15435874368) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1035951066443415638) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 108857020432392) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 127556100849700) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 138001461231642) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 828755799320117260) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408225) (lf 882806693846089776) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7969885249331675054128) (lf 1106053)) (node (lf 127005338427555) (lf 1035913683316555804) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 138001058660388) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108541542600) (lf 909831587729326092) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980976582794) (lf 900814492802809900) (lf 127558248546398) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 8486484158687564480566) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1130525565549002822) (lf 14698586323) (lf 14698586323)) (node (lf 1126035161941164210) (lf 891813891356016662) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525670547) (lf 10469687324) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 954873079279550536) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675162) (lf 972867685371379720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 8191147090228696973344) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342723) (lf 138001863180296) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564941984) (lf 6124985642184786214924) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178821) (lf 1044931881713664038) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 118760007991384) (lf 1409359877)) (node (lf 58827831877675) (lf 900814489246040108) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162573) (lf 1130525563401519142) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 8781650055176219508748) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 102260353220619) (lf 8781623065464292442182) (lf 1695889)) (node (lf 97318457409680) (lf 954865382698156090) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 138004683096174) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577798329) (lf 7305631313796454940698) (lf 16577798329) (lf 16577798329))) (node (node (lf 100066162565254) (lf 102266795671606) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362575931) (lf 981896874993303628) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 882802288551657480) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 127554086895648) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 15301689444) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 1130512367516958732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426180) (lf 7305586270103599759372) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457357) (lf 7305793449980110340134) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 11543863340) (lf 111063023091786) (lf 319495)) (node (lf 33538124898341) (lf 954857686116761644) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097464460) (lf 1130511270421233712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040902830) (lf 101165002522644) (lf 16040902830) (lf 16040902830))) (node (node (lf 2214731785) (lf 981894679258415176) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 112157300195392) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 81369229328392) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711431637323710524) (lf 855780696558796826) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120409073901723) (lf 119859250413626) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187618913386528) (lf 8412697198885266473044) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087639) (lf 130854232637448) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821505680) (lf 837755296893321244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486430125394151096454) (lf 1130511268676403222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062977070777794724) (lf 7305631306099873546252) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3277145) (lf 828759099868315690) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155085) (lf 15435874315) (lf 999906882167226436) (lf 1155085)) (node (lf 130303739076749) (lf 1008906378532094006) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 138004682702958) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 855774099220496406) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 7114244107) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1026943867054456896) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866671304) (lf 909811792090447880) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195139) (lf 8781623041275036631066) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 13422477384) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235342531) (lf 1008926170412744794) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 1071965570347876360) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 891802891542118436) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 918820093004709916) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 1130514567479771162) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 972878686393663536) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 972874282441506864) (lf 1597573)) (node (lf 1035923583015338118) (lf 8264961094718503436332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300426) (lf 1130514568150859812) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164705535475754) (lf 127556100653068) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647185) (lf 981879282806915083) (lf 1044943978355015748) (lf 647185)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 138002265931850) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 891817189890899990) (lf 974951) (lf 974951))) (node (node (lf 14295474325) (lf 126454307012636) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272303001642) (lf 1035937872303800392) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1810525) (lf 104464745021448) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 15033172054) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 138003205521416) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 855765302456254476) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 891820490707484740) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 900814490588217388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 138001461362730) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 6272586620770541846548) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 109955995140107) (lf 8191327257303536304202) (lf 1302663)) (node (lf 11879694480) (lf 1008908578226700346) (lf 11879694480) (lf 11879694480)) (node (lf 121510599237829) (lf 765688905285599240) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248755897) (lf 7305658335394219212826) (lf 17248755897) (lf 17248755897))) (node (node (lf 50031738724379) (lf 116560447045686) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 8486484170782192386124) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 972874282441244680) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 1071984265401319456) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 774704902110019612) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 1130485979774369812) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425541) (lf 6272586616372495335436) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 7969885243834116915238) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 524299) (lf 118759604551760) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 8265123224305089069100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 138000521101360) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 891794095449096212) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436088337) (lf 109960491778120) (lf 5436088337) (lf 5436088337)) (node (lf 12416606357) (lf 1026937269984591936) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 747680004065902600) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 12483117114) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 8486511196778003169364) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 118760007204872) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 104465954013220) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 918820090991345692) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1130525562327777302) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 828753600296828940) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440987) (lf 127555698245674) (lf 3440987) (lf 3440987)))) (node (node (node (lf 81000834017446539126980612) (lf 85766202163211) (lf 972886383914582086) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 7822338321638029361206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 12751642704) (lf 5436465225) (lf 5436465225)) (node (lf 679987) (lf 828753600967917590) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 119853881704459) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 126450951569472) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 101165807435784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7305649331493499338784) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 126457259802696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1026943867457142880) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 15569911816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 127554355331108) (lf 3359035) (lf 3359035))) (node (node (lf 11611185315) (lf 8412670146501176623132) (lf 11611185315) (lf 11611185315)) (node (lf 127556839325892) (lf 1130494776672829472) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407143297191) (lf 1044928581433901068) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 891817191635730480) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p33859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30365e98c7300aa11c40564bfd85f20872004c6db053e01bc5d2827b11421b3400e802d006246c460b80b3018e066c0dd81ad012a0244211842502ca00240db8c0e801300b48d881dd0db60a7c5d2827b00d60a348c1805500122e6c5f58c6118b603d423884ff0c36103c8de81448e8f205c3a34b9b845a09445cd86f9851a01ac366846b0c36298c11e87690df21c8c05680dd17c613fc6064009982a2f945fe8c21183e03d406e8008982f0a7c367835105f2305c628822d1725460e36d829f174a09ec3678c7706a20be41838bd298ef00b48d880310d9a031c0dd81b708462f445e58bc717b62f7c128861b09fe298a607cc0f179d308e17c82e49837306c5c683e51839303e6008c3b17d2312462280dd051201a407a800988e213fc0044ba58d9e07bc12648a1869631dc37ac6cf05f20d221a5c34b184630e41148ba486971bd4450827118ce0d2c02e829f03ce460c10e4bbd834604a2380c18323711bd637a80b9239d1bd65de88a12392470c60780d1052a019c8e58c4d0e02473c05f81bb036e06cc65a8be117f605a407a8055232e46848d980ad051630e410e82ef02521cdc39c86f50df21d4c3a181c90a9e05128e7c8a123824722652c6cf06991c0645091c9052a1b3c1a68bbd114247248e18c0f005a46c45fd81692396313436d827f03ce30e41458057006203448d080670d9a031c0dd81b7084632d45f08ca5232e03d427f8700a39b20c43a151cb977a22848e491c3181e03448d0829500ce093c36786cd04ca0934611802d006200fc8d88bfb02d201ec38a86f50e820d3406381bb036e108c65a8be1194a03d427f8144a3931b6c367827d050201cc14d91c6a31702cc8c551c783d209328e2c82f0f3d1ebe2308059034a02b439087250dea1bf43dd87a3091615341e44701828a02b43a188310e4500260a287430e8e1be438087230f5e02b4004840aa38706b48e0c6cf237f0a541a648a1914231da8dec747102e1eba8ddc753039146ce07a8055236546e636786cd236f01c40af51b58d9e06b41a651b38e421c8c39286f50df21bf43a987430e7607240a2854d025546c60d99188a35703dc098517f8e7a205c3af48a1a2fe22848d68c4d0dba1b3c1a680b3017206cc0d682b718ce094412a8c23177a0b8c0238193012145fe8c982f922fd46060e3810d178b1d54511c8310e5d228645086cf23020d32450d1ab0d9a228444e8bc5235a313405981bb036e06cc0d68cb517c22fec07a8a23194a44d464d84d914b146be4218824a35b1b3c8d2c0732349446603a9118a3571b7436c81bb035a32d42ab854f0b2e296a8d4c845234f20dc406476185f604c2394c0e505751c0e3b080ad0e061ca28cec6cf0d9a46728d2c29b04912f165e28bfb03462f8463b86cf05f60d225e2d1a1181e066c050809d0d9e1b34038815f02c606040b2818301d62f145de803d00f6468e38c86fd0e6204328d0c19b0d9e1b340ce819f17f62f848cfc071233b03fc0b1519b905e1c82511cbfb181e466c8cb80690d9e1b3427f8a63144608e40a287430df21c8c05680df1959466e0b2816702d22f145de9199808a02428cbc6cd08da11a48cacc9b226a32928c9c6cf0691464602e829f231f079c10e518d80ba0a7c0f3821e903f212433487078e0e207a8c5c0b50699462636786cd230f01c40b1518588f215b28c1c2f918ed460614f917f852a319c1a5cc3904562e921a4c34b018a0d228bec3a322f7151426341f383e207cc34b517989e645de30986c2a2eb1e241aa51738f1a0d4a8b8c2cb05cd45be0dd9161069945b6356916b862e1b1a8acc2cb22b145a63c88354a2b3042c8ac5167a23a00ca384c7090f1145960f480470419458e35186ec8ef71e24421877aa2c303242b5515f8afe1f1c41b87eea2bb03241a7515b8a761b928acc31705cd1f2641687c8a2af012c10651558f8a1f6e42187daa2a7039c15b51518d9e0cc419982d9048d453e2a48085039e06528a6c1f7053a091a8a5c299048d45262a2863d075a11428a3c4f10de21b0a8a2c6e90cce21044218818a287173c37184c6a2831a8c178513f8d36138c24784a8a27b006c01783b6a27707ac0f48334a2730cc419a913780e607a414d8246a1ff0dcc87f513580ea11cc1b98422866b1b3c19a5133816602dc2b4513188f206e42b2512f816e031c0e9512d87ce35d2895c05f07a900060038005000211841f384d5079204ac3d29129902e1cf2893c3d7224b17942f78696a2470b341725121817a030c019511f8dae1fec4168838a23b07ac0f68696a237017c23983d4a23311d4211511780be1b0c35583dca22b11f4065511381fa1282888c54108ad443e0d78564a21b1aac364510b81ee048a0edc54108b507560ed80b303a9442627a86caa20f190437251058c2e1aac36386d90d2d440e07382bea2030a5c32e50ff80ea11cc20d4567973613fc5d045638ace031c2b150fd8dae0d4c41a88370f1543ee1058203006543e62a486e4a1ef1494204862d21eb140436b87db21e7210c41950f1853a0922877c1ef04891fe641b87f8a1db1904875c5410dc943a629284090a0d439e2908502a1cb210c42050e3820e0572870c6910d0e182430182a10439437e24c849b0065437631a82b30cd9436e1628337063d4366290854d0926140286bc2b30c6a097a117c213045d) (ReplayFast.packedGroup 6 0x1c945e0882f105632d43a9873b04aa04b48cb8c02a3e70a1462a415f82ca32c40d9819b018e0314029815f231e2f04056828d0cb6322a5e0cbc324c206a40cd80530e421c94417882b0ea61cec094812d01da2f048cbc55103912f065d592111781463e0d48cb781ae036c605415f82ca06a465a824f02bd32d60678cb1178649840d9819b018e02fc029807b24961c6438b83df105620c439d8723025a02b426c828d18f6322c2ff83da996306d40d98c82993317fc32f4bc3978606d4177926b186e48ac624813b17da031c06280bf01721b3410e8cb1006249b42118cb50c36328a5e1d26b03662f0c6164c398cb630e2625c6cd23e52f0e06380c51786310e238865b232d2f0e91592610366310c3d187a51056205c392873d187e2f0c1468c8b24da321a621cc4305de06cc06380c5017e02e4366821d0062108c63e4c43a4560bbc930813b17da031405f80531932186c1118c4b0bb217cc8d68c429937031405f918e99330bbc93080c5017e014c11185d9235a326464d85f3196d32662ff926d193149c61f283caa4df176410f526d818e03142f6865e9717035c5c58c02a4d7498c0d9926984563152933c471232d499605982bea4c702cc06282bea4c32e6c0d98bd4a3d31b34234846d17b644d45ec4bc3836606a460280d7036a320c0cd80530d9a47a45e180ed0256136463d913518fa01b423480aca3d306cc0d48c0501ae06d4641819b00a648445da8067015a11a4231846d23d231f292fd1cf0e891fa607b82e68edb1fa43b64c158d9e305461d91c780e6471a926c1e92499497602d81b902651e6e415879a8f4f1e1c3d3525b8506496607282bea4af01bc36782670491495614b865aa3b3476405652538e4602b2928c03700a6035c0b38063249f1cbc086522b80e648aa926c6cf00e60994125524b80a6033c03d8063249347dc38c524781ea04a2922c52109261534281522780ba489a921c1b3237d08ee035823a82bf01c436e86cd0d9e0a4c15b80b301ca057c8c480f90331490619e923f855e0d6a91ec33706a548ae367922aa47721143c0c8370f0148be02980d7033e071c0949175a39e1d5a5f6cbed173645d434786830d9e48bc1878311036648e614f834c8e3f1f0c3c3871ea46f1db43f4871ca46b0a4c15f523397ca48c60728271056d477603780e504e247725f6cbed245f0c5c8ba522d83f60baa915c1ef05320932914c2930439305e0568c1700c52f8632d8be0a44f0a4c8c751758d9e45d44af5225a3ea309a8bad17512e1488e42287dd906e1f72910c2b506a545d619b894b058a0c843c28795109a458c36689ad0aae26923bfd20f0efe210c8ba521f97de2e6c5ea521d8fa21fcc42547c7906e1f1a90dc24d187d1c261a987090efd486635085510dd9485603886cf2429485e0d98350a42b092c124802d018a4622380c1a90e012e6e0d88b9aa42301c436686cf2421484e03886cd0d9e00d401b8bb51786484607c818502c1483e1628320a333038c8cc520d841a0baa397c72f10621c325c4cbe90c362fda2b3c5671711303e23e8568974b01546248c43174a069c60751f388da11a48f9520b8d9e06dc17d8350a41306cc1a65207845a30428d9c2a30cb51d8602d81b70ec132968d982a3194a031c32d4ca5a3660a8c6524be397c62f1c0ce8bc8a40b066c600819d033e2fa45cd8bcea3670a948d94767905e1d9a901c0c701920d328d9c8a123ea08ac8d952018d9a311489a8c42a3ff20ac3ae51fd844e08ac5c651fb836e0bec09b51f98eae47de415870e826f016c09b51f5801247d44504c778d9e0194034806b17ce30940d98c76a3eb198c61a51f3986644d461851f180aa02b48e8812ea3db03ac07a91eca3df210c3bf51eda3622f9a8f5c0c706a147a6366913519292e2e06e80d917152f8e0cf81a317c5479e61985dd192147964188716a1e71b345f38bf70bba44d45f948258d021b5c8798824a3c71bb4420c6d721e621028f0d0e50fed477e64a919d195146be34091af0fed47760238090a3b720c43b4519d88f246728ecc721105e1c528ebc6cf0c922b02382c7a7015a1c1439546fd8dfa475639280aca3a720ac3d151c98d9e1a3c3418311069146b61b184d9079d4676366856c992f17741e54c77a3120a6c628c02d0499304e3808c02981b1b34235846f17fb316c89a8c58973701c48ce46f9a26a325a004c009239246b445086f9173630f25d2c0eb01ea46c45f44b9b9142002437c829f0d9e01ac5cd8349069a0bbc183819b037606cc6064b9b9142002462886f9a39246b414f805d0dba1b3c36682f9236a0d4410e80b9018e066c0dd81b3006207740f3819508462e9437c8c0317d62ecc60a8c3b18c2316c0b484ff04b2271237cc05517fa2e6c37c825104aa2eb25cdc0551736307a5fec6dd032a1b345d88c1317d230046228c4904ba05a427f89c4974b06dc05c91ad18ee2f3a004c29f00ba00240f38bfd053e228436791bd033606ec0db81b306920bbc5d251cba39602b28e7c82b0e752e960378ba5239e31428e8c73b10561c928e7d19b181b2f4c5c98055051203645f68c0d01ea472e3939129025146f614f8ca4a367198c5ce51a1834606945ef519b80d201ac5f4519980de06248cc4c23905e1cda004c009053e01743478c230439460e0568c17a3361c2a607c4d9025d)) (q (ReplayFast.packedGroup 6 0xa8c64087af17ad300e5ff8c0189fe04943678c7d05460d325ffc4770cb52fe63678073053a093401886cd08ee108a5f5c29d0cb51ebe06d83e90f5d04965f581ad024a2fc606d8c8097d732dc0924be58dea30f2395c72b01592f865ef828d18f632646454bdfa45630fa5ecc6cd23292f5e3668c7b190644d427f8c7c97ab30fc1468c8a9783108c5e0836d18f12f36029812a824b498c0924bcb8166031415b4bc989b22f6a5e3c61b08212f06392882b0f460d74018805307ca49bc1e54bbf85de08725d4c6f518e5057e8fb87be824b04940af8c55001249b46324b89873e1752413c4d923e1057e09280c7018a196c004922b0e1e057c092922b2336066c0298bef1916193c056822d0e4a3064413882b19362f5439d82ef248d2e0e39080ac904f306463582ff19351c3e8f98c3e824b031c062865b024905b663285eb18b1049609281b702da1be6645828f185905b609281b7191604940db870f02da320a0dec6f9194505b609281b7037a05b461680c504561e7e1148c1482db06f40af816d0f2f2f9c1158bea837b11c40de815f0336031c05c80530d9a1e5c5f68be70f3e466c5f48b89015a186c89a84230e4a43cc5f9835d06da20ac5f887a324e11e7e0af924d04522f923cbc125035606dc6028471037a066c0298069015a05b4390882f0e2a04940db8069018a02e43678c3f0492495c1278bf9176905b60de816c8ebf1774938416d8172031c3668125036e06ac238819b00a601a4056872310621d0c3b487ab02da108c1ae91350e4a20ac3d1875f17fe302c60383e9192d1d7e09281ab01721b3406381b708e2066c0298069015a1c8c41887430ed21eac0b6841f084a44d4390882f0f76320463d857907d2122a0b6c06908e2066c36686cf180a30b46008b8518fa13fc30d8abd047a103c208831b063a1b9c0b641bd824a06ac65b4125824a031405c86cf179a06f45e7824d03d208a45e541bd824a031c0628be1024a2f34145870f17be47a40de815f178e01a45c1819b018a014c36686cf0ebe2f6c27f861b157a1b9c18d831d17aa46d45e480d7015a1c8c41887430ed21eac11e840f082205b631d801106ce0da4412816d02891d7e0de815f178e01a40cd80c70172014c3669135083e108c5ec8425005e007c1ae836d0bba2f5c01d83e507961e7c3d087a3105e20c441587970dee1c941c88015015a128c07780d7019e2efc5e48ba90312048a387c125037606e45ea41bd818a02e436781dd03c609345e74125837a049405980c504561d7c8da870e8ebf02cc06282bf18a91cf608f84cc8e6f20dc41386808e1f0afc60141bd824a2ffc06291b518590496092870f0ebe06f40928737037630dc62591ed18ee057c5f380d70336031c0628053248e48bc39e8169102e2ebc3939257015a30941468c388ebf049439b80c7018a309c32d91f48e6f1d7c387c2ef23250496616875f024a30b21eac0c7018a196a0dec6cf0e6e0bbc1a48bc1024b1c3c6088c01024a00d401c8bb518324774934412582be2fbc07a8069037e04940de80d7018e02fc05c80530dba1b3436c80630e1620bc379801506ba108c2b18c7d0b360d841b18c7918f60fd41ea4c01818a02e436781dd03c6486a387c6cf05de0d2406b819b02ca30340e4875710561c3c6008c1199020f7c06380bf07d20fbc63d8c7906d60f52606c1bf02be1b3c1778349024a06f43668bc298031b740df815f032a1b3c1778349024a06f42a580d700a6018c01c822b183631525e1c56f0ac52f06367873705de0d24616473781ae057c0cd80b3018a014c5e1875f17ce01a492387370e7a20bc40b87150e4e2f040568c0d182200e41168c27056e496c1278c01175d30360af8be700d2035c05980c50552309c8ee82b7175e093c5fcc03518012f066258bc08ebf057c05980c504561d7c15f8bea8ebf066c11580d700a601a4923873d102e1c9c3af926304522fe2600c16900f52fe60cd80c7018a30540f1828b015a085460685d90cbe319a5e1c1bf02be1b740ca8bc3180201a436e81bf02be0654029819b1802491c114822b0e7620ac3a280f502ca2fe40a284ff183631840dd8c54983703149188c2103763062600c15f018a08ac1148c4097f3059406b815f0336014c3668c01102e1cf43ac9247025a07245fb856f226a158c5f984d917f130060df80d7024a1c4460d8c00988348cc5f54c1b8e4e1b740df815f032a035c0cd80c7018a02e402986cd0d9e00ec60d9135083e111c0478c8d191e09242308c41051602b260dc039018a307c1158c1a98031b740af8195032603140298063045608a46008c1f183748c462d4c01818e031405c86cd226a107c2238c1b24620b8c8e48c5497871b740df815f032a059406b819b018e02e402986cd17ce01a407a92470e6e1cec417882b0e161d140a28bc3186644d420f8447186230d461783e90076018a5e1c4ff178330dc0dd8c2c82bf06cc9358c2d24c206a40da80c7018a48ac6588b8b1886057a5c5c6dd0db201ac0368c01240213642cb8c470af223ca0afd22b036630fc0d99213231e32c45e192610366066c06380c5017e02e402986cd0d9e057c0b0802d005e03ac21181290e7a205c39387a5015a0a3410f8c7d191617642ff91ad18f5057e0d4815f171606cc0af91f302ca32c45e192610352066c02980ad0e42) (ReplayFast.packedGroup 6 0x107e03a841e8e4304f403480530d9a2ebc39081bd190630b463d81a5226a31f492a86f9189a02b439188310e861eac5f18be4837b1b34231845f03791c865d7813d00d2014c36680bd019211746418b8518f6069489a847b18fa1be462680ad0e421c8c41788310e2a1d0c3b487ab17ca001c008801306ce0da40a4814506761d7c61f831d0c3608f420786e70c7610a4412475f8d9e1d7c1248bb5049e10b403f4be5978e102c61f842d0ebe2ed25f1c6cd226a31f409e80690dba1b6c1ae801106c2051463c822902ca321c60c83f70b96013c8ee845707712ebe09e86cd0d161a0c1e08baf24aa18346168bd718992ebe1e0813d0d9a1a2c3418c83185a06945d78c4d0c1a2f5e2ee864916f92ebe0648461027a01a4029847718fa0d8c5d78bb7984230ba5d7c7a10f4620c441587ab0e4a102c056842d05162ed43af8c3e9757014c5d54bad816e076209ec1250d9e04f406c80db190246fc62f46fd815a4744095413d8dfa1b34092813d0ad92eae031800707912b0609d86cf033a2f8c6028ab1860e0d42557c0e519311d76366840780ea108a11fc22b186104f609280c90d9e1bf423c813d192d05061158c34827b049406486cf027a0d34640413d8dfa11f4626813d080e00243318c54827b1bf423a8407027a31f437a8c6e827b050437e847d189a04f414680b7019201a4367861b047e192c560423f8bb230bc3d082bb1062093c3b4823e82831bf423a80c9024a1b3c620845d00d21bf423e8c4d027a0a340298141015a1c9441587a31759101e37e813d08ea032409286cf080e310437e847d0d0611e4345860d189a032409286cf0c362b042ee8c8c880f1bf423e8c4d027a0a3423a845d019201a409280530d9e0504056872510561e8c3ae8c8f03c617746178215191631f209ec6fd08fa04f4203922b001230fa203c6fd08fa04f4626847508f2117434586830c1a3054203814123ae17743318c26880f101c38bc289051e309a09ec13d24562f9461f413d8dfa11f4626847508f2117403480530d161a0c306871718162abc09e875f187e30948e1828f17ae4814382413d976a04f48e1819d17552abe36e86db00ee10b422b86cf1562194c55747178dfa11740648069024a1b3c0a0813f176e1c5c09e875f069a30fa09ec6fd08fa313423a845d176204f45d74bb78dfa11f4626847508ba3114619813d851e04f238bc035085a01f438b88310f7a2eda64cc05d0526032a638c46517522f62608c47524aa3042625c3ef0915310e03a86cd08460db4012841f0db60a4c06580e503b530de1508c98983f47e40e54c1d8526196a0b6c655045605b2606c0b701920aea605d1e723ad300e23e8ba8901b203441b8bc3908a1ba25dbc6cd07d22f0c2454bad8c9630ba203cc0300d204943668407184e2eb4064856c975b01cc367824d03d2481a203c053015a1c9441587a30bba30bc606413d80e601a402980ad0dfa04943678291249a1d7c124824d049e077409e919d19221c8c41886f70e4220bc38a806900a630745db8039080d04f60348053015a1c8c41886f70e4220bc38a8bad007208a46198baf06c604f25d6c72310621bdc390882f0e2a01a40298c1f175a0d8c01a813d827a01ea5ebc5dd185e311a5d4c2a10cb5285e23e92548ebf0a4492b46fd8dfa320c3af8ba9186d1d7e37e875f0f5f04948e0475f84563182203cc7700f6101c09ec13d00291bf63d7875f0dfa035c06d8c811816002237ec6fd0f5e310c3af8c4d051a499c0d2806900a602b43908725105e20ac3dd87a3189600245eb8a171901312e3d7926700d2069437e8c430ebe31341468053015a1c9441587a30e4220bc3dd82931946320437a8c70983702dc15f475f98961d7c06c80db19020a5462f475f8f5e310c6258c4d00ea1b34064842306da0d74141913524ce06940348053015a1c9441587a30ebe0a546038c1b0bba48923afc7af189a014c5eb8c2d0ebe31e2625cc4b1963035c06c80db1902317c605d1c31815312e3d7926700d2069437e8c4d051a014c056872510561d743d18721105e1eec3668c43226a312c651c6cd226a04943678a17192f0d3463d4c4b98963252647c1250d9e32361a68c2c99170bbc1a84c4b851a049402986cf186a32040f185dd06a20bbc10a4a1780a60fa403a86cd0aae153c1e4848b06ba109421046fd824a1b3c37e922b247230fa37ec6fd142e0a6c1488bbba4d230b250bc6fd0f5e313462181250d9e2eec50b834d0df1285e36680750d9e09340188421084a07a4124824f0d0644d4345860d24ce06940348053015a1c84417871518ee312c04786490c96475c09f8a16989b228464546fd8d9a310c89a87af24ce06940348053189a309461f828f191e2eec37e8c8c991f30fc14a8c14991b1cec09286cf06a20bbc5d28bcf241630f25ddc0d9019e036c6238c5f24ae2eea63bc03500fd312e5d782291759310e27f8c4318fa0a7c14a8c02988713fc09286cf18830d3463e4c2f88be014c1b18c2e9873014c617c3e9079530862ec86569837014c23686fd18352ece06c80cf1765306e02987a307960f94617822b18ad305661d822b1849304661a8c0d8456317a603cc3104563162601cc5b180308ac61947af8f5e30041518c8298030494367834d19051ebe03486cd180201d423b841f084610941ae8c030506))) (q (q (ReplayFast.packedGroup 6 0x174112422180ba088210fc05d043d088e02e8222849b01cc126424580e60912123c073048d09260398248970f01cc877424b80e6092a198c6cf0661145e36685168a331b3428c451b8d9a146a28ac6cd0a290f5e02f83d68273016c09c409380de024a048c06f0121025e03780968267016c09943338d9e0cca197c6cf065d2e1603890e282bb01c40ae415b80e2056a0b0c07102c11476366851c87b3017c1ec43db80be0f6a560c37322352ae60928ba0956304945cf48a1824a2e72413c125173120960928b968f6304945c747af824a2e323d5c125170d1e8e31e86e48f3f06ac3cbc05b23551dd607b813580b604d23afc8210ee91d0607181d08263016c0d581308e77190413d47338c821142393c5cb07710f7602f83dc8e4b06bc2b647238f0e1ec2390c34b0d9e0a5438bd26506991c3e41787408e0b03b409446f9824a2e4a37ac1ab01951b9e0f3820c885702cc05b856c885304945d1442380e643c2207c29d0cbd0da623c860c86cf04945c840ad8e4e02b21a5c12517290c1e8ec807e8473495405b816d852e0afa0b1c10d027b205c399412582da04f409291bc827b04f403a81250d9a1b3c1838163005e108c064834a827b05b409286cf247204f45f6823902da0d2c14d82a306d2228460a861b18010d2e3678125069a05b2183c34b04731ebc0b6c13d024a014c36686cf04722fbc62a921f00e22e6c0b18367005a00bc075840f18fa44d42118c7b0192117423b847502da09345ea8c4d190601ac0d383070159103e09e921f17de1b343678071024a058c0758021005a08e41b38bed00da103c616922b187e1c3c30d8c4d054210ac21481a71806320a214c053085202b2215c45d08ce30dc63d442980a61c94415873b177e04a2207c23924d10c1e029872510561cec3318bdd060e32a21b4cc5b1876186c6334367824a035c06c8c1317650d2e09e8796847304f45f6812500a61b34367823917de487c626807102c6484c017834b00d60a3430d8c7d226a108c63d845d08ea32c46408c8307d2069c60b434b82da0a4461f431b816e08fe06482be847304f409286dd0d9a1b3c14b8cb117de320403891b902c6008407c823f027a487c5f7921300a6117423b847d08f631f46418c7b06c608e211fc23f01950c1e26c812a847f0394073819884730fa426c8063079206f68e2870a82db04f409286cd0d9e2fbc61f807118a2058a0a0c05300da1c14617413d827a036406d8c5f0f5e2fc409ec16d028204f409286cd037a325489a8c9f08d2477a0dec14108ba2ea409e846708da327c6088ca882db050409e86cd195a11bc2358c95226a327a0a0c31b02da08fc0a080090471050611f82a3027a0494367835102da050414281bd05de01a461a830717522f74215836901ea068c413423f827a32020a0c141245604f462341bd845605b20a0c16d027a05020b6c13d0636317a09ec31b024a04f422e846108be06f4638816d233a118411f416d8d9a2ff209ec31b02da0d9c004813d047308ac912413d84720c6c0b6836700120d2c60386f900d204940298c27027a02b40d2919d18c104f639188310f5604f461d829b0f3d04f6366913518b604f4034861b178e103c1b0848518ae31941fb8b2486cf1c5c1b3816d84720494367816d05460d443738ba905f210a2373c31b0dce1bd48d946e798b211ec8d9416d847205b45d4847b18f505b611c86e70dea0c6c0b68c2c8deb11ec11f46e78636316423d8c3702da309a11cc31b027a1b343458683078208e43738009069618343318bd7184d1b9e11c831b0dcd08e611c91b304722ea437a47178636315211cc31b0ebe08e400486e798aa0d9e3318c4c84731d7c06481250d9e11f411c8c051562468211cc47708fa1d7c91580c907d20c6c09e812500a61b3436786e706a20bbc17c83070e2e0d9c142882516d608e455c436787d201a402980ad0e4a20ac3d1873b06ce31cc3908bc8904b318426c8bd08e2f0f046248c45179e0d8c5d284d90e7e1e9c1e446e788ee032418d806900a61b9c5ef875e8df31be438b834a8ebf049406486cf069a1bd2390c06900a602b4392882b0f462eda37ac31b17751b9e8f98bb501590c6e092872105260c6c22e86e70cb6499c626846b0d9a32a464f8c430ad11b9e22e86cd08c2119422f81bd17b215a461b8c4319210c6e3908293024a1b3c1a6831a885711ec64a436988fa32a218dcc810e420a4c09286cd17c60c6c56091c30ada301218dc31b0e42049414986cf06a20c1c17786f517c648ac215875e863704941b4831b1906467463d431b80d2014c5f1872105260da45f080ad0e4620c43d5922b027a1b3436786e7170a30fc6268c7b226a0c6c63e436997c61c84149922b00ba04f403480530d9a1b9c5ea80ad0e4620c43d58c3f189a0da463e807517811b9e5f18c1d0e4110ae0348053187a0a34056872510561cec9238bd2885311ec636436986c62f1a1b3c3c900220d8c0978bda863b2ddc2a88b6a8637186c5f28abd081e0d9c1b4831d06361b9c214842b104930160d28c8297c702dc91a8720976b3084392882b0f4630bc63e47218f5e1c823afc65b18991c86640875f185a1c8409286cd0ada04f4034847908fa11d463d8c4d18fa17741b18c2f17ca2ebe3d0876990621eaa3afc45d08c2119422f925517b11d0e03982910195) (ReplayFast.packedGroup 6 0x49a69118502a4cf13ac3ec8712a4cb08ac6cb5261806a10b403e4db78bba36da0a1c1a301ea050a92fc295069d49763f88832977b010c5de525b80e60a6c0655257853e0872397c3f1094e018c397810ea4a304148c346fd80aa1bf2926c04f0065492e2d692478d5e1a5a91cc1b101fe04e28ebc47323ad48de3f1884b0fc2202c324861d0cea1ba2603c34d0652301a91ac2750583039404a42b9858202d415c427784ee062417552338a92023c0cc522f8c9619a2914c59f0b71489624784e10955487e2f0921b8fd61fda909c48f2425485e3f8884aa427138490c84ab0f92211a908c53f098d482e07c815aa40f192437552058746133a900c6830dc947d626386910b9d47ce24b917ca3db0a6c1a751e9892e131a8f3c2b506ad477e19b8322a3b311f432e51d786e60f5a8e8c5b7077f1fec40743b5876a007c1df51c98ef2470e383866ca383012422391bd86da0eda8ddc6c30d0a17428dcc6930ba946d63e68832a35b1bc437251ab8a72125c2644c958c5632528d0c7c70ff216dc33d84a88a13155c284514b8c52452a8cec4970999466e10382eaa32f0b34175519582a6065a8c9c7c90951463e3bc880b0c4545e616582e8a2eb200c3b7514d875a17528a5c6490c41450e29e911aa273200c3d9512d8f8e1544893c7ef0afd446e0a98516a22b0e9c8a150f38b5600ca878c54f0a0943be3e484aaa1c70a6c1a650d7856a19b2712c487087b18cc21e4e09823a133265bc5ab0b5200ca0bec52d02f932d640187e69963125c28a4c918a463242656c1cf039a032a654c11f05d5328e1598260993f0b341974c9983d2091a64bc06d00ce325a64ac06d00d6325264bc487087905f60348067067e07140be4c958b42188a192c2c5064932462488506991f0a6c1959216991b1edc3a64c8b80da11ac3d44c8780de038c0654c838a76146a640c36b07ea44aa63ec0490125076e20f840706da076a63dc0db019e03647044c7988f206a4630850f039e159263bc17100f531ce2a1819898e300ec1f283cb18df06f40314c6d9c6617747124c67836203fc0ad4c658c821162630c50f1709166605b80b50cb5164e2cc86e10b25317e08282cd02b5316e07c81a90302056a62cc20d059e0b9a421c28b03c6210a62bc0d5008210d403f4c5182b646dc0838514989b06b40ec4c4b81ee311e0db8132988706ec2b545fb805e03ec07e83dd0beb17d42fd8696988303dc0994c3f89f215b261ec5b10d2d30ee03781969873151c3724c3781ee497261ac37706ea1a5a619c371076d30c616582e4985b11e41ee4c2787ee0f5a612c4630f51308601a83ef086a018c60ed24900f930660dc81388ef71dec1a946f580b61bd260bc0c503a1305614a91029827039c0e88c11818a440a605c5450dc9301e1a6834f05a60cd2602c295057d2fb60dd8bec980715f42454c0186be0f225fec37107752fc623e8bba97df0c24182869697db0a8c88a4be588f20f6a5f1c15f09152f868fc81c897bf11e48954bdd8a4a43f25edc43500f92f662a284c897af15f40e44bd587ee44aa5e9c2dd0d2d2f4613b86e4979b47bc3f34bc980620ee25e3d11d04192f062bb84d3039245d40954bbf8f5246ea5dec4a7021d2eee151865c976f04ac92f8144976b0dac1ee4bb3859a0cd25d4c31902852e961af83ca974718c43f94ba186d60fdc1dd4b9f8f76122a5cec5cb07752e663e88680971706dc09b4b8386d60eea421c07b246e08f241fc6d70f260d521b8c37106de1a5a41ec04704ee113c04a483b834a1ea23a0c2a3069d0c4e0c4874086170c2c3448312860f019c183483980be449a0a0c467028120de06d8c4a906b152c5c5483181de4942417c067249520b636791388e0b067c382482b833e2f32414c461187120860338c768acf04942b3481787e644b2031c05300c516ee34c85ba828701a40a1407f80ce01fa11ec06b047905160348144829301a40a443cb80b20f2a03dc06700f51036036840c879301641e443cf80b20f3a1e6c0590799051e0348146842b015c10a412f80aa04ba095c055025504b602a812c82530154094440b80da102a03ec06700f902060338080895b1a6c25644b18d3612c2257c69b095d12ae34d84aa882301b420844a98d3612a2408c33d21ad16f634c85bc8b6f1a642db45b98d3216e2403c82d100d1f3e41687ce8efb20b43be4763905a1d8a3fdc82d0ff51fce41b88288f6b20dc3da4771906e1dc23a5c8370e951bee41586fa8fab20ac3ea473190561cc23d4c82f17051bce41786f28f2b20bc3d447938f2a1e4a3c2c7950f091dde3ca87768ecb1e543b247518f2a1d423f8c7f30fe11f8e3f987e28fa31fcc3e847cd8fe61f323dcc7f30f711d3e3f9874e901720844084809904220223dbc8210f6d1ff641087fc9007210c40547eb9086200a3c3c7870fd51f663c387d88f871e1c3e142c9902e0b223ebc8170fad1d6640b87588def20c437b479990621e6236bc83f0dad20ce41e86d6905320d436b47e790661b5a3bcc83b0dad1bfe41c86d68d0320a434045358fce14d2164c7790591005637f80148df71bec00a46f78dee0052379c6f300292e5e07a8b9580aa2ef25c9c05d24512e463559178971f01cc8a64b8d80e6452a20dc075083502660378098812b01bc04a421d80ba087220ec0750839108603a8420844b)) (q (ReplayFast.packedGroup 6 0x4cae1b386e4a62f04946a786c11afd4ac629192b09ef3049402f8d4b1eef1b046ba4125999604941f283ef06fe017c02e933f1f7a0b8c7bac2291eed3dce1ef805f00ba0fa48298f9f173a4c5a092c85919963de42c4812507be017c01280171ee6414499e90429ee7332c42c8f790b12161c278812507be017c02e82e30dca428c7ba83e91f6e08a47b94f7580ba3ee41148f74a147009400b83bb0c7a0eda828c4c31f830eec1db863d1ef53de602f805d214641447e082e304523de2851c3df07d2428a3d1c025002e0eec3d183b6a14701748518fc72196130c5ce82291ef93efe02f805d1f7e4cac7de4e69a15e0fcc85a4ccb9996017c66a8e5f07e6017c7308e630d823952665cccb07d239a466583eb07d2395c3608e6699b346ac2b64ccb80b6332c668934d19b21b0466d534d89aa21a29a5ccd907ce335a9a4c5a10c5616e29a3c5a70ba13dee010801721f2048a645cc8b0e15182e7e282291ef5181e30586850c0d4d0e0cf8eb0a67f4134943c3e520852e76012801717393ade9438eb702de375a943c17102ce3722756c67f0cf2136a2b4c5110ad13506320808f08b534a61a78d5e9a330d8c2054cf183464a1a667c0bf004243e40ae4ccd80ba34a468c82271a8132f665e8ccf197205a46664cbd9d5a32f40b78cf09d5b05c40b38cba90b33ab499f88589a134cf46a548599a124c7c9a188610d820304058805d0c26217415f8859056a3e3a9a2c5290b0133be02d8ceea6873ab499f8d0909be3ab402f886d10c213cc1ff886910ce0dfc247852909521f2c3fe805f07fe0dfc42e80c1016201749a183a510e20afc15a86311f2e350c11485bca687121c43253418076018c1c987990e194b2e31c92caa67b0fa41f7903e9f9718fc3724d09a67a4c7c9a08d0900ba3f2c43090cf0c2621629a0cd091d5a4cf4859c05f1b060fa4859533f891221b299ac48f0951342699a8d091d5a0fcc98f805f10c24cfc42c531f8d5a0c5c98f533f8c261002684cead017e02c40ec886d0afa4cf468453359d5a02c406082bf017e076402e885d10da15f415a8f029ce713547394c7186be31c27c8c05f00ba348c7a2cf45045a3e42995c05f00ba0f9c1f98d22a15b089c1148d3e9d5b4cf499a90c500b642b4756517f8f320e4242cd32b10b142b602f886909aa42b2097c21522fe04ba99ec0c3017e15aa99dc0bf267302c40ec5337a0a217748365335a66a4cdc06180c1017e0d3c2b59038a66f030405f805d00b60c2c356831105a60d3299ac86d09be4cd418b8858a66b21748b1884b0fe215fc15a86d510ba4cce8b1933186a64cbe3c9884ca65b14f40a98192a6374c6c1dd532b842621d2994c0c101620afa993c265056d4c9629e86e4a64735fc7e482291efd4c8643a8861078a21a27a9c22b04523d4a98fc05d00b60b2c188531d845235fa98dc05f00ba4c662d38608a62f017c6a582291ec14c5602f8d4b262708ac7f84bab8e221e941f48baaa6231a4434a81f8a61f06c4099530d86be0f8c1e4530b8a8e131a984c01f004a00ac01890df09954c1e22f842708160e443cd87ac87af11ec1eb53059e3208ac7854bad818e2eb232fc0b7016a197a981c44726030db420d450f8a1e461a97fc1f30439052627f8148a5fb0dec34b52fb8a2243fa97cc28b04292ede0d180f502ce2eda97bc47706f61072656ccad25d14bd640587e0862b04cc18a52f380ba087c01480caa5e31b3c37252e78c6e4b9a977c499077145f6279917ca5db0e2c975c5a10b6d4ba62a18596a5cf0e242db52e5835a496a970c6290a9e4b8433d867725c7203430e52e18a9e18a491b92d6a5bf18c429484e707164682909c52924254b7640d866ca5b71b8c0ca8193008a0252966c5a7259946f62e885cf009e46f28e8c6310c9216848e8861ca5b30b4408c82eaa5af14842a78500a5ab191c2d2861c87571904047827c87370e6c1d58032a5a718e419e81fd055e098a968cf891f42186c7d552cf8ff62072966c6110b9d4b2e0fe85bca593121433352c780ea01c429e8518a3270dfc8c952c580520872961c69505cd4b0687286eaa57f1f3425446818f9a1a0295ec54908ad4aee36b8785241d4a5e03780730c7e4a5a95cc4ef098d4ade371827ca56b01bc0388547023e065a959ce4502d236527aac25904a238027a1c0bd017201d4038856b0a3137666ec82551ea9343e0fe8f431a1e08ac7aa52b1892212aa955c07500e214e495552af804e006409152ad846e10247f052ab892e146a954c6e303294a9e2d085b8a54b178c34b52a390161e0a950c7790ffa16da94fc27d253b02ec05782bea52f081c13f4cb5996a187a75ac8410dd5392634982ea9c8301bc0388dd59c824a5c724816f1ba939067208eb4a537153c2815249806a018c9248820a5331c1c3bc50efa1de1bfa8dad1b50951390672081711b894a5e0b381691b3d4a5614c81ef043d4a4e0248094a52318bc32987f3108a49f2947c1f503ee1a5a946c69703ee0cd2945c1e7043d4a262c5856a984f0dac613528781ea1bf2942c06d08d21ea2941c30502714a060728267012949fe0d9832b02b549f634f86eaa4f7039c93cc1ad019549de0739275835e032a939c47b07b549c6148826503d20912937c631245116ee2d085baa4db013c5fe526b867a0acc87e480f8f92203a637cc6f0791) (q (ReplayFast.packedGroup 6 0x18f487c471d821e4d4c55883810d7a1b921c0c38100b6338c08788250e3a0e047bc8d530b16216238ec3811a9e043c230812500b6338c06080bf00a233fc42780df09121c748e787051a8e0bbc1a7471d80b6338c0cf805d1a3a0144010875723aa0724145816502ce351c3d58d2e8703043c1f486f907be017c02e801700463de499f8fa320c608a41158f631fea2e742e584bf041a09cc66a4211834e1364095410f821e4ca466c410f821e1e8c02f821107024cac1c08d150f4511fe0588025002e024c1db81651ae50e063d1810f0d82084402f805d1f8608ac80c42b7a13e0fbc85742118182440a087c7a3024a017c02e82111e0e11fc789810f056e09c41148efe821f017c01b8dd7019e0e04087871900f6093c15bc0c101620ada087c38100be016c73880ed00ba3c1c01b83df0e6208a40878eff09463ccc5ce8f2d07de3cc21c0c05f1bae016c73880ed00ba3c1c01b80c1017e02c401081651d6e056c18c82291dfe0adc12782651e1a017402f8f0703c60a2c067806707be0144012801704761dac3b686fb0e3a08a44108eff084a0e0479987271e5911fe3d1821100be01741158f0684231e8c02f805d00b60844994847f033e3fdc741447f8f46017c02e847f0f46049406b803707be017c02e805b07de12240e487570e6233a4713822b1d063edc6f28fc29c4f017c02d900d20323a2c6f2cb9d01da35ce251810e99b3017c02e8e6084231e8c092805f00ba05940b882111f7a389c66c91dd1ee9336602f805d08ff40547de42118f46017c02e805b04223a0c9948ff6842300840b280bf024a1e8c1f78d7302ba05c402f83df0162017400b82111f7e37947db8fc3012602449948447089e11fc66c8ce888ff017c413847f0dca4ca406180bf04f62e7425a86f10ad61452108c12502ca1e8c6b9817100be0844994822b1c0911fe01280170a7612fc1db42118f46049499482110162005c04983ef00be111c74042119cf202fc010815b0632017c75f847f04213afe036822b202539e602f8021050e0a2c7ff927f1fb5084605880170122093c0cf80ed01ae017c02892532396476c1158ce90422336411d8fda9ae7059c02f805d1d7e4ca41158ed899d34d3c02f8f9119cf08a47ab47a38f4621a2477c17111dd3366058801704d60242477c0d100f91e8e092805f00b633a46a583df19ce35bc3d18d71102e134c1f68d731ace1af4432805f104e042c06180bf0dca219e66c90a290cb009400b853f1ef51e8e02f8ce71a9613c402f882707be219436086f10a821e8c477486590ce0f7c02f8025002e21941db83871acd38e62e78d038d221332673c05f017e02c442c8d6f19ce07646814ce78af221b2665c0c301821972477c05f1aea110e6b683e11afd049671c844300be04946a58d4907c2353a3d5d27f19e9049671c8ccb00be3ddc09284431c72209402d8ce707c233aa2b3c54b018602fc02d802500421b343d5875d231213642b388ee9c7339e41f78e391996017c82686c1215d3a5612e807e9cf338e42218e7919953a06115900c9cf3017c81f86c1213d39562d385ce9c73110c1f28125104a017402d8e951c723a0417182291cf1110e66583df004a005c22183b709863952412c4d910d1110e2218ccb07be009400b8e55098647f41dd82e3104a1b042e84e998e0e1e4c33486d306a5398e1158f14904b1a2c4124e5f9b2e395e1158d9a9cab395466b8e572652394272bc05d0456393272ace5507d2110c66d86c1199539562218ccb1caa017c3608e629cab017c413844319960f7c012801709860edc412c6bf1049334632585de999f192c93e44439996017c22184c319a239541f48e5688870f7c02e84431a9e3e8c8318b9d04523d8a221cccf07be110c66583e91aaa1be48518cd58d761b92667c05f209a017c7b98d4a88871be41ef8ccb00be1b8425f8ccf08863f0472a4ccf8df212fc3708fc119a1110e37c86e307be009400b8ccb097e0edc370853b199e110c092805b07d23a6482b8ee109b213fc4774ccb824a01749948f7919aa332c72f8d3f1a4e0b8c1138d169cbf397c26888689cbf017c02d8d711cbe33a2665c05f19963efc80b83f3202b08ac80a501780be405c7df4ff784563a2a733c22b1fed398698a8f9e9cbf134c4344cd580be33547338e6107e6397a733c3eb07d2399a66ac05f269633527bcc05f1ef24d5c1f5935987d2417a9abd04f26ab0fcc8265353a0a236141f38d7ea16b427c1f890b4a6a30f941f590a8a0a30fac82848f189b223c2828c3e9218d332e1f583e900ba3f14115901e824b04948288ccaa02f08ac80b534f854a08ac7c85051a0a24c5c02f9329265740541f99016a62f0fa41f59329203d414602e8d1507d20fac1158fc49a2b08ac7df4ccb824a332c02f8f791a2a3efc1718d112652333268acf791a2a0b8c68b805d1a4e4ca41138d3e9a2b3de402e83e71a4a0b8c68a9329044e34f27e0c025002e3f027bdc541076d3de602f8d4b1aa20f9c6a74d399aea0f8c6b64ccd844e34e2412c4c31ef504960928ccb104a354c1719329199920966658859024a3de41ef85870b124c5c1f08025002e4cac41286f920a23522995c05d004a005c3d890511a413dee8fe8f7a904b20948fe86c11ad947f626190a2904b1b94214882526561c8437248258dca20942618b9d23f9) (ReplayFast.packedGroup 6 0x4e0619e8832a6ff148c297852916751bfe297833d0dfd4df62a886e8a6f714bc3bc53798a522752879c5d70ba20ec48795237a6624caa3e8c7f10fa21f343509236a6ef15448f15237891e154491b53758d2620b28dac6af06213e4634d91b49bcb290452a862d26e91bfe1c6862d0d3620cc37f8f910f721fec21f82591bc93c3629e8f0ca5fb0de497e53758ef2202c96a4a478c56291a5a4cb490c7218dc5254b4994ce18ec5a44a478c5e18b452349f1a6ea4ddc4f8852b13f94dde2968533165d4dd629785290a6227d29b9c04701254dc60e2883ea6df007c049536d893e056428b536b8d9e0b4c925536986e611cc20e474b8e961e2a9b3c5a10c56447c2dc536586f2041c8908406a6c71aac3065361816e101a9afc1c5135d4d76350855723c54d6e90b857ea6af031c1a75353838a24829a8c55116cd38262a283af1c114d3e148824ca69b00b4017824d0192101a983c0c5018e4c1a9a5c29b2411449e3ee9126a31f18a48c753458276065299fc4890ccd4c860129320a6571a8c37553218186101a98dc37b080d4c5e3e687fe9e5b3cb433886730c464bd42834f2d8fce463c3ed8f2ca62b0dec1b685cea61f07dc0f485d0a60f09340188406a5f30e949665155836203fc0ae50d9a1b2455455c480f901e12aa976c60f0b4e4a22950c59f0c624a8272ac60f1ca94b8640d8666a59f1a7c32586e8a57349bc33482270bc14a263558602a4ff192c57f527b8c962d92787cff51e1e15e47fc525d8a9e15445a652378952136c1f0857ea457444c34b52298aae4cca912c49123fa324290fc173266547f68aa84a896df155c5b747ed8fb61fb288dc0c503b118962d286530c4944260f485d4a1e3154427081c52432485c9a250b58c1a1814309912aa16713d42c850a38c261812828c04f08b540668a58649202f202c42486eaa02b0ec4809c2090ba940360d480ca8b0b07142c24ff78c621b5a1dfc3bf0b713f7e14882be9fb71a647c84fc3838a05ea7e0c1ef053209327dfc4e709c225da7dbc69f042621b20ebc1a903ad3e4631585a1231d2f060d08bc09cf3010c73c4cd18d3e33425d5c0db17553d561b093069bb33d546ec4f7b81ae07222fdc47b0bf5050606d81409bcb18ac6f24e95807e3a527bcd35121693dde32492e0829306940a44f758c564bb27b9c629246d2f6e06a8bda9e270a5493d4eff835e4a2263bc03d18ed142624985089d7f14848784c978c66325a610c0d5184120be01a882e9a8314fc95c4ced8a7a3c4a663c5391d7d0bd60f882f497f7013c6764bf988be331a2b4c1b50ad12fde0da847e91df00f44774bf38a9235025f4c1ab026516ee31585ba97cf03fc987474183761d0255cc52924491c1602a87049043033c41048278de24422341c0690d9a01b45fb913517e601ac5f4922b17ce2fe45fd868b0d063bfa2b3c6cd0d9e46dc0d9834a817f02fc02f88270d9a030c2b3856d1571143e0da850e98c306d46304b8785322e1a7b1c44b04de3d667838f3101293d1620f841d00620de488d824a9e63007400f824701921072796c67b0a0d3c4e0a985189e1b054c28b869506693c1e05a80b7048e00c420e4d3b88fa0a740654d139a76344c1158f589a77089c1148d3a9dff177430688769dc311e46404ed980da23dc86c88fe914f229c31f89069d7f054c6734eb783ce087246dc4f509e2236c1c688d49d5713c43634e8b8ee20982741c1fd0c7248a2740c293044539e6253811085eb0bd41104e7183ce0882734c2cd0661398623b840e83c7078c97c4d798a4635e2713d05b20de186c7ef4de5871a16ea6ebc6290c6618c45a44d798a6214bc4f94d738a7e1322695c9930a4e2452694c6af07b10ade1f482b69657192c3248b2a9a371abc2d386029a2b0cd4132882c902f34546bf88171b0934568288e6899df4b3c334450f820e143a676c2650b9633a60f4820c99cf125c28b4ce3836a482a66cc5af0065331e1b0842708150d4619a835087af17ac1eb4b8d83de2e325cecf450456339a2b4c4750ad11d8607f87608caf06dc1a746558caa032432b486d8c961bac423877d100e0bc433e85e08887167c937864b243d0e060248090821f18dc2db405180b6043c028838108860fac1f48eaa8887016c67683e719d50e06028838108861b04677482585960baa221c051021e016c1f4844326523a32221c05100b6043c1f4805d04563a12028c0510702043c22183e507d2209436090a490cf151426648658306024a221c82500a20e0408786c10885209602883810d822092427c523092212a2412c84f0ade043c4128858909f01441c0810f07be009400b886d0d7213c498d93208f5734ac6a182271a351e8e15a81ca8b0b49742c2471d89f2159223fc51102b90f0e0cf80dd0df90496250869680a3043c02883e907d601747e2810f04564c5a028c051269a043a028c10f00a20f0c4344051824a11fc68387ab109e067c07680510e3a472c06f8d7a8edb099c15d471d80ba349c14393291a7d11fe087812507be35ec1f084611ad61e8c3d5876d0e3a03b4028812923961ce4033806d0006288c6638d79088e11fa3b6c0c101c21db238ec3df021e35ec1f08d6b26762194092810b018602fc0d390b310ce1c723d5c0c1017e0bbc69447a380ba349c06082870edb440c69f476b86b616143f887908e4f))))) (q (q (q (ReplayFast.packedGroup 6 0x15249ff863d27c637941cf863d261e0b3464f83350366053c3b9912321e60c5c01193388ee7080c98f90fa896312c439e937f0ee650045978a4516762b44166869b09220cf49fd8b390fce04ec564c5570fa31f6c28147738e7a12c44c1873d26fe12c434d8773159e4f045218b03067a139c41987d1166d1dce258873d12e6158c27b84e70a9e433a258c73d084a0b349fd813b0ee6265421294010e7a4dfc3f68b2314be2ddc577838714760cf425847ed8d361094a0084910fda0e1c51d92251f22102457c833d14c928ee271899e8fdb2ca45648b1b1476155c19e90f68ee7109439e82cd27f604ec9bf913f217e46f424189910ee61fb42048b52a63f4c7c99c4773932249743b9499189ca26428ded3cd162d42fe89f873d084a4dfc8af90bf0c5a18ec51f50bf8e7a10949bf82cd27f604ec89f915f0d3650cc99093fd0a9e21649f390bf147e0cf456550bf89ee3efc2b1854f084a1024a0587e3109649f4a1a90bf0dbe46f2a1ac4f70d861aac4bf5339859a4c84019933901820d3c64f515f8a9e457a89fd13f12f150ce08d820b05d544fe24182b9227e28aca18c2b5204544fe1589022a25b139c896913ea5232b9419e8a5889631a6c16693210d9e20cc7c887cd091a123c258810b05d6082c02893e70d2e1aac5b4929114b1457e1c3848309ce457c427542f8fbe1f2442753fd8fce1f6c94d4b0b8aa24b3a53dcb0b27fa2c0c53d854f282d5096324933f16012c2e5859425169550b61598a4ea8535034a09c049032d4fee9fd939f105a007401883b70ba5449e324932a9bcb4ffc2a4863d224e4f9c2e74b65a75e1fcc419881b108a1f8c5b2929b15ea50845314ae1a3da02cc0d692da9483292c41987e30fe6206c5209413285129065708de51482102452751ed866a47b4198542b8d3e2c7aa14c52925364ff451c54218566437433484891655504e29488330fc61fcc40d929b28261924a105427856a19a2570c7f310364a44324942115c15096325933ea8470ac452253cf85a61ab49cf8031279d50861578668a83f0ae45288b2f16220ac42429024a83b0abc999541b83ce1822a0cc81921ca1bba9dcc81b1032469c9dc54178c921a8c3744bc38fe62f0aa0ac4750839442619a833105364422a09ca2b25222bcaa03c5a70ba54dfe9bf9406a8234fec416939f0baa0074371940ca81f1244873540d8326065c0718094a81712448745109a212091ca04c01d00620edaa03d4070a5614845965407965e14945aa5405a7f620b42e852478b4e491aa01cb010a562c429e0d3c10c5a18bc521529b89224a6aa00d4010c5a18bc5225401968e18ec53253e78b5616a49f353ff8a9218f404583b108b54ff6324933e90db1a8c43653fb8d2616ac9cf53f98a52148c57753f781724eca9fac41508a14fce23a856aa7db0acc8e453e380de01d422b486180a22182912c52324494c3e98793389e77431c79d8579219d4f3e01684a1279d4cee9ee832ea6734fcc9f3532180e200a49cf4e679f4a399c6a8430b82660c2a893d32108a11cf62a3873d075a0e841d982cd023e30ec1758203105a4f8c9f3814b26711fb6922854d224d1dce290857f0fda141239ec5470ee6125c39e47738a8e1dcc166811f099a30ec17584990936082c87d80b126764fb29e1c40927851dce3b99148a7e7030412353f1a7ae0cc49f7c1ad03251ca61488728a7db02540cc53eb86620ccc03993dca7d301c40398332a7cf4f7401993e5829e4e7a9f1cc3b0332064c949814f016200ca9f0d3e1211615f479453e18aee15d479253df9e4e42242bc9090a7bb0b6416d8032987701c461d53db83b206529ecc40913094f5e0c9819701c607629eac409144d4f4e159835297bb292c5a38a6516ee2be41598bdc971f0cbc5c78696a7a30db420e53cf8d9e0b642d58696a79b10247bb4a4b8c52292a93ec65324f94f2e314863514c54f2636f86c2a78f183c36453c585662b929e1c48321794f06531863b16814efe2a88ae4a77b4cc437553758b9e4dd42eb53bb881214943bc87e710164ee68728356a76f182430293b588f644aa9d9c0c50376454297cc63d25f14eb631e93888ee7151c367863d075a1dcc37285cf0d76131c267845b030a4eb29d8c67723c54ea67b985009c132a4c2928a828ee71a4470443158d5a0b4c1978331171a052c0a7831486af192430e86750dd5098e15987730f1a098c03b8199037e0d5a5b2cb5b27522d929d7c5290a422d6a9d6c6910d2a0de441684210c7a17529d5c36d0841292e319863514954ea62a792ce94cf18d43188a669c1315141d684cd0c7a4c8434985ab06f64e7c20380f9018e38240ae53a7808a02429d2c52b0a422d027e1c52d1f854d462a79350a7471abc2d78696a7371a44343939aa7430ebc22d4e098a8a01d4704803306da116c0c284cca73f0cd4198829b048d4e767d1822b1a9d4e6e10c860c96db155c5b65399848609fa9cbc4cd06fe16ea8b4c74f22d14b5632992d5235249f29cac6cf05a61ab434b5109a212091a9c9ca4f0a4229429c8c493149927f69c885210a4e27f29c8cb550a5a27ea9c7c34f065d4e1696a91a927091ffe3ff92eaa57f0e2c7ba87ffa57e1ffa9c5c531271544262d59108a71b148c2948b76a717148c2948a08a7131b3c87c5387809e0eea9c2c6530d3e1ba29c1c4911f21) (ReplayFast.packedGroup 6 0x506412944a1870e1f2425043bf8a421a643f988450a9e1924377425b908a1bba129c5a10cd2094c12d83bf2519203e9908b1d066a46f40858235091a203c94647c98c52299a250c7c9070e2c54250813b26a22ba44d48521133a44b4337867321ce1f8c42586ec95d34d44574931f15e11f26250813b162a1f244cec92f125a49143f1884b24311f2634c84a1029e04ec58a83870f9244b4290899d25aa1a8429089ad0cd70acc19e864928321ba4335884d0af61e4c91f512d867a1f9c3ed92d514e64ec48734a73867a1fcc422899d253626b23e4d1510f9214a42908adb15ea4d9432488490e0e44b499f8ac68f93454434c87c90fe61f9c42287db26ca4c7c8738aed0cee29ca9b2cae515ea4a6e3508a738c921ba23e4c2cd22a215243678969263e2bb42d0864914e61ab418b87c905ce047c56c4a738c9245445399417108a1fe43ee91a72536439c9468965091a095c08f9396a63f1a8492287e310961ba43248970a5b714a49c944a1859a128296ac54f0aa226728a8c54f277d40b632482b320592c760c993d7018a06b48a844a1894215249f8810b06624e7c018882d0d9e0e1c96a86ab0d5a47b406381ad023e448c1ee81950d661adc35c86e5089e0ff440b8b1ca5ab15249f88b15023e2b82250c38725b61524198939f066a07dc250939523da06b40ca8031237a1aac06383dd046a20b496a869d0d9e152489186b30d6e1b9422783fd102e260498bc649202f405c94652d5894246f441686b905c9128658a854927e24e7c018802d023e1282946c5a10c3d2c5658a8bdca37b1b3c946939e962b054c8de869506620cd45c6882d2642127424b86910d0e4c5c29e838727e213dc891810b062e47b48af80c7276606b49c4912b0a321af43048405102e2c5458ecb1324262c7258ad2db162a3efc79d4b15962e4b5458a5317a44a2f76987869517b94c3e29e81532286146c9fb93f297bb054c19a882d17ba448c9fb831723d94bd63509376a5b718ac533527da23e4baa912c153244a0b4c416831722454896912853d02a60b347349321105a47b489193b3035a1afc35e8519032a111c20152258a7a1b3c8af86e4a37b054c6419143082a4fdc2b5515f8a7a054c1668e69264247b49d981ad0a32112c0ca4b578a5214845ab50dd856643748acc90306a5098e13187fb254d44fe5bd8a630b7a0cf43fd8262a25b1524279811f240944262d286a70c8e43de10985e0a17f1e2c3b8825ea04b11d42b24f45a5ea18723e4c4910d36439c3f087e3101620cc30e8405204a124487387df0f92128c2a48f4509560dfc085845305d6022c106911d00621282812c4e1125a0cf44b34f59895e4c5c9754f45a85e503a5a4c15327e1291e5238b4895c31b3c9cf8335005a2b82783c7db0fed2e3e61a83dc95c300c4250928e909f0e3442793170b7910ee242843a93230a8497f47ed8d9e2e3a39ec99112e90e1e1c38153059a20b4891873d275a4e7c01186bd0fd928ee51d897a8e7b0e1c39e815315c12f7629e85191e8a3d6478380c727b52b8673482cd066a0a6c4169123062e2b841a78615016606b496d940496cb18bc9c049038e0e1e3a47cc10302691dce15a8a24890710142284387870e1cf447c848312062d8430a869b0fda299457c833d17b9120e1c3877309052906325881f259d120e47c89ad070e1cf42a7885913360b34990943327ce120c27089a491f30e1c39e8a4116ca297c47c8b550c5e185434d87ed26fe0ac457790bf14bd2d961c3877314821cf49bf93c116ca293c59682b1090e1924335925d28312d965b28487130d2d9634d892f0c924f04158866b103650643f98551252129061c3877316ca500439e902514a22cbc2048a40a04b1a6ca00873d26fe4094a118ad1148a42fe19e90fca04b124434d94010e7a4dfc20493bb2752155c52d833d15cd2d961c38b650ee70e949ff863d0c2a4dd42e785d700e2053c0a585a90ee52d962a783870e7a21645b293cd1305379623a841e96cb0b34990943327ce120c27093d91eed120e16686150a9e148424187ef0b0206fc6f2813b25361f7c3e48b649bcb50149e792db016647b25b2c491059a50cc99086150d9e213c255837f021650442e982e7029e052c3b9840307fe1ae461a4b03856219a253dc18505d5290632482b1277219a23f6c2cd0c7a50140a7943326424f9c2e785d1073e43ea258c40506fe1142241c4910f8e1f7425484ab25360dfc085813b28210e1e25886cf059a50cc1c38549275a18f435e86b105ca0b9c2e082030b9620b40c2869726ca11621c3c4b10c1e195439e838709062d84324941e89070e1c525873d26fe1a6c2418b2314be2bbc59d833d090a4fb2241c38713120e1c39e8ae102764dfc3f6438789621cf415c860f0caa0e1c5208adb161e2cb4a168b5b090619248124a419496266c2a7864928324f34a1243878e7a2b8409d937f0962183c34d8387149629045b243878e7a12c4307937f15c204ec53d8387159e0cf452143878e7a12c4307937f15c204ec34d8a7b16060e1c241912d25212c0e5928a39158e0cf45204a7b9496124458184e722be4a6c3ef87e10fc61f24383884b0956456453d4b09862e45c2581cb0325352b861668e69105a4424891831715c12c0e52587e10fc61c1c4258b0324fa4f345844b03947e508456544b18962)) (q (ReplayFast.packedGroup 6 0x293435085570dd2211442387f90e6e1f3c97583e11d59095e12b82b315b10c56324941909f64ee212bc6490d42155c3749419108a19ac33491a704ad0206324852301022b145868a350aae0acc0f2d4190cd1020637884250a8615bc0b284f52166079418a81af0ada11d423e845d2182432427e80e11dee122c0c187bd1c6a0ac48f28080870b097c2a186cf235a094c00a87c9070a2dac5318af516b6123c2548b250716140c08584ad0f961ff496545038f92097c2a1922d227d12a6254864b04b62df21c2c25f0a861b3c8d68253070a097c28186490ab23dd43fb87f921ca206c33486eb0d424f1452c45598daa2b1c58c8a390d4214d615993bc8a071924254c6f10a8642cc0f281af0ada11e423e847508ba13d41ef84250ade0c5486090c9216e03841b1848b08160e3e3b487bc870b10942b781650a6a2d3456d8795285a192418a8b0f0cd2206ca0c93b90ff21564975838308150c56378854309ea42cc0f281af039e15b4064847d057a40a212dc6ab071d094e0a9915f06620d0c1a290d2802b00543e482530d32097c33b85030d3a1aac3568385062a28fc52e8a690716155c32591a104b50c562488699062a0e2c9c184a9067a1f1493f92c08a071a6433b849109f22b8409d87650fbe28fc2818a5c8fbf124434c831507164e0c254833d0f8a2b24576431595960c54590476584be1bc427a916b070919de5718a57062a2d4a281c557071647f428142538f92094c00a4385892213e43788543216607942a581af23da15b409d818308ea140c22991930fbd0c5619e935c84a70c5424884f904be1bc42a1867704a61a7435586ad0caa19241c28765146e13d485981e5035e42548ae856c8ecb1bc434c8e09163e2bac859833d14cd094e18a84910cee13e412f8ae10276052c3b286490592094c51b47658de2150c85981e50ada060c23a88010ffd19de1c587fe871f1bc427a9176862b0c5434e86ab0c920e145268e0916a10e162ab82c90dd204ec4228a5b06690c5627c8ae102761924164825314990b263508557092649a437441e58de213d42cd401584be150c3e486f10d320c643b2867705de0c541a1834521a6203c00a8b6b14c61a84247833d23c63e442a5838b21662c9200ac6990b422a7c44e889f14b21924350848f0dd621143e391a70e6e12a4255928d071e0e1407881e5059200523e6c841199d19de12f85430d9e46b48af87c90d32203c33b926b14c519de12f86cf0a8646b48af8765101e1a643e68677091e4a443248eb48f9b24bc34c833d16ca1f34255810b0d320bac0fd9366901f2bd44078a2a8ecb097c2a186cf235a1a6485f831506860d143b290d3a642097c0a9939f229e008c06584150abe33b285fd15f0ec940b61c592ca9e0f12449c84e098c8e094a66cc54709913286324866897bb14945a34b398d2212649db4b378b5a3362335c62b0cd52c769d18032962b054c1984ae9873a1332573c031041929ce90e84dc94b708d48d3928c94a30cf4a0e4a45809e2f1a4cec34f05460a7c3034929a17e0d4a407c64904a51c7e38f848a90030dfc22942538c721a6412987f30fce4d9c40d88030cd2095e128928c84a7094c40d87f9234e4a9c12b928c8ecb293c9358ada8b773c1c2dd422f90021d941174771a58220621dfc31713390e1e324923684bf097c1df8387135d097e12f83bf13651bbe18b86132219128631582b519de4a9a21cc6a10926155c93486ec84c700b49f2425f84be18ac34c83bf04c610e42a3896b125224c221cc263059a097c1df84a1101e047c09d82e705d60c5c0fd86ef0872297c5228a1f14b610242ab85092446458a21cc33d08721dc47048525055e48a459c4771867a18ac34c8b650ef21f8c3fe85bb06fe133424690e914a2140a21cc33d0c561a6459d82af22e643f41a987fb0f1616ec3b8843925a51bbe3158aef15ce29dc35185570ddd29462ab8b3892534dfc9354263859a0efc2a482630943097c1df892914e6128409d8a5f14a2287c52d864926561244291855724d124a616683870d5a0c5418b834515c20b94173814f009624a2250c3bf04be25ac539814b15d2327c11a8b15134e148c5a7855709412c5619e862b0d321de4405864925192ba62b1834f05460a5457489a70a462d3c2ab902c95d318ac54fc69924d529ce166825f0c562b8419a869d046a4c5a131c11f05d607ec498896b067a18ac131480f8a8e0b3408f93f0894318ac32484a084bf14f40a9825f2556047c58e425f82a64c3c34a8335105a2f74407862b077e489427b9123062e47b412f915f018e28ec9c48beb0d7a1924869425f94a22b7453982cd0f160cd43b8823503fa097a539ca5127a62b72407c53d02a618ac1df86d5059a4fc408f8a73261e2f749128687147619244074a7394a20cf456e4a678a96478a377c6490dd219ae8f092a689434a348d486ee877f0e1c58a84a1148e0efc2b189a9059a4d444c5866b136e19cc3678409270a4b5c65087e308420de41bd884b0d2e4e548b186ab153d19ae1df84a1162a0e1c3358afd15a64f34578425f855e097a4cec11f05cd24a609986e706210efe34c838709422c541df866b870e12845238b150cd6148493589351eee1024494466b925e267429593a525aa2cdc350866a933b4b5453943bf948e45444b48971077e3ddc9ea8a470c92) (q (ReplayFast.packedGroup 6 0x119c1e5541d806a018a51ec6350c6228f2a07c01b281d50660da815aa82f06e409b541180d601a46df540f805e0ee201fc169007e01f2a05c6f10b352f5e06f8bd6a7bf4f849ef540593aa084c509429983de0a6410e5403a7ae06ac0c9540188e60dcc1ee4e998c96333c15a88491d32213248bc967038a245a9fec29718364402601c3e718054fee9f6851b0a2e174c9fbc36d28294fce1508222a7e3157c2c853ed8d22145c28d837b2829106e23a841aa7cf0cfc1aa53e5823e46aa254c64909524d221dfc2cb077d2026404884894f7333c8f0926e8ffb16843fe880b14f616e28adc6cd22b54f6e37884f50d854f660d4815aa7ab190415c53d383e608829e7c5f3184d4c7e01b80ef02ce035c0a2931f00c50c0617a83dd171e00c41808220a79b069c26991a0a61b11b498653c588c2135498653c188ce0d8c1e453bf8aee06847bd53a981fe2fda397c0370e5d339e29c8ce690b34ea442c53bba65e44b29dcce9309b240c226ec52b0fe51256076849509b94ece81e85dd20612d2629e8b48a48b04fc92253b181ae071c8fc8062a75b0f9485253a98aa221a29cbd11f021d4e2e68e85dd1a954ae626c882a94f74a340fd823504f5240634b84b705d523c63e3933480a3014406180c10cb523662d3805f00ba29ea464c59f0c62211442388490ff2201c38392b880a3232402e805f0c0e014430988d89193232405880c1057e240415a805f00b62164325901b11e23a4291ec2b524793f0e19f8fc2a167150485944438d3e110a5d5c4611755487629e921c94bb023c52e45038c56140a946c62b251927f69c589fca02b190480a52eb8c564baa8a6c63d22993a560698e9498ef034463b4c978a56325a416c53d10594b5631f92d4a3d314e48f4539181ee2fa28e5c2d9065d115602a91ca88a711543718452a71f067c8d04c6f87de00ec031482b97560fa4894882b0022001463752178afe485c37653838d321fca9c0c04d227a048a9bbc2b521f94dd602683b6a6cf07ec2de5365852e49da9aec54f22c548de038806f246d4cfe037807508b14ce67bc8d84947301c403780af017228e2990c5a90742173a98fd1cd0e1917f62fe8696a62f06ec1a6530fa80614a42978b04a5c31abc3044ead87663ab296bd0e3035a06cc0ca52d58b5608042e852d381fa065a960c0b522354a9e0d49186a5373e6c1148d469f9b00cc0a793ea9f033e046c282291f993d4e1058f52a5230604934ce69035a47b292ec2cb249532966528366955b0e8424c84cc95572aac55d852515592aae290852b155548fe0388073066948de05780b927b546a603a91a89c373dac802825d1c3548b60dd8330945b053c08a8196945328a42948a2ca45314a42958acca44b039c0ec521d822a05440cb4bdb8d0e4eda416c151105901060208bdaa3fb07a412551bd859a0b9a8d8c1b3230d46a61b68032a34303b409551938536093211ec61b047945ce01691b1069545ae1bc841aa2bf0c44623830ca2a30cf49e9514f853e087a89fd3f30a3533c626c8cf0a25b0cdc1aa511187de08ca874c337241d434e20b8450a19314f424f81512192505428d50c98a7a296c28b841d02a244827a9d0fb1eea3d4a860c6af16ca1a5a7a9c11505cd343601b806295d72bac6868f531e8142fe8028f6b04a23f8a85bc311204f040c34b4ff98ba21a4c2d485ab05d63e4608a80329eeb0b3c16880329d5b0e847564b6585aa3dd2575cb6515d53dd616b80329e0f40246b1822b1f653bde150821e9d5b047c5b54a6794ce4f5a704cfa71aa608ac7fc4ceda06a15f478d4b0da4ba2c3262ec3370dda48ec1914b6ba5b20bac167803296cb08b41138d1c96ab047c1764b519aaa3fec5a7c22b1f51045e2a390df0066045c2644b25840e0a0258fc08f25792c3e34a830c961b2d3c2ab8b5495db4b544d38557133d1cf67df873c95d73e3c7a98d3295cb06343724ae18a7a053428d4acb8efa211a564c54323592a7e07d80fd0d2d29ee30786ab0c1129ce16b830c94d306bc2b54a67835e064a52ec54918c9296e29e8514947307640c84a37858a084c8a049a5856a4cca407c485101d227e62e91c8913b121421e482d893e145a407c633239120064b2896109c6259a3ffc017004a017c1de83fc8fbf011c04a47d1a28633b4209c49d08390c563249144802b0c5420980148f9711e420047378e6e266a209c4df0826097a0edc1db2221104e378916c83b7076c20991188f8b0e2c93e4765a1ca4caa39bc9a509c6260218ac01509be0b3412f85430e6e166c2c986df062a47b40a9856d019211d43b28a7b22211cde166825f0a86073439b91ed05d6054c0c18765019215b42c886df03b6115a3b2c34f1932327a39bc1cd030247b22ddc5bb21d119de05a80b3069d15661b583d88a07168430e42639f9a409c1158d84802b0b3400a83bf04be1bc4166811f05d620b40a9814b04c6097c2a186cf0dca190c2818d73099e164424c83af0ada4ce406481e9271d140e278825e89fb148c2978a8089f71abc30244ad8922123c5724015859a0052254c7f925c1020619e86a301010e1632484a0802b005412f85430d9e190c8d6431582964fda12bc7d10fcd094e3508a730dd102063248534802b00543e483850a46266c12f85430d9e46b412985a10a461a643248081062a19a433382571e0e) (ReplayFast.packedGroup 6 0x41408383df107236b2300c0270042018406581491b1e00b45d381a7033e068c6d58d931b2231e408281df043d0bfea588daf0bfe087a0a4c14905fe366c2f8c2951b3d0bfea498d97005a04040818ba71b5a367417f82210be250822fece5f19710526013802100c205240658d9f1b3a0bec33b4149816e05246cb9493294117de203841d0a76145a1a6d4ab1b4d0526a4c814883bf17e43008696829300b410e403980720a0c016821d025a00e2053c3e91971028e2fb85fc80730a0c6cb828f1b5e196c6cb8d9f050601841a6828f1b5e11dc6d2847b1b460d8c23e8dab00420a2c6cc82871b36367c05380a301d600bc00d802706324f741958d9102921d1468a8d9503be1bec01c8cb885ab0b549cd93a2a96311946d354af80c204caa4fc2a3292f01841a74e65a926366a1a8c0d700c508f6146823c80c332e40308da7293e368c06383f307de36a46408da080c3369c030846306a12f8e6378da080c332e403080691b2206cc6cf40619b5a525c6c98da72956527c6d180611b2e031ca578daf0bd6309c6d094b10516367c6cc81bb1cc236ac6378e650af22f8aa59c7c3091552c6063949f1b4652bc6d785eb184e36846d394ab00c2365c02b819b23aa47dc63754af9b4e52aca4f8da300c2365c02b819b018e0a3c8ea91f718de3684a56c36b17a952ae06d8cb8a93f52aca4f4c0187c23002a55d4ab09b20d42a55cda7292e364c23080df295320ac65c5497835a367a384c3370e110f3e947824c85f3036465c4061818a0184111812d9b3a0be46cf4061a93e36b42f68daf0be6368c2378cb9025a01841a8cdab0376367a096ccb90166031410e81e71b2a08b4a5040619b4613646d785d903360bbc096873f0f4e0d441e78061001e004422a828d292e367aa50c2bf1b35527e6c781b71b3d1bde29f84cc86a313641e641f185de0872093c1ef1b3201ac0f38d951b1e527c14f84d91b5606ec0ee85d90dee07c46d281271b4d07c610c81ef03e20a7c0dd842b0a220d4237bcd951b1e13646d581dd0052008c06584751b4e369465c812786c6016401c8c2f02821e8409386f6a93f07bc6cc81e71b2a00c40148023051a36bca4f8bed1b5613646d185ff08f60f72a4fc28d1b5e0a146cd94a1293d529e0db8138a92f525c6cc54a5843a00b409a54a381ce1bd2097c45f06c21032006c00b001a04baa50c5ed1b59409e0809026a93f369ca4f8cb90452365c05a94a31b46528410f54a381ce364c65c819f00d6014c6d380cd07d220ac26c943d1b561c2c3d4828d1b3e2fc46d754a1806202dc1ee549f88be11846d294011b4549361b8924ca93b198c6d7549b8cc6369aa4cc2ff1b39517e23a945ea92f0a64a4ac2f91b39323e1778d99191e3642a49c22b197144d62889134a92332e4945822d1b294a962f492a487af0fdc1eb4d6ba92235ac1f490a0a9230f841f28d7aa91f0b948b8804b02453996a478e65085e369aa47c435084e3692a46c04f0779492606792488ed70cfc296876a8b0b0cfc2c2548b80220f227b2cf651f5208a46aa4ded866a06cc1974cc99c1637b46645305a60a342a729cdd5138d393e7298cdb0456393a4ecc33f066e2762a15c6a12855270619e833f138152261f483e11ad9521e00e8031077552163af8260906718f4a42417b90661d3c0bd48bd846e01d4037807300e201e46fb8dbf081204fc45e54858a8a0eb499f4f4589de35ca280c4090c5a3d1428054838dc248daa40c69b178551fe36685370dc94ace32090f89d5f1a2434986029c8b18d49354e3ba56638ea6e7cdcf1d5e05bc7224c3b80de01c40c880b9015e07642a18c3aa8fb02ec05c947ca7c718f49f14dd182de37422c2c52d0b0951f65d9834ca8f705a40e4547989860eea5d9c07300e22eca879c63d21e548162799204a8ef1a2417254758c7a173a681c545075a340c8a65419805e127464194190a2945762b586ad22b9278656e852d13c127fe296852913fd474622d845706fe10148e8533ba74a090c99d53a5806605649f54bdda74a2f745bb50138c7e0ecc809547384fe51c60728092a8df16ac100914ca8db0e34975546b8a22443a0dec1bd278146be8d785b6a8d3036c637527d8c5649f2335c66b240d43de35390f6a62b4c5420e5467866e43f23fec2a50ff9519624291c8a8c70a7c8c89461843a07c4172545f86f21434203545b861a0c440db90b7026507ce34b860d03e6516aa2ec24306692f2600e8bc8a8b70a7c181821c8133011404c5459859e0b92a2bc2b928ab18fc1039346a8a718fc2e85451890a19b2808c3ef20214d962a283ad098d48b623e93649e9706d491647ab8f563d2c11582291eb93d2e7a5822d1f2d513e06c80dd01c23412a26c0db01ae3c52a25c05301b20a14056463b82e200f4068807b0c7623baa24c2690571511e02684c6a88b11f48d954438c7a175a9c7c5470999436e0b881671b792c3e3438b0e9da701ac0348ed2908313549c74779853a093230ec6290ef2202c30e83570ce221023bcc8490ef219bc37547098e12436aa20c545099d50fe995932f2481391e34d85310fe538f66cb8e3d02d2391a962d2c5019537b61158deca87b00e4031543b80560ee2a1cc03500f550de07a812aa86b03d40a2542fa51e0912a16c4750a224c02a12c4f902b9508e1b5912aa843179c34b541f86c6)))) (q (q (ReplayFast.packedGroup 6 0x4f9a37dc6fb2155395e29d863d082e0e7c22c4cef856233ba724c53d02a65032589c6990d362c4a3b8c5af0499199e3b8866694771cf451d89949c170134a3c45058a4a1412676cced206d37fe3258ccf101217826eec299193e0cd414f81b3069d36be18b8c3094ab171c30b4a5385ca293634486c6946b1a3425d86e489cf36bc2738a350c2a184c5298a550d3e192c464937d149936be270892c89cf139c4954dad84b21812406c649101936ae29791e2905711844154da9833e07223e2c62b0f89275e2f693f2937f0e94a2149bd93ae26fc19b89bc93af0cf419c89d682b7056c0b081b50a29369e61a912a9b4b00740168122982f02d460b4da3805a00c4a0490f30775368608d8115166d367e0268bfc9b3b47849754113894e044a6cdc3f1277e47e41a84bc597ae2f145de4d998096011c0cb4d97871a3d6230fc61f25460c7a207c40f17760cba58ec2cb24ba2c726caccb7040e17c25b5c20716d5364e07c815c9b2303e40d4815c9b1f038c6c6c0450125345661a83d899fb081c2fec6e30bfa46e41754bd397a61b1267dc031049533e667c8cfb19fa08a47814cfb845a089c67d4cf99dfa33e41158efa99e300b400d820c99df18d43258cef1d0532e62438666991f0dec2104c798416465a637cfd51f0e08a46c64c3998723c047c285791efd30e661c8c6f04523c2c2bc8fd098df342c2bc8d8898734c747e44b6982362da2612cf7505d52fee72485d297c70ebc4334ba7840a046c1754ba5a2b219a25b4c205232d276e19f833713b5240e1599241120619a2128c07508ea49d2093c1271c1637741288dfe963f432c331902a90732da42a88b748e8706d48c34741a25e15aa10fc0c5043d1bee6b583ef1ae114162048f730a090bfe02e82fe8c0311e462145fd87420ecc2628b6a8be318fc2ea450b86fe4d9a1ebc1ff27310d36102812105d50be6320825e85171b3c61c42878c822c7a12cc6930d0a0c32096c2a324f1049e0938fdd04b23d72093c25d04aa3d3a055c6e10331018606f8c248027035c95c400d802632e40068d97050e0a2c1148d9b1b3205246ca400d9b3e004c055800c8027018409380131b4604b405b94b11b5e36b42f5910080c3049c2fe8da70026368c23184651b5636bc2ff8060824f367c17c8d97001b52540068d8f025a033405a8cb9043a088c8c88d95045a366c6d680e70be6369c6c98da3024e20aa17ccd9f001a363c09680cd016e32e4029822b0452366c6d68d9501ce369c6c9819f05f21ea48ea870b23a631bc1a68da1000e001422a8213105252b46d142f9801a363c09680e71b26067c0358069191e0be21a6c12d019a02dc65c8c6f00c636841f983e91b5232046d141f18b1607c217fc1e724990be60968da7001a363c0668cb900d6002c6cc812917f644a46d0871118dd052613282b8825b04b40a486fa842b142c0ae4149825a0524150949b1b5d078e16e924c8293369c6d6812d029217b4a4e4149a92204b66cd85f1057d02a69948742814f0a44993400d801a52ba04fc46107c22e92030c06108f2366c1ee80311dee5272030c12d1d0100e61b583d680430684942400d813e368c006801388c2369a006c34d001a027c6d181491b1e369c00994a91b25004e00982f92206366a009c0a91b2e00e46cf400d869a027c6d181491b1e13546d480a91b2e00346d58021004e004c0cf8d930b1632e4030822b1b362eb493b406181923bfa009c0a91b2e367c0098039852a3992009c01305de525c6cf401383c6004c6d787410292363c01c86008027078c0548d97013e368c0a48d8f00aa00e42ee806123aa474c8ff821500260f2c0538da680c300346d582ff1b220084013806100da369423a85110856032a381c5110ad9078e0f18d9b05f302a437d41e38152365c04f8da30292363c02a8039052e0a446d78d990bba01ac38181e283e311d4a35400d805a00346cb8d9f053e07c40068d971b3e05246c781a7013e368c26c82ff1b2200e4075834d23e201ac6cc832b1f81003617c809f1b4620e46d785dd0292363c0d384d9007203ac1a6800d23e120e6a498d9b052e20e43a0c2ff1b2200bc016806b00da36643a08da490730d340a48d8f034e027c6d184d9007203ac8f882ef293e367a3a0c477049a056420342ff85fe36bc0a48d8f034601a404f8da3007203ac1a68da708c233c422a8dab05de1d046cf46fba926365a17fc0a91b2e39942f88d9f05fe525a300c0eb08a90bfe04f8da308de05246c781a300d200e407582ef069a1152054c02d1b3e0a7ca4a821c813f027c0548d9705f3367c65c82ef00c20d3c14a8e56815302a42f98dac815300bc1ee81491b1e00e4075845d08f211cc6d58da51b4e069c03694ab0dfa369ca5581491b1e015422e84791b56069c01c84731b4a01b43d4870b005e134c1ec8da907ea36846378cb8813f027c23c8dab0292363c22e81a71b4e52ac075803908e636940368454813f00bc89580a922521c4465c809f1b2e0bfc6cd8da705f231bc6d093cf1b590bfe01686fb05260bfa04fccb9015244a4388822b0c02366c04f86fa8c0336b41fb8be31b4d02a66cf883901521bec6cd8cb924ca0a7c30048398292363c07581288df717c40a48d8f007203ac0178021004e01845d380cb019a039c65c8d93033e04a422a912900d2000c3888d9100c6) (ReplayFast.packedGroup 6 0xcdc19d89dca04f14c429789eaa03b14c429489ee9fbf118c2454fdd8c82023c13f47fd8e0e18c43fe86689f3307ec6d74f91a38e09f2786c33725413c2e23e856a9e0307ec08591969cfb2da46d94db7856a2e92391c723082131961218549011e36dc1b7837918c936de00b8fcd00660cac9694db3802e3c348a1824326cd35169538198999706a40c081d099930e748bd48d9802e046c7c8487981ce3f7a27dc21909f521d6813813290e336dc6d9486986be0e42430c48f1eb921768278fa50bba41a23ffd39705d5030e08f8ca90d2a4e3a060c11f19521a5426440bf8676095a058c2eb0d2a35ca02ec5392339016e1148e7c80a3451c27886871ae500967808d0b04523c2a011d30502e2332200bc85d01860304058805d004a005c011805b10e2014415f80bf0f5607ec106826d0c8221e420e82b50942407430d8fdc817f217443082b50c26030405882bf00b621c402e8ccb10f219242508f9904523512028c05110c2016c27a80bf235a150429f87fe80b7014442e80c10162528415f82b511b221d402d8868a94313d4430549f88c20f229cbc6950999064604a8190a587047ca494ea5a1023a92814c08f0c820a0242cc63f1591017e04e806280b7030c060805f00b6192c32e8858a03718dc2cf93969ecf06840e44b15859a2c527b0c11f25864e3a748cf671ec12166748901b09aa40a2028c85900a13d9e2ee8f66a93b14fc2c8542f845a349a751d0811d45504e0269412a5431a6495053ad892e2e12757c697065a50ba15bc2b71afe4eb485749918d261a2434786950c122644757549b809e3162a44c29b26390ade15b94891ae938e631e83ad0a8a38e2a4cc3a528e9525e083940ca3eb18541d384f30d861b7c37091f4a92b1b0c34285d2a927151c26751158d0a1a1c2799114a59318cc9645491953e12f484d547b8b56079c2e84e3b885a2082009d06b20a611b48298f2120c63a6c0098d549b9f373c71d4a079412155c5034ff38c363fca806c0712019373e6e7817102ce36ea9f0c69505d542f679e857d219511c6232847108d642f2729d3e11ca551e61dd83b70c7a4d1a8b5c19f1e49372e033806d1b951436286847522d500862bc8020a8d704fc21c461d8c921872237c46f0799513639c87990725512e035806700da37daa21c4ef0a7e133aa1dd0df09993ffe80284d51ffd420684084d909a641fa840d08109aa4242a1cc49315b550de2688e96a8431b3434b9367893e127401953438d224d9a2d2c59b035e1642280c5250b4a191c280444d889a31f221dc633071210ea7c3c19f025139be05b8f869cd739ac0ce81a31cdd39ae9a18e6aa8332e1c8d2830ca82311dc20e4d3b80e634ea41dc06910752e7e2698d6a8043117c06f8021173d4fd69fa94111e6d3a1e02a80571d0d50462ba8f3aa7eb15dc79d53f18a6614bc4f653e78a66260a9e7c34927ba47b29d1c5370abe14629cdd035273346f48b88348a71301ac14291d4a4fb01ac0338df4975f34645d793c082f70cfc0bd4e9f89a2134c74f475d836a11d48c4802f0eb9115e34486930c090e0622b838108a1453631987e6a1cf369c3064a37a6ca1a448a6477b8ef628da33fc69924f90c863c087dd064219fc873466d890e19b29bec0192875161699484890b092e8602785cb17414dc62969370a6cf042459b51ff8fce478c8f7867923fd4d4e15f8278a25b07149f349e5838a44b24f0c9e10a6214a44f2532fa7da1752994c6310c5226da993d1c913654c7e6a38f5f045a08a47f68e811f350bce1798348a63b1a243478695079d4c3608094a6a5cf1a4c344868f0d2a4a3c7e087790c094b6e0ad851aa59b04140b052b98912121459d4d6f833a35ba942c19d263d366e01d8d9aa4f31a849be5275882e5062932c06b289500fe068803ea4bb14dc9f850c9805a43225edc69117b500562d980149a33119c68c412f884e04ba7acc53f1eb130062308c00a2b719048ad516584d64592574c54515d148162a29204955f01bc55740d981b2513292dc0cf2839490623b8beaa42f134498650b38de242ca658c5391961363e0c48d8e9b2306046c8519f80ce504285bc1b1233d0b5e16b90b6a02f18ac80b50dd867a43721abc62906ad42d635590b4a193006c8644bdb893a2f6a427c637109d47fe19b8320a1a714ec8694e258a5638928fcc56f25b52c8e29d93f496332c642a88b22a3e72b0422b51678aea40d284ec0e318f921960718864a137012c8b34d6f81a251ea6b5c1a3286d0e3e23484270af22fe41c788369ad30954a1c42158366496a0c3c1b501f2061c10a4d678a22446214ec29d19311bee37d8d6b07d60f9c1f18d688df71bec6b383f107da35ba6b3d09b07e6359a37dc6fb21393426684904ca3e314fc27886f10b2147862a0863d074a114214fc29f044547269a989708ed707143b551c38aa2485a8dcc2b50d3247228acd11f04bd44be2a88e5ea23f19049c4510183d21de287bc6ab25da4c649a382a11d6d43be331835aa157100c5da84009fa313cc8f94f87816615aa3a0c1af0e81058e0b180ac9cbf071472f4cb98c6632e27c2d163056a470c4244f738c9623249674f5d8d3643ba7acc4f10991095e293813f04ad1cce56087329e9f0dfc9664f038c824bc277ec59f21ed3bee19f93769ccb1a642cf8637223e4b9a72fd163265e)) (q (ReplayFast.packedGroup 6 0x2d7a7fcd4331ff1064609b92390eea02cc0d5819093770cfc19e89baa99f437c121931096df2dbc4f9548986920d2a990d2d91b2a17c4349834c96d74a5c31f932125aa175c1d98b6aa6bf24749af896c956b1a5455a4dad852636b26d9d2c71b6500562a480149ee71a7c7b94d69819e35a26d1c0291b45300e06f8c029057035c41550f3a91243ca519ca3321b74ad486d548fa56a537227dc5af09f5465629e91948183151c06051158c2a445293ac53b24e9432601790c8a91316a4a674dcb80d2372a9f4c32729114c36182930c95d312645744d978c6e365a962c2cb291d43de30790f68227010c0894da3803a368a030c1a100c145760dd915ca54f4fa49534c0388c2300a254c631095133f694b8cfc9b2b4a5c6ca4f53a7d24b122d1cf5329c90e0e1c185a30b6d53a619e833712453ab6756833f066e243250cc9e9121e0d0449249cd939a0d0450c4ead921e0cec4a64a33a56a3ab24f4c33d067e24224e5c9cb14660d044f449cb867a0cfc4e554e78d0e439aa5bc08d009a116a841d0831ac60f9483c4a9b8d2a0b7c54d54b1a9621074063920b296d537e3bc8606a96b0dc41dec04d077950e61c5838913054ebe7a28d408a17142c7b04a0396c214b4501538d970a47b24e8c9d10a62148c4e949d19512149c4e84be38d2a2a6e5748ab4951b2a342948a9a95774e349d74ab5859e50845f18f74956747e4559938d046e2aea559d3af046e2acc2908ab496bb2d5c5ae53afa75e2d8256cd43915b127dea5a8a0f0a4a27daa5ac5270a662d027a2c3a90732508486f8f44a92f131c2678a9f8932508236dc6e30db61a5c54f9496a6a3192493c528d8232126487050db823e030c9c7820b29bd3ac60a991ec858309c41604e3d820e4384512c03106ea28926e8cb37295d095e249855704ad2d7e2978912940328042948531142528065af852d14012dbe29089f496db0cec9464b438d2a1a2497f84569663327c6f6834e95ef4d445b64a9d9c7a436c6e88eb095172bdc2948ade907320e42a78b6e94632cc4a5a8b4293cf50041ff49c99462272419e89e694630cfc1a08a3095070ea41cc8f7494ff29fc541852f15152a3e54e8529151d29fe295852914fd539617282ed02363dd2a71c8d905d5538646c8f7505cd4de69bc8a8b0a5a27429cbc2cf272d506ea0d8a249423007c04849ff93fe28445ae54df8406437aa6ec547023e2ab406084c909364382a6dc6411815536607c91eca9af14cc2938a80947f18a431a8a3ea9ab2a242928a7ea9a714dc96d53798a624de2a68cb370c0952ee2e294baa72738342c951f9a3f24e4c2918a5ea99f0e7ca3a54cd953e048aa65c0470096066298cc5a726320dac9db54c38742530aa64d0df098d4cc69989206949318d43198a48968b4cec28a4a2194422d142978b5e964b18fc59254c781920f72a62c2b90f55530e2d383b329595306706859696d750845b54ca5994a0d2aa5fd40108a552f648f81c5136152ee25a8696a88f04cc1874a218a5214ac59944dd8c6e13724dec9bd288e0cec1a08a20a97300c400f820c96db2db45b954b799ce11d4a5854b58a5e2d72a58c4970a724b6c07c851aa5df0d3497754af8d9a125c34b4ca58e423292a56d0df218123c6478884486870d0c1a280caa9572f9c73442fb85960bec3f4c7e9026552a634885ad294f1324a10c121284152861b593b4a92315ac0da851aa88f0cfc4de4abb8a4614a455d543ba88e1322a10c1190065500e293946a9b5b1abc14a82971b594fc610c92e0966314ac2948b30a04f4cec58e501d81ee0c42508c9ff0a62284273ec0f902452c4686f8cc893db407458889ec9603409c9f88b009973192465c4b1582a60b3458a8e7d037647b29f7c20500652c4680e852d16212c6e2a0859a96332c642a7855716354fae047854903294aee0b3920ea51b04fc29392ba8ffb19243fe5143a51e092a82bc4791b4d2c1602790de95431fdc401928c93df1b8c14049eb93d614cc2968b0493d727bc29589ea8fff13343ff849b093208140ff803293b327648a18aa0a087503c92645e38bda178ca2d4e11835604da706c0b7018e0742583c6330c622c1a217c42f1c2210b42138e0c9c23410421a8e0e885f384482b842f208535166a28196a5df07fc86f4d738a8e047c06094931ae6013c97753dd823e46f29e7d2392805439e348869521cd4e960d993eea72f36941754e8382ba364c6789196845f07f474182af045d005e00b9490a6cf005ca1d4d3b802e34ea806c01720194d0e00b9420a677005c9b352e5802e4d0a84dc01721354b4e00b93ce842b005c10a4b6b802e2daa67ec01719f9309600b8c249b2b005c6ca4251802e09426d1c0171b4532b600b8cac966f005c59b4da1802e36822fec0170bf92c7600b8b1ca49b005c92641e3802e078a096c01702594b1600b933aa183005c86052a7802e4e9265bc017196d4a8600b92c4a45b005c9164fcd802e3f327fcc0171ff146a600b91a89ea7005c7a94117802e045a7bac0171ee93ab600b8eac96cb005c5b25277802e4f728e3c01727d543ce00b90f28737005c1cd519d802e4b9287dc01724ed3c4e00b8f12990f005c6434bed802e2fb2870c01721f5032e00b80ca8067005c01950df802e437a512c01721c127761c68972938327044ee8341144900567818014a287) (q (ReplayFast.packedGroup 6 0x348e1b883bc8147028c77b4ccd973a33346915371867e4dc2494c33d1251547619f886095432a849a4551ba73e542c5c24e83859a0cd46f68e82987b447461e540d9b325032a8cd2b5023e1ffc1d483992a2b53ec01942c1808e0b02519ca331ec2523c86d82dd2975523634d8e44877b0ef4a4682ea93f354544fc849313f54b9634992e4aa2f399c16e88dea8b308847389458aa2b12442478a04a0370e3480d54f9869a0b940ff8f948eff07143bf49dfa9f2277a553cd45154e50a2480cb371201116697e84588f971f2c855542b996650ac5e1550f8a7e543ca4e4e41890a4e6a429ce4110a554366d2950ca023363c2cd476b890e1daa6e7d0111b9d544ea878590824b0dc40925511808a048a588c12116225082915c5b124554c5e90493170a2d4d5e08c812100660dc49ab550f885653222f0c59f0bc1270e4e185310a4e293a553c0492435270e4e1852313892a8e5538529154554369cf8d932a1703141238decaa13391c3c54331a47247b40db8330830f3d2c0c391eca9bf3f04a6f550783a2164aa82cc9916614f8637193e1099143561cc9420963f2c7c86a54ed8986539279acd6320f20fbc846422581920892797c4790b252ce626486871671341e7978f3507de341a4eec97513ba25f2a72d4d711a553262d281d10b354ebe09093aea6af0484a645071a0e24d5ca725071a0e235641f5907487670ecca76535787e20f8c6ad52c786924242890cc3522422e3a93dd2c72676145a90dcd45012a02cc8c345df81924d5a2dcc59f0bbe486c2dc4b818c0614a43248b808c07192493d437d8b5a0df4301532596564252858c6cd2649063e13f818f0dc9360600f803100ea4d0c20f4b718c9249ec271864b16e135de6c083e707e635da6c0cd8107d642c2a81cd6520f60fbc8475473a8e609eaa80c6e10d8d265e34c869b132d4ebe86f93aea10b3f9c80482551c3d387680382551c393f8e37886c68dff42147f1861b2129102620486fea0ff42246af83e920fd53fe2968b3aa6734ce46af54fda97a25baa72cd5f07ca41fa848c56315da424289fc3dd07f9403e5c783fc9703192c5c04d2b9a5614c429189189a6f44fc28b4d2f879e09e2597d4e503fe0814a70438b87120e2c5974d219a5e4b425aec2cb299a340c5ae48979a42225a45ec8bd1a6e0fc41f9900e9a6f34f41f68d36917b22f469f5255a4aa115aa55cb2b0caa31baa17d19b040e1a4ca29535989864e0265ec29325fd2a7654e8cbca67342241f790749a7334e499c40238046393a9aacd8526aa0fc41f68d7ea6ab35b41f990a4968f0fbc5a352ad805e0eea8fdc2230f552c1686383b526fa2f2408f80c1160a13228a4c5d317f616ac2d488d8a18f151c2a483b4870302dc1c04dcf92e6121c4bd4a9d9b9e08a454e50c584421eaa856cf6f1f6608a46b150a98ac6404457690c48e471c8c3954f5ba6aa3d6a808c489090a26227ddc97d12fe33bc4934f499e9234727dcc04f077120ce8bd883321bd3e567ba914886fb1a1c1be4d219a4234941f88fb89a430fcc1f68d209eb7413c9ac8d509e933e7c1f48fa29a2f47eca5548df91be42b468b822b1eb5237e7ca942f1e91235e02694cc91a701341dd484f92fa25d44b9884f12f122f6808901e91672484486890912264ab448c48979f76349a440c8df11a622cc44b8881117a235a7ddcfbb07de3f127f9c5cb15cd34be7f9822b1a5d3fce7eb8ff31ff92b9e57383ba84af0cec12b4d85a15236141f790c6a9af00bc00f8122a9ab17bc6d3546f986a44846d3541b806e00d4006536781ae072a7bcc04d009e0bb269ccf791a714a1e3488687283543068318d5507de411a6a7c6490ccd342668490c1250e353a9aad3551a9e0f9c6a5535587d64d5299ec63d18154b4e175869509954a7e26c9054a497355483183e920a547ae34985ad0b5e4526a1082e69e170f5478550c1a67a0f846a44eef819247aa3e2c6990f89340e17282e70096442a5aec5f906212ca6325906e964315447b94b1796422c5c9098b28968f0f947774aad8dca172430b4a938d9a14f47e549df93be340a504c52b0a4a14cc50449df90660eb42a2863d155a116c023936728de024405b84072291140e5ae8acf0a4e277a258c7f9234e4bac258850293eb149c29289f49427284c2938b74943f492c59b90c0943740a47ee8291079d2856568838d15b9273ea6b89cf0a4a274a27ec4fd29a9275650d8529143d27364ea8527152526ee4dd89cc9407280c294853114292cd659a852f0a522d1a94bc0730cf701bc94f44af8ff21f1c2db867b095d2e26103864105d64a5c3498b88a52f081c94b82eb184a1a4c80a4b5d8a6614944f14b5796ba2d5c2918b729a9b3f3496980329a5f35346ab861b1a5d2b6606d8062895b12b456c54fb83fe3092a7cc3ad00b933f667e9297040e4c848cd8aad07663dd2a7bc2d90486510e19a8ded1b254a36a218f4503fe02c251bc833146e4d941d6928d28814c7610383a726412d567b0931c8a17142c5aa54f59eea0b92a79c3ad23d153c691994efa05221e47ee4f619ec24ad41d085a2a69f09fc9a78280a9db0e847ba52d3829e4e9496954eba3220a6464f54dd84563fb2a4dcbf323520a1a98ecb55023e526c7b04b61a63a09ea59acb350a562d827fcd2970c7e17443498ff8a867305c6434b5f8a62) (ReplayFast.packedGroup 6 0x1b0435f86b909ee45243938ac90a86082c10182dd0b861b6c68a93432436541405a809503320adc0df8b2b12762584a1f892681c317f42e985d505ba19547ab82b921b63dc459580e10de22c92070c20b02ca3d5c39381910e4a0d2484790951cba402c83d8d651d520384076872e8e4b097c72495050a86166c2c880c90e4917f62e985fd0d821afc35c8bfb05ba345415b8f57138228fc4ef84f7165619547c18f5717f634c45808b2b0406082c9cf813b1f6a170ca3f8977059225e27dacbd32686546a4efcb2b0caa13c402e89df13d6158c58c942a8bfb175416e85fd1ee34d5437d86b71a2917f632a85d31eae0ae42ea820b05ba39c459585fd1ee23e0e1a490989ee3541405a8c171222024401145fd85ba080c1058e710d6e170434b93432a360d248058d6504563ed22eac5d30bfa17526cac65506922cac8058f71045a35922eacf570572465c7c182eb0d260bd42ea86e30c7a365499e8a3b2a854cf62c88be50df5365632a83491656402c7b882271f69174e16f82e31f06174c08f81152292046c2d486b70d8236542ea8d150dc6175e32a86fb1656249c2eb8b2584be28ec1a490948baf2cac15c8655281616940c091ed0692425480582af1001174e1718b250d821ae42eb85d30c7e1a4415c8fcfa7a61eaa592c2e3164a3e0e36f86bd0bad2c9659282e305be525435b8d150caa1bec595933d23ea16ac51d82211b0e3e0c1148fcea67b4cf46d28a3b0442551299ed33d23d2124e58c8492a3335434875c34920e134c631e90ea964b0b8c378949505be551ca6b8da507b21bec698863f1f9643b47c6947f030e510c2c982411b1e440c5924d318de23fa417182df0d6e34c27f4d19916360262698c92705722cac32a8da504421bc47f485372816532460b8677048e37646984fe9a9ae444ca869143069237647f45547a3d2543aaa2c2b911bd124e4c0897f12ee25e424989728eff25e4488877f027e253a2fec5fd099d3d5e8cd82070d2617c2495cccd1ead138e49584e31259550e6e7860b8c1635ea3bfc93b12f625844a7877f12213f8e3568fe29a97014c02c8d4aa03725f480d897e86d311f41b44585923a25b42c289aea37f438c8df827caa83183c362553f88f2165a79fcf371e7e198c78c553d840e30c210fc6ad059645c410f8203186154ee16586ad05d245c408c915f1861404e2d590131a8154e613f8879050154de31f934e940b153c50245ab8c7e16ac10085d4a0271a4480990de9bff06a49124a418d3e37fa44fc485113d079652081e52a6b19244dc51e18d5a1bc43624eab8d5a3aaa4f3d2f923c20e944f35533816e4e9aa98c54b25c54a6631a864b25322c0a5b2c39f07622d92962c6af25895196299946489bb1a6426e4eab8de23aaa0f9c6ad03e554be6d081ff268554b610c944685d30b2c1749171043e07fc618552b86fe2fcaa7fc649154153ee4b5838513654a2e35686c50db245c41658da1165e1a5c1b78c4187a20ffa174c2cb229e31041748cf122bf457c8c6928b061e0314099514f859630c48b8811b022a1b9c8af501d924a33bc4b74c419b4a087e10f914f203a457a10fc30f061a087c6204f7d8ac62bb46e78f7ca95b00b400d802f295a13da3fec7fd1091516e97e8420a88f1ab4348869528b525c64b8896112d6259c2a884890d420c5280dc977023a25ea6cec6990a5e406a1d7c6491b3a1baa08ec6990c622dba08bccc9022e0ebc08e84cea7f32f641dc84caa57f123c27192be91e323c493c4b6f8d4a192c2a88bc2941314e45b744518a8a11424faca0913e92dbe24b8d3693eb2dbc4fa94fea58b46d407b915e95f34fe4a7d4ae395c614a457c513f816e44fa813c6cd204d472e2cc94d08e2f090c8e545ed8d1e4aca0f9c2cb004e02e4a3e944680131abc16592c51a0603f48da830f043617b42f985e703e61b3c38b800884b351f42f38258a14316cc1da89dd1b9e4282828c0c9054644ac3064cd194f62882402c805108a3342045c54901164142a7dcadb0a422b729f3c60d07f21812258c649240e12c442252cf97fe0a1a4e6c9cd0a5a4b3a4e3d3e70a42149c4e353e794be14b44e252cf8a42274a502c55114093e367c6934e9dfb192c77e4b5f89f243fa280cb5f27ce2452249c4930a01334696784d119a12776a1c89dca4f714f493d4b6f94122dba419c3ad10654c8600e94fa85f706dc17d49f58a4227d27fcc2071ff147d6103932096d7081c5b54cc98932332288ad11523e9394e1a48e528bc71abc2f151af8d3246ba8ffc33723fd2c565d98b149d5f485475742fb85f62e2aa54c5af295135cea478d7298cb01cc63251c38d42470a9fac54b27e9365e2978d96a5933d2c2b551a98c964b22873c0b70b32439a5a5c64916952d168d48b44944f18d43198a269f1b01147c655298ca64c9aa93c547003604746a2504f8ad610746584d518ac6419c827905f1aa20fa458c552587f6166aa06c3fb0b214a6e299843e9f1b51cc6c680b504991cee390873a8b531a4c2d485ab29c53e2e29b85169ea34a6c7af4d319f1a3d441148d309e9b3f647a682271f1519ee03992370dc619ea90dd40d1a8a011c90d55238a260a1a979c0b9015e02ec05e92f30f5530f61b88c3c920718d44815521996e4d0aa8fd51f0d2d4d4e039806f015e02ec9a9551f83f2437a77bc0c70839)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d320abc9d912c22c4c9cb8b0102ae1b94313937682af2c0458986e31bae3e3487e82af124d00ae01580e18d9e5222015c0e102ae30ec171929d25e61b04070815718760b8c16f92b5017600ac1ec8029044202bc35e82bf26a6185c46f83b31476150c2eb415781c202e45d980bb068e02bc0e8885301c20b8c0ab86c1253a4bca0abc2e305be03845d98029003229f495580bb015e0afc9a992f30d7a185c419888102ae3dc253ec0af0172074405d8347004e00640918852947f45949b980b516611f3658c897b122224ec72f89608eff25ec488897512c243c44bb46db93b21dfa2ead2db258d174e1a4907e8b6b3db46b082291f61133640082af14a23a247ff8a7c84eb16d487e40e181c2185c26685d30ab209d4027811715ce08343e68fba822f0b7402781ff022e1afc35c92b32085045e8638b05022e4acc3598bfc84eb133407085d3218e156430b85d50db60bac17a8a3f29e20ed458280510d7e1b943d58275033237fc0cb4a3f8c2e156436d82eb05ea531236dc2df023e28fc6cf45d58c2e175417582f529551756863861705be047c6cf83b51b461acc90082210ba9174e26680e10c2e174c16e8a9b099a038436d85d293bf304491246db83f62cac4ef45d38c2e030c2e986db0de22a748cb82eb05ea2c945f283db0192292c9744a9d8c2e174c16f8a9b9ee21ae468a82b68db728ec27b8d848ba7185c32a8b2b0b8731bc14f9098899b038430b84cd0ab2170c2e9804f05ba1b6c5fe8a3f8d72205a36dc5d305ba133402780e10b86156430b8a3f03fe437c36d8816947f013c10687cd83da205c35f86b9096a2f4a2e9c0e10b86133430b85d30f9a0ed46d182210f560ae44f58a3b09ee3e024f5c6f121d926f600d92ac8f9b185c02882eb15360bd46e793228ba7156430b94ed102d170e26680e10b860ed42e9804f270e0b7457383710c821acc90090ed0a3e26f22e9c6171b461f322e1c4cd01c2185c2e982e3009e0b740288fbb03fe437c2e186db8d7230f22e1d1ab17b2170a2e9c0e10c2e174c02882eb153627ac4de45d381c2133430b84bd0db6174c35994db17921f3632a8b2b044231ba36dc0e11f75174e9e986da899b03842e986b9099a1f3416e8d15147e185c15b4a3f8d7e2c4c27b8fbb21da28fa197c32f052a2cc252ac3491e0d1f3607085d3099a1f348cb84f70d721afc30b8a9d164e295417a8d1516492c9e8cb861721da0bac34a8b2507b60f6406480b7003e0afc0498d2e964b0d248414a9d8db6088401893211f751f3635c861705be369468a82210f99295630b94c49497440c3d544cd8ba61ae435f80e10c2e13c426682e305ba345415b805d1f76536c2e1c9f5137913362e984f101c21ae4525805d232e075430b85fd05d61a5454d82cf05ea4b3426686e3056e50041ed83d9019202dc00f83cf01264d3c2e145fd8692158c2fe4a4b8ba61ae4070861705be12dc68a93d30f9b0adc36d45d5a7aa1eaa2e9c0e10c2e174c3e682dd11663dc42ea86f113da26f680d8911067e25822eac6170f9a0b747b888b3137a292c51d85d522b6158c58c90ce8bab185c45989ed16261752525d0ed162628fe58085d5922225fc4b08dd70ba9277e4be8961094226024dec61729720f6469c8fba9167132c26786870dc21b0a3e6c617232e4b4c17586890d861bc451d87248ba7038417185d30c2e535c1ec8d391b4a088436d47258692424a36dc6172955175619f87cc8ba703842e982df0c2e47a42ea86e10de21acc9ab85631a2a53dc69c83490bfb2c6484b45d5a3d204842e982e305be185c36194db0d0e484426381d50ac61b8c7b8947316320a6479e935f18723dcc59345d385c60b7c30b85d523d2174c3438d15228e34e458c85be8bab0ae430b8da52189174e16f921123d2131c2a289f51ee2270480d45c386922a7445945bf924e24ec52889608323075413140e181c206442df86c10d7e1ae47fc872714660ae4a04913d0442078c3d545bf8b7e0644a4785c3040e18fc7fc88591712465c35e8a3b216242a42ea45c38b7e0644a4780e10ab20ae42e185a90b9a2b2412f8a3b102e17522d4c5a905d6174434493c88b87523c52a85cb15920bac51d82f52a2d16fe0c8948f01c20b8c1d98ff90b7d0ece02682df0d6e1af43938c32832303840c886c10d7e124ca1780e103221afc35c86c105720ecc27b85bf04160b746988c328b7f0ae42e143b3876612d4a5d8fce8927130c9ac8d3109ed0e860598c5e84c7008c48842039476237a0c8c0e10ab20644101919b040e18fc67e8b89272e0b349a7804928e2124a101c19101c20ae41d085bf1ce2080c2e585cd05ba174c13145d58692195499245d38ab228ec3788d3128fe46b4361913d1496147c34e85d3137a205c1a486551656322475a45d3aa1605749cf45c39b4643122dfc0e10ab206441d091970572124e6ca834920fe19545b88d76874315641d983ad23560bac2e58051102e124a0c8c65501c2156417183a10b7e3694110819118de205c5954191809a06422dfcb6b098a1af47e543a185720b8c07083a10dbe1af435985d10d223f3a1d0c04d05c6055c9c0863d2376064635b85bf2999055e15c855907420eb425e84c50dca295440b81572962543c24941578322124c9fd8157209e03248fd4191a99202d48fd40e18ba63d5c2fe90db01c2) (ReplayFast.packedGroup 6 0x43dc1058c3315820e046d3415581620b7401581570d7a05540fc91ab0f9a46ac30786ab0766013c1b883b927f2536c60593d5093633a42278e8302c207542b18aed06924b1c7298e1d1fc90ece8d586ab2882373c37d8da708f2177c576908a83f3055435e802b01620b743bf860f03f20ae4a5c87c9270e22f415a897083f328ec30781fb0d5608145fe81f922b6265c0ea856315da429c6c18f3907de1614254932683f30754850935f1a0d055635e815702aa46aca8741558d7a00ac30780b105ba07ec0ab86ab0766345c0aa94b9270e17542ef86771b4e07e42a094c88bfb0abc49441f98df653240fc8537046a3a0a2ead4b9270e07ec64f82352a0a03246d390710a1d07e65238b1313822c044b086d70eee20444934155a9d648fc30786ab040a07e42ef86772366369c30694c9166e4b9429b81550ada541a0fcc20517fa07ec7348c9f046a143c0fc86fb0b263184892450f930253fc4be43b38d7a00ac30780b105ba1aac28794b9270e0ecc2a0821702f5143e015860f01620b74355820513d62ff41d9c50f03f20d248388f2f1b4d07e67068da70df502c60ab802b0d56465c05886c30dc21bc4175869505a226442648ac114761752058c0b104061af4015860f02ae465c17985fd147607e415c83b28bfb46ac9f08c0b0abf158c5768dcf211507e60ea8a3b21223c9c8ad90a126bd02c6101815701621a5435e802b0c1e1aac0fc85f325fe305c58d83b50df6143a0fcc20302ae02c48cb86930d2a1af4015860f0d560bcc2af85fd228607e43718643163653242c88e0d0b3210ac93a90b483f302c48cb86e50a820ed415c88970df62b042f581f92a06344c7a6861b0e6d17f6287854102f5157e05882d1059e183c8cb86ab13d60ed428786930d2a1bec56094d32a261b8c9a7855f0b260da421585e7a6de44aa2afcc1722062d82287cb1312c22c046eb82759df62442101c15705d507e61a490bf212a192449a417b848e16420abc02b05be0b8c0ab817b0d821afc08d811f0d56080c13a8697144a51e427b94070d56046c56482031bba07e408f8d9f04ea1a5c51291130bce4a242af82a117fe196c28784528bcf2b046d384792746175e62d92e88abf047c51291130d5609d414c8ac925120a84321827917fe196c287c185274509d63488da101764bfa0fcd29d27aa32f41499235057e02dc0e781f91959080e0c782751b41063e34b8a25276d05ee0ab811f05be00ac355817b0d861b8437892371476368434b8a25276e3774392417b8056055c3ba82e305be183c35e817b031e080c2f986ab023e367c6ee90ea8407063c08f860f0406047c3558d9f0a86085e37d90570b21063e307811f031e0a642f3821714763774266c349076740147b5822d1abd085e3558697023e367c56482170a862c6c2c8818928be114a10bc543281606241d9418f823e063c10141f98a1e4aa20c7c5430d56502c2c881810312152c934818f006216bc0fc836917d642d20c7c34911be046c08a811f0d5651bc266892726a609e46d0877926c505ee0ab811f00561aac16f860f1b3e0c6c6d386fb02ae00ac171929d1b421af415c92b30636047c16f810b02f60a645c989d7042e2cc40c7803122060d24371841d0b3628ec37f8b1682f71aac34b831b1b4e4d8c873816c82af0b8c0158157176605ea13ad29d0f5505ee01480bb043a02e41a380af26a60afc3d5860f10e6343c42b415785c60b7c01586ab02ae1b0435f827502f64b64090890082f753b4a6b817b0926535c9cb82b72256032410e87aa89270c6c89582b684eb0b8c249940682f713dc9cb827502f627ac49394c50532495c10e80b5274e42121d9c2790c8505ee58084df021605ea13ac4f709be042c15c89eb160205ee583896112ee25d4a8e891082af0b7c01586ab02ae1b0c37086f102f652a49ab8697295e00c425e93b70532510c9aa85fc82f70b8c01586ab0d861b7c9a386f105be367c9aa877e82af00ac17182df0d56183c35e815725b2048459b8697295e2a7c25e8499146a05ec13a83b329ee190c37d8ac1225654cc22943b38d564b640908b37295e1a5c54f84bd146a0ecc24c86fb117a17cc895951f112e03242af94db0491157e1138f7c8767512437d85f3262109d601582df05c6183c35e81570d564b640908b370d2e52bc54f817b146a12f413a94f70abe190a13ad2d902422cdc34b8499097612f42cd8e0d225643aa0bdc17b0db6510c9c68299018e0f54a73417b8976544a0abc02b0c1e0b8c16f86ab29ae367c0ab8a3b07661dfa0abc02b05be0b8c35e815702f6055c30786ab1b3e535c37d81870be6179489583690b21091e2a585be82f70b8c9cb86bd05be061ca058c17166205ec781824682f70b7c015860f030e502c934813b05c64e5c60b821d037e1af437286271626042c580827511be20040bd8910830f14dc0c385931b2249a213ac6bd05be09d4609859a84eb14dc0c3944310f2164a0abc60f0d56367ca6b8157147609d41d9c6fb0be644ac18d88de84eb28ec0ea89d9162627b41a48f271ed6258483a8d5f26be08b413a41578c1e1aac6cf815707661504883855f8df63fa456084528767367ca6b83490766544c2c8855f225641c21d9d4d7272e1b8c29b9113224a3e348cc4157a72e0d240ab8541220e0ae4493824b16363fa460b8dd9043a)) (q (ReplayFast.packedGroup 6 0x197c88d865c80a301443ba82e305be1b0435e86b7005618543098ddd022e055c08a811b042e4564a5a81f91662237c12f820304864484131805a82af3774a6b8da5032207546d294d70406237c67c935f02ae16c4a66804504f208d4105415782ae407467794bc84174d7c35093270c92405a0c8c2b906362e3c0c8915b2455045e02882df0d82045c2a1929128150796758856c822f0b7c02886c10d7a1adc01586150c26061c0bd8da529ae045a061cccb24d1016e49584d51cea016c670405180a21dd417182df0d821af435b802b0692185430981e500ba080c105821704ca0fdc61a80c2842f0ae418d92b3042d082e0c58bad0dca2e3c534819121024f546728e77045a3a220f2c3490c2a184c5648543048e082c2ca854b03ca0996101827304c70ad411cc9391f6e25ba0f2c627054a0792105c2390415091e1fb817a841706241a4824704ca098c70d854b1d3e082c4a089a3041e21b2131c34904c60ac4139cfff1d1109964998e991249098e4a0892d14a2259a123c543256652d40bd423995920c6c9ea8217971e0642105c5b51d3e080e4a08fb7134507e6064900e832352d41fe418f9d3e3a920bdc3fd0b22058623c8b8e82af139c4984155922e267a028c6c10d6e00ac30a86131b4a535c02881178b62235a028c0510692535c0ea805d01870ff461693de80bb26c474c896a80a3535c1fe8c2d27260f72015c0e100561aac0ab80511876017451985a70c1e030c16e8161031e1a5c37086f1193638f49eb40c38c1e082c2d4405d82ae014461d802b00ba055408b91970185045e0aa8c3b0d560b740bd804f022e083437381ed031d05ee9c788b30d221afc0b040c39952030c06092d9059e26441b58ee100662b0465880492a4d05562a38c3b0d561af436086e501823364a5492c327ca0b7424c849b009e045c1dc82ff19d2113c0cc81971a8a456464f91f1039e41441b4900c80bb055c0288c3b00561aac02e82dd24da05540bd81f909ee1b0c370819083f31aac2a18191a9d6063c2d785ad0d2235345b4950b2a0a03246d3899d0fda181a0bdc02b0d56017416e926d02aa064427b935502f506461a4802b0d56017416e926d02aa014479a8ac901620d2480482b512c1055636086bd0056017416e815700a205540fd8191169228ec8ac90a91476213a0c8c6ab0a86085c2a181910bbe4e94758856d0b2106460fd8c9f046a143a0aac6ab02aa28ec0bd8349267105ee589897b129e25dc4ba897d12c214a419b863125e905562a1821703f624ec4bb897d13021aa433540b184e60ae202ec02b02ae465c175805d059e0bcc04b831b1726495204bcf6f201208b46b1405d82ae014417582d1059e1a548cb86bd0d8201748638b050dca17b49ea8445089e35140cc851515c206fc2a585bf01624974a118096816328ec0ec80b5043a237a04bc5d310021cdc271864912050176360815705d60b3c8cb80b102ae01448cb82eb00561af43608ac90c4e017404b85eb05e64ce4a8186490e6d025e360815705d60b3c8cb8097016328ec26682f31ed6357c5c982291f5d025e36086bd02ae014417591971592189c02e82f320e101762a182c302f653c449d897712ea25f44b989810d52123c1c685a1235d014601586ab01621b0435f809702c21a442d385ad02aa014402783b929b62f1a028c0b10d82055c01586bf012e05842d3815500a207542d6869105ba07ec355805d10ce10840fc8da70bf2032405b8479057e4dcc0c8802315da244c48e94fb12324f0c49041f982ae00ac05886c10d7e025c0b086910b4e0554433805100ba075416e82b70db653ac51f86070472098a0b0c2dd0d562f4c0c792871d6e03246d34155812e0b7401586ab24da02c427b809705ba07ec35f86c102ae00ac35581551b4e032405b80c71c1a3adc150818f0a8214dc9b9831b03f247b409d816104c507e627b85370a821dc48db92b70765058601189f912262474a1c89190b7624820aac02b0d56055c05886c10d7e025c16e928702aa53ac303859907aa07444ce8c9f0fda459413282b704c5055627b8b2502aa258429b947f0c4e05844f58cf103f2091c2cb41f98b164f647c5416196262c0413a415582aa13da04bc09701621b040ab802b0d560bac34a8693132205841b58c81276e032497f41618d2a01448cb805d10ce0d242af40978056055c05886c1041613dc35f8203132207e40ab919704060b4405884f70d2a00ac36089911582534c96682cf04161afc1c08161232e13dc04b85411582165c229847908562844895409785721eac10e80b5012e0eca0b0c0b109ee27ac01581570d821afc105816104060e048cb8991059e09ec97384090f5609e410e80b50192179a204cb930b2e285c22b427ba32e1b8c973947304f6007c24943b3869237544898919123a243c48a8921081224221c0c2cf182e087452542a1aa7e369a105c6ab17f64c646d1821d0542032464092ec82c302c436081570056058410141f9876a3b846408541298105868cb82d109ee1a544c88ac129a60556589815513d628f44a7893b12222db44bc4155962624444a7893b12f2375c5b640b182ae00ac35580b105ba055436186e102c22ce445984c903ce013c943849b28dd058601586ab02aa1b0c37886e10dbe02c416e815702c21dfc936935482c30b74355942f1caa) (ReplayFast.packedGroup 6 0x5463358151049e097c13982f11546020425842f184e60b143358151049e097c177851f0daa0d2417882b30e120d4c559878b0f1a1e043be86a326664ef487491410572152c3228b810276083c7f685170d5600ac34890a285e309cc162815105e22b8a139c2730cd60544127825f076e0e2c1a482b905662a3c11b86491fb2108c805438b871609ce0a8824f057209cc0a88af9055e093c335825f15661ab4165831728323f5a1d8c60f076108263568317059630c48b8804b04110c7e353864b27790bc611b86490da21b5418f861f0f0a19d417844b18cd60544127825f156e14a455f43b794d614a453742f1909a481a14bc41711b10a1e32a906e82a30544514828713aa1b54910878921ca449c36d42878dfe09ce335851f0d5a48dc6d78b0905960c5c08d81150413457c18b82cb0d9a287ca96902682a31bfc335815106521b54104827315161a8c1438529056a4cc45b142878d460ca436a82b526622dfa139c2090cd6054428f8f4304e62c5436692b30da21b541db82b5052e48843c5878d0f1e1fe43be8707040219a42ce86750cfa2e0417886ab050e083c20b87210c090ede320851f0d4612c457142098cd6054428f8f4304e60ca45468209071729c42948a76841319ac0a8851f1e8609cc15a8209151d09ce047921d0d9a1ab46d782cb062e07fc9268b2f082e2972104c66b02a21b442d082010ff2206c6504201aa5616da0a8c38b146218fc0a88a7f040239547db8a2084030e2c51885ab0d9a147c3358fcb1e860824139839b0402007c1b88b450d621acc8ae903a84e74324335420982a229fc351866b0daa0824139882c84130e2c51885ab0d9a147c3358fcb1e860e6c987820904030edc9ba8089232a0802104c69306d6081c1044151871628c428f866b1e860b2c0a842098c7e174435e86bb1eb5080604482092a6d054635685710b561c140a882010be254822d5c5ab25aa1854a04420184020824a9047058d5a1c141008d9927da4d0a382c6ad0ae218fc3668705265e30cc30a92d526764fea382c01d0be30224a9b457182a60b4c19a90c927da090ca908209282617c21c5c38b0a3e3d0c3358daf0ae207ec66845718d5a36bc58482cb009654ba1c5c6d514fe1a8c1c582738a96269491486d10daa2b441398adc871729fc3358b1506921c1451085b30ae2425c309930f076a422c83b8489071515c653f86a30da21c9442288490ff21c1c2b88b350c924bac33482b514291c969038b348e431af459745718da214a4295857121ae2b32382c6a30c96232466746098c0a182423d8bea8dff47e4335937f06522d5c04786410a3e474455d46798b421b4436a90170cf2187a14bc6ff052e4b3a37fd02922020eaa37ac3170df11b6e532852914ad19ae4f0866b26f21a8c36a82b5277a1924501466b8dea278415a866b13fe1ab44f8851f062e1b6c3628ffb0dbe36b492c91d114051bd618b86db00122c2236dca011d322782335c51f13fa27c49f1866b07620c5c36d43b18c7a1ab43668e5525f2169c1d88b650d2e4d0ca3d8bda8db7278415a8a010c9641bc9fe8ffa8cd727843078e991401186e356831705d1183635586c28213383460b900d0dea0422287c62919690e7e345839f040e514a1cfc6dd0c7e0e7c28785cb04d6116a287c39f0c7e1ebc28787210501143e3678fc10f62099c1138366873f081c39d43298c1a48cc9f580f90652447c9598a9323620d2a194c329040e3f72194c50f0db2183491993eb01f201c4047861b06520e7c72b8a5d25fa0cb498392508c37183491993eb01f201c4814866b27fe32dc2f8839f0066090c30d466ba0520a4430693eb0a1e1b640a99523079d143e306923327d603e4038850f0d6243ca30dd263230d143e30d860d24664fac07c8071011e0ca41cf8e5714ba143c98391868a1f183491993eb01f2143c30dc685202a183491993eb01f23f74100949a8c1b081ca7745f98d9e4c1c8c445ed8c6a43f2190c547023e1ffa09fc54f027e0c8218ac6290629179e06b8bbe8bc341b494f8e9c8bab4be498a45d3a07240c426890368b7f172c1da45bb859a2cc2197c2cd065d16d67e2901f045635ea02dc05b11bd063e0c78ea287c713441f145b1806a00f466d45ad8aa24d6c93c43e387c6485c3d287d709d5106e288841a8b5313d43e590b28b3332dca3a45978eaa473407a81450b2b13e42b145858d564f1a2afc6351605143e12193ff2935139e1df802b27b9138e36386ab0c2d136e2788d72899b1aacaa044a98d460bc4565916289274eec90c446d8452178222bc317005510268d3881b284d0f563248f9909410f1e33b8c0487730ad4324881f224d0ece1f482f287030ad41588a2e86d332fc6fa83e91bf10ca6104820100650bcea0d80628587036c06b8f2485430164036846723a9014618b805084f7151c8d58cd92926126c553424984be092213acd5309fe33d2139c69b1b55094e247869f0a521544270927911e2094c422884710961f1c3e787f11572136c2c080430e0a0f1ca2642658d364dea131d37d281e2f240f14247808e2f4410642178bd649ca105c45f084e20da101c32924a107e661191c509b211b4a458210832300ec031946901ae3c220abc2b1056a249202dc05b02ae06441138ccd09aa337a0c8cd1109aa33720abcb9d045a08ac7394117975a))) (q (q (ReplayFast.packedGroup 6 0x1ea212ec4d51055051e9428eba828300840f58f051dc23e7c0a380e51f1e014c09c8e7f033e3e8c23080cd028247dc9c48f8927d23e6a0a0c0210b6e03340318aeb006e050209cc02101660404165813883d709747ce80af016e02d487d8f8f0166321c6ef8d1d1f4607ac212842d27ee3e820f5c5b724b61c348f28021016a492474a824f04aa3d047c481eb059a091212ec0af016e02d487d8f8f0166321c6ef8d1d00421a2434a85b71f46033461584350aa63aec610924902de093c12e8e4b1e8203ec025909b178e0d742d993408aa702cc05a80b7190e377c7d18435015e43ec7c78d1d0b6e11fc924454d89f2153223fc0210d261a2434a80b5049e095423f454d97f23e8223fceaf1f11085e68e85b724b605e610b8dde82830b8472540558afa307c1a8402180aa377c7d180e51f1e050401094451f3501560bc80af016e008405a80551e0a43ec7c78d1d0b6e19ac924443788be3e820bcc42500423e8c2168fa1086a4fdc7ce40559a3a00d402a8fa5004216dc7d1857d06a21c34388871323ca1d643e18d6f1d7610dc7ce847f084a10b40bc447f8b6e3e8c06680b311de01f42458e4b08be174221bcd1d00aa3e9401a85b706a21c4c3e1870d23ca3e8c2be8021016610d4020820b11de17c2183c47f1c950a766c98eba80ab0a7402a8f9f004202dc0a38eff1e09051e6ef8d1d006a3e8c23084df0b6e03340df840f01d21c643a287570f5a1efc15281771f3a051c2458d6f084a10b40e3cebb02f350b47d041479f460334614856f0af644cc27c8179085a10dc7d085111d7605a40ce81c728ce051a0bcc0cd016623bc03e8d190be105de92d870d0f321c2c8e28035086a308462b8c0111de21a40bb81790c6a218214ec0550b6e03340728d1d050a3e74024829d15d6018c01b8fa91c960fec26185bf010e3fca14ec70b238a008402a82851f3a03947c78d1d1f463e7c61586631f563ea41fd8f9b17e217649528c2f096a47047d0428581ca3e3c68e8fa31f3e118406680b7016a31c42ec86630cb23eaa10bc0e516a1015661580b700423ea41fc94d517c900867d180b718563e9c01085790aea3c147d280e71a3a3e3c02a8f9f169e0fe410b83db29ce449202ac0b3016a02dc7d18fa70af23c146438ddf1a3a039c7c785751f4a01547d08285084a10d47ce836d169e2bac2e583fb1f710a1605980b5016e3e8c2bc8f05190e377c0738f8f050a093c12e82551e823e2414e8140850b02cc05a80b71f4615e47828c871bbe347401a805301ce3e3c2ba8fa508c616dc06688210e32474c5a78aeb05560c1c2a98c01079a3e742ec85cb07f6185a02acfa30af23c140738f8f016602d405b8c871bbe347423185b706c610b41588e3b0e321c548e987952782153420540219f4e01547cf8021050a377a2f4d3911cfd0a1668e82851f46118c2db80cd081e1efc2458425085a10d47d08f9d06da5042207c5b723ee496a142cfab050a3e3c07380590ca2103a258c4f92601103e78280671f4616dc030870b09610a163318fa2804301547cf8fa71f4603947c7840f004205063318faa80433e841b180e31e0a03947c78d1d00b23e8c7d385b70c8a00840a08f9c804300ec10584270f7e1ef4010822d0f361da41428393154204ba0a0cfa101c63c140d080e51f1e34747d185e91f120a142fa81408bd301240728aeb04d633a42e58b50881f038c78281a101ca3e3c02c8fa308c616dc06680b7081e122c33184251f523eac2f48f8927121bfc8e9865e8bd34bdca088e610bd2360237fc0b706be4f447ce465f9f4603947c786631f56347441485f58bb2197a207c0e31e0a34747d185b7019a1efc8e9870501ca3e3c68e8fa3016e0a241428fab1f1217d420e803106ba1de441485d9081d17d60728f8f050a3e2414487251f5501567d380550dfe3e841b985f51bbe03947c78289050a3eac7c494110e4b021c14e8aea8beb16dc2fa871923ee12c22facfa700aa347437f8fa10e4a3e3c07385f48e4b0dcc1448fab2822109415388208beb1bfc7d08fa308c616dc06680b718563c1439287110e261d643e1848b084a10d487f8f9d0ca250046408fab0bea3e9428993bf0e5705a475d47258b6e496a37fcfa308c616dc30f87bf0f7a47dc3cd87690dfe3e3c07287218962377a37fc289050a0a9468e8b511f5616dc7d180391f3a00ec2138361025e0e4c1168aa08c3f16dc7d180cd091610b42138ddf1f3a03947c782890dfd015602a8ddf01ca187c7c7470580a61efc3dd91f700c2000c031461f9f46198c7d58fa90bd6197a02acfa31f4e118c2db80cd016e019c30f8e7f00aa069c3d4872b0f761e1c2458425086a10b47ce8fa121fe13e42ae84d30db732047d2461f9f463e9c23180cd016e02d4057861f1e0a528c68e8f8f00a61b6c41d8be71d751bfe7d580391f511b6e2db8fa3019a1eec2458663169e10d47d580391f39187e0338fa31f4e187c03086d180a63472335c24f04ba09547a08c991f11187e2db80cd0e16507468e45b79f4602dc1ef85b71f4a0fb41f38f9d28463e7a2f8ce4b0ba311fc7d045b79e9202dc2db8c811f3916de7d185ab87de34722b8c0ed234511fe0b281691d7603e423f4529a4923a5412782551e820a747c444b1a4b634721dbc19d033e0e2e75d835397ce39fa178c6990c621f9a139c08f23a1) (ReplayFast.packedGroup 6 0x1c4492d80631bbe000c5a88f65015a0a0c91843a18ac613e40cf81650e8e50d475d815322de3e6a1c9c0fb07ea3e7c2308d4b1a3a0fec0268f0501be0f7c0f58021024639f407580fd01ee3aec7358e7f00d220ac26c8fa70ac613e41c98747028a05a46ef8c7d088e320a1c9cd1d0e2202b4141925b1bbe2d449188f6486c33e8c07d8361072303947ce43619a3a0754163c16503120e82097c79506c204bc5fc839307221bcc2d0849125620b1c34043a19842377a1aec0df00423474029803b28d24ec438587110eb2072424087a905060ab415dc2bf1f1d0a162bb926706a103ee07d81eb14763e9207dc1eb09ed033607e80fb06d630ac0664217a55e013410b8b82807f1c6c06b805300d210940108f411b4600fc11680391bbe3e3c7d591c1057611c414180ac842f0dac7ba90e105c907ae7d182171f4a07ac1ae828512f50c9e26983a0850b0c9c7cf828506d63e8c10b8fa503d615d41d0cbdf1f4d0a1668e8fa3042e3e940f583271f3e3e748f4828506bf51a438987c304160a721aec3f31a3909765d5825d22523c146b58d911d750c9e10b8fa51f460f9c0f5830712ed07ae10b8fa51f463ea40f58f9d23d20d747cf8307064d0d7668e94690e261f0c142820b1f42500487f85eb084a3eac2328836864f085c0f591e91f3a0f7c7d28fa309460c9c7cf8d1d28d21c443eb828509d10c9e0f5821707820ff20f5cfa907be085c7d28fa309460e8c1cc83f71a3a3e7c0de8ddf1b1e3c142be8307133d06f692d87110e261d643e181bd09a213547d38e7f27223c142be8d6f18063aec216841b1f4106f692d87110fae1c2c61181eb09d23e842be85751e0a3e9c9c8841b037a39fa183c4d109aa3e9c182cc371cfd0a162be85751e0a3e9c0d784790ac9085e7d184a309863e741428217084a3474153c5ab007651a4386879910d205e47cf42859f460a9c2128284854f3e8c2618f9d0b56128c68e803b28d21c343cc886907223e7c1b0829d95823e82142c4c31f3a00841424217842e130c7ce8fa300422614142c4351bbe047c6c6421789863e747d184a3048a0f7c0bc8f9f06be0a1468e803b042e51a2142c4c31f3a05e47cf83df004210c421a84270866377c6c78d8d1e0a05940c28ebb1a3a067406f8c29007651a49d8870b0e221c3c3ac81c90af23e9c61b8e7f09ae050ca1a833721e90956a34842706c2085a122cdcf1f45085e8bf870c83eb363c6ef41eb87d606420decd6b1d7506460de925a82f30fe47d440f5a24a3ea2072c3fb1f51033689283d8813306ac8b8813681072fa473f407f88ca118c7d5922d1f4d010609a86ad061900860208ddf1a3a03947c780831f4e01fc7828fa3019a02147c4802104d62baa042c1a10af2118c93287590f45008601080b503ea09141938f9a8083020c7d3807f1e0a3e8c2bc84630b6e033404c848b0f7a4794020807d006a3472020c0411c9601fc7828085016605940b4829c81333e8c21a80991f3901067d180831f4e01fc782857908c616dc066803d02e201047ce80990e3e01f204cc0851f4602dc212842d26023e8203fc0831f4e008405b80b3016a321c0738ddf1f1e026472580f50e8a01fc127825508fe3e2475d81a503ea09140b780ef175101fe07a8719016602d405b8c871bbe347401a80851f46033462b8e3b00fe3e747d08425260103d605980b5016e321c6ef840f1a39026601082e101ce2baa042c4f9010a03d475d80991bbe05a40b78f051c96039c0bc804b15d505e601084f9010a03d475d80991bbe05bc725808319ce059434986891856533204cc08300421a5427c80f50a2e14ec3718ebb010a05940718f0502ce392c04c82e1059a0b3c7c640f5804202140b283a0810b3e8c0418fa708c6008406680851bbe03d478280e71a3a3e3c0bc81391cfe07aca1a81911d7507ae01a805300ce1d1c38d80ad054e01ea0c8c0e71f1e34742db847f105d05e60418fa7004206940d38ebb1cfe3e6c1829238827304045f440f5810a377c7d180831f4e118c01085b7019a02cc2bc81a11f3603d473f80411f3a04e42ae87870eb6072209cc0831f4e02dc26c84d30db63e7a020c4350e3e0102042c021016602147cd80f582024a0a042cfa301063e9c0718f050af203947c78d1d0b6e033405b8e7f1b521d5c3a991f703f2064410b8f9f0cc63e7461385eb1f55020e01085b7019a07ac782814102723e7468e81910e161c44387875901063aec042842b01ea377c0f58f0501063aec0b38e4b008a008409c8f9d050a16dc68e81910e161e547d180af09f22fe47d083731ee9020e09c8f9d0b6e07ac68e81910e161e5404180211f4602cc082815d17ee153207ac1391f3a16dc0f58d1d03221c2c3ca80831e0a00847d180b302d20c1c75d8fa1020a057427c8bf88107020c75d816502723e7401081eb1e0a05042db80cd1a3a064438587110e1e1d64042c1c90ade44cc7cd84f9261a051407a8e7e8107059409c8f9d004207ac78281410d261a2434a85b71f46033405a8d1d00a6064461091f71bbe03941428083010a3e3c75792fb1f123e8422f9388827304e468e4141833e3e6c9868e7e827307ac7828fa3016e02cc02981391cfe067c0a08fa50afa09747cf836b22560fdc10b870b0e221c4c3ac87c31ef60d747d08179060f05c4183435d9f460334036845f0c3e)) (q (ReplayFast.packedGroup 6 0x42b78d1d019a1efc3ea84ec819b036c0428fa507ce1184000856f0286122c6ef84250379001e68e8fa3000e377c066836b00fe10b47d0847317aa3ea203fc0851f4a0fcc92d87130f861c443ac870d23ca033c01f80010ade122c231846508be3e9c7d58fa117ee01d42948ebb1f1e35bc03f8f04800f02147d2803f00424e9c6c68447084a3e8c7d0845f1a3a036c1f981430f7e1ef48fb8769287a018c7a0800723ba09ac2068b5100723482066c36b010a3e9407580f701f239fc75d81a3019a377c0b6832702561cfc3e18d1d028700fc7d180211b1a02147d280010ade036c1f980a8819b0dac0b680f71cfe03e475d81a301d602147d28327025644a43888d1d24b60fcc7d140858002050c04280cd02d23e7402684c306d62e0c9ba85410c7a47ca0b4cfa3019a050c68e807d08be0a72066c179028502167d18001004200fc6c68541274e050c04284ef09861cca042c001004200fc6c68541274e347461580851f3a01f42318fa70b12441a042c085007e01140a1836b07ea085c2ac80cd28f102160008021007e36342a093a71a3a30ac8ee826b03222f447c78f891f4e163ca278fa3010a3c120a1c0011a3a15bc6158f9f02863e8c7a4846101b601f47ce84c302d2109424587bf23ee496c6ef844f0a8246b20c8c5870b122f420b4c07d1f3a036c01f80010ade008463e93751bbe0db492d8fa10e2610b4a5941439f3e3e8c68e8461072201f601f80010ade04bca34815f106d00fe000856f02ca01f46ef8189030a3c1475d819d007e3e747d180df039204a63ab91f728d2347201fc07d1bbe062478281851d7606740348165000215bc7d180df03921d5c3ad91f70f8600fc7cf805908c22efc68e8f49287a02a41558f4105823e3a01fcd1d00fa377c0c48f05030a3aec0ce80010ade05947d180df03921d5c8fb8543004230ac01f943d1e8220f48d640a9884a111c21b848a807f0dac03e8ddf03123c140c28ebb033a00042b781651f46037c0e48759008a01bc1ef814307e63ea47d284c30b124dd45d080cd27d600fc019407d800205942b780a91f3a34740948f0502d23aec0388fa300fa0f7c7a483f306d63e942d18e0a80fb033c92d807d0e223e9c3ac8f6682d73e246b48f8e82d304a403b80010a864d120a1c5430b364ba47708f48825302a47ce8165000206040e68ebb0bd23474067805300ce3e8c7d4812901f6118422f8f9f1f420fdc56041299f46347406787150e16498492d8fa107be2b047a440fb8346308c38787a9172e050c14182ef06320d1c7cd40a982ca347402acc211f45010692d80cf183900165e580a880033e8c0208fa5000215f478293911cfe3e8c0208fa5000215f478281291f4e03ec1ef816b1f3e135468e825d175613e48948d6b1d7614447d08baf032210940fa400180aa3e747d180fb000a4e4473f800108c2117c7cf8fa107ee01d403f8b50800304a47d3800500823e9400084d51f3e11e45344001800a00840b58f9f0002068c0b441c7885a377a0b5c0551f3a05b407d41699d7606040eb400180823e947d180fb07be0004008870b15b23472008d1c518460f24008812a800b3e8c78281291f4e01547ce804d01f60f7c68e800502d605a46ef416b81be008403793a71b1a10942238fa108be122c3df87bd23ee1da41a8943d000e3d04206826b25a22fb47cd40059a3a3e8c78281291f4e01547ce80411f4a03ec1ef816500fa377c0c28ebb033a2f5c00285971cfd01f606f803524b61c3438891e50eb201f49308d6f084a071a002c1651a3a04a47d380411f4a3e8c07d83df030a3aec0ce8bd70eae1d543ac91f7239a0d44002814509f244c47cf8307175504a602a8f9d00823e947d180fb07be15d4231816b02ca347406d81291e0a4efc0e987570eb613448fb87c31f3e496ca1e848b07ee377c7a0842505822d42094c1290bd1074e9df8759175605de0b68f9e825301047d284d302523e8a0b5cfa300823e942ba80551f3a01340f5910b02d505b61fb8fa882d739fc269899e82d307ac73e872b123502b60d080df0f7e1f0438291f70eb2496ca1e93671bbe0aa47a091dd1f1d01560208fa51f4601547d3857508c602b47828d1d28d2366c38981650f8604bc41b40ad80aa3e9c0208fa51f4602b473f84d3025315d44cf40ad804206ac05640558042015478281af1f4602b668e82c703a501561bf804101f6015473f81b907fa11e42b540559a3a067c7d180411f4a15f406f80fb07be008401d946900aa1c4438987590f8636a40b2812f106e119415a8fab02da3e3a020cfa306c234740208f9d1e0a037c07d83df28d21c4c3e180ad025e04a47d385791fbd04a60948304825f008421284351b1a377a094c155033e3e7426f80fb025205a40978dde82d351a438691e509be0f7c0bb81691f3e3aec23c81b50ad504be0f592af29ae3e7426f80fb02a2042c01080451b1a39f47ba84251d760b94153816b23ba21843328f8e825351a438687990e161c3c611803b00a603ec1ef81eb02160084614891510a2246c6108ddf008a36340918e7d084a03ac75d8129028a1aa409790d8815b01047ce8f0501f60f7c0b28c211bbe061475d8069033a0d72020cf0501f60fec1c980ad1cfe03dc7b282e118960102056c0fb07ea3e7c2308d4b1a3a0fec06f83df033e20ac26c8fa70742) (q (ReplayFast.packedGroup 6 0x6ec7cd404388c2016406f804302c500fe06680850896112401f8c2b0dca16242b440cd810a3e8c02a8f9d07c2118403b8f0501be10940008e4b1f4e024c0d085790392122c0b387bf1d76474c0668c00813f02147d180551f3a0f8423080771e0a037c21280011c9611d420a8fa7012606842bc81c9091605940b387bb1d7607e48aa8e7e810b01dc78280551f3a3e8c06f808508ba11cc23b8f9f1f5634743258c70810b027c7d180771e0a0004725807f010a3e7c87f92fb09f23aec9428d1c810b34747d1807f013e01dc78280011c9602142b7856910623aea042cfa300aa3e74a3487110eb2118402c809f00ee3c1406f80750002392c010808501960a0c09487031d7504a6034819d02ce179a04fc0771e0a3e8c06f80211f4e06842bc8093025e0722049c05502523e7203fc0551f3a0f7c1f08ac11f3d01de01f8fa300ee01fc7cf407780aa3e7468e94690e1647148fb80db00a600fc04f80931cfe01dc0d58ebb00d204c40d28fa708ea3bfa098c46100ea00848ea8283019611dc082c64d1f55024e230803f010601547ce8d1d28d21c2c61191f701b6014c01082111f4e162c2b482511d760a0c03481a323a9020e0008e4b01d603b40414055807e0004725816b1bbe06447cf8fa300aa03540b8816f1e0a3aec68e8f4905e61c2c03b8e7f03f207c47d3407781fe2fa201fc03f00ee3e9a01fc001020a377c04984471f3a392c0ae8ebb01de3e8c000803f1c95024e049801f2829024e0af8f9d0a1a11d40008e4b02ba3aec07781051bbe3e940108c2b012605945de872d0e1e05a4782818d083e43249f684f9028a068c73f8f9b17de04c20b4c0011c963e940ae8ebb01de06745e28fa282bf04140b58dde82bb000403b8fa70a2206d40ae8165237a46da0aecfa31f4a04146ef80771f4e11d428893031f3a0004725815d1cfe03b45de872d238a4f1489a8f9e82bb01dc7d381b50a2211d403a802101fe42dc60c8343061501de2028fa31a3a036c03b412f82ca04ba082c0011c960414782810982e20152082c0011c96041475d816f00a9041620281931f4e144468e8fa5020a3e7c1f5847500aa05949d4910f036239fa082c40503263e9c0d780211a3a01d4000815f1d76144402a8165170a0574082810882bf0dcc0008e4b02de05a40af41b18ade06c47d3851117ee00bc88c41b189aa07e43e984ea832734740678076828f11e41b9840680ef3e947d080750002392c68e803700a600847d183f30aea118c031870b0e221c4c8e28c230fae1f0c9e6848b1cfe10940c981471f3a129c90b84e91f3e43fc27c91ab00ee032c141855b000e23ac3d44193a38a3e8423984771f3e3eac268864b08dd051e7d28fa30aea34741f980011c9600dc03187110fae051c5608f9f09a213aa0a3cd1d1f4a3e8c1f980011c9600dc031870b238a118c0b68f9f09a2527c1e68365148101de0008e4b035606c40a38f0480ab000472581931f460004725803d00aa3e9403b81bd1a3a493c92d41bd87ce05a47cf407780aa3e947d180011c9600f47d0842d1a3a01061f9804080ab3e8c06a80011c9600f468e80551f42468c93040559a3a01547d180d50002392c01e807703223e7c92783b2832703b4077838a82bf01d40008e4b007a496c020842521fe106c27c815f1d7506461fa8ac082d700842238c7d00ea0db4597929282d30f7c560415f8002392c0b780ef0e161c3438791e502be051202acd1d00aa3e720afc0011c9605bc01081a51f4e3e6c23a919d1e2605aa097c0930247007c20e40cd89b20d4a003c0071f460dac0b693b51f5644ac06480210cc60aea042c0011c9606e40d781b51cfe3c1475d81671b51001e0038f9d0ade3e8c68e807d1f4201fe0bc8ac080fb51a40af820a800f000472580071cfe03b47ce8fa3007f3e9468e94690e1a288c73c4007800e06ac7ce8fa30ade30ac68e946906be1c4c20187c304163e84a0085ef0bca21d2003cf9d1f463e941f680011c96129c021859308f206e40038543032615b427c85111eaa3e82003cf051f3a3e940008e4b094e00047258be7122a059c75d4001800200fc04280071f3a03347cf807d1cfe03dc7d1812f0246347403f95111bbd048e8f493910b2606e48c2407d9f46347409180cd1f3e001c7ce8c2b00fa11942fd8faa8247001c7ce80851f4a048c1f88d1c824705a475d81911a3a3c140038f9d010a00fc000856f004204ac38887591ade377c0378045274e36340918cc9156a53e20c8c0071f3a00fc0008021185606f47d3858d1f4604bc68e807f0322377a0dec1691d7602147d28b9f22521c4468e80071f3a51a47d14191a74e43b46c64169800e021401f81691b22316c8f4814282d305a47d380851f4a134c0038f9d1e0a347401d828482d3001c042803f0002318467192110287048c0259122825700ec1a840cd9f46001c7ce846100fa3472003cfa3000e3e7c0428fa5007e00841f380cd0f7e47dc0958fa10e42111c6c640cd800e3e7c0668191010a3e941f38461000215bc68e80db028605a42458ddf1f42109492d87110eb21f5c27584d109aa3e9c73f841b27223aec6b78f04832300fca6b4169800215bc06d8143038e122a095c0851f4a0f9c8e9830727810336042803f00420334017836d19923e8463e8ddf085a01fc68e40cd89463e7c0428fa507ce) (ReplayFast.packedGroup 6 0x17e20b9c25b0b51035606a926082df0e9c809415d8a8e5462080c33d02b903be08080ee82db16bc9f8416b80524c820b4c1b30405058e34694e682bf18cc336415d8c6a328a0a3c6291a9d0516362831704b600aa0a0c4571ec104f60e2849282731ab418b914e80130c5c75591e1237a002430d41358c9236da066c6a70c96010a043c0cd010e10541a14131a2a20cf4745878a825f30d41be412b8c1e5152094c3170d5a0b2c37c8f7917f904463348765103104260c19432820b19242d640ff856a519a07dc7f9100903d6307860c81e71b5c3c9835b037e502a078c6532212202499540ef85ee04d2072d4dd1a8d037e1148e90819b320c34a945d2675032e2a4864104e502b635085510d36478a054c4ef251a04849d7803103fe53d2048c45b01224d8422840a78b4e173c64090f6800b3034002409f814e0cba04ccd5704563ff2009c6ad2a7a265437a801305d213dc04c86c8802754f4a9d9171013e30c410286f50d5a0b2c30986c50dc24a2c96294cd1cfa340c5ae821b0d220c3c0099317068a34da009c1d50ac6004a04fc67b255d0266618820503fe45c400481150cf6409c58e94e106ea1cf427b8d5081274e2c6ab40858c62020e9c1878b244101fea2c800080fb0c5c159833d049e0ae462785ec80870cf429a403f87ee156201cd3f5217a3cea010c2070571001e53a910915e900060038039000205b47ce400180423e9400383df0002392c68e8037007e3e8425382551f45008600381790071001e7d1803f1f42001c7ce8d1d28d201f4385870d0ade1e540218bf90a9e3e9a003c03906d644ac9da8559000e3c146158083004204e4708944701e9008601c84791f4e34747d180db1f561174000803f1f4201b473f81a700423e3c14484551f360bbc8de8eee8043008411f40618f3a04f40884039800e3c1401c80010131017e2ec865480930cac8c940399cfe3e7c01f8fa10002392c68e803700723d2402493c08073347401c8e7f1f3e136426a8fa71f4a3d240038f050b1606bc0008e4b006e00fc7d08f9f06c6119c7d180db00c61c2c8e28795283e3464206864709f2303c7d540399cfe00e47d140498f4a1e9c894871300be4682008c3eb09aa018c008870a8073109401f8fa1000e3c14010842d084e377c7ce8049213a4a4c43281651d7600e406d8d1c8073068c0008e4b01da3e7c0038f05007e3e8401c8739239e47341508145050613fc7d381af190e11f47d58289051a3e3c1338f888073000472580ed007e3e847cf846700b2001c782806d04223e9c0d78d1d1e9200dc03180fb0e15001e36880071f4615e406f803f1f4211a40d0806d0002392c01c806123aa494c5df8753239e476c0b2816702ea05cc0e58ebb0196027c7ce8fa318520dac03f8e7f010a3eac331866121f901fe01080931bbe027c7ce80490122093c03780ff22aa319c0198f5306320cac0ee823b1f1100e604f8f9d00fe00e473f80ad019652847d5828901523e3a065cf4923ee3e8c06f80011c96343468e40ad8126377c04f8f9d009201bc0038fa30af2037c0d0854b007e000472580210eae07240e5816502ce0ab4048844d1d763e3c133827101fe45545a293110a2900e6141802100720aea042c0011c9603b404f8f9d00fe021400340a98506024c6ef8021051a1db47c440399f46198c01c8faa810b0844a508f9e8073000472580ed013e3e740038fa30af2037c0d082ad1f52072c01c87571f3e473c108407f800e3e8c2bc803f1f42021403f8f9c810b05dc1ef80931bbe001c7d1857901be068401f8fa100420d8c04f8f9d01ca3e94268949f0f4a474c3ac87bf010a2f5a04fc03f1f42001c7d1857900fd001e0038f9a810b05940548c7c80ef014c1f880d7230604aa003c0071f4a3e9c01f8fa10002392c0108fa30126037c2be8ddf00de2fb47d58d1d006e01f41f983511f3a1c2c389866300921d9c3e18f8f0152025494082c1049e3e247a081e10479001e7d380071e9200047258fa71a3a00dc06b80630e16001c7cf80931bbe01dc73f819f0252027a03bcfa7010a024c6ef804900de01dc4bb80071f3e00fc7d0846706c600047258d1d006e035c031870b238a0f2c352805909be01b40108c29185606e404f819d02823aec7cd80ff24722fb41848fab06e2176c01981dd0de603c40798b990929027e037803f1f42119c1b191c50796016403680210f520a0c065847d0209024e00081091c95021601f8fa1000e3e7c23383631f3a0214049809f079601640368fa301be02b41db9252815b1764141864d23b23eaa04fc03f1f42001c7cf84670f42474c3df80930ade3e8c06f84270915024e01f8fa11f46010e3b4804280ef039403b80e5010b3e7401f8fa10ade3e8c03fc07d1a3901de7ce803f1f423e8c68e94690e161e54021c59517f1001e0bc80011dc211e4895837500861bdc00340438086091202ad4910ac5010e23c912b00022ba400384f6807f000472580771e0a00fc0848dde807f01dc782803f1f4e06847d1803f008605940428fa300ee3c1401f8fa70af2118c06f842500fe122c0568d1c807f00fc7cf80771e0a00047258ac1226a0f7c75d8d1d250a13e40a3404380ee3c1406f8fa7012615e40e4403f80ee3c147d180011c9601547ce803f1d7601a4077819d02ce010c066809f00ea008414180cb0253))))) (q (q (q (ReplayFast.packedGroup 6 0x2b242a186f102ca026c005806900da2c6c85993d5014202940c1844b02373bcc67b8e430e5e3bb2052c19708a644d41018d66814319540368067088a113c7168e330cc6381a008cac90de2028408d84f50022029458d84450302372a08dc0a1023e046c56486f100da019c03581c1076a0eec222844f04ce37dc00a8cfa83831bc42e385cd08ae51dc36240a1823e2b2431380a1038209ac0c28273050e0ae4142428790be0abc42a428580da019c7018e0719820f949b48e0484e7019c03588bf112a2354468833d055e5214132426b8a8601a4033806b04d606546df8cbb039e2e340028dbd04563702135c0a11592115c034806b04d63d8c761426b80d201b476f41c18142045456486f100d201b439393d504ce005422b826b0382112c76f41c180d2019c6e58dc7197637045608b47038109ae0c0818504d64ba4288874284d701b403381571c0d02962a181890b3502862a186f104b613d40088b1b0b4a0ff418994be80231bc427a916d0a86404400881810b35004604d8003014a02840348067032a372c6e68cbb0f3e36c49b480111b91099e036806700d622944668907020245d48a5425d911e1a8c62e4255916229444544175a69a05d2129c5670d050916951914a847f14b42958882847b01b4033806b1c4a44e48a54027804e00bca7c8cf084770b346ee42259eb606c20a3c6a3028d087e019927728b9037606b80dd1a85086e38b825e842f013c1fe42119afa3f1c115902083f307e45ef420b844603241804203872e0ff20fcc479185a184c88b41f58b9649b20f8c8170ab24d520f5c031037e535a0f0c3d907b600c411241c98a7e15041de4113894e044c27681c38fb21cd2082c90f1216041448f402b862e4f6c01541c185621dca0a1c0f918b606040a1413f8c1e515a09ec4f308ad047610f817880b733e402d8154820b0ad43bd40ad921224940e2893080b30cec29685510d4202b431991e3067602b43198487023a1944327856f0d4215442968105027a158c27c813f0386070402c8c4318fd016623a8479193a324c036805906c61c8a09fc56f027a02b424381650e82302209ec0ad090e1544653411d8aa21a848a241058c922f0c6538f0b195502b60568105067614b42a886a1023a18a432493511786211434c87dd248a26a208ec0ad020a14b408e863128d62dea08ec13d15fa2bd434c8256815b0cec29685510d4202b434c863123c502b6082833b015a04745b190f115f9047629685510d4218a432493511786213434d879315be07148f340ad820a02b42968fd112fa122427291c2820b02b419d852d0b6618f408283df074a4be430a91150caa5264348811d027e192c585884510961e043e387f103c2266c325853b0aa215bc314938503922dba09fc53b0c2a52642ce869125f219541d2863d067614b42a886a10ade04fc93c8845137218a497187f3039310146598b2300a904fe97c91150c92180c878927e823b041488a80ad25f20cec29685510d420474a358b7d16b218a43249480823b15bc2b180ad020a4be432a911507be16cc19d852d0aa2192c5858cb3108a212c87287e70f021f1c3ee87f10c5249140f08b5a820b02b42968105238612240d84105a43221343c9833b108a04fc26f84e109ca279456394f3158902b6082813d0159041690c833b0a5a211442681c90f26279456940ad8a5a02b4561848909ca041456b40ad823a44540568b3321e22b52056c0ad222a260a056c33b0a5a154435084e103d61fbc422857f0dd2198405641eb8f8e391c99a86271e9d04761ef864b0a5a0cec08e8b0b108a1e043e3884b0fe207844c191151315078619d852d0aa21384247825309564aec2c041dda56a0c820ebc5f31ce1074e0fe878b0f1a1fe43b191112595042608481831c19072e355917683931a645d141c78c2a3fe20a0c14112bd06d6244863125be4b720a0c94d0282256415a86490c5219a440c90e524f225520a0c6f102822534a74895f036a45b449b83490d4603c44ae825b03620d2c0a389eb090a25420dac94d02823ab4a74895f0daa13c427a89530362255422b92bf0df221644ad41418282096c4ae8e99129905060d8814112b606d44a8838912be19fc297853312a6136c48641b5836a115c37c41b58282256c4a686f121da248c0fe81b4828325340d881c70de20ad40a08953039225442a0863d0396074c7e58e451245074e1b3839f0571072e291853112ae24343668ac8839314bc4074141929a0ad40d881c70de213c40a081a7121a4d944a8863328c9071e37886990d36256c4a9911509e245b41a48c8518d21adc0d541bf8a7e3d14a4b41bd856a057a0dac38512bd06c64c086490362249c2af88230f2645444b041b18c52258415a81b512fa19240d841b5836a258415a86290c1e25fc3238669103a201c884893b0373081c6d741b592c20ad431481b512fe191c1438669103a201c8848317127506d64b082b50c5206d4322945512fa06c6250866903f620648728daf036106d632482b50c5241bc334881921ca0c5c0d8d1271275004e18b801283571bc427881a4834f1a1c0d2c4570d8d068e88a84f10de214fc95a811f02ee09ec32192f083271fe42578f010b79064630a8172831b44540a04179862e54ea055c6df2a7202aa0bbc4ef251904260d4810880871a8c02141758d9a) (ReplayFast.packedGroup 6 0x1a0c034806b1d9a00542bc8eb301c62b94225812301290056034806d00d6232c4ac88a3120a477c31792a30c41003602a8049002a372c033806d00d637dc0068e172316085202ac00d00920054033806d0192372c9048e16802b022c024919f00ce01ac5d8800d002a0154921834902d20eac356945a80ab012402a408b801a005404590e30022012403480671b89026e18b8dc28117003400a9306801b0054024800d0142026c812808a813701a4033806b0166031c0a58dbf27d64674734408b8092005400680a10a920be4034806700d6022c6df93eb032e0904a5b8c6501360d3c6e2409ba72a2eb498d408b801a456402481650136002c033806b01160cac1d58dfd1bde48943b086bf1ba636d45e08dfa81171c5c0a78049001a456417c8bf32936022c02680aa81430be495e405580ce01ac6f8400d801a012400a806d00ce158c5768e30801b1b3c00a841f191e10841bc93950bbe39a400a800d01410056024853d002a054c0ca8bad00ca054c6e5806900d6019c6df824300aa1f4429e8a690329015614b9194802b005402480550a7a01949f581971b9653bc20b811280ab0194366921d0c824acc0a691bf00aa144c20b8b2f0d66286c88e93ee80ab01b40338e16802b14f4024806900ce01ac00a8dbf25ae371200ac055023600540a8806900d623944ac89950c660cdc8ef869b1799046e0e688ca82270b8c59740558092046c0a684970a7a1b34036806700d6044c6fb8cb11f8239bc69d805508f2379c63680c910ee1aac1e7411b8a7a065467381af1411044e366801501410126024808f022623ec0ba855711e5044e036811311c63ddc47340498092046c29e8089011e01a4036806b038207340e78ef11d9a3b9c14d90e3262e031c20941cf80d201ac24388b523be1e14426921911c10736032806900d623044588c970f6647bc0e683251155073658481150411070629e806521924fb410f849d272a2c5208dc53d00920224047806d00d62394319811b038236cc9f689050a1a19248a59395101622b4424932a8383232c034806d00d6070208dc8cb00ca01a40368bf50a36146424f8497093a152c0a8821f23fe2562024c06900da01ac08d81530092232c0e0c90512b2452c95191de8093054c047804882eb01a447289050a0a23ea08dc08f00d2046c472890511f6192429282c911e5046e047800d801a044e03680671c4a08f43d987db1db10056006815300290286034806d00d6232c482914b102a202c3c2884923be449c4ac88ad02a61ab4169945a8093003400ac06900da019c0358e250f6647bc11e88bb23be233a006c06900da01ac46088e722963ddc40a88e30f0a054c8ef88b4800b01a4036806b0de2150c002800d159200545e8826f00923b2c0c2811309ea115c1764049801a2b2413786f12566150c034806b26d202846f293ab009216440c184f51d92046c76340a18de200349599369159209bc42c806900d64324050850d0a224fdc2b081331cda3b2403580691d8e046c12d84f51a8219547678ed509aa180c47a88e111ee129c2528d96823701a40358ecd07c2218a050c6f1001a150c5e8808900ca01240e68313030649ec0188c2480931bc497440158de20034959854310b201b4033806b002a467ca25936924fa01240a985111bfa2f9c6da84d9118a23d445b88f7066e187432486788093512c9b4927d0de2019c0358de5275637cc6fc859107c213d446d88d0802b019c0368015001a2b241368ddb04d2381c033806d045a330a00ac00d159209b4134854300d2019c00a8dc1032a36ec0248fc1044e36f2024c1cf001a2b2413685430de20904128859109ea115c8914015801a2b2413686f12566150c00a8153065a379420f945b016e164497486b919960bb200ac6f100220534289851121c62f9c2eb86f1001a4acc9208fc110b23d6400a80c9083205ac1264015a6d2019c20e837b26c621dc00a8049014221c46dc40a180ce136470a4049918a23d445b88e111d20e342978f0c802b37ac71b85dd1c550046983934d230d0036036806700d61b3c3668683001a2ec40ba8bb8801b1a0c8b98701001a01241a5400d8d062e6c036806b179e311441a875d18910016378806d00ce01ac0028683242a2ec462287010eba4ba2002c6f100220014006872704ce005405040a5a3fa092c16782ea81432c241a4806700d6115c1768c5923fa011c6f8400d80222b2431385430de2019c035800d09e209cc22b91bd05da0b9c34a8689059e0b44362921b0b92316412394cb0b16296c5608f3106d1003656480110c4e35cc13986431ae6028437880f5001a475c37d400d82ca003408980a4801b19540368067001a388c7178e33094e180a089c5430306502a050c1c10769001600885430de2096c27a80a1022650a408d80050306166a002c54300da019c0358199039e37dc6619295000a379c1158e06823713d4378942d0b21044e12d80a1034621dc27a83df00222c24564856f02ca019c035811b001a044c1018dfb171a39849b48de91c6a177471442038c4e019c03582031be62e346f1821310b5080e033806b094e226446182af0261044e03680671c46044c717411b89ea059404d800b00d201ac08d8183014a3d8c71f8ecf1d8e1cbc679411b89ea150ca0540a58136002c034806d0235028627a825b0022)) (q (ReplayFast.packedGroup 6 0xd3486f401384da33a2008cadb00220544009807d149d004637884f522d9003e1c68193103606f2005c05700a608c2002c37f03b9000e005806d00d6000c3b788030165000e00580050006224c1a0806700d618d415882608017002c001885480170abc033806b0c6a04c2002c00510a1000e008886f0de20054005806900da01ac00d881510261e143f180490006003c2938509118a0cfc3148f2c801f002c034806d00d6231c47e833f23be3f6c45c851f0a663c0c471400380160054378801b10261f8c02487b9102a1d44405800504a6003c46380031a62238a007c63f00160054378801b10261f8c02491a71036200c008806500d201b42938c910a12141c33980550a7e13c40b792f101ea25dc00791a910ed0156461833f0c521f9a00dc00b00da01ac00d914b009301a403688ff0a1223da00dc06d00d61f6c00d914b0016233c47f8907067e149c178401b8fca1e143ed86f100160014129806900d618fc00d88cf11fe0cfc8ef852711764bc4698853f11ce23b434d914c803701b4035862500350056002806d00d600543f0880b2296223200ac00b000a221c034806d0a122212008c00b000a01a40368015110e3afc00887e110f6202c00281b9111632544464015801601a40368015067e231c75f87e11016233c036806b192a1894466801b825621da00ac0a110bd003634c8ff68017002c002806d00d6003400a888d048a006a00ac06900da01ac296801502fa1d343a4880b23de452c8ef88ba802b01b445888cf06761872006c00b00da01ac006914b102a204c40587510f0a1ee4007801b0006005200dc00500d201ac43e91df10fd003e007800504a623044f588ca801f01b4035914b102a1e14002825300d2477c4ac89eb11690036005800504a601a4035888d1176233c48291df0f061e143db884d199e21dc12d88dd001a27ac473400d80da019c299889c8017093c0028253001a006c024800b111a239c482833f0a6618cc29b91ad0106229a005c06d00d618a48a586490811000e314800f0016000c034806d00ce01ac19f85332536099421e8fdb02fe12140308394809308fc02a8629047a01244414055911a239c0be8c8d192d0126036806b067e05f43a687511016029200dc00d119e230400ac00510fe14cc316825300da019c035914b0c9208f440988cb0f721bc429b843d087e3f2c462848511b6233435085910b4254c2006c00504a601b4035853b0c8246b400688cb119e452c405884926a22312006c53b000a094c32091ad001a125c0a88015120a23dc2a886a1009100560a8806d00d6452c324880b1092005419f888924f2221200ac06d0c39003629d800504a619048d6806d00d6005400d800d0cde19d434f86a310ee0154043810126d605448c788ae810f005400d800d0d461a7c43b80550d3a19d4337853b000a094c32091ad00ca01b4035808d02a2463c055401b80ca01a4033802d003600bc16d8159254e3d2c8f680870135003600a854b0a7600141298641235a0194036806b01c60544080800d043e3d4c288832b288a45747f5808d011504061ce90d281c70014024c06d00d60124406914a80932234482833f038a040200ac53b000a094c32091ad0092038c00a888d120a0cfc0e2852d020305f43a487510e9e43943fa87910dd243bc2c140e38a7600141298641235a4db428a841700ca01ac33786750d3a1a7c351887700aa02340a880ab0c92143a055c00500ca223448288af02fa0ec43a88ff7120d012629d800504a619048d6936d0a2a105c032806d00921a7434f86a310ee015404681510c3a223448280a1838a45a40be408d801a49dc6e84055800a094c032833f10f62c246d7804b1639012629d800504a619048d68015120a154447b401580da01ac80c400d811a190429d93a0800b0014006401180d201b475f922326b90036006825f002a0c5c00a801100d201b40338e0f01423b7a00ac011001a01b4033806b0692005402488911fc2385c159872920010126006801500d201ac8ef8785109a1e0c3af80491146486444d404980ce01ac080401580d2224c45888cb11560ce49078785109a48644624011801a01a4008854b002a012444988b111560ce4907923b22c5012600a80110a960034034806700d60154024825480ab01a4035825d1121005600a80110ad21ab4341806500d2019c5848115062e0b2c6d78dc325fa43848b24015802215a4034806b002a0c5c761401580d201ac1a48ec4802301ac02a8011002a019c6fe818516120d247f24055801a2154036806700d6015445881010ede4394401835711750156006805500d201ac19c83230f021e2c3c1880b0ebe1e1407180ab00ce01ac08088ce81c701b4035857306aa02ce8a588ce815701b4035862f014b188c33886d6814306145844011802a00340339215170e108c9a580110a26450c355940110ee02847108de10bba3852050c00d030a029204ac6ab2145022e3258876802b003400a8423001a00545c382490496032401881f7216a21dca00808b234a01a4775408ba34a2e1c034808b0bba3af2045d1a500d23b9200ac01500d601a476a800d05723b343318ec0802b01a40358ed1001a0054766806900d601542ba8ecf0d763b4a00ac00d00290156034806700d6232c4ac88a30093477c3c1875f0201005623b8645233e) (q (ReplayFast.packedGroup 6 0x2bc48978b66819b2bc415a81790bb2052c02484df0ed5001e036816d02f2001c4fa8699001218c49bb816d000e27d400482f10fd629d477e8af2800f05b4066853f00da375c0a684f50de245b400481750a06001a0bac06d1bae053427a86f122da002415a8007139e0e1c4fb40cd82da1a6400480cd0c624ddc0ba417d8c922a620bacacf12ca367457940078d320bc43f580f3000e2bca079c2b501e505b60a6825b13ea00240b689f3159e2cec0e2800c82db053434c825b001218dc3f9881b134e05340de825b15de32e457a414d80da26a40a681b1001234ac4c987c5135905a68838f03291105360a681b100da26a44b48157125e45440e990dc829b06c40368009029a26a44b489190d3210a431882b526e251944d389eb130d0536435806d0012053431386410c2e1aac0d589f5135225a46e791b8829b009c0b680e1029a130466a414d804e05340ff816d01c20b8c170816902ea1b84358935682eb06c403680090d8e1b94355851f1352261c73289aa82db01b40a68169040a07fc86f816d0992132c37086dd02de1adc131416f949a0b9a0b6d0df1eb2009c0d8813d0d764e642b180e10dca12fc4d4898715da0e2483b4169840a07fc86f816917c62f6409e82e682d3009c58880e102d1053622b82ed05ca048434782cf1f2a053466481698d76536a0a6c2e5059e0bb48918f8c80db01b40958123935625a4325869f00120ad49de406d80da002430a911502464be44f393cb02a2158c0a6869b161a32ba0a6c14d13464a6452c414d8fe621140a68b7526a22df20a6cb6f2532297a091c969003601b488a80cd0012053452189f30c6a048a0a6c01b00da4454004863302d205344fd41698c66048e88a8123029b1a6c87e412380222d34544912f1d32265412d8b58819b35e4596853313f501b60368123019a140a091c06d057206c4004801b019a289c44f8ace819b006c03682b90362002406692211d321e3c3838a4928a22cfa066c1b10c1e029495c902280db25a400d8009029a18f415c80270246033403689d11386020418f8b7c819b271c4e680cd10722692091c60f268e02947fd82e3024505364b4814d0c7a0ae40b48a4f1d320eb472a8a6082d30abc7228e9918c6313c30786c1146e2d620a6c69b291a27149e58efa8247054471c89f4801300244f186d302460c5c4e983b9141d048e0a680091416278c0b4912303f60e14507400982da05a40a68123062e009c004861303aa01547904123829a0cfc5788169059a29d457a86a30c92048c3fd934903f6465ca218235202d05b60b68a0d067e2bca0b6c16d02de3edc4e9416f829a05b40b78a0a82db053419f8af102da05be6d781fb14f505b653a80f115e905a64ed8aa50676278a0a6c14d141e0cfc57a414d829a04ac0a68169067e06e457980f114e905a60a68a0d037203c44e9414d829a271419e89e2829b0d04497414b8dde009a099c3ed036104c6896874b1f8500368f38793001904a63fe9126824b1b3c564825e8247211c375411b9b9e4e747fa411386e21162081c3a308a504062568f5c81ef281450340eb817202f42b540e39df23ae42bc8ef481ab084c25440b390921c1ca1340ab862e009c3098ffa814b1bc422b84cc81430b1425440778c922d6a001c00300ed026e0018bbe811b000c1e1408b80061bf2043c00324a501e661885a70c22022c970905302da01e4043408b8c22021c2ff83d316a236b432d40878c22346c04583f5010d022e30885a70b9e1b7c26640878c22443203cc3ff0c2235542e6906300f2416c23b85d480f3118430883df0bb2507c1b187a10f4a1da48f2912900f20c0c81d4079874e184463a85a70d5e491c043839b024a01bc27c8e13081638ec03c80d4810f0bbc0758103020e3a6c5ca8ee2809f0b2c3f440278362005e043804f004e005c36082b6810f009c00b86fa809f009c00b8d08804f023401383170b4e1abc16586f9248e45c41658371097a235c61885a30b9651f481d4027811a1abc04380170596026c01383170df245e402680f71b3e12f434b8259143d009e18b804f0d5e0b2c37c837103ea178c01382d5011600ca04dc08d0d5e0b2c18b8129221a1be40f984b523d61a5a046c179011a005c18b924a811b172c6d74087862e021a045c04f00524df41068641252d021e16586f9010e1abc8da830f043251f417282ff011626f40fa85c50b0a4784a56408b8596530c01340878596021c356830e810f0b2c3568311231a36ba00bc08701160dac00b8d290596508c9018317061d022e043801706d634a4165808d0116040ca11869724060d2a046c68b0d22021c00b836b1a520b2ca1185590116480c0ef831714e5022ea1180c70265005e1b58d290596023400b808b273e03e45844017802e508c23d836b09f60f6200bc36b17661b3c6948daf161207b400b8ba0811b0dac5d982cb062e2c240dc8b2f29f25392045cbb30d9e0b2c019924d009a2092043c0870596022c1a5808c8117021c165808b0df202363568c3481170b2c17e8ca51869021e18b83d921821be469482cb224a17942f982d7161e311c8da407d9d6e5182036c3ad00c901ae2ef8c4280d30d2433b809e80cf448c0a48c9e80cb1bc427881a7242101862a78557152101564b481c5134d014e10d8fcc80932de412d8b7280370ac415a8a2a802b) (ReplayFast.packedGroup 6 0x1346c680b70089013626386e103961b7426589ef0636011602183dd06ee294c16f86b70d2d007e00f943b0dc201340e583a90996012c02289ef06360f74021404da8761b8c00f81a50996012c022804d13de09fc895829118350696a1d86e100ea069435586b70ab2089203ac6c30d5603da026c04d008501c60388074839b06ec61f40ab816602aa0adc1230166056a0e3c0c522c1056e0ad800483830ae40dfc1571fd906f62ab89a282fb05f46aa41b9a64e53fc9af40058286505400241b5825600120d8c2cd0361056e07c815b1dee482a016c02d05b244ec0f48ded284906c66f69425066901d603a81428027532c00941a7859a3d2c61f41a184de4aa20cbc335066606ec603419581f250920c9c91f13624dc44b7408f8c8215240478b69145a0f5ca4d418d9e6e3ccc0af8d0a8157048c055418587524354906417f8166048c264417d82be418a0bcc1af0e39018e1ef806282eb0f7c275416d87be13b20b5c3e1036105a61f281b082bf0fa40d8415d87d606c20acc3ef0361054e1f881b0829b0fcc0d8414b878a06c2002c5170009051628c80048287146c00241398a3a001209ac159000904ae0a98004824b14f400241238a720012089c5370009043e36680048107523c04140a789de06fa03bc36f00ed010636080a6806b00d402041038b662772080c68f168503fe8008ed709fe401a07bc1f103610336663800481973ba484b84ff210d02fe41680048167125c00240ab8a2a0012052cce7000902561fc9030812300c40b54087869a5452042d32d0009020e08f92c30182336413d8b0515064bba00bc017004d01de25e88d280ab0b348de814324d10126822904109fe3b72021c6fb07fa06c200dc25b134500561d18015222a3f44902917d09e600142468499023e0124859804303961b7c00d80770d3218c402a895915da02fc48d4055802a44547e884f3240a047c02490b3074645f424c804303961b7c00d80771d5a015203bc34903aa2bdc9af8f2880ab3f44002854f09e63f4400285210d320e8c021863122fa072c36f8545091a120c87a404389e6012485980150746481408f8fd1000a45f424c848d222a015400d86270c824f540218aed00ee1a6404190f5080a44fc9d381028107272c4dd80f1139101de0ea935f07023c5a02ac34903aa2bb4794935f1ee653f2024d205023e13cc7e885450ac610ac37894c88087001429080cd1425006e0908545267e5084a7b8090802f4c74279814b02f1005688a84f30746100c3098178802314ec002400d8d2a0052005c6ad0d89001e68481b0800b25a400280071351002635586f10289001e005800d000e0634004812b125e0544528948d161900260048942801b096c052400b8012002c74c8a968017002c0038fb7001a298419481c7167e06c4242814716f900367db800c80170024002816d152900260038b09022a0c5c01382cb1b5e1ab48af8079135200160028027000e0efc0088009001636bc37a86ad05960c5c0218017168214bc31881fb14f62af45be800f04b62dda00bc3d5000b002c0048007000a29b41668a990c561924065942709422a0440d81fb0ff232a4a368a88801700140058a1d055e18e419e817d1749002e00385b3027100262d98007001604e400280088017001c00581b100da005c18b801b02a213d47f140438a9219040478049022648dc5974017800e002c0d8806d002e01240a8801b8c620cdc0414017800e002c0d8806d000a1a6454084fd0c6e03fa005c00507be005c004c3370c6204d454c40058086001431882ef0b66001c321812506920ae400d8c551592002c004864914c5002634c81fd24d617f45ee82370011010e002863100860ee453140438d32001400380550c62010c528915124d601dc2a5878b02a242cc3fc902d036101565aa811f00a9002e3188080800b00141778007010a150c00540858c62021c04281b1056a02043248b5b036a2dda042c631000a3a6404086450c922df40428b410c62001c10087f721ca0c748b14087800e01b4003863115da458c42287f908ae142a005c6f102d218c41dc8b40800b001c31b80050a5e002c03b80808017047c03681b108ae3902002c087000e001400540878c6e0204005838d00ed002e74c8637010219245be8645056a002c0d886ab0c264f6c042810f0ff2206c0af8b76810b1aac30993db0b3a19f404a820f063a12a2040c0b32655002e15a86370d460ebc24294510cce3e1440d881d1046194432787f90f6a1d8c3c98383087611040058359082206840688769010d01b608f84f302ba126c66c4055a40a115a024c08f0c82076c859400984be2aaa003c007029a0024091861304b601540ea82b900363c62006c08116f90026003806d1416278c4e282af0012274c15c8cef01562832004c007138a01b4505814d14a208bc506825b01ed001e0038641252e0534091825b010a001c004800d09e6481458894f7009201540804049810a048c1a4814d04b607543098f2a801b0124091814d04b600240ba805502a200344b44175829a048c12d8151009218c434c800926ee278a080c9e313a603dc4d240cd9f6e2732042c06d02f22c240858049029a002412d814b09be13cc0088151010a18c4080404980da26a2003c14d00da001c5058b3d019a2a54024816d9f6e2de2024c5d90092)))) (q (q (ReplayFast.packedGroup 6 0xec02f85d900ee012481b8e9309a640e2024c011044600041479401000e177c1a783dd176a066c0d981ad06ea04e4024806120ce416478f846b000609d203bce9d20da134c834405f802217641118001000e4ecc32b806b00ed00ee02b80110bb2088c000800700be01fc043809516520fec04980a90b2a310c23a803b2092419482e8bf90f5a47dca34403b8bba413481f904b01b600ec5fc87ad23ee018a054c0110bb2088c00085e10bba08ac06f80691fe1025604380070c0202a2043c0012766040c054405f80ae00442ec805f0cba031c23e847b026e4ee481c405f80221764043405780be015a043c5df0cb9015e00885d9000e015c03f80f70cae03fc05b407f8022088c0008b8b282e40f404a903880af00442ec82230002001c04380f700ae40f474e860120ca4154049882b00fd015e0008057000e0a3c2ee810316524ecc74b83fb1886024c81f904d08ea01fc06b94692096067c6454103800e18041fc903a81ef00442ec82230002001c03580b7276611e45348cec810f00442ec8223000e021c05480b701ee040c833857d20c1040e2bb857920bd03de00885d90446000407b80ffa072459c81b40f7802219dc1a782bf035a3c3c1158cfe81531764a0083f507f202a481d8f21182a2d42054c00720d6411c82d8d5520c600fc1c74087802217641118001000e4cdc05b809300fe15e482685dd20c901fe9d9807f1e3a3054989407f8bba3c8c60a809880ef000442e933709a650da008c01100aa518c0008295000e071c03b80c316a2184c077405580260d22008c08700fe351c008800105260154738903b0be640c40af90348023043c003903b01ca02a415c9035206e373c00886bb220d03d60af903080ff01fc078c6132075025600380ef2076177404a407f800e071c81c80ef018601fa077c9b10aa2268a061c2131d3224e205bc9a31f6e2a42054cd47029a40d2043c007010e00fe2ab803e810f031406480070e3a01de81c9463052a3822030c1bd0426018202dc61525f239c44df400780b6001c1a48677237a0194033c01309ea0b3402d86f1030e166a032c2cd0185001e03286f10df2001c03384f11a8e40ec03b82e1273605640af902f174240c203bd03b0d6a351c0fa902f00eb056481a40678d8e1aac6a3903702ba054c8188559205d001e032805b000e1be4378856f09ea096c41386c70c2a1a24931831b253a02c415c82e701522b24372903729ae044c0e483dd187e40bc81883e32071016e378916d09ea009a003c065000e081c0df4007837e1bc463590ed00b601941708c6b01ca000403f86ab0012096c0d594b503ae001a02dc1bf0de231ac87682e70d2a1a247ac86c709ea0ed46a3902f0206056402d40658de2019427a8a5280cb009c37880650d561b1c2788009099a448c1a48f5100aa17cc5c99487000d0196013912306924c7a02acd471ebe08b47f640399ff2097a009c4570072004c0be90528073115c01c40458302075201cc2cd05ca46f40258013004e08ec5d980390d560f6c05b809f16a100e63678c351a2a369c9da80c729b25342009c2cd00aa1b0417291bd00961b3c35a803900ca004c0339125000d004e032860f00aa1b0436782cd05ca46f435a8039008a1aec013823b1766139c6d0869700ea1b9400985bb193e0324151816280cb015436082cd05ca1aec367806509ce2ab403ac54309ed019602a80650c2d019e34884b72999019616686c105ca46f402586b50d761b3c2e485c125e21a5c25994cc80ab115c02a405b928e051c4db405580ca01548de8077059a0b945d986cf0c2e441435591eb03e9015602a802704760004733805b04563524099939c80cb0b3417280270476081c2e582b902ae399c02dcd3302a63fba02ac2cd05ca009c0348066808b009c02a84e700ca075201cc4c303e900b600b877511f2132200bc6e1005a1b0c34386cb0a8e005c29f86ab0d3a048c03a84012156445406480b708f60af4022803902a901160ea8f3e807353f43258038807f153c4cf40398a3e4d7c05686990c72155c50c8bc2805b1b8401c86c70d0e1a240168045098a0b9a016c6e100721b1c35681230a8e016c88a803f14a6455c0168349038100fe370816f007300e4021854502462d7c01f854700b612ec00b82b90d6e1b74171853f0dc2072c6d782df023216545c780c70bbe5094077403f8a8e00e498486e100b6072c01f83dd018e151426593ad0d2a0c6c06480bd03f2048c5af849b22da021c1a780ef82ae03fa01fc04300731adc2a3853f00b6445437081cb0dba12e4262803f002e291401c82ea80b7115c02d403981de0bd401c405b80b614fc2a286e101ea1b1c34386ad01e2011402182b903c2046a078c05b0dc203d401f822480b71b8422b84e280730ae400fc1d500b5005e02284c519fa1b8400b81cb08ad005e00b801f008a1b8c94b84c508ae0e645418c25024614fc2ca804503aa1b7461e86b7007225144d880f1136501361718280804b075401285c32a5253f2022c4c702461b84371917b09964c2c022804d0d8e03dc88a86ab0d5a39c40218b5f000204a42178d8d23ba19dc0724129931624f4094898e81ef1b8436386ab0d9647d430b404d808a0b8c2654045898e1b8402286c30d56100c07b4045898e1b84022845714a50116263917b2616132c36e86e10396) (ReplayFast.packedGroup 6 0x2452017c03d00aa00bc031807f0001018e02a80210002137c8018d5d045a08ac8468f691f5a1af473881d70396057483e402f805e0154010856f02a20a940318c7f1cb205040328965127e0cdc87e86a30e124ef430c899a80cb357445080210ade00047df84a700ca41cc16e9227211a3eb435b86bd0c2a184c4ef80b10186348c79290f929f9018e000805500c61b04844406380aa4232017c055193e465c0178149012a00042da86c1012a3c1a017c01300aa327c8cb84df029207a47348095059a2ecc2b7800100c64b240178479042d018e0318577042100be36792c90b2a11e4017840100861adc0f140638ade018c0ea8bad14d204ac2a7821080ab15bc0108677189a0d2404a800100f20154171806900c6019c727806b037606cc108854f0aa22edc071406b80f2000417180210692025433b80691c9e03b42b78c4d00c6067c1a7828300d608442a88555011a022c06b8d3c80d70084035406780420d2404a806900021b042da856f0aee01ac10840639e12398c682405580420d2404a86cf00aa00048cb806300a21eac61c81bb24bd00f6010805f007a01ec03b834900ce465a03bc08700ee4232043c0210002021c04ac021047501ee02f802100f639c48c88613211901ee010800100f6021e1a4807fa1121b04846407b8042024c000805f0b6a1b0427a943112d501de00086c10c1500f602f803d00cf01dc6ae807700c600841a4823b00ce34944a2821300f635fa03bc06300020b8c0108065069219dc11d8067128a01dc7a382131efe01ee30989b080ef08b41148c051f25018e00082e30042018c6ae80659ed208b411490031f5a42343098e8080c700841a4867700c900f603f805f004201dc03d83491cb203b403e9073010e05d43e987d718461c448d08d6b013a3b9c0848e19007a018c6ae408789aa134c83e908b08f22ed412d8a6880fb129c73c81c302d901ee1a48d5d069239640768f25028245ac03e82c3006e04ec031870b0e22308c3ac8f87279a4d9c8b1923b21d101de01086cf059a08ec8cb807700f6021c049c149065d021e00080d9010e08ac7e48e4d1e121adc309803700c61c2c6118841279a3ef40b08fc6810f036478a8e51033e03b401b80630e161c343888c2314461d647c393cd021a487c9b3407ba32e008411d807b013e349469e8d7f0c26030c15a896e80f7465c1668021016a2cc40a48021059a02d4598919701d235fc30a916480ef465c010807719ae03b403d86771ab901ee01082cd24d20424662803d0352027c0e88d3d02ca034c08687310e320ac403d407780420b3493481090352465c11d84df2836024c04f81d103b231ec2a1812b0de2018c2c887110fae05d426a81a700ee11e40438fbc8127039c33b8fad010f08ac801407f80be01fc03c80211c223a8203fc0790042000403f82e31d421e5c9318d5d1ed208b4801407f80f2357403c80211d4248e403ecf251cb20b0c7738037033a059c5f0806280f300841a48677059a08ec1988e8500f2465c04f8e8d045633aa03cc00105c639ec1148cea80ef0d242ef81e480b3243c02c896a805f00bc09a91c680eb048c05984c70732072c0fc940101550186279805f88ae000202bc001002a115a027c547016604ac0668143038e065c23a8a690341012670681af187d00ee010803b12720124027805712ce25bc590896a80af24e42798049009e259c00b80150096015c0bf80b302b601c40f540578c621a642ab82571ee62aa2025c6f109e6005c88a801517664bc4053864302ee07fc12190110095013e88a8fb715f5012600a825b0c26258c4b589670aa207543508487062a472479b403ba22a00ec02b8049009e0cfc2798017002a251449e853301e5013e88a8015009d015e01d833f222a00540e2852d009220fc027c6330c622a12024c699128d00ee01d833f134a152c2799115002a01244d7833f0d32013c4c4863726ed013e299898880970cbc13c40498de2527201dc4f31cbe152c2a780a502fe04ec0858130804f2594013802100762654897893e8077008449f800108ae096c7db8998804f259419f8021150e259415a838716a5008618b8000802304940da400b8d3e1a844d14003800635b40b58d74800f42bc0b48d7e800705640af909e8003000c61880008007000408e8001004e184c81d8001004e184c00586df0006079c03c8b0922ae4a5c02586f905961ab400382ff188200ca003c001004e184c00181e716121be41658007005e03e408a80fd03be028c008916f29be480c2fb8001000e009c0ea86131c4e4c9c79040118002001c01381d50c2601e40fd82cb066a08d40dc8f208007000416586ad06220c340db804e800300ec00091230691000601d802100223adc000861300d22d42000c0111d6e000401d80030bbe01a432e9535013100ee01d80030022001c077896f20720ad473782bf1fd900ee0788021802201f402a8d470002008481780e5063640d4a1180f48043015403a8d468007000c02a80110bb2088c000903b0c2e3d4401080e48007176400880570076000c32e85df08fa11ec2e940038076015c00885d904460004003805f2802012403584790ad629a481e903720662ed40cd8f1b051e11ac81780031a8d01262ec80570076017ca008011009248e432b8edb206640e427f8139028a1a1ca80404980ae)) (q (ReplayFast.packedGroup 6 0xc0a88b1f007e15e4042896b1df6246a002c0030036008478393050bbe007c8cb81fb003a2eec00289971d0e03740098dd7004626644a4898d056a009c040852f1d1e3e5c2b7828f0c9e3bec0cf809a804f000c4c689b1090e00ba011c0210186192c7ea40138006004c0b981510046023c9af8a7b29f9008e0018997003a00840ab87c91f2e49ac0618932800b000c0108f07003a006c33b9305003e2ecc1668013285e31e40138335027600140c883a50b32054412f8155087204d2002d197285e006c3ef8023000a31cc01c40058006055c00289e91212140434d85ec804f465ca179136803f008452a401b8042295402080130036075470684f52155006e010801b0cee3c1a00dc0210f56019c934812b035204ec5d9801303b23c1c02080210bbe04b40358021003600b4061864b0aae3f4a00dc0031332006c2918438803b008411c4017826e031493194a51e0d0056020802100fe39c417540118042024a006c097007a396a002c027000700340018b9100bd000e00280030039001602f8005003e0054014800d09e6005c36184c7287613243568399215602f406385df00a6065400a84f3001a1b0c35685df1cd200a2002c015000a02aca00805f09e61002002c00500060054008847908fa00ec0c6815529fa052c32590ba8077005427987ca802300a416692c8800b00a4006828b009e097a001c01f005201040228547000a13c42798bad07b6000c261803b002204ac533403b800a13cc2788041175a0f6c00a8179007e00ea002c0450a8e007c0024045803e01140248005898e001402f404989e20752022c53f03a9007e00680150d0e018436140158096005c02f801f0992126c00684cf07320ea400a911500524bc45d995150c85007e02484bd0096005c02a8071023e00a4367807700be00f4022800d2a4a0e641fb8021012a021ca10928f065e007a02ac05f009201dc08f84bd073200a43678bb32842046494781b08093012c00b84c700be005488a8029001a00f4978809517660484a678642808b017c0068b910096005c03b80290d9e00142638695093201ec0bd8bad07b900ee8658d8902be42e2014c021005215bc01d806100be001496181d48077017c01d854b001a2e440228141127225bc16280d4808b00a402f803b09e6050419b8045001a2e442b780eb002a124c04181c50209011602f8029007600345c8854b002a445400586ed108a259c0a089a1130a0cdc26e403b80be00a41a484f327bd00a602f800d172200a4018c9a3005b3a644b34029805a00a427880410a7e00342c8806300be001403d402d803a00a6030805f00ae00a407580830076246a014c00d00be2e44030802d00ae25641a4818f00ea00c402a80bd0106155ca0194051f610076006853f09e2166a006c04500ca017c2008065008a003402a80210bbe018ca0080ab0de2012200cc03d0f55003602f91150042019437886df00820f4c006802900e6006403780af017202ec95a9297253a083495080792609003637086d900d2011400694a9003a0b3c036869680f30ae409380ac80db1bc40598595057201940ab803f2055007602f91150dc20114a4b8a830309003602f83d1002a0084370806500d21b7c022806d2952007400694a6803b00740ff947305321822024c03f212d00d6324894a800b00140bf801507520e640208049175a12c408b81d51472005401a81ad00a6020a01acbad258200540208c87006a01e40bf8525002e0754020808927ae04ec21c40898c96268a01ac17f175a05e40ea8165007e362c8668e3721a200d48614049800a005c264868702fe005437893db281a068c0244035885a00d2000c20b000100ae015800080a3014400040879a2e000203fc2f5000101de35b800080d31acc000406785ba0002025c6c10001011635f8000800b017c1cc84bd00ce005400b800518b60114010804a80cf000417180c103aa01248f840418082184c02f40418042010400492c100d23adc03392c122a6025a034c00900ce4b0402091531e0d010e35589911a460ffa020c009175a4b040ea86ab008200845d9823b059a2da4934900d029e472a020c001008604f40008043001207545d692c100821afc355802100ce01a4070808700ee348c044865b025e01fa044c27715c901fe000800903aa1aac5d6802101c201dc5d392c113be196c03f818b05c6045491b94e304f207bca68407f80124b044ef802100ce024410e8f0680ef00040ea92c10d561a5416e82df147201fc7ba89df00ed01fe010807f1321021e355841d06e6264497e406986964aca026d079211a05646b140418086013400492c1175a017c00080210b4e1aac02086e30cb648dc9f392ed1d6e0fd48a4404d80021aac01581d48087000402186ab0d861bc436f81d513be01a40c4804c80ff0f4402f406980421aac36186f12582010c048821d13be0754a41806900ce2eb436c86df0cb6181c0808605174e30d417592e500a6060c7c840698de2075437080688087008435586c305721bc403381572011001e910890e8007000402186c10006001a03dc00100861b041ff40798c962d2a03bc0891a5d00c611082230062531a035c5df039901a63cf93ce80cf19dc626405980b2259a032c6bd0001001e00390a480c711e402ac01707ba2ed424c84c6807b0b8c0004027804e) (q (ReplayFast.packedGroup 5 0xd40a085770141002e02f8003002e000426f800d001600444b7400380be0024003856f0002137c0068021053e0d240018015001625bc00989b50c62003c9358193131a023c499401780420f1c02f80090002137c00680211d02001c2b789df1a02002c2bb857d12de25244da86311f09004615a8d348017017c010800109be00340618d1f0bbe2eec3258d2c800f017c010800109be003400c8005000e0d24005834b0062505c00b8ce519a603b426a807d1ab60fdc6ac400b80be008400383490002137c0068d610062134c6728e110b25001e02f800109be001400686cf010e005c8cb81fb0022001c005801b09a600c200dc2b519c1001e02f800909be00344b3896f000e25b2005c0210016006c4a482b522c608cc3b1884680370024010864b1f6e1ba446489468033017c26f800d00b90006000804b0009000602f800d0caa017c00d8d27000235c400c800d1b0e17743248afe8037017c010800d053e357a000c05f00422ac400680010782006c02f800d003225ba00dc05f0012349c00c8021001a084c53c8631006a1a7c2dc8d8703f64ff446f40199abe0ad469f8021078d0026004805e801b00340e540038006054200bc00300a1005600189968027000c4cc400d80ca0012004c6150009001e937859f01f50016010800505f6005a002c0050026008404a8349012e001c023800d0006008404a83490026025c10389971ce2079c9948eb7019202ec00486ab1936019c1a5829900be15ac00a83ab008630d40ef93690066041c06580be802b000c0a881411d5a1fcc3c5922100b1003602380211d6e02d43ef86e700b6017a003c0030042001404a83490026025c738800902a200f400a800d0282001c0ab8e8918a634d47888e0101da067c01b80d102e204348c0873128ce1c6431d40078006008404a83490026025c738800902a23adc06486ab007a005464d806706960a6413e92b7040e4ca43208199132e348c756804d00f61fcc9b4878b0ad6001c6288dd48027000c010809502820a64152831b24c60ae4740922717262abc004813f012209fc0a889970216189ca33896512ce484c4b540058006006400280130572093c01083c7003600749fe8e5b1f66358c8569099018600dc008827124e226644da81411c3e3f9c3248631247a0cdc06795091085006e00c80050572093c01083c70082006c1388e1f1cb63a9c79585b118ee05c42b8401b80420f1c8564019800a00841e3803d2159004e15c8021040e04fca298ff927fa1a140158024800b006400f80211e0e177c00286ab0026169c8d98604802700842ef91b300124ca40018997059a4b2400d9305005e) (ReplayFast.packedGroup 2 0x5f0002184c0024001801200044da8631004225244b782b52a6a0442000c0010006002474c896c80071a7c3258631000648bc40d881d0ff2201c236926e800708ac11684428003017c00180070ade008400084df001a002c107809504464fcc9608d651a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33859 : (runProg 6 (evenMask 217) (s33859,get4 s33859 0) p33859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h104 h107 h117 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R Z7699 u31 31),(R u1 Z3 1)⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨(R (R Z1869 u68 68) u104 104),Z6304,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2659,(R Z6983 u31 31),Z2659,Z2659⟩⟩,⟨⟨Z271,Z4076,(R Z7779 u31 31),Z271⟩,⟨(R Z1128 u94 94),Z5456,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2038 56),(R (R Z6584 u31 31) u104 104),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7219,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5653,Z1376,Z1376⟩,⟨(R Z2316 u61 61),(R (R Z6784 u31 31) u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3324,(R Z7409 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z679,(R (R (R Z4845 u12 12) u76 76) u117 117),Z679,Z679⟩,⟨Z1713,(R Z5843 u117 117),Z1713,Z1713⟩,⟨(R Z2477 u64 64),(R (R Z6877 u68 68) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3591,(R Z7562 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7724 u104 104),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5222 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1922 u117 117),Z6392,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2743 u61 61),(R Z7008 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4224,(R Z7808 u104 104),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5509 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),Z6661,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7260 u31 31) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5676 u107 107) u117 117),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2351 62),(R Z6810 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,(R (R Z7451 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z6020 u68 68),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7742 u28 28),(R u1 Z42 1)⟩,⟨Z1051,Z5258,Z1051,Z1051⟩,⟨Z1950,Z6464,Z1950,Z1950⟩,⟨(R u126 Z2818 126),(R Z7059 u31 31),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4427 u96 96),Z7839,(R u71 Z328 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5577 u117 117),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2175,(R Z6720 u68 68),Z2175,Z2175⟩,⟨(R u124 Z3117 124),Z7332,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z615,(R (R (R Z4804 u12 12) u76 76) u107 107),Z615,Z615⟩,⟨(R u62 Z1520 62),(R Z5728 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2388 126),(R Z6836 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z762,Z4925,Z762,Z762⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨Z2590,Z6921,Z2590,Z2590⟩,⟨Z3692,Z7615,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4002 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),(R u20 Z160 20)⟩,⟨Z1100,Z5287,Z1100,Z1100⟩,⟨(R u7 Z1984 7),Z6524,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2881 56),Z7154,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4519 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),(R Z5612 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2243,(R Z6753 u68 68),Z2243,Z2243⟩,⟨(R u126 Z3202 126),(R (R Z7357 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z650,(R (R (R Z4826 u12 12) u76 76) u96 96),Z650,Z650⟩,⟨(R u1 Z1666 1),(R Z5770 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R (R Z6853 u31 31) u68 68),Z2431,Z2431⟩,⟨Z3505,(R Z7524 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R Z4981 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6232,Z1819,Z1819⟩,⟨(R Z2635 u52 52),(R Z6962 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3738,(R Z7654 u31 31),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R (R Z7703 u31 31) u52 52),(R u1 Z11 1)⟩,⟨Z909,Z5029,Z909,Z909⟩,⟨Z1879,(R Z6329 u104 104),Z1879,Z1879⟩,⟨Z2663,(R Z6987 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z290,Z4095,(R (R Z7787 u31 31) u104 104),Z290⟩,⟨(R u7 Z1139 7),Z5465,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2047 56),(R Z6597 u31 31),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2957 121),(R Z7239 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R (R Z4734 u12 12) u76 76),Z436,Z436⟩,⟨Z1386,Z5658,Z1386,Z1386⟩,⟨(R Z2321 u61 61),(R Z6790 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R Z7418 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z689,(R (R Z4852 u12 12) u76 76),Z689,Z689⟩,⟨Z1724,(R Z5968 u68 68),Z1724,Z1724⟩,⟨Z2486,(R (R Z6881 u52 52) u68 68),Z2486,Z2486⟩,⟨Z3614,(R Z7568 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7729,(R u65 Z29 65)⟩,⟨(R u20 Z973 20),(R Z5237 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1926,(R Z6409 u28 28),Z1926,Z1926⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7018,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4315,(R Z7813 u52 52),(R u7 Z315 7)⟩,⟨(R u20 Z1187 20),(R Z5516 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2157,(R Z6680 u104 104),Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z7264 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4773 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,(R Z5689 u117 117),Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R Z6815 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7458 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4877 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,Z6036,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6897,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R (R Z7595 u28 28) u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),Z5263,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1959,Z6484,Z1959,Z1959⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7073 u31 31),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4442 u96 96),(R Z7845 u104 104),(R u71 Z332 71)⟩,⟨(R Z1256 u26 26),(R Z5591 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2185 u122 122),(R (R Z6729 u52 52) u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u124 (R Z3121 u122 122) 124),Z7336,(R u124 (R Z3121 u122 122) 124),(R u124 (R Z3121 u122 122) 124)⟩⟩,⟨⟨Z625,(R (R Z4808 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5739 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z7497,Z3451,Z3451⟩⟩,⟨⟨(R Z780 u12 12),Z4932,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,Z6176,Z1787,Z1787⟩,⟨Z2599,Z6925,Z2599,Z2599⟩,⟨Z3710,(R (R Z7625 u52 52) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7765 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5303 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R (R Z6533 u28 28) u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z7165 u52 52) u104 104),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4555 u107 107),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5619 u96 96) u107 107),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2264 u12 12),(R Z6757 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7368 u31 31) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4830 u12 12) u76 76) u96 96),Z654,Z654⟩,⟨(R u1 Z1678 1),(R Z5791 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2451 u127 127),(R (R Z6858 u68 68) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,(R (R Z7534 u31 31) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4987 u96 96) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6248,Z1825,Z1825⟩,⟨Z2644,Z6967,Z2644,Z2644⟩,⟨Z3756,(R Z7659 u31 31),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7708,(R u1 Z16 1)⟩,⟨(R u20 Z919 20),Z5036,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,Z6352,Z1897,Z1897⟩,⟨Z2695,(R (R Z6996 u28 28) u104 104),Z2695,Z2695⟩⟩,⟨⟨Z294,Z4199,(R Z7791 u31 31),Z294⟩,⟨(R u71 Z1158 71),(R Z5474 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6632,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7247,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4739 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1391,Z5665,Z1391,Z1391⟩,⟨Z2336,(R Z6799 u68 68),Z2336,Z2336⟩,⟨Z3355,(R Z7435 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1734,(R Z5988 u68 68),Z1734,Z1734⟩,⟨(R Z2501 u104 104),Z6885,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3618,Z7581,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R (R Z7734 u28 28) u31 31),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5242 u96 96),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1935,Z6424,Z1935,Z1935⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7024,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4371 u96 96),(R Z7826 u104 104),(R u71 Z319 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5538 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2162,(R Z6704 u52 52),Z2162,Z2162⟩,⟨(R u124 Z3102 124),Z7294,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4777 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1496 u94 94),Z5711,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2367 62),(R Z6828 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z7469 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4884 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z6056,Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6901,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,(R Z7602 u31 31),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3975 u12 12) u76 76),(R Z7751 u28 28),Z88⟩,⟨Z1077,Z5270,Z1077,Z1077⟩,⟨(R Z1971 u104 104),(R Z6496 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7123 u104 104),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4471,Z7850,(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5601 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2194,(R (R Z6738 u28 28) u68 68),Z2194,Z2194⟩,⟨(R u62 Z3191 62),Z7340,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,(R (R Z4815 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1605 u127 127),(R Z5756 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2407 63),(R (R Z6844 u28 28) u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3458,Z7511,Z3458,Z3458⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4956,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1794,Z6192,Z1794,Z1794⟩,⟨(R Z2608 u122 122),Z6933,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3722,(R Z7630 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4026 u12 12) u76 76),(R Z7769 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5433 u96 96),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R Z6552 u28 28) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2935 57),Z7195,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4594 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5626 u96 96),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u124 Z2280 124),(R Z6764 u68 68),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7383 u104 104),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z663,(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2456,(R Z6865 u68 68),Z2456,Z2456⟩,⟨Z3528,(R Z7538 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),Z5002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6264,Z1833,Z1833⟩,⟨Z2648,(R Z6973 u31 31),Z2648,Z2648⟩,⟨Z3762,(R Z7690 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R Z7716 u52 52),(R u65 Z20 65)⟩,⟨Z958,(R Z5209 u96 96),Z958,Z958⟩,⟨Z1908,(R Z6368 u31 31),Z1908,Z1908⟩,⟨Z2723,(R (R Z7004 u31 31) u104 104),Z2723,Z2723⟩⟩,⟨⟨Z298,Z4215,(R (R Z7796 u31 31) u52 52),Z298⟩,⟨(R u71 Z1167 71),(R Z5484 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6648 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7252 u28 28) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4743 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1447,(R Z5672 u107 107),Z1447,Z1447⟩,⟨Z2345,(R Z6803 u68 68),Z2345,Z2345⟩,⟨Z3375,(R Z7442 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4863 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1740,(R Z6004 u68 68),Z1740,Z1740⟩,⟨(R Z2505 u104 104),Z6889,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3633,Z7587,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R (R Z7738 u28 28) u31 31),(R u1 Z38 1)⟩,⟨Z1038,Z5250,Z1038,Z1038⟩,⟨Z1942,Z6448,Z1942,Z1942⟩,⟨(R u62 Z2790 62),Z7045,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4391,(R Z7830 u52 52),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5551 u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2167,(R Z6713 u68 68),Z2167,Z2167⟩,⟨(R u124 Z3107 124),(R Z7305 u52 52),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4800 u12 12) u76 76) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1509 62),(R Z5718 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2380 126),(R Z6832 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,Z7483,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,Z6080,Z1761,Z1761⟩,⟨(R Z2582 u52 52),Z6916,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3677,(R Z7607 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3990 u12 12) u76 76),(R Z7756 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5277 u107 107),Z1082,Z1082⟩,⟨Z1975,Z6508,Z1975,Z1975⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7140 u31 31) u104 104),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5608 u96 96) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z6744 u68 68),Z2207,Z2207⟩,⟨(R u126 Z3195 126),Z7346,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z644,(R (R Z4819 u12 12) u76 76),Z644,Z644⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5763,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2418 63),(R (R Z6848 u31 31) u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3472,Z7516,Z3472,Z3472⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4967,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1815 u107 107),Z6208,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2613,(R Z6950 u31 31),Z2613,Z2613⟩,⟨Z3732,(R Z7634 u31 31),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R Z7774 u31 31) u52 52),Z267⟩,⟨(R Z1123 u94 94),(R Z5437 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6572 u31 31),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7207,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4622,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5634 u96 96) u117 117),Z1372,Z1372⟩,⟨Z2295,(R Z6779 u68 68),Z2295,Z2295⟩,⟨Z3320,(R Z7395 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z667,(R (R Z4841 u12 12) u76 76),Z667,Z667⟩,⟨(R u65 Z1703 65),Z5823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z6870 u68 68),Z2463,Z2463⟩,⟨Z3559,Z7549,Z3559,Z3559⟩⟩,⟨⟨Z859,(R Z5012 u107 107),Z859,Z859⟩,⟨Z1852,Z6284,Z1852,Z1852⟩,⟨Z2655,(R Z6977 u104 104),Z2655,Z2655⟩,⟨Z3776,(R Z7694 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R (R Z7700 u31 31) u104 104),(R u1 Z4 1)⟩,⟨(R u90 Z899 90),(R Z5017 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6308,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2660,Z6984,Z2660,Z2660⟩⟩,⟨⟨Z287,Z4079,(R (R Z7780 u31 31) u52 52),Z287⟩,⟨Z1129,Z5457,Z1129,Z1129⟩,⟨Z2041,(R Z6592 u31 31),Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z7220,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4658 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z5655,Z1378,Z1378⟩,⟨(R Z2318 u61 61),(R Z6786 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,Z7412,Z3326,Z3326⟩⟩,⟨⟨Z680,(R (R Z4849 u12 12) u76 76),Z680,Z680⟩,⟨Z1715,Z5886,Z1715,Z1715⟩,⟨(R Z2478 u64 64),(R Z6878 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3594,Z7563,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R (R Z7725 u52 52) u104 104),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),Z5227,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u117 117),Z6400,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2744 u61 61),Z7010,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4227,(R Z7809 u104 104),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5511 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7261 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4770 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5680,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2354 62),(R Z6811 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R Z7452 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R (R Z6024 u52 52) u68 68),Z1749,Z1749⟩,⟨(R u57 Z2515 57),Z6894,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R (R Z7592 u28 28) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R (R Z7743 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z1054,Z5260,Z1054,Z1054⟩,⟨Z1955,Z6468,Z1955,Z1955⟩,⟨(R (R Z2821 u117 117) u120 120),Z7062,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4431 u96 96),Z7841,(R u71 Z329 71)⟩,⟨Z1235,(R Z5587 u96 96),Z1235,Z1235⟩,⟨Z2177,(R Z6725 u68 68),Z2177,Z2177⟩,⟨(R u124 (R Z3118 u122 122) 124),(R Z7333 u28 28),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨Z620,(R (R Z4805 u12 12) u76 76),Z620,Z620⟩,⟨Z1590,Z5732,Z1590,Z1590⟩,⟨(R u126 Z2390 126),(R (R Z6837 u52 52) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7492 u31 31),Z3443,Z3443⟩⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨Z1770,(R Z6136 u31 31),Z1770,Z1770⟩,⟨Z2593,(R Z6922 u28 28),Z2593,Z2593⟩,⟨Z3696,(R Z7616 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4003 u12 12) u76 76),(R (R (R Z7761 u28 28) u52 52) u104 104),(R Z163 u12 12)⟩,⟨Z1102,(R Z5288 u117 117),Z1102,Z1102⟩,⟨(R u7 Z1986 7),(R Z6525 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2888 56),(R Z7156 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4523,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),(R (R Z5613 u96 96) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2244,(R (R Z6754 u28 28) u68 68),Z2244,Z2244⟩,⟨(R u126 Z3207 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,(R (R (R Z4827 u12 12) u76 76) u96 96),Z651,Z651⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z6854 u31 31) u52 52) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3510,(R (R Z7526 u28 28) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z823 1),(R Z4983 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z6236,Z1820,Z1820⟩,⟨Z2640,Z6963,Z2640,Z2640⟩,⟨Z3739,(R Z7656 u31 31),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R Z7704 u31 31),(R u1 Z12 1)⟩,⟨(R u90 Z910 90),Z5030,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1893,(R Z6332 u104 104),Z1893,Z1893⟩,⟨Z2664,(R Z6990 u52 52),Z2664,Z2664⟩⟩,⟨⟨Z291,Z4099,(R (R Z7788 u31 31) u104 104),Z291⟩,⟨(R u7 Z1141 7),Z5466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z6600 u31 31),Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z7241,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R (R Z4736 u12 12) u76 76),Z440,Z440⟩,⟨Z1388,(R Z5659 u117 117),Z1388,Z1388⟩,⟨Z2325,(R (R Z6791 u52 52) u68 68),Z2325,Z2325⟩,⟨Z3351,(R Z7421 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z691,(R (R Z4853 u12 12) u76 76),Z691,Z691⟩,⟨Z1726,(R Z5972 u68 68),Z1726,Z1726⟩,⟨Z2487,(R Z6882 u68 68),Z2487,Z2487⟩,⟨Z3615,(R Z7569 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7730 u52 52),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),(R Z5239 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1927,(R Z6412 u28 28),Z1927,Z1927⟩,⟨(R u62 Z2777 62),Z7019,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4319 u96 96),(R Z7823 u104 104),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5534,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2159,(R Z6685 u104 104),Z2159,Z2159⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7283 u104 104),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4774 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,(R Z5698 u117 117),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R (R Z6816 u52 52) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R (R Z7459 u31 31) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4878 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,Z6044,Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7748 u28 28),(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R Z5264 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1960,(R Z6488 u52 52),Z1960,Z1960⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7097 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4443 u96 96),(R (R Z7846 u52 52) u104 104),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5594 u96 96) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2186 u122 122),(R Z6731 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 (R Z3123 u122 122) 124),Z7337,(R u124 (R Z3123 u122 122) 124),(R u124 (R Z3123 u122 122) 124)⟩⟩,⟨⟨Z628,(R (R (R Z4809 u12 12) u76 76) u117 117),Z628,Z628⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5743 u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2401,(R (R Z6841 u28 28) u68 68),Z2401,Z2401⟩,⟨Z3452,(R Z7499 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z783 u12 12),(R Z4933 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1788,Z6180,Z1788,Z1788⟩,⟨Z2602,Z6926,Z2602,Z2602⟩,⟨Z3712,Z7627,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4020 u12 12) u76 76),(R (R Z7766 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5421,Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z6536 u28 28) u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7175,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z387,Z4563,Z387,Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5620 u96 96) u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6759 u68 68) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7369 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z655,(R (R (R Z4831 u12 12) u76 76) u96 96),Z655,Z655⟩,⟨(R u65 Z1689 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6859 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3521,(R Z7535 u31 31),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z4991,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z6252,Z1827,Z1827⟩,⟨Z2645,Z6968,Z2645,Z2645⟩,⟨Z3757,Z7677,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7712,(R u1 Z17 1)⟩,⟨(R u20 Z926 20),Z5037,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1898,Z6356,Z1898,Z1898⟩,⟨(R u124 Z2700 124),(R (R Z6999 u28 28) u52 52),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z295,(R Z4203 u96 96),(R (R Z7792 u31 31) u52 52),Z295⟩,⟨(R u71 Z1161 71),Z5481,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z6633 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R (R Z7248 u28 28) u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4740 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1392,Z5666,Z1392,Z1392⟩,⟨Z2339,(R Z6800 u68 68),Z2339,Z2339⟩,⟨Z3359,Z7437,Z3359,Z3359⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4860 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1735,(R (R Z5992 u28 28) u68 68),Z1735,Z1735⟩,⟨(R Z2502 u104 104),Z6886,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3619,(R Z7583 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R (R Z7735 u28 28) u31 31),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5243 u96 96) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1936,Z6428,Z1936,Z1936⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7026,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4376,Z7827,(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),Z5543,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2163,Z6705,Z2163,Z2163⟩,⟨(R u124 Z3104 124),Z7295,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4779 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u94 94),Z5712,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2368 62),(R (R Z6829 u28 28) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,(R Z7472 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z6060,Z1758,Z1758⟩,⟨Z2560,Z6904,Z2560,Z2560⟩,⟨Z3671,(R (R Z7603 u31 31) u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3976 u12 12) u76 76),(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1078,Z5271,Z1078,Z1078⟩,⟨(R Z1972 u104 104),(R Z6497 u31 31),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2836 63),(R Z7126 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4472,(R Z7851 u52 52),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z5602 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R (R Z6739 u31 31) u68 68),Z2196,Z2196⟩,⟨(R u62 Z3192 62),(R Z7341 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z635,(R (R Z4816 u12 12) u76 76),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5757 u107 107) u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2408,(R (R Z6845 u28 28) u68 68),Z2408,Z2408⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z806 u76 76),Z4958,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,(R Z6196 u28 28),Z1797,Z1797⟩,⟨(R Z2610 u122 122),Z6934,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3725,Z7631,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4028 u12 12) u76 76),(R (R Z7771 u31 31) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R (R Z5434 u96 96) u107 107),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z6560 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2936 57),Z7202,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4595 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1368,(R Z5627 u96 96),Z1368,Z1368⟩,⟨(R u124 Z2282 124),(R Z6767 u68 68),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3317,Z7384,Z3317,Z3317⟩⟩,⟨⟨Z664,(R (R Z4838 u12 12) u76 76),Z664,Z664⟩,⟨(R u65 Z1698 65),Z5817,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2458,(R Z6866 u68 68),Z2458,Z2458⟩,⟨Z3530,Z7539,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),Z5004,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6268,Z1836,Z1836⟩,⟨Z2649,Z6974,Z2649,Z2649⟩,⟨Z3763,(R Z7691 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7717,(R u65 Z21 65)⟩,⟨Z961,Z5212,Z961,Z961⟩,⟨Z1919,Z6372,Z1919,Z1919⟩,⟨Z2735,(R Z7005 u31 31),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),(R Z4219 u107 107),(R Z7798 u104 104),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5488,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6652,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7255 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4744 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1455,(R Z5673 u107 107),Z1455,Z1455⟩,⟨Z2346,(R (R Z6804 u52 52) u68 68),Z2346,Z2346⟩,⟨Z3376,(R (R Z7444 u28 28) u31 31),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R (R Z4864 u12 12) u76 76) u117 117),Z705,Z705⟩,⟨Z1741,(R Z6008 u68 68),Z1741,Z1741⟩,⟨(R Z2506 u104 104),Z6890,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3635,(R (R Z7588 u28 28) u31 31),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R (R (R Z7739 u28 28) u31 31) u52 52),(R u1 Z39 1)⟩,⟨Z1044,Z5251,Z1044,Z1044⟩,⟨Z1945,Z6452,Z1945,Z1945⟩,⟨(R u62 Z2792 62),Z7054,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4407 u117 117),(R Z7832 u52 52),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5559,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2169,(R Z6715 u68 68),Z2169,Z2169⟩,⟨(R u124 Z3114 124),(R Z7322 u28 28),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z599,(R (R Z4801 u12 12) u76 76),Z599,Z599⟩,⟨(R u62 Z1510 62),Z5725,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2382 126),(R Z6833 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7484 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4922,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R Z6084 u104 104),Z1762,Z1762⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,⟨Z3689,Z7608,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3991 u12 12) u76 76),(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1087,(R Z5278 u107 107),Z1087,Z1087⟩,⟨(R Z1976 u104 104),Z6512,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7143 u31 31) u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4491,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5609 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R (R Z6746 u52 52) u68 68),Z2210,Z2210⟩,⟨(R u126 Z3197 126),(R (R Z7353 u28 28) u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z646,(R (R Z4820 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5764 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2420 63),(R (R Z6849 u31 31) u68 68),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3475,Z7518,Z3475,Z3475⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4971,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1816 u107 107),Z6212,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2625,Z6953,Z2625,Z2625⟩,⟨Z3733,Z7636,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z268,Z4063,(R Z7775 u31 31),Z268⟩,⟨(R Z1124 u94 94),Z5443,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6576 u31 31),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7210 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4623,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5638 u96 96),Z1373,Z1373⟩,⟨Z2297,(R Z6780 u68 68),Z2297,Z2297⟩,⟨Z3321,Z7398,Z3321,Z3321⟩⟩,⟨⟨Z675,(R (R Z4842 u12 12) u76 76),Z675,Z675⟩,⟨(R u65 Z1704 65),(R Z5824 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2469,(R (R Z6874 u68 68) u104 104),Z2469,Z2469⟩,⟨Z3572,(R Z7557 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z864,Z5013,Z864,Z864⟩,⟨Z1858,Z6292,Z1858,Z1858⟩,⟨Z2656,Z6978,Z2656,Z2656⟩,⟨Z3778,(R (R Z7695 u28 28) u52 52),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R Z7701 u31 31),(R u1 Z5 1)⟩,⟨(R u90 Z907 90),(R Z5021 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,(R Z6316 u31 31),Z1871,Z1871⟩,⟨Z2661,Z6985,Z2661,Z2661⟩⟩,⟨⟨Z288,(R Z4087 u107 107),(R Z7783 u31 31),Z288⟩,⟨(R u7 Z1132 7),Z5458,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2042 56),(R (R Z6593 u31 31) u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2955 121),(R Z7222 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5656,Z1379,Z1379⟩,⟨(R Z2319 u61 61),(R (R Z6788 u68 68) u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,(R Z7413 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z683,(R (R (R Z4850 u12 12) u76 76) u107 107),Z683,Z683⟩,⟨Z1720,(R Z5918 u31 31),Z1720,Z1720⟩,⟨(R Z2480 u64 64),(R (R Z6879 u52 52) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3596,(R Z7564 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z7726 u104 104),(R u65 Z27 65)⟩,⟨Z969,(R Z5235 u96 96),Z969,Z969⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z7016,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4231,(R (R Z7810 u52 52) u104 104),(R u7 Z310 7)⟩,⟨Z1182,(R Z5513 u96 96),Z1182,Z1182⟩,⟨Z2138,Z6672,Z2138,Z2138⟩,⟨(R u57 Z3032 57),(R Z7262 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R (R (R Z4771 u12 12) u76 76) u96 96),Z493,Z493⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5683 u117 117),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 Z2356 62),(R (R Z6813 u68 68) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R (R Z7456 u31 31) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z6028 u68 68),Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z6895,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7593 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨Z1070,Z5261,Z1070,Z1070⟩,⟨Z1956,Z6472,Z1956,Z1956⟩,⟨Z2825,Z7068,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4435 u96 96) u107 107),(R Z7843 u104 104),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5588 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R (R Z6726 u68 68) u104 104),Z2180,Z2180⟩,⟨(R u124 (R Z3119 u122 122) 124),(R Z7334 u31 31),(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨Z621,(R (R Z4806 u12 12) u76 76),Z621,Z621⟩,⟨Z1591,Z5733,Z1591,Z1591⟩,⟨(R u126 Z2391 126),(R Z6838 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨Z774,Z4929,Z774,Z774⟩,⟨Z1773,Z6168,Z1773,Z1773⟩,⟨Z2596,(R Z6923 u31 31),Z2596,Z2596⟩,⟨Z3707,(R Z7623 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4006 u12 12) u76 76),(R (R Z7762 u28 28) u104 104),Z194⟩,⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z6528 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2894 56),(R Z7158 u104 104),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4527,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5617 u96 96) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2247,(R (R Z6755 u31 31) u68 68),Z2247,Z2247⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7363 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z652,(R (R (R Z4828 u12 12) u76 76) u96 96),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z5779 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2449 u107 107),(R (R Z6855 u31 31) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3515,(R (R Z7529 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z828 1),(R Z4984 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1822,Z6240,Z1822,Z1822⟩,⟨Z2642,Z6964,Z2642,Z2642⟩,⟨Z3741,(R Z7657 u31 31),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,Z7705,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),Z5031,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z6340,Z1894,Z1894⟩,⟨Z2665,(R Z6993 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z292,(R Z4107 u117 117),(R (R (R Z7789 u31 31) u52 52) u104 104),Z292⟩,⟨(R u7 Z1145 7),Z5467,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,⟨(R u121 Z2959 121),(R Z7243 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4737 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1389,(R Z5663 u107 107),Z1389,Z1389⟩,⟨Z2332,(R (R Z6796 u28 28) u68 68),Z2332,Z2332⟩,⟨Z3352,Z7427,Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R Z4854 u12 12) u76 76),Z693,Z693⟩,⟨Z1729,(R Z5976 u68 68),Z1729,Z1729⟩,⟨Z2490,(R (R Z6883 u52 52) u68 68),Z2490,Z2490⟩,⟨Z3616,Z7577,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7731,(R u65 Z31 65)⟩,⟨(R u20 Z982 20),(R Z5240 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,(R Z6416 u31 31),Z1928,Z1928⟩,⟨(R u62 Z2780 62),(R Z7022 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R Z7824 u104 104),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),Z5535,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2160,(R Z6688 u104 104),Z2160,Z2160⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7284 u104 104),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1490,Z5709,Z1490,Z1490⟩,⟨(R u62 Z2364 62),(R Z6817 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3412,Z7461,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z6899 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R (R Z7600 u31 31) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R (R Z7749 u28 28) u104 104),(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),(R Z5268 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1968,Z6492,Z1968,Z1968⟩,⟨(R u56 Z2832 56),(R Z7102 u104 104),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z334,(R Z4447 u96 96),(R Z7847 u104 104),Z334⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5598 u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2187 u122 122),(R Z6732 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7338 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,(R (R (R Z4813 u12 12) u76 76) u96 96),Z629,Z629⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5753 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2402,(R (R Z6842 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3455,(R Z7503 u31 31),Z3455,Z3455⟩⟩,⟨⟨Z788,(R Z4953 u96 96),Z788,Z788⟩,⟨Z1790,Z6184,Z1790,Z1790⟩,⟨Z2605,Z6928,Z2605,Z2605⟩,⟨Z3713,(R Z7628 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4022 u12 12) u76 76),(R Z7767 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,Z5423,Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R Z6544 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7176,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4575 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5621 u96 96) u107 107) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6760 u68 68),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7371,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z656,(R (R (R Z4832 u12 12) u76 76) u96 96),Z656,Z656⟩,⟨(R u65 Z1692 65),(R Z5796 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6861 u52 52) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3524,(R Z7536 u31 31),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),Z4992,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z6256 u28 28),Z1829,Z1829⟩,⟨Z2646,(R Z6969 u52 52),Z2646,Z2646⟩,⟨Z3758,(R (R Z7688 u28 28) u31 31),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7713 u104 104),(R u1 Z18 1)⟩,⟨Z943,(R Z5038 u117 117),Z943,Z943⟩,⟨Z1899,Z6360,Z1899,Z1899⟩,⟨(R u124 Z2706 124),(R Z7002 u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z296,Z4207,(R Z7793 u31 31),Z296⟩,⟨(R u71 Z1163 71),Z5482,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z6636 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),(R Z7249 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4741 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1393,Z5667,Z1393,Z1393⟩,⟨Z2342,(R (R Z6801 u68 68) u104 104),Z2342,Z2342⟩,⟨Z3372,(R Z7439 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4861 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1736,(R (R Z5996 u31 31) u68 68),Z1736,Z1736⟩,⟨Z2503,Z6887,Z2503,Z2503⟩,⟨Z3620,Z7584,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u1 Z36 1)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨Z1937,(R Z6432 u104 104),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7033,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4379,(R Z7828 u52 52),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5544,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2164,Z6708,Z2164,Z2164⟩,⟨(R u124 Z3105 124),(R Z7298 u31 31),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1498 u94 94),(R Z5713 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2370,(R (R Z6830 u31 31) u68 68),Z2370,Z2370⟩,⟨Z3420,(R Z7479 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4889 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,(R Z6068 u31 31),Z1759,Z1759⟩,⟨Z2579,Z6905,Z2579,Z2579⟩,⟨Z3672,(R Z7604 u31 31),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3983 u12 12) u76 76),(R Z7753 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨(R Z1973 u104 104),(R Z6500 u31 31),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7130 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4475,(R Z7852 u52 52),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5603 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z6741 u68 68),Z2198,Z2198⟩,⟨(R u62 Z3193 62),Z7342,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z637,(R (R (R Z4817 u12 12) u76 76) u107 107),Z637,Z637⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5761,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2409 63),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3470,(R Z7513 u31 31),Z3470,Z3470⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4959,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1813 u107 107),(R Z6200 u31 31),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2611 u122 122),(R Z6937 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3727,(R Z7632 u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4030 u12 12) u76 76),(R Z7772 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5435 u96 96),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R (R Z6564 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7204,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4599 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R (R Z5628 u96 96) u117 117),Z1369,Z1369⟩,⟨(R u124 Z2285 124),(R (R Z6769 u28 28) u68 68),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3318,(R (R Z7390 u52 52) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z665,(R (R Z4839 u12 12) u76 76),Z665,Z665⟩,⟨(R u65 Z1700 65),Z5818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R (R Z6867 u52 52) u68 68),Z2459,Z2459⟩,⟨Z3531,(R Z7541 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),Z5005,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z6269,Z1846,Z1846⟩,⟨Z2651,Z6975,Z2651,Z2651⟩,⟨Z3764,(R (R Z7692 u28 28) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R Z7721 u52 52),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z5214,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u117 117),Z6376,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2740 u61 61),(R Z7006 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4221,Z7799,(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5490 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z6653 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z7256 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z484,(R (R Z4745 u12 12) u76 76),Z484,Z484⟩,⟨Z1464,(R Z5674 u107 107),Z1464,Z1464⟩,⟨Z2347,(R (R Z6808 u28 28) u68 68),Z2347,Z2347⟩,⟨Z3378,(R Z7446 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R Z6012 u68 68) u104 104),Z1743,Z1743⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,⟨Z3637,(R Z7589 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R (R Z7740 u28 28) u31 31),(R u1 Z40 1)⟩,⟨Z1046,Z5252,Z1046,Z1046⟩,⟨Z1948,(R Z6456 u28 28),Z1948,Z1948⟩,⟨(R u126 Z2815 126),Z7055,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u117 117),(R Z7834 u104 104),(R u71 Z326 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5562 u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2171,(R Z6716 u68 68),Z2171,Z2171⟩,⟨(R u124 Z3115 124),(R Z7323 u31 31),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z606,(R (R Z4802 u12 12) u76 76),Z606,Z606⟩,⟨(R u62 Z1515 62),Z5726,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2384 126),(R (R Z6834 u68 68) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7486 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z754,Z4923,Z754,Z754⟩,⟨Z1763,Z6100,Z1763,Z1763⟩,⟨(R Z2586 u52 52),Z6919,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3690,(R Z7613 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3998 u12 12) u76 76) u96 96),(R Z7758 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z5281 u107 107) u117 117),Z1088,Z1088⟩,⟨Z1977,(R Z6513 u104 104),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7144 u31 31),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4499 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1316 90),(R Z5610 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2212,(R Z6750 u68 68),Z2212,Z2212⟩,⟨(R u126 Z3198 126),(R Z7354 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,(R (R Z4821 u12 12) u76 76),Z647,Z647⟩,⟨Z1659,Z5768,Z1659,Z1659⟩,⟨Z2423,(R (R (R Z6851 u31 31) u68 68) u104 104),Z2423,Z2423⟩,⟨Z3501,(R Z7520 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z4979 u96 96),Z811,Z811⟩,⟨(R Z1817 u107 107),(R Z6216 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2632,(R Z6957 u52 52),Z2632,Z2632⟩,⟨Z3735,(R Z7641 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z269,Z4067,(R (R Z7777 u31 31) u104 104),Z269⟩,⟨(R Z1126 u94 94),(R Z5445 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6580 u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7216,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4627,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R (R Z5639 u96 96) u117 117),Z1374,Z1374⟩,⟨Z2304,(R Z6782 u68 68),Z2304,Z2304⟩,⟨Z3322,Z7400,Z3322,Z3322⟩⟩,⟨⟨Z676,(R (R Z4843 u12 12) u76 76),Z676,Z676⟩,⟨Z1706,(R Z5828 u117 117),Z1706,Z1706⟩,⟨Z2472,(R (R Z6875 u68 68) u104 104),Z2472,Z2472⟩,⟨Z3575,(R Z7558 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z877 20),Z5014,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6296,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2657,Z6979,Z2657,Z2657⟩,⟨Z3780,(R Z7696 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R Z7702 u31 31),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z5022 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1876,Z6324,Z1876,Z1876⟩,⟨Z2662,Z6986,Z2662,Z2662⟩⟩,⟨⟨Z289,Z4091,(R (R Z7785 u31 31) u52 52),Z289⟩,⟨(R u7 Z1135 7),(R Z5464 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2044 56),(R (R Z6596 u31 31) u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2956 121),(R Z7225 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4679 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5657,Z1384,Z1384⟩,⟨(R Z2320 u61 61),(R Z6789 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3335,Z7416,Z3335,Z3335⟩⟩,⟨⟨Z685,(R (R Z4851 u12 12) u76 76),Z685,Z685⟩,⟨Z1723,(R Z5964 u68 68),Z1723,Z1723⟩,⟨Z2481,(R Z6880 u68 68),Z2481,Z2481⟩,⟨Z3613,(R Z7566 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z7728 u52 52),(R u65 Z28 65)⟩,⟨(R u20 Z971 20),(R Z5236 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,Z6408,Z1925,Z1925⟩,⟨Z2772,(R Z7017 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z312 7),(R Z4239 u117 117),Z7812,(R u7 Z312 7)⟩,⟨(R u20 Z1183 20),(R Z5514 u96 96),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2151,(R Z6677 u104 104),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R (R Z7263 u31 31) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z506,(R (R Z4772 u12 12) u76 76),Z506,Z506⟩,⟨Z1484,Z5688,Z1484,Z1484⟩,⟨(R u62 Z2358 62),(R Z6814 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z7457 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4876 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6896 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R (R Z7746 u28 28) u52 52),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z5262,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,(R Z6476 u104 104),Z1957,Z1957⟩,⟨(R u56 Z2826 56),Z7069,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4439 u96 96),(R (R Z7844 u52 52) u104 104),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R Z5590 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2183 u122 122),(R Z6727 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 (R Z3120 u122 122) 124),Z7335,(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩⟩,⟨⟨Z623,(R (R Z4807 u12 12) u76 76),Z623,Z623⟩,⟨(R Z1600 u96 96),(R Z5734 u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2393 126),(R (R (R Z6839 u28 28) u31 31) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7496 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),Z4930,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,Z6172,Z1779,Z1779⟩,⟨Z2598,Z6924,Z2598,Z2598⟩,⟨Z3708,(R Z7624 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4010 u12 12) u76 76),(R Z7763 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5299 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6532,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7163 u104 104),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4539 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5618 u96 96) u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2253,(R Z6756 u68 68),Z2253,Z2253⟩,⟨(R u63 Z3228 63),(R (R Z7365 u31 31) u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z653,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z653,Z653⟩,⟨(R u1 Z1677 1),(R Z5790 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6856 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3517,(R Z7530 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),(R Z4986 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z6244,Z1823,Z1823⟩,⟨Z2643,Z6965,Z2643,Z2643⟩,⟨Z3742,(R (R Z7658 u31 31) u52 52),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R Z7707 u104 104),(R u1 Z14 1)⟩,⟨Z917,(R Z5032 u117 117),Z917,Z917⟩,⟨Z1895,Z6348,Z1895,Z1895⟩,⟨(R u124 Z2694 124),(R Z6995 u28 28),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z293,Z4195,(R (R Z7790 u31 31) u104 104),Z293⟩,⟨(R u7 Z1148 7),(R Z5469 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z6612 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),(R Z7246 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4738 u12 12) u76 76) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,Z5664,Z1390,Z1390⟩,⟨Z2334,(R (R Z6797 u31 31) u68 68),Z2334,Z2334⟩,⟨Z3353,(R Z7434 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R (R Z4855 u12 12) u76 76) u117 117),Z696,Z696⟩,⟨Z1732,(R Z5980 u68 68),Z1732,Z1732⟩,⟨Z2499,Z6884,Z2499,Z2499⟩,⟨Z3617,(R Z7578 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R Z7733 u28 28) u31 31),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5241 u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1931,Z6420,Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z7023,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4355 u117 117),(R (R Z7825 u52 52) u104 104),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),Z5537,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2161,(R Z6701 u52 52),Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z7293,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R (R Z4776 u12 12) u76 76),Z519,Z519⟩,⟨(R Z1495 u94 94),Z5710,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2365 62),(R (R Z6819 u28 28) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z7464,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4883 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,Z6052,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z7601 u31 31),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3895 u12 12) u76 76),(R Z7750 u28 28),(R u65 Z71 65)⟩,⟨Z1076,Z5269,Z1076,Z1076⟩,⟨Z1969,(R Z6493 u28 28),Z1969,Z1969⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7105 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4455 u96 96) u117 117),(R Z7849 u52 52),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5600 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2188 u122 122),(R Z6733 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7339,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,(R (R Z4814 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5754 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 Z2404 63),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,(R Z7510 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z799,Z4955,Z799,Z799⟩,⟨Z1791,Z6188,Z1791,Z1791⟩,⟨(R Z2607 u122 122),Z6932,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3719,Z7629,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4023 u12 12) u76 76),(R (R Z7768 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z5424,Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z6548 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z7189,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5625 u96 96),Z1341,Z1341⟩,⟨Z2279,(R (R Z6762 u52 52) u68 68),Z2279,Z2279⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7378 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R (R (R Z4833 u12 12) u76 76) u96 96),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5797 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R (R Z6864 u68 68) u104 104),Z2454,Z2454⟩,⟨Z3527,(R (R Z7537 u31 31) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z6260 u31 31),Z1831,Z1831⟩,⟨Z2647,(R Z6972 u28 28),Z2647,Z2647⟩,⟨Z3759,(R Z7689 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7714,(R u65 Z19 65)⟩,⟨Z956,(R Z5047 u117 117),Z956,Z956⟩,⟨Z1902,(R Z6364 u28 28),Z1902,Z1902⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7003 u31 31),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z297,Z4208,(R (R Z7794 u31 31) u52 52),Z297⟩,⟨(R u71 Z1165 71),Z5483,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6644,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7250 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z473,(R (R (R Z4742 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z5668 u117 117),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2344,(R Z6802 u68 68),Z2344,Z2344⟩,⟨Z3373,Z7441,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4862 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1739,(R Z6000 u68 68),Z1739,Z1739⟩,⟨(R Z2504 u104 104),Z6888,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3632,(R Z7586 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R (R Z7737 u28 28) u31 31),(R u1 Z37 1)⟩,⟨Z1032,(R Z5249 u107 107),Z1032,Z1032⟩,⟨Z1940,Z6440,Z1940,Z1940⟩,⟨(R u62 Z2789 62),Z7035,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4387 u107 107),Z7829,(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5547 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2166,(R Z6712 u52 52),Z2166,Z2166⟩,⟨(R u124 Z3106 124),Z7300,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4799 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1504 62),(R Z5717 u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2377 126),(R Z6831 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R (R Z7481 u52 52) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,Z6076,Z1760,Z1760⟩,⟨(R Z2581 u52 52),Z6910,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3675,Z7605,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3984 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1081,(R Z5273 u117 117),Z1081,Z1081⟩,⟨(R Z1974 u104 104),Z6504,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7132 u28 28) u104 104),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4484,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R Z5604 u96 96) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R (R Z6743 u68 68) u104 104),Z2204,Z2204⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7344 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z641,(R (R Z4818 u12 12) u76 76),Z641,Z641⟩,⟨(R (R Z1630 u31 31) u64 64),Z5762,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u63 Z2413 63),(R (R Z6847 u28 28) u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨(R Z808 u96 96),(R Z4966 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1814,Z6204,Z1814,Z1814⟩,⟨(R Z2612 u122 122),Z6939,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3729,(R Z7633 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4031 u12 12) u76 76),(R Z7773 u31 31),Z247⟩,⟨Z1121,(R Z5436 u96 96),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z6568 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7206 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4607 u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5632 u96 96),Z1370,Z1370⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6773 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3319,Z7394,Z3319,Z3319⟩⟩,⟨⟨Z666,(R (R (R Z4840 u12 12) u76 76) u107 107),Z666,Z666⟩,⟨(R u65 Z1701 65),(R Z5819 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z6868 u68 68),Z2461,Z2461⟩,⟨Z3534,(R Z7547 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),(R Z5008 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,Z6272,Z1847,Z1847⟩,⟨Z2652,Z6976,Z2652,Z2652⟩,⟨Z3775,(R Z7693 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7723 u104 104),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5215,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u117 117),Z6380,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2741 u61 61),(R (R Z7007 u31 31) u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4223,(R Z7801 u52 52),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6656 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7258 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4746 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5675 u107 107),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2348,(R (R Z6809 u31 31) u68 68),Z2348,Z2348⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z6016 u68 68),Z1744,Z1744⟩,⟨(R u57 Z2509 57),(R Z6892 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R Z7741 u28 28),(R u1 Z41 1)⟩,⟨Z1047,(R Z5254 u117 117),Z1047,Z1047⟩,⟨Z1949,(R Z6460 u31 31),Z1949,Z1949⟩,⟨(R u126 Z2816 126),Z7056,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4423 u96 96),Z7837,(R u71 Z327 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5568 u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2173,(R Z6719 u68 68),Z2173,Z2173⟩,⟨(R u124 Z3116 124),Z7325,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z609,(R (R Z4803 u12 12) u76 76),Z609,Z609⟩,⟨(R u62 Z1516 62),Z5727,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),(R Z6835 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z7488 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4924 u96 96),Z758,Z758⟩,⟨Z1764,Z6104,Z1764,Z1764⟩,⟨Z2589,Z6920,Z2589,Z2589⟩,⟨Z3691,Z7614,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3999 u12 12) u76 76) u96 96),(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1098,Z5285,Z1098,Z1098⟩,⟨(R u7 Z1981 7),(R Z6516 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7153 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4500 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1317 90),(R Z5611 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,(R Z6751 u68 68),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,(R (R (R Z4822 u12 12) u76 76) u117 117),Z649,Z649⟩,⟨(R u1 Z1663 1),Z5769,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,(R (R Z6852 u31 31) u68 68),Z2429,Z2429⟩,⟨Z3503,(R (R Z7522 u28 28) u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R Z4980 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6224,Z1818,Z1818⟩,⟨(R Z2634 u52 52),(R Z6961 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3737,(R (R Z7650 u28 28) u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z270,(R Z4071 u96 96),(R Z7778 u31 31),Z270⟩,⟨(R Z1127 u94 94),Z5454,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2036 56),(R (R Z6581 u31 31) u104 104),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2947 57),(R Z7217 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4635 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5643 u96 96) u117 117),Z1375,Z1375⟩,⟨Z2310,(R (R Z6783 u28 28) u68 68),Z2310,Z2310⟩,⟨Z3323,Z7404,Z3323,Z3323⟩⟩,⟨⟨Z677,(R (R Z4844 u12 12) u76 76),Z677,Z677⟩,⟨Z1712,(R Z5839 u117 117),Z1712,Z1712⟩,⟨(R Z2475 u64 64),(R (R (R Z6876 u52 52) u68 68) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3589,(R (R Z7559 u52 52) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z895 90),Z5015,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6300,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2658,(R Z6980 u52 52),Z2658,Z2658⟩,⟨Z3782,(R Z7698 u31 31),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33859 ok33859)
