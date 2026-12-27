import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30783 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 900825487919087680) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651620) (lf 9150503894947532996662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376005711) (lf 1130512369932877872) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 104463939911706) (lf 958565) (lf 958565))) (node (node (lf 221195) (lf 85767947091996) (lf 221195) (lf 221195)) (node (lf 12416606357) (lf 136352864600136) (lf 12416606357) (lf 12416606357)) (node (lf 9076770979996205891734) (lf 8191029983444245594120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 828755800930730020) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 1116978477548781596) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 8486511197877514797142) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 81373255860236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 7305793455477668479024) (lf 3506497) (lf 3506497))) (node (node (lf 14966579351) (lf 7379562415175108132908) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 1130525562327777302) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 104463537258516) (lf 2040009) (lf 2040009)) (lf 3391869))) (node (node (node (lf 1335435) (lf 1035937874518523976) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1035927976967716918) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1130512370872401982) (lf 16040714439) (lf 16040714439)) (node (lf 1117028512710705334) (lf 999900282681540634) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112710479093893) (lf 7084369465202851627036) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 9150611991234194735176) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043081) (lf 828752500516749320) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424537) (lf 7969885242734605287460) (lf 3424537) (lf 3424537))) (node (node (lf 84023517546408279781031942) (lf 100062672109608) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644392003) (lf 137997837049864) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214430691536) (lf 107761535320076) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178833) (lf 999906881764573252) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 9150485875051465343020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 16845717546) (lf 14027399305) (lf 14027399305)) (node (lf 1941733) (lf 7674638249566820237332) (lf 1941733) (lf 1941733)) (lf 819740903148535836))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 9150503900445091135552) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1130525565817438282) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105595) (lf 111062083518506) (lf 2105595) (lf 2105595))) (node (node (lf 1433745) (lf 9150449837458353291292) (lf 1433745) (lf 1433745)) (node (lf 136902151184567) (lf 8412724216084984234060) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955624935450) (lf 8781415865796572561416) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711))) (node (node (lf 6107144219) (lf 1008918473160097832) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311429) (lf 1130512367248523272) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382180388) (lf 7969759128750899150860) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424613) (lf 7674737351848366751806) (lf 3424613) (lf 3424613))) (node (node (lf 56628540137507) (lf 1026915279752085548) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263322349706) (lf 1130507971080994852) (lf 113263322349706) (lf 113263322349706)) (node (lf 1958097) (lf 91269531746326) (lf 1958097) (lf 1958097)) (lf 1116978478823964700))) (node (node (node (lf 1237127) (lf 123154631229530) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 1008911876761583680) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748119) (lf 7674476113383164837896) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105569) (lf 122058944790596) (lf 2105569) (lf 2105569))) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (node (lf 4362575917) (lf 868442) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 7305793433487435923464) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 972878685991010346) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 7114276904) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023060679) (lf 1130514566540247052) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 7969876222341210996748) (lf 16577847527) (lf 16577847527)) (node (lf 3309935) (lf 8781623065464292442182) (lf 3309935) (lf 3309935))) (node (node (lf 1333088032240467976) (lf 864791191127326774) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886871693) (lf 1130534359494672422) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 7969759134248457289750) (lf 811091) (lf 811091)) (lf 11543863340)))) (node (node (node (node (lf 548899) (lf 1008911876090232843) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 126456051843126) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 972874284387729456) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 114359544709146) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269899) (lf 6715389547731715719196) (lf 1269899) (lf 1269899)) (node (lf 12349489300) (lf 963880278534307912) (lf 12349489300) (lf 12349489300)) (node (lf 53332287348809) (lf 93467615510536) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 11543085096) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 123152416637018) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212121) (lf 7231799293808627335180) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 7969885249331675054128) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 864785692495446060) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 765696606900404250) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 114359142055956) (lf 61030076604459) (lf 61030076604459)) (lf 3539325))) (node (node (node (lf 1597603) (lf 13691347020) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 900825484630753344) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130525565012131902) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583256) (lf 8781623041275036631066) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7526974222789667537028) (lf 819740900128636956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642841255) (lf 117661435084876) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007638) (lf 7969732104954111623176) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293467) (lf 8781623046772594769956) (lf 3293467) (lf 3293467))) (node (node (lf 963857191810515078) (lf 105559156588584) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 118756651761676) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 1071965575314260038) (lf 3391835) (lf 3391835))) (node (node (lf 88255274378863047984037892) (lf 8265060173910305767468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 16845946950) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 7305793440084505690132) (lf 15906676909) (lf 15906676909)) (lf 918820095219302428))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1130525566756962392) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 13154844740) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 900805693421453340) (lf 1695883) (lf 1695883)) (node (lf 4093992987) (lf 8486529206778466173004) (lf 4093992987) (lf 4093992987)) (node (lf 6241869901) (lf 7674638242969750470664) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 7969885243834116915238) (lf 3408169) (lf 3408169))) (node (node (lf 86871888846986) (lf 1117004865827602472) (lf 86871888846986) (lf 86871888846986)) (node (lf 1026930679425286276) (lf 1130522262853320712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 7453277316283856453644) (lf 15906676933) (lf 15906676933)) (node (lf 3359079) (lf 8781623061066245931070) (lf 3359079) (lf 3359079))) (node (node (lf 88859811120685952352403462) (lf 8412724198492798189612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 1130525563267301412) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941681) (lf 107762206408726) (lf 1941681) (lf 1941681)) (lf 112159514787880))) (node (node (node (lf 1140924421) (lf 136348502523994) (lf 1140924421) (lf 1140924421)) (node (lf 12953460909) (lf 112163608428616) (lf 12953460909) (lf 12953460909)) (node (lf 135804250415303) (lf 7010429355525432049672) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 122059079008326) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 136349911810076) (lf 11879456909) (lf 11879456909)) (node (lf 4362592311) (lf 15033253984) (lf 4362592311) (lf 4362592311)) (node (lf 105784551419033653416149022) (lf 8191237149027105013768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 7969849217236121141290) (lf 3408183) (lf 3408183))) (node (node (lf 120956816359564) (lf 125351439925288) (lf 120956816359564) (lf 120956816359564)) (node (lf 7896134315035445444742) (lf 16845537300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 6493929535256949604372) (lf 15503777959) (lf 15503777959)) (node (lf 3391859) (lf 8191327260602071187536) (lf 3391859) (lf 3391859))) (node (node (lf 7181017131) (lf 7896107283534492270646) (lf 7181017131) (lf 7181017131)) (node (lf 130306155323533) (lf 1130511270018580522) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 7969849206241004863510) (lf 2056439) (lf 2056439)) (lf 1116987274916986924)))) (node (node (node (node (lf 1204357) (lf 918844284206678088) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1026920777310224438) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 138001461477438) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 828752501724708890) (lf 974903) (lf 974903))) (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 109958277054536) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 107761266884616) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 855785095276511268) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1035922479140667432) (lf 1220629) (lf 1220629)) (node (lf 140750441922744) (lf 126450951569498) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490641) (lf 6125012663782550487052) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293511) (lf 8781623053369664536624) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 1130511268944838682) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355938164155175485482) (lf 7674584206371291693076) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 1026932874555457612) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 900825485704495168) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 1130534361507938372) (lf 14027448525) (lf 14027448525)) (node (lf 17249018041) (lf 12349374500) (lf 17249018041) (lf 17249018041))) (node (node (lf 253963) (lf 9150404801462079504412) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 126457528238156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189259) (lf 7231871349203642138632) (lf 52233044189259) (lf 52233044189259)) (node (lf 3490077) (lf 8781415882289246978086) (lf 3490077) (lf 3490077))) (node (node (lf 1543675913) (lf 918844280247222312) (lf 1543675913) (lf 1543675913)) (node (lf 14161633475) (lf 16845438984) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 972891881070067792) (lf 3277151) (lf 3277151))) (node (node (lf 15369281699) (lf 9150503889449974857772) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 16846143582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 8781532965983954173972) (lf 7449960527) (lf 7449960527)) (lf 85771235835932))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 963875879414054976) (lf 35737416605737) (lf 35737416605737)) (node (lf 117661905731730) (lf 76974940848136) (lf 117661905731730) (lf 117661905731730)) (node (lf 7986864191) (lf 14899675230) (lf 7986864191) (lf 7986864191))) (node (node (lf 1433759) (lf 9150485866255372320796) (lf 1433759) (lf 1433759)) (node (lf 1414164371881738282) (lf 14362034262) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241755165) (lf 891813890416492552) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 8781623047872106397734) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 15301640232) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359235) (lf 16845471756) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 909828289194442764) (lf 1892455) (lf 1892455)) (node (lf 3539303) (lf 8781541999571487998020) (lf 3539303) (lf 3539303))) (node (node (lf 1035923583015338118) (lf 1035922479409578028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 138001058676774) (lf 59928551710733) (lf 59928551710733)) (node (lf 1712305) (lf 118757322850326) (lf 1712305) (lf 1712305)) (lf 123154362794024))) (node (node (node (lf 79791760605864921497911300) (lf 1117018060974129252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 918844282260521032) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 7969660047360073564168) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 122059347443786) (lf 3293443) (lf 3293443))) (node (node (lf 14027202705) (lf 85769021243420) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 136354743648356) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926440472734) (lf 8781541966586139164680) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 8191327239711350259754) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 8191029990041315360788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 95669055742090) (lf 8486403093894271664182) (lf 95669055742090) (lf 95669055742090)) (node (lf 8117504253868195217548) (lf 972870985852846122) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 7674728322658879438870) (lf 2056419) (lf 2056419)) (lf 963870384875814966)))) (node (node (node (node (lf 1204359) (lf 963880280480464968) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 8412724203990356328502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 138002669437008) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 882806692369694746) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 8412490002516081475612) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 1008916274808094792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 118756383326216) (lf 8120967257) (lf 8120967257)) (node (lf 3227927) (lf 1071957877390688292) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 900819985864507432) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 1035951066711900256) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 91268860657676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244363) (lf 891820490707484740) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 900814489514475564) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1130525562596212762) (lf 14564270277) (lf 14564270277)) (node (lf 7315742765) (lf 7969741118750436147220) (lf 7315742765) (lf 7315742765)) (lf 117656804573195))) (node (node (node (lf 4630618117) (lf 14362435670) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 8265060184905422045248) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 1130525565549002822) (lf 14027432137) (lf 14027432137)) (node (lf 893021) (lf 96768163708966) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 864776896402423836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 1026932871938129996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 7969741112153366380552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 855785095410728998) (lf 3309861) (lf 3309861))) (node (node (lf 153937533648904) (lf 109958276907048) (lf 153937533648904) (lf 153937533648904)) (node (lf 97926681079912863791333380) (lf 1130500272620437512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 828755799320117260) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490145) (lf 7305793463174249873470) (lf 3490145) (lf 3490145))) (node (node (lf 15369281669) (lf 126455380754476) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 1130496975964553252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 7969930269934786052116) (lf 16040911023) (lf 16040911023)) (lf 1035913685262712860))) (node (node (node (lf 188423) (lf 1026938369496236039) (lf 188423) (lf 188423)) (node (lf 11215841098488869093392) (lf 105560230543424) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 828739306377019400) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 122058542137406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187857) (lf 918820093004709916) (lf 1187857) (lf 1187857)) (node (lf 1414164371210584090) (lf 136353804124246) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123160135041180) (lf 7231979435594699227144) (lf 123160135041180) (lf 123160135041180)) (node (lf 3457325) (lf 855785095679164458) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038557708) (lf 1035945568885194792) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 98531217785703672605851654) (lf 792710508083281932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012120989734) (lf 1071957875780075532) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457387) (lf 7969930297422576746566) (lf 3457387) (lf 3457387))) (node (node (lf 22542605918217) (lf 7896071254737473241142) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301387) (lf 1130514568285077542) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 6494001593950499291158) (lf 958547) (lf 958547)) (lf 136348502523944))) (node (node (node (lf 109960357789828) (lf 864776894657396764) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466515) (lf 123158724870216) (lf 1466515) (lf 1466515)) (node (lf 135804116066455) (lf 7231799291609604079624) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 130856380121176) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 1008892085552283676) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550622) (lf 1035945568885227606) (lf 105565935550622) (lf 105565935550622)) (node (lf 122609909481630) (lf 8191291192222633558024) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 819749696221659180) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1130507970141470742) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 91269397528596) (lf 16711999689) (lf 16711999689)) (lf 3539321)) (node (node (lf 26941055131685) (lf 918834385582129206) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 138001058758704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 90170288537626) (lf 1859763) (lf 1859763)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 548869) (lf 12886007872) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651596) (lf 12214550582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747535) (lf 909823889604427824) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 107762474844186) (lf 2023543) (lf 2023543))) (node (node (lf 352267) (lf 1008892084880736284) (lf 352267) (lf 352267)) (node (lf 12013838485) (lf 963880277460566088) (lf 12013838485) (lf 12013838485)) (node (lf 9076798002144061472918) (lf 84671522357256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 864785690750451752) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702576) (lf 1117010363385987158) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 6051207673089068548108) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522881) (lf 7674728336952530599984) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 7527136367765052981292) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 1130534358420930582) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 107762072190996) (lf 136354878750920) (lf 136354878750920)) (lf 3416479))) (node (node (node (lf 1597579) (lf 109960223342664) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 7527172407557188288576) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1130514569895690302) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7969849208440028119066) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 7379517370382741323804) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 1035937872572366920) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 7231862342004387381256) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490073) (lf 7969903257133114802212) (lf 3490073) (lf 3490073))) (node (node (lf 118209782145171) (lf 1116992771199516712) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 2056309) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 108861046964236) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 1071964475802632260) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 16845766704) (lf 14564270217) (lf 14564270217)) (node (lf 1941709) (lf 7969786154746709934100) (lf 1941709) (lf 1941709)) (lf 819740903416971292))) (node (node (node (lf 11074084997) (lf 15033524320) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 1130534361910591562) (lf 14027399313) (lf 14027399313)) (node (lf 2056429) (lf 111062486171696) (lf 2056429) (lf 2056429))) (node (node (lf 1695889) (lf 7527172387765978988572) (lf 1695889) (lf 1695889)) (node (lf 16711688377) (lf 8486511192379956658252) (lf 16711688377) (lf 16711688377)) (node (lf 12765561280206010400794) (lf 828759097586614280) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3309863) (lf 7674728331454972461094) (lf 3309863) (lf 3309863))) (node (node (lf 6107160603) (lf 1026932871938015272) (lf 6107160603) (lf 6107160603)) (node (lf 1026932878649893058) (lf 909801899371872264) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676963) (lf 7010555458514021908492) (lf 15906676963) (lf 15906676963)) (node (lf 3457381) (lf 7969885257028256448574) (lf 3457381) (lf 3457381))) (node (node (lf 88858040197222780681601030) (lf 1035922479141044268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 1958065) (lf 96767089967126) (lf 1958065) (lf 1958065)) (lf 94560953106439))) (node (node (node (lf 1368199) (lf 125353654517850) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 9150593972437638709312) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 7969624018563054534664) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105537) (lf 111063962566726) (lf 2105537) (lf 2105537))) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (node (lf 4362575901) (lf 16643981402) (lf 4362575901) (lf 4362575901)) (node (lf 6376087639) (lf 7453367386077380771848) (lf 6376087639) (lf 6376087639)) (node (lf 3309873) (lf 999900283755282474) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408724) (lf 136347495645224) (lf 120956816408724) (lf 120956816408724)) (node (lf 118211393151171) (lf 1130517865075179532) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040911047) (lf 7674737324360576057356) (lf 16040911047) (lf 16040911047)) (node (lf 3342703) (lf 8191291228506517274698) (lf 3342703) (lf 3342703))) (node (node (lf 1333091880732508168) (lf 9150449851752004452406) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510062301381) (lf 1130500274902138922) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 7969786155846221561878) (lf 811059) (lf 811059)) (lf 963864887317676076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 12214681654) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1130522265537675312) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 118757591285786) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 7084324429206577840156) (lf 1400971) (lf 1400971)) (node (lf 101167016476820) (lf 9150548940839411433544) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526963769431) (lf 96766150443016) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 7010555471708161441828) (lf 3293453) (lf 3293453))) (node (node (lf 12013756563) (lf 963864884028997672) (lf 12013756563) (lf 12013756563)) (node (lf 141300197695665) (lf 1117015860944044122) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 7453160222693544607756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211591) (lf 7969903263730184568880) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 1130496975293464602) (lf 13490512069) (lf 13490512069)) (node (lf 13355938164705535475786) (lf 118757188632596) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 112159514902604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 8265042170506912530496) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1130534361105285182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307144792) (lf 91270471270436) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046280383705464964) (lf 8264961085922410414108) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841239) (lf 13690945612) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354006221000) (lf 6272640657369000624136) (lf 136354006221000) (lf 136354006221000)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 963870385950048390) (lf 1026926274868150312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624729795) (lf 1130484879457419272) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7010501415318493364236) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 936859785516154954) (lf 3473755) (lf 3473755))) (node (node (lf 10773348921001831055364) (lf 8412634126500250615852) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979623499) (lf 16845979722) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 7453367392674450538516) (lf 15906480301) (lf 15906480301)) (lf 10469212171))) (node (node (node (lf 13221601413) (lf 868363) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1130534362850115672) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 13289062470) (lf 1941725) (lf 1941725))) (node (node (lf 1302663) (lf 8265042150715703230492) (lf 1302663) (lf 1302663)) (node (lf 4228276251) (lf 1026932872340865100) (lf 4228276251) (lf 4228276251)) (node (lf 6241869853) (lf 7969786148149640167432) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 7969903258232626429990) (lf 3424553) (lf 3424553))) (node (node (lf 85772310036618) (lf 14362001448) (lf 85772310036618) (lf 85772310036618)) (node (lf 1026932878448541828) (lf 1130525561388253192) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 7969786150348663422988) (lf 15906676901) (lf 15906676901)) (node (lf 3408231) (lf 7674737355146901635140) (lf 3408231) (lf 3408231))) (node (node (lf 127005875298467) (lf 1008900881645305900) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1130534359360454692) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906513073) (lf 108861718052886) (lf 15906513073) (lf 15906513073)) (lf 1105960))) (node (node (node (lf 4899020805) (lf 136348770959450) (lf 4899020805) (lf 4899020805)) (node (lf 11879686289) (lf 918844281186779208) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 7231790284410349322248) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 130855172161606) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 1008892084881145884) (lf 14026940557) (lf 14026940557)) (node (lf 532543) (lf 136354475212896) (lf 532543) (lf 532543)) (node (lf 123710025162959) (lf 7674737322161552801800) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 8781505956480817807402) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1117018059967332392) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1130488178931875862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 7010438369321756573716) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 8781623070961850581072) (lf 3252619) (lf 3252619))) (node (node (lf 7181033515) (lf 900819987072614454) (lf 7181033515) (lf 7181033515)) (node (lf 121509793800333) (lf 1130512369530224682) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651)) (lf 900819990092513334)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1035927976699183158) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 138001998348358) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 6494019610548032061466) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 7895981168451274506268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239992635415) (lf 1117002666804461640) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 108860778528776) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 909828290805055524) (lf 3260687) (lf 3260687))) (node (node (lf 10537312403) (lf 94565113888808) (lf 10537312403) (lf 10537312403)) (node (lf 140750441922736) (lf 1117019159478976602) (lf 140750441922736) (lf 140750441922736)) (node (lf 123709890961617) (lf 6493947545257412608012) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342663) (lf 909831590682116158) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1130512368456482842) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7231871355800711905300) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 4630585349) (lf 112159515033676) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 9150485886046581620800) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 1130514570432561222) (lf 14027448521) (lf 14027448521)) (node (lf 141303956054201) (lf 111061680865316) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 385055) (lf 7379562406379015110684) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 13691076684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 7305658325498614562824) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178789) (lf 828759099599880230) (lf 3178789) (lf 3178789))) (node (node (lf 5972877333) (lf 13422362664) (lf 5972877333) (lf 5972877333)) (node (lf 15235375299) (lf 1130493675550572552) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 11611185285) (lf 11543461932) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 15972868206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960495) (lf 7674737328758622568468) (lf 7449960495) (lf 7449960495)) (lf 1008892087766876188))) (node (node (node (lf 7231862348606289805445) (lf 16644137080) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055115281) (lf 8412679173491640680512) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761367) (lf 6051162634893771505672) (lf 1761367) (lf 1761367)) (node (lf 7449862207) (lf 111063425695806) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695903) (lf 112160655638556) (lf 1695903) (lf 1695903)) (node (lf 1414164371881738266) (lf 123159664394326) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 15101305037) (lf 936849886690279432) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 828759099868315690) (lf 3309867) (lf 3309867))) (node (node (lf 10478164998020038606868) (lf 15435874344) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 56630151028807) (lf 1130493675819008012) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 7969930296323065118788) (lf 3359083) (lf 3359083))) (node (node (lf 1035927981061849222) (lf 1116987273641803820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1130507971215212582) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248690353) (lf 122055857782806) (lf 17248690353) (lf 17248690353)) (lf 126450682626059))) (node (node (node (lf 79174032212100) (lf 126452897759334) (lf 79174032212100) (lf 79174032212100)) (node (lf 450611) (lf 9150503904843137646664) (lf 450611) (lf 450611)) (node (lf 118211661586583) (lf 82472499068936) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 118761215164496) (lf 3318163) (lf 3318163))) (node (node (lf 936845489248239752) (lf 1116978477548650524) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691372703) (lf 15435907174) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269340830) (lf 7674755336560062316552) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440955) (lf 8781623050071129653290) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 7379517379178834346028) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1130496975025029142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 84672327663636) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 94569476931722) (lf 900819988146356278) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707800064226900869260) (lf 1130522265135022122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 7674737329858134196246) (lf 2056403) (lf 2056403)) (lf 100064886997046)))) (node (node (node (node (lf 1335431) (lf 109960223211592) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 1008906379203444790) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 138003206307928) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 8486276978811053899804) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957911) (lf 9150593976835685220424) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 122054918258696) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 7969849213937586257956) (lf 3277079) (lf 3277079))) (node (node (lf 3691175955) (lf 12214255656) (lf 3691175955) (lf 3691175955)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942040) (lf 93467883945996) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260747) (lf 909834889216999492) (lf 3260747) (lf 3260747))) (node (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1130534358689366042) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 7231889370199221420052) (lf 7315693645) (lf 7315693645)) (lf 85771235426332))) (node (node (node (lf 2483200005) (lf 1106010) (lf 2483200005) (lf 2483200005)) (node (lf 12819243183) (lf 8412634137495366893632) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 1130534361642156102) (lf 15101206733) (lf 15101206733)) (node (lf 892989) (lf 12349390886) (lf 892989) (lf 892989))) (node (node (lf 1187979) (lf 8265006121918684200988) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 1035940071327088716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 8781397851398063046664) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 153937533632520) (lf 1117002666804314152) (lf 153937533632520) (lf 153937533632520)) (node (lf 125907840311491) (lf 138001058430984) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426148) (lf 7010528436916257636364) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3514795) (lf 7674728344649111994430) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 11543593004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 792723702222815268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 84672461881366) (lf 131407076245678) (lf 131407076245678)) (lf 85770967531548))) (node (node (node (lf 319495) (lf 1035945571099918422) (lf 319495) (lf 319495)) (node (lf 11215908654132681342992) (lf 1116998268757950528) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 7231754255613330292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105593) (lf 108864805060676) (lf 2105593) (lf 2105593))) (node (node (lf 1140957193) (lf 9150503880653881835548) (lf 1140957193) (lf 1140957193)) (node (lf 532541) (lf 15033172058) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 7305766411889671651336) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 882806693443436586) (lf 3522861) (lf 3522861))) (node (node (lf 86322065875085) (lf 123151745499176) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 1130500272888872972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911075) (lf 7453340366678639755276) (lf 16040911075) (lf 16040911075)) (node (lf 3506539) (lf 8191291226307494019142) (lf 3506539) (lf 3506539))) (node (node (lf 26940786663433) (lf 864791190053584950) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 1130517866820010022) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 7969741119849947774998) (lf 958515) (lf 958515)) (lf 900814492534374444))) (node (node (node (lf 109960827576454) (lf 900805692213231644) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388643) (lf 125357748158536) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 7305586267904576503816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 828753601907441700) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 8486529180390187106332) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 117654858448982) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 972878686393663536) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 8412535047308448284716) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 1130512368188047382) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 93468420816916) (lf 2040037) (lf 2040037)) (lf 3187075)) (node (node (lf 26941055131661) (lf 8265060179407863906358) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1130507971886301232) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 91269800181786) (lf 1728691) (lf 1728691)) (lf 100064618692662))))) (node (node (node (node (node (lf 286739) (lf 12885426187) (lf 286739) (lf 286739)) (node (lf 90673421238057828838834188) (lf 123157516910646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 108861986488346) (lf 991351) (lf 991351))) (node (node (lf 614411) (lf 85769020833820) (lf 614411) (lf 614411)) (node (lf 12416491669) (lf 8265105225299742343240) (lf 12416491669) (lf 12416491669)) (node (lf 9076798001593970114710) (lf 90169080578056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 7969759141945038684196) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 900814488306286632) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028284) (lf 1026943867054456922) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 6272568601973985820684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 7969876242132420296752) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 105564659515436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852041) (lf 16845586458) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084363) (lf 108861583835156) (lf 61030211084363) (lf 61030211084363)) (lf 3441021))) (node (node (node (lf 1335443) (lf 1117002667811340360) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 109964048269376) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1130517868430622782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693419988264583256) (lf 8191210137324945391642) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552966797) (lf 7527091322972686172188) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 9150620998433449492552) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570696) (lf 7305649318299359805448) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195163) (lf 7969930278730879074340) (lf 3195163) (lf 3195163))) (node (node (lf 118209782210711) (lf 900825483422728232) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624713411) (lf 138000118751274) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 111060070252556) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 936857586492899398) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 7896125292435443646508) (lf 55528357437477) (lf 55528357437477)) (node (lf 7969930299079227113608) (lf 2056376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941677) (lf 891813891221798932) (lf 1941677) (lf 1941677)) (lf 864776894657298443))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 12885639232) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 1130525566220091472) (lf 15101206673) (lf 15101206673)) (node (lf 2056413) (lf 118759067680816) (lf 2056413) (lf 2056413))) (node (node (lf 1302667) (lf 109961632350236) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 1008918473831350348) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 7231916385199915925512) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 7969876236634862157862) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 1035940071326973992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 918844288368394372) (lf 1130514566271811592) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789637) (lf 7231916387398939181068) (lf 15369789637) (lf 15369789637)) (node (lf 3506533) (lf 7674755366246876266558) (lf 3506533) (lf 3506533))) (node (node (lf 88859811084653856798556166) (lf 94565114265644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1130514568150859812) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040730801) (lf 12349259798) (lf 16040730801) (lf 16040730801)) (lf 94560953106443))) (node (node (node (lf 1630343) (lf 126452897726554) (lf 1630343) (lf 1630343)) (node (lf 12953460911) (lf 8486529200181396406336) (lf 12953460911) (lf 12953460911)) (node (lf 135804653084887) (lf 81372987424776) (lf 135804653084887) (lf 135804653084887)) (node (lf 17248821441) (lf 114362497499206) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 125359358771296) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 7674728314962298044424) (lf 6376087631) (lf 6376087631)) (node (lf 3326257) (lf 1071957877793341482) (lf 3326257) (lf 3326257))) (node (node (lf 120956816408716) (lf 123152416636968) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 1130525561656688652) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911015) (lf 8191327223218675843084) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 8191327257303536304202) (lf 3482023) (lf 3482023))) (node (node (lf 1333091880732491784) (lf 7527172402059630149686) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724033677) (lf 138001058709546) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 909828289865531414) (lf 679987) (lf 679987)) (lf 94567328858156)))) (node (node (node (node (lf 1106053) (lf 1035933476472012864) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1130525564072607792) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 6272631660065350516762) (lf 974951) (lf 974951))) (node (node (lf 1663115) (lf 7379472334386467536924) (lf 1663115) (lf 1663115)) (node (lf 11946721428) (lf 1008916274136957000) (lf 11946721428) (lf 11946721428)) (node (lf 6510288983) (lf 12349145096) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 7305703376888051138596) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 94564040146984) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272048) (lf 1035953265466703962) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 7674521151578461880332) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 7969930285327948841008) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013063) (lf 1130500273828397082) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355938164705535475754) (lf 122055723565076) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3383707))) (node (node (node (lf 872488965) (lf 1008918476045942860) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 8412616123096857378880) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 1130512371275055172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130745) (lf 93469494558756) (lf 16712130745) (lf 16712130745))) (node (node (lf 7527046286980976582794) (lf 8412535038512355262492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570696) (lf 828753600028393480) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 963870386419851398) (lf 105560230330408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14161600707) (lf 1130485978969063432) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7674584201973245181964) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 972888582535184458) (lf 3490139) (lf 3490139))) (node (node (lf 11611185315) (lf 8486421102795223040044) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 16846028880) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999)) (lf 10470121500))) (node (node (node (lf 11074183301) (lf 1138794) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 12885770304) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130534363252768862) (lf 14430134467) (lf 14430134467)) (node (lf 140754267504860) (lf 13557497930) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1433735) (lf 8486403079600620503068) (lf 1433735) (lf 1433735)) (node (lf 4228210715) (lf 9150621000632472748108) (lf 4228210715) (lf 4228210715)) (node (lf 6510321741) (lf 855785093397463048) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 7969930279830390702118) (lf 3457321) (lf 3457321))) (node (node (lf 86871821664394) (lf 737320) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026932878649892996) (lf 1130534357481406472) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 855785093665898508) (lf 15369543845) (lf 15369543845)) (node (lf 3424615) (lf 7969885260326791331908) (lf 3424615) (lf 3424615))) (node (node (lf 127005875364007) (lf 8486529189186280128556) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 1130496976098770982) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105553) (lf 111060741341206) (lf 2105553) (lf 2105553)) (lf 327691))) (node (node (node (lf 4899086345) (lf 123154631311456) (lf 4899086345) (lf 4899086345)) (node (lf 12953460881) (lf 8412634141893413404744) (lf 12953460881) (lf 12953460881)) (node (lf 135804250415255) (lf 7305577260705321746440) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 114362765934666) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 1026906483659063324) (lf 11879456905) (lf 11879456905)) (node (lf 4362592311) (lf 126459138850916) (lf 4362592311) (lf 4362592311)) (node (lf 123710025162911) (lf 7969885227341442498568) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522871) (lf 7969876238833885413418) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 126450951569448) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 16845553686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 7231799298206673846292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 8781650096957661364312) (lf 3375481) (lf 3375481))) (node (node (lf 90068884478223274941366282) (lf 8265042165009354391606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1130514568553513002) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 7305793441184017317910) (lf 2023635) (lf 2023635)) (lf 12214919222)))) (node (node (node (node (lf 1597573) (lf 13422362635) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 100062672404534) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 138002266783818) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 828755800259641370) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 774704903854850076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 8412724213885960978504) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 111059801817096) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 936849888569327652) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 1116987273641295912) (lf 10537312389) (lf 10537312389)) (node (lf 140750441873584) (lf 8486529217773582450784) (lf 140750441873584) (lf 140750441873584)) (node (lf 141302345441489) (lf 828747003226963980) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457353) (lf 972881985465417790) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 109962706092076) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1130514567479771162) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 7305658332095684329492) (lf 7315742821) (lf 7315742821)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 1117004867103031372) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 112163071557696) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 1130517868967493702) (lf 15101206735) (lf 15101206735)) (node (lf 16711884985) (lf 118758262374436) (lf 16711884985) (lf 16711884985))) (node (node (lf 647199) (lf 7527136358968959959068) (lf 647199) (lf 647199)) (node (lf 9076653869361651925142) (lf 136353133035596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 7453232278088559411208) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173))) (node (node (lf 5972877321) (lf 963880277192015912) (lf 5972877321) (lf 5972877321)) (node (lf 1613893) (lf 1130494775062216712) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 7674593209172499939340) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408225) (lf 1071975470918910040) (lf 3408225) (lf 3408225))) (node (node (lf 15369347237) (lf 123156845821996) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 16846274670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 7969885233938512265236) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026906486007955484))) (node (node (node (lf 1105927) (lf 117656804606038) (lf 1105927) (lf 1105927)) (node (lf 35737416572945) (lf 1026926274868363328) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 6272523563778688778248) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652382) (lf 114361960628286) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695919) (lf 8412634117704157593628) (lf 1695919) (lf 1695919)) (node (lf 1414164371881672730) (lf 125358687682646) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 15101304989) (lf 972878683709308936) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 7010555475006696325162) (lf 3326251) (lf 3326251))) (node (node (lf 10478164998020038606860) (lf 16643981352) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 56630687899719) (lf 1130494775330652172) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 972878683977744396) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 8191327254005001420868) (lf 3391851) (lf 3391851))) (node (node (lf 1035927981531652230) (lf 7379562420672666271798) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939107644646129676) (lf 1130511269750145062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153052362329948336) (lf 6272631657866327261206) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 9060565032))) (node (node (node (lf 900799099506311300) (lf 1117019160485757030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499315) (lf 117661166649416) (lf 1499315) (lf 1499315)) (node (lf 135804653068487) (lf 828744803935240200) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 122059750096976) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8412724189696705167388) (lf 1204243) (lf 1204243)) (node (lf 864796144030826654) (lf 136354877866086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 7969903241739952013320) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 855785096081817648) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 7527091331768779194412) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1130500273559961622) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 7231817312605183361044) (lf 2040039) (lf 2040039)) (lf 3473785)) (node (node (lf 95668988559498) (lf 9150485880549023481910) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854109071898132620) (lf 1130525563669954602) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 7674755344256643710998) (lf 2056371) (lf 2056371)) (lf 1026920777309929483)))) (node (node (node (node (lf 1597575) (lf 1008916276754251848) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 9150593966940080570422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 138003608961118) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 936849887898239002) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552868493) (lf 774704904928591900) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091751) (lf 8486529204579442917448) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 6272631650169745866760) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293463) (lf 7969876235535350530084) (lf 3293463) (lf 3293463))) (node (node (lf 3691241495) (lf 100061598367784) (lf 3691241495) (lf 3691241495)) (node (lf 5033746499) (lf 1117015860944126048) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564942032) (lf 12349177868) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293515) (lf 936856486981271620) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 8486403088396713525292) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 16845668388) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 7231916391796985692180) (lf 7315693613) (lf 7315693613)) (lf 774704906874748956))) (node (node (node (lf 4630683653) (lf 737291) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 8486421113790339317824) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 1130517869235929162) (lf 14027432081) (lf 14027432081)) (node (lf 761917) (lf 111061815083046) (lf 761917) (lf 761917))) (node (node (lf 1187975) (lf 8412580074508629049372) (lf 1187975) (lf 1187975)) (node (lf 12953526455) (lf 112157300310092) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 6494019600652427411464) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211559) (lf 972878685722574886) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 13690830888) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 1130507969201946632) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604253569890156580) (lf 7453250294686092181516) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375461) (lf 7969876249829001691198) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 1130500274499485732) (lf 113263389532298) (lf 113263389532298)) (node (lf 1958125) (lf 7010456384819777716246) (lf 1958125) (lf 1958125)) (lf 85771235967004))) (node (node (node (lf 581639) (lf 117657073172566) (lf 581639) (lf 581639)) (node (lf 11215908654132681310224) (lf 8412724209487914467392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610110882003) (lf 7305541231908302716936) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018081) (lf 114362363281476) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (node (lf 499757) (lf 15301640282) (lf 499757) (lf 499757)) (node (lf 53332690034775) (lf 7674701293364533772296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 909828291207708714) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230805) (lf 125351037190184) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848774) (lf 1130507969470382092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007367) (lf 7674701295563557027852) (lf 15504007367) (lf 15504007367)) (node (lf 3539307) (lf 8781587036667273412678) (lf 3539307) (lf 3539307))) (node (node (lf 26940786647049) (lf 8412580088802280210486) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 1130522264866586662) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947)) (lf 900814492802809900))) (node (node (node (lf 109960827576452) (lf 918820090991149084) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388627) (lf 126457259802696) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 7674521149379438624776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 1026906484061798428) (lf 10134659219) (lf 10134659219)) (node (lf 864796144030826654) (lf 1117010363385856086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051161) (lf 8191327221019652587528) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408193) (lf 1071957878195994672) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 819749697295401004) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1130514567211335702) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 96766955749396) (lf 1876169) (lf 1876169)) (lf 3219847)) (node (node (lf 24741897609229) (lf 8486421108292781178934) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 882802291840155696) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 93468823470106) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 100064887128118))))) (node (node (node (node (node (lf 548883) (lf 105559156588555) (lf 548883) (lf 548883)) (node (lf 90673421238059478307602444) (lf 125356540198966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 1130517867491098672) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 111061009776666) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155211) (lf 1116978477548240924) (lf 1155211) (lf 1155211)) (node (lf 12349489316) (lf 8486466154184659615816) (lf 12349489316) (lf 12349489316)) (node (lf 1777753) (lf 91268592222216) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 8781415881189735350308) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 918828887084204072) (lf 12013723795) (lf 12013723795)) (node (lf 175926223011888) (lf 1035951066443415642) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401323098192) (lf 6493929530858903093260) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178821) (lf 7674737344151785357360) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 7896071249239915102252) (lf 1335331) (lf 1335331)) (node (lf 12101460469257547055112) (lf 1130494776270176282) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076801099) (lf 111060607123476) (lf 61030076801099) (lf 61030076801099)) (lf 3473789))) (node (node (node (lf 1597587) (lf 13691314252) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 7896107289032050409536) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1130522266477199422) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 8191327230915257237530) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6346382602072256233604) (lf 100066027552796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669463) (lf 1117002666804592712) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 7674584199774221926408) (lf 123159866687688) (lf 123159866687688)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 12885426216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 138001460928574) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 114358605185036) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 972886383511928902) (lf 3359067) (lf 3359067))) (node (node (lf 10773096719422698307588) (lf 918828888023990316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 16845881406) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 7969849205141493235732) (lf 15906676941) (lf 15906676941)) (lf 900805696441352220))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 1130534362313244752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 12752191550) (lf 2105581) (lf 2105581))) (node (node (lf 1433739) (lf 7896107269240841109532) (lf 1433739) (lf 1433739)) (node (lf 4228358171) (lf 9150593979034708475980) (lf 4228358171) (lf 4228358171)) (node (lf 6510321755) (lf 7305703361494888349704) (lf 6510321755) (lf 6510321755)) (node (lf 3375401) (lf 7674737338654227218470) (lf 3375401) (lf 3375401))) (node (node (lf 711654513434574986) (lf 112157300195368) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412634141899923931268) (lf 1130517864806744072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789605) (lf 7305703363693911605260) (lf 15369789605) (lf 15369789605)) (node (lf 3539301) (lf 7969930293024530235454) (lf 3539301) (lf 3539301))) (node (node (lf 88859811120685952419553286) (lf 1116987273641672748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140427) (lf 1130517866685792292) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941713) (lf 104463671476246) (lf 1941713) (lf 1941713)) (lf 109960223064104))) (node (node (node (lf 1122313) (lf 9329000538) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 1026926275271098432) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881943) (lf 828743704423596040) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 118760544075846) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 10469851164) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 7969876220142187741192) (lf 6376087583) (lf 6376087583)) (node (lf 3359031) (lf 7453340383171314171946) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 1117015860944044072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 1130534357749841932) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 82473304375316) (lf 16577781959) (lf 16577781959)) (node (lf 3359091) (lf 8781623067663315697738) (lf 3359091) (lf 3359091))) (node (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1130507971483648042) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 936849887629803542) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1035922481355735084)))) (node (node (node (node (lf 1138821) (lf 105560230330379) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 1008906378532306998) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1130534360165761072) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 6493992588950267789338) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1155085) (lf 1155085)) (node (lf 12349374612) (lf 1026930672914874440) (lf 12349374612) (lf 12349374612)) (node (lf 66526426882121) (lf 104462731952136) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 1026915279751708712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231119024) (lf 125351439925338) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490649) (lf 6051225687487578062860) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 864785693569187884) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 138001058578458) (lf 14027399367) (lf 14027399367)) (node (lf 13355929156955920744490) (lf 130851816718356) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 1026932871938015243) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 8486403099391829803072) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 1130517868833275972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018073) (lf 96768029491236) (lf 17249018073) (lf 17249018073))) (node (node (lf 7527046286980775231620) (lf 8486322014807327686684) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322647) (lf 125358016593996) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007624) (lf 7010510420318724866056) (lf 136354476007624) (lf 136354476007624)) (node (lf 3440925) (lf 7969759143044550311974) (lf 3440925) (lf 3440925))) (node (node (lf 7896026205551422750854) (lf 1116998268757737512) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 1130488177992351752) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7969732107153134878732) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 999910180299456586) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 918828889097732140) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 16846094424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960551) (lf 7969876226739257507860) (lf 7449960551) (lf 7449960551)) (lf 85767946993675))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 136352327729216) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 5682227753418909384712) (lf 14430134419) (lf 14430134419)) (node (lf 7986864223) (lf 14497022040) (lf 7986864223) (lf 7986864223))) (node (node (lf 1695879) (lf 900805694495195164) (lf 1695879) (lf 1695879)) (node (lf 3422904347) (lf 1117004865827848268) (lf 3422904347) (lf 3422904347)) (node (lf 6510321693) (lf 882806691161735176) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 8191327237512327004198) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 15033172008) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 882806691430170636) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457383) (lf 8191246189211708604484) (lf 3457383) (lf 3457383))) (node (node (lf 819750800901554310) (lf 1026915280154820652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 1130500274633703462) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105521) (lf 114359276273686) (lf 2105521) (lf 2105521)) (lf 117656804573224))) (node (node (node (lf 4899282953) (lf 125353654567012) (lf 4899282953) (lf 4899282953)) (node (lf 864788446912544912) (lf 8486421118188385828936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631495) (lf 7674512142180183867400) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 118760812511306) (lf 3252619) (lf 3252619))) (node (node (lf 14026940553) (lf 1035913683048022044) (lf 14026940553) (lf 14026940553)) (node (lf 516151) (lf 15301689444) (lf 516151) (lf 516151)) (node (lf 123160269340878) (lf 8191246156226359771144) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359035) (lf 7969903260431649685546) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 136347495776296) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489772093574) (lf 1130493676490096662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 7674521155976508391444) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 783720904639398026) (lf 8412616117599299239990) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132676) (lf 1130517867088445482) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 7453367393773962166294) (lf 2023603) (lf 2023603)) (lf 12214951990)))) (node (node (node (node (lf 1138823) (lf 13422911560) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 1116992771199811638) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 114361558278224) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 828759098794573850) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017446539126980612) (lf 8264916049926136627228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 8486511190180933402696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 114358336749576) (lf 6510288969) (lf 6510288969)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 864791188308672552) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 1026943867457142880) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 90169349013516) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195211) (lf 999903583229689918) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 7896107278036934131756) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1130517866014703642) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 7674593213570546450452) (lf 7315742797) (lf 7315742797)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 14362402902) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 918839883140268096) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 1130522267014070342) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315055288) (lf 93469628776486) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (node (lf 9076626847213796245654) (lf 9150548943038434689100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 7674593206973476683784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227941) (lf 7969786164642314584102) (lf 3227941) (lf 3227941))) (node (node (lf 5972860937) (lf 1026930672914726952) (lf 5972860937) (lf 5972860937)) (node (lf 55530505183301) (lf 1130496974085505032) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7969741114352389636108) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 1071978769453793374) (lf 3440993) (lf 3440993))) (node (node (lf 125905692565637) (lf 125355869110316) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 1130494776941264932) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911055) (lf 7674755343157132083220) (lf 16040911055) (lf 16040911055)) (lf 1026906486276390940))) (node (node (node (lf 73735) (lf 1008923973335646294) (lf 73735) (lf 73735)) (node (lf 91880723694654925561987088) (lf 1035933474257322048) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 6493884492663606050824) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652350) (lf 118760007204926) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7600842271574581133446) (lf 8486421093999130017820) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1414163271698956314) (lf 14362165334) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 14832738461) (lf 1071957875511640072) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 7969786166841337839658) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 1026938369496236072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 1130496974353940492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 999900281742016524) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 8781623064364780814404) (lf 3441003) (lf 3441003))) (node (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 1130512369261789222) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 6493992586751244533782) (lf 958563) (lf 958563)) (lf 9329000488))) (node (node (node (lf 900799099506311300) (lf 774704900767809564) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466531) (lf 13422510152) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 7010438362724686807048) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 122060286967896) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 8486511165991677591580) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550638) (lf 16643981418) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926440472734) (lf 7969930263337716285448) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522875) (lf 882806693846089776) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 138001058545686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892553) (lf 90169885884436) (lf 1892553) (lf 1892553)) (lf 3506553)) (node (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1130534359763107882) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 7969930271034297679894) (lf 1859795) (lf 1859795)) (lf 1026920779927552054)))) (node (node (node (node (lf 1204363) (lf 1026930675263766600) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1026920777712959542) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1130511271360757822) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 972878684917268506) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 1026930673317609544) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 6493992579054663139336) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326231) (lf 7674737337554715590692) (lf 3326231) (lf 3326231))) (node (node (lf 5838921751) (lf 1026920777309929512) (lf 5838921751) (lf 5838921751)) (node (lf 5570650179) (lf 1117019159479009382) (lf 5570650179) (lf 5570650179)) (node (lf 1153045214564909264) (lf 104463000387596) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490125) (lf 972885284000301124) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 900814490588217388) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 16845684774) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 7305703368091958116372) (lf 7315497005) (lf 7315497005)) (lf 774704907143184412))) (node (node (node (lf 9463472261) (lf 1138778) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 918839884214009920) (lf 11745452199) (lf 11745452199)) (node (lf 15101206729) (lf 1130522267282505802) (lf 15101206729) (lf 15101206729)) (node (lf 1711431637323710524) (lf 118758396592166) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1302673) (lf 864776897476165660) (lf 1302673) (lf 1302673)) (node (lf 16711622839) (lf 1117004865827717196) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 7969759126551875895304) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227943) (lf 7969849215037097885734) (lf 3227943) (lf 3227943))) (node (node (lf 50029725442067) (lf 112156226453544) (lf 50029725442067) (lf 50029725442067)) (node (lf 112713432342661) (lf 1130511267736879112) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076771388835266596) (lf 7674611223571009454092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391845) (lf 8781532989073698357310) (lf 3391845) (lf 3391845))) (node (node (lf 56628540153895) (lf 1008900880974168108) (lf 56628540153895) (lf 56628540153895)) (node (lf 112163810721930) (lf 138001058660388) (lf 112163810721930) (lf 112163810721930)) (node (lf 2105583) (lf 8191048005539336503318) (lf 2105583) (lf 2105583)) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 1117010364392734806) (lf 1122439) (lf 1122439)) (node (lf 11215908654132547092496) (lf 8486511185782886891584) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311441748167) (lf 7453115184498247565320) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018049) (lf 118760409858116) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957261) (lf 10469720092) (lf 5435957261) (lf 5435957261)) (node (lf 499741) (lf 15435874394) (lf 499741) (lf 499741)) (node (lf 6510338139) (lf 7969849198544423469064) (lf 6510338139) (lf 6510338139)) (node (lf 3211569) (lf 936849888971980842) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 126450683035688) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 1130512367516958732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 7969849200743446724620) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 8191327255104513048646) (lf 3285391) (lf 3285391))) (node (node (lf 1333091880732508196) (lf 8486367065097252634678) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112713566560397) (lf 1130525563401519142) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899)) (lf 918828891043889196))) (node (node (node (lf 106507) (lf 10469310492) (lf 106507) (lf 106507)) (node (lf 12416606373) (lf 13422641224) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061571222) (lf 7969669054559328321544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 9150620974244193681436) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 8412724221582542372950) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018385) (lf 8781623031379431981064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 7969849220534656024624) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 9150404810258172526636) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 1130517865746268182) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711983305) (lf 12349243412) (lf 16711983305) (lf 16711983305)) (lf 3375485)) (node (node (lf 26941055082509) (lf 918834386655871030) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1130511270421233712) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 12349292570) (lf 991349) (lf 991349)) (lf 900825487650652224))))))
set_option maxRecDepth 524288 in
private def p30783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec2f390270e790e4602480a680eb021403a805b02fe420c5fa8171072202e48078691060219bc17b86bf0522071a03ac06101b2039407080dd17de2cdc03a8b56872305fc8418bf5097205c4042805b202207dc33580b901b2039407080dd17de2cdc5ab907d0722413a335c1f7010a016c34786910cd619bc35287170d7e071c0e28291000a002480282ff028a0ebc063814f078602440568b56a10b1af43be86ce80eb00fc1c880748dc71b8c35f5083883e4192840cbd9168a41bc0708fc0a0ff1a343bd8684a0fb021c01f80a6a09f018403a8645007e01040b350258822409235dc409081a30ca33ac713017219d434b46738d761b0c33386730d021c44827507b8cde41e634880b8a0ef02e434686910cce19bc340870d209f413c03850758ed61c32839c05b00ba2f5a838c18703e941be0c681c4a0db154c18e835ea04b021c812506b8c8217d42f482b7062a0bda834c31d08b20d7a833c05b0386404c0c38be3048207d2832c47709f1418e204840d20c330147e28c00a0bf3f1461c46a781ea03ec8168b8a8cef2ed433b86a7174941760218f9ea0b70394201825aa0b30fec12d50578d0e41563be86dea09b010403946a7a07a40541228063053a0bfc0e780c501a6060c0bd8029031e0f045d18ba1175641340fc81fb16a519de12280630cee063c3538ba4a0a71a64371c76b0d21096e05c869504b619cc3714b6ba0a22e640ba8b6aa0a305b40b88b80a09f000c1ac504b8102020c5c55049971605b45b946778cee091403185f52092073a823c45902411a9e14e81ce8cef190c1228087208a08645da8013005219dc82380bf01a605ac0c180ab014e0f041e1814f1742009481680130c860914822821900c6020c8258b9d209e2e346068c0501f6103c25c858907661a9c0a2504f83ba07e48268073168941362c489c5170a12e45d85047848a018c17f829d208e01cc5df8bf903ba2cea825c643048a411410c904b05fe0a741568b76a0970094816802901a6060c0bf83c116ea2dbc5b58b7d170207e42c484b9138919de5da85f50cee412614e8286a08f190405f8ff89223244c2d789108cef00a41228087208a06f417382ff01a6060c1e0864304322e845d5858912421624489896105ba09cc30882970dd219dc37882d309722f240fc8c0ca08b065c0fa504386120a7417b5041844a016c05c900f0d220c0433782f70d7e0a440e1503f84ae3efc0e1503d8c86086c10f808b048240e281dc21f207306440fa448387863f141ef83db187630c4623805d07fe0c641b984dd189a106c27a84f909f6114c24150378ef61c2226ec3ff00ba05c405c868d0d22199c33787210e1a10ac26e83568e371df434746a78d4e1d7c38d5023a0461a527fdc6411ff540d60448148a067190417b82ff04760c52818c5f50bd2018403182b7200d40be05f826ea05b05ec7fa502b81fa049a814c75f0d81409e3c68766a02b022c80a502587b60ef27d8c08d1f61408e0e190218ce61b0a80fc03f00e540763c7901b8f061d5280cc29f024d405e36180b90ce61a5280ac24103e140460449010a02706340e15011820a0532807c257201b02e436e877b0d19402e2058407201330ec7e28c42a00f032c06682fea00b02fc06082fea007018c1229001831e073a7ffc05f00f13ff60318245031e07427fdc0c101da3fe618a82fa9fef181432b8f750c490e5e02283969feb02240a64f778c0a3dda17cc5f30bd20dac1b6841f08fd0bde17c80d105ed3fce12485bb0ddb034c17d467d8cfa1bb20ccc199033617f27e9c4d71fa53fc626785029fdf1bec18241538282054a33fc76d0cfe1e2c7f6c6050cb119e63b886790dfe0c0a7f5c27505113fa630c82bf0c6d1c0638083049fcf064c0154fe58df619fc3c58fe38c2219627f0c6fb0dcf1e343734fdf89120d547b04fdd823e0a62393c5a30c991a8e393878d0d5519ee33d86a29fb71e343934fd98cf21bac14c47258f1a1c927ebc26d04ca035a7eac5bd0c993f4e04d816488b7047c22d4fd1847e07ba7e7c6250a021cde3b887730e6d3f3630882ed052d3f2e008802706893f2612081ee9f8f017c07680728747017c1d1807887730cac1dc4fc5811a106419583c09f8715742fe4fc184b23efe35d877b0db91c3e387875f0d353ef61b58fbb8aba159c2fe4fb98192033c0154fb78c7e1d043b987848327064c0ca85fc9f6b019420c83689f6702345a58fb188360f027d7c635095d3eb621180d69f57040c2284fa989a60fd27d3c5eb0bee11fa7d2c05f00e53e8e07e81169f43134c1fc4f9f80be0e8403b4f9d8b5619327cdc05f01da01da7ccc05f073601da241c35708561c243bd87208773023420c83b888fb120c2f6847c9f2f190432285208a231444285864c89e72d1425c8b4a8713104c032838906460daa277c4f301a613ba7cac05f08260e441b5439780be03bc1cb80749f27113422785fb1f1e0a1a7c8c63f06061e043c186fc9f1f06e40d8802a8c53182c24c86289f1b17cc7c5c4d70c993e263c6877e9f0f17fc313853b1f0b1dbc39fc7830e7d3e0e10086d98c7e1b643b287869f0316ac7bfc4d30c993df62fd811505113dee26384be821b040c08681629ef317fc30285710b5a3dde31386571eeb1db47b9c78d0f153dc62ff860b0c513dbe13982e905b60b42312c5ff0c49) (ReplayFast.packedGroup 6 0x532279cb8512161f4c2fa85e91ff20ad20a6c4f316d905265c2890b0fa617d42f48149056a0adc0bd824505f505265c287d30292242c85a890b011217d42f4864317462db40988b691f821f1407f82bb029a08e405f904504de0a1410e50b583ba2db45ce8131050a2da2857c0e9042209ba1c8c08701d208441c850a78ee21bfa852c197047e07d284cc239039d425631387fb8c7e1dbc3c187808d9b1d9436647d38ff60bbc3e94a1b80860a323fdc7fd14361f4c3fd901905ce19143208313170a2da44858b6d02622cc4076807320d7004401f81690295286e3e9901905ce2e1407f8ff502fa2ec41778a150ca6137c5da906b1435424e5b6813516611fee17787faa10302fc065904ca0d7191432083130b8a147282cc5630909411e1b08484a00308e4800500786120bda3e9c7d30ff62e9c8028b8512163f04816801100e62db42798b309fdf17d41464b8f8c0a189a3e9cfef171e2e9c8238285200e1f4c5c250478bea411c14647298f061ca23e9c90b061205ec816900505fe0044124807316da047427987d31671411e5c28fc1174d2e3e2fa8b8f18213fbe17b8ba68ddf1f0c377878d1fdd1dc63b987708fab1a5405c41498c82052417382eb05de24b449082bd062105263eb8645174e2e144858fc102f640b40a48b6d16d200440b487d5213604c45984b8f85123f045c7501985de0bac4f050118c82190c7fdc43b0ba92efe30784e10cb1244e61184091855244604481f303e200940688ff4921705e480847c5811203fc0ad814a8f8709cc17782d289e704c45b4424f804a00440dd828c807b405412685f50be217a43208643007a093c5da8677045213cc48689130f8a1f0c48885b10ae23f142ea890b177e2ddc7fccfc105112efe0a1908b1f112dde5c585891729242e2fa86a720ba0a1a279c24d049e19dc01e8bd103ae076c5df8b3b09e61a9e05f8ffa89e70934320864320ba175212ac4f3165d093e1278249007a19041268ff8849f092401e9015049a17a432085f301a605ac0bd817f030616ec825831520d615b417b848505221a9c6098c1d049e2434271890a849f102c127825516ee2e3c22c898781f6414a353c989130e138c60e425b844608945e6407980b22fd45f586a702ea411a01ec24d007a427412489092032416412d829d00f22cd40ee8285176d01e6020807884b700f4126909d203209248209089202a412c17b82ff0602034c0c185bb0aca2dc45e6909317be0164111825b0816101c84a50598492410432285e90be6058c5cf8063053a401417f81d5039e03140c1856d0026121405380b1112a2224449811f09c62e02820c17f053e0bfa80cc24d213a09240bd90989f8303fc81640b196d22e140a88b50807b02c401e8249049a429403cc05f00e601e406185770b7503d6030817f203102c680a80f5205a412c01e908b01622e8427381db166119b682c85ba89cf0924112805b031a41041fd85bb0aa23f0483740f5807a092484580b1044a06f402d90150bea17cc00f802701ea034c0bf85bb078215440bd904b021e0a148538ba1121a244c7c483ad210103d601e8249213102c601e824902d6426201ed087007a02c40b58ff501fe0044044814900be191484d81688163017c0b580b10022406484440b180be422414f900500e500f684380b102d6089402d9015215e271448981db214e050c2738b37165e06347fa81ed004a004401380f501fe1b440dd8fb316561dac2a68b450cda2cfc18d803d001542be843816b176a40545d090b52112022485780d52133426417f5089a1122db285acbb5202a421c5d0858902d606f42f885e9053e404417f80d5216e05c45d88b3109f211dc0ed90b4a16f06f42f885e9165e2e540ed8fc5216b15c448850af844a06f402d85f10bd2162485781db12221544859c5711f8a4202857c16b165a2d140b683c1165e009c7fa5087849a1f4a5dccbb9210e2d5a84cc2bd05f5416e3218641084e17521d1c043074525b602f80ef074201ea337cbed1f8a2faa333c05b045202e4348866f0d7e1a3433386dd21311f4e84e805b176a08a433b85f10bd2416c8458b3103b642bc5d58fc50ae22ea420685530fa625b48588ba103d23e22857c05b0452021420480b90d1a1a44333866f0dba1afc8578ba12163022c12081f103ea07dc0c39040a15f016c1149099a132404a856c3bd211a0f0c0168094a15706342a981c88dc71b8c80950a98ed61afa853c1d703b62cca5dcc1ff03f62ee282dc05f00b608a48528073017e030407380ef05f640f45a88bad0602405403f905b03f62e82852c645002200fc0218041205a40f45a88165173a2da45c2815103fe075c43b50a182fe0a7c80282ff018e035412090a11741428e3b58682a14340445c2901100c219140938011004e03f403983c102c62cc45d581db0b1225840a08884a13f2d147e28b40a12703640708b3500be424a84ec677173d426e0738072a1330a4417b830104b9425e204840d212b2f647e28bd6a0a7016405c90530241424e07080dd166a407c5aa50918f1a1bba847c0d305fd42360468fc5077a2d7c1ed8c34a1170384598508982da2e1282ac6cf20aa0962843c1f916a5415e5ec85531865403682b80969f13403412c47678bce18fc7c487668f17196431f8f890f1541f67b9873ca09f30d48418c44a04f)) (q (ReplayFast.packedGroup 6 0x5222f3d0fd2226179a34ad04317c9179e2f3806921b6430c8258695220f441c5f346978d2e02e288cc6531881445e61d8653187144565c1840916f930ae88a822d045e30842b68c2aa22b430c5f38beb0ada43ca889c1830d2944465f582cd1841443e8458bb4a21b19bc2048bf6a1df43cc877510b984230a47e284b9184543fe33784b917e943be5f3822f185543861e090e1064a307a5c8cb9121b601a4825d04317492e465d390ef0bce13cc03490c3209605ac02b90f3017243fc5c85109a1a2437e16690dea20f437c5fb4b91a1de179c03484f301a6034406580c502920f0487083251721441628e84aea2070f0c1de5101a1861b0a87fc2cd21fb01a487cd0c317412dde22c8b7c829301a486184f302922ddc5cd50f58b120ed2879c22d21e54386348876b0e1a0c5c014805706ee43841ac50ef8bce10345da50ed87822fb2875d0431839439e3298c0ca1b701a486d90e6a0ef015c83b50e789e601a433b90c321c72e9c3618b84a1bf194c5fa50cf9f8a31027dfc45920a51aee35d8c3b080a310a354d0251845179e86d8068830b43ec1138be680d32e7c0c28bb109e62e147df806901a603442f385bb0aa205ac02b80810d52433c1d684070816439a867c0e101c62e8c2e28bac8d5303440628187031a1aa285ec56318013efe2f385ad03b6437c5d140698bce01a40bf8fbf046208942e18bfa9f7f179c034817f17a6089c86745e780d205fc2f38b99973208cc11a8bd297332f841188c2a8bcf179c5da46718062069a2f3c67100d205fc0c284f31f7e2f7c6148b990bce1b0282fd05f1881179e2798b99010205ac06980d10196031402b81f50052061c0c883c1179231040ec803108120eb405c85510aa61a3461c877b0bcd405e0fb82588bcf1a042f34fbf80d205fc3298ba68ed3154c8774695859a2e9a338c06902fe13cc06880e101b62e145d3876917450eb680b81c480d301a45b6418580d206045b6406981a217d42f48119173e19c403482e705763efc34a80db030a0eb43b4cb5121921b0e1668ba0830b0b9c08c84f303091a56173811909e606140b5829504621da47df808100ae0eb487686c30e661a5405c90df2117102420690e6875b0a547df82e70c820c4c4ed83ad13c140a60a681c69f7f13cc5c2476989e62e140ec81db17461a7616690e280d301a45d3469b8b122f9a0a6cfbf04b901a634d8bb10ce22e7c2798b85029a01a434e822504562e8c5d0826920291a762798b85010205ac06980d1018a015c5d283091746038434e8bb50b76154412e86e10ed61afc0e2906f21d51aa60fa8ba08d3b2e8c20790b10cce2e82338c4f305d61a6c3388b848d37060c5d3467185d62e7c338814d83b607645d2814d174519c61758bb1060201a45d345e786d60dc4038438d8f061da42f3406981f62e7c06880570c8a190c17b82910d362eac25c8069044a08ac1198ba317422ed48648b510b8a2eb41fa83cb127d01a602b80fb0d362eac25c8407010204640b580d30196019c87686c30e661a54338869d0d5202e409081452116038c0348baf08a611640a78bad175242f41c6818906d20c5c005469b82d6034c06880c51f8a0f045d4802908b207d40908ba10d3608ac81490128d830b345fa43ad852a08c408c8067175e03ec040816b00ae0eb45d490f5175a1434277845302421a6c3af86c121da076c2e88ba2a1eb05ac02b80e306f60ffc05c90530d1a114c3bd84ef0e4243c627d842e875b02040b580571f8a118c5d584ef075a0eac27d850d175a038c05c868d0d221dec3b587210d7e10ac03790ec93b70bbc4ed509381a603442ba85baa017114c27d84ee973b15442dd490b97ee42fc5e544f389e62e7c86190f516d2402c4854b6981062e82485d0c3174205ec485816b018a015c8789093174a2e9c87c8b69045a00b407f80b902961a340a7877b0d0a024c0fe8285173943c6033908b01b643c45d150fb845a088c5fd50f996a21f145b450f1827a05240718bad16a240948788baaa1ef0a1418850f582fa2ec22b6c56d0b75402e20790db201543ce11a8bf6a1e316242e28bb4a1df0ddc1ac50e18aa2074286dc0d301a243662b285ba89e7019c87084f321162e8a279d0e109e6076c5d144f3a1b605f4485816b01a6031402b90d90462424c5b48bb10f8a03fc5a8814b00fe053c87686c30e6613ca876c0d1018a404c0e190eba0e22e82874c40f2015439e5d58fc51751438687090d8a1cb194c5fb50e3974242fc5ce50e182fa2ec432990df8b862ed286dd0db12162db286ec0b90d1a1dec36e825ca1b705ec14a8ba6a1b305ec5d3471b801602e438d8668a07303f414446d38e661b4a5decbbd17c6022c81c414d829a2e7286bc29f200d05365d3823b20820a140a650d1a1a22e6a85fc191217d43563bd8721085d434e030818108ce04a2868c2cd17ed433e2e18bcea19b03f407a50cb8df21c4a864c087041607c283fd07f0171431e5f190c5859a2fea861c08b214943068538306a17f022c10481f2a12704c45b64bafa1262eba85ec0db17462e741c88b50a177428c344500180c6400285cc23b05f542de5c781df0d9a1dd25c7c5ff171d42d61708251060d42b616d82eb0605411611b81f489e71a5434580b90802101c20590ad175505263e98149057a13ca378c7830de13fe67fa80ff1216) (ReplayFast.packedGroup 6 0x5bc040908317722f3426e8b729773090c2b185ba96cf015c5eb8beb1802022c12181f503b6061c0e2476980d2108c27c845309ea015c5d5831d06be0d5c2a8837d06f616ec121870797de14345f944dd81f60a5482943a9989a1374117840d0102015c0c683a90aa61c1c1d6442d878610b2383c1db18191aa611b90c889bb2f7c8758676845b08b45d843a980d208ec5e482fa86732f2c04983a9027f04fc005422d89ba01a487683390ed208b438380db01c61aa41228b670ced1c1e19c84dd21da1da41168bb5045e023487481710102015c05c868d0d221dec3b586850e421c345dc867717f6442c3838c2517fe1aa25c8c1fb17212ee626e90e9010205c419c90ed0ed208b45da822f00ae02e4348876b0e1a1a343bd872100d208e42f3907b16b730948218c18845b05c4040822d047244dc116823921c908b65dc822d16b6439632990e9045a015c05c86910ed61c34346877b0e421a147e28c3b181e1c1c04690db188e2ffe0fd84111723440c5e54b5b8ca601a42f390e900ae02e4348876b0e1a1a343bd87211f8a30ec3838c46969f00c40384769a1da13745a78b910ed2038406d80e30d5208ec5ad476989ba43b419c8b4f17222ed404680d507820c9418b82211f8a43a40b8808100ae02e4348876b0e1a1da411d90e517fe154c84e476989ba2ed402b910b17a61da460f4b91811a03541e08325062e08847e290e902e2020402b8b9101722ee606d80e30ca6436a5c8c6530d221dac38690e900ae30ec618837709c60d5a5a7d0ed00d22d3c07080e316b62d9e2f38bac969f0ce426e8b67176a08bc8768fc521d205c4040805701721a34348877b0ed61c845dc90e50d7e1c340348707169e2e42872cbb518422f5c8968c0097731374874808102e20ce45b38bb5045e015c05c86910ed61afc386868d0ef61c848768fc500d2179c5dc907b9f8a01a43838bd198420bec1848c1297732e4461a45e7811a179a5c8c22f00d2015c5ed8c25031a154c17f829103912d9e1668338969f104481145e7882203c42f383c08e0f015c1bd808d09c6137c1ab842b062e0f0c1df4339a1f2137419c8bb521da0234874817101021c1c5a780d50442090411b83c122162f4c5fd83250aa603840ed911d183d2d3e38384dd176a43b40349131169e2e64114823305f62f3c1848bd0969f02340fa8029077e0f0c1e08411032207c40fb8fc521d205c404080570c82190c05c868d0ef61a145e58b6721921752383c33921da3f1426e90e902e2020402b8bf7179a2f9c1198707226241ec241470789ba2fdc5e6823306722f9c87f90ed011a035411d83bd07820f0c18b8325169e4482241c69900d20bfc148807916e641045f24339a1da023426e90e902e2020402b86430906035411083bd07820f0c0148015062e0c9487290c3047243fc5f48be3169e00cc1bb80e1172202e4047868d04361dec3428707012e0ce45dc853703754396876848301aa08848728237226a44de07080e316b72d6c8128c06a26b13748768fc5011a0f0419290e902e2020402b80b90d1a1dec34086532267015c5f08c3b181e30c40ed803306ee01c2872c4dd21c9120e87684dd2262120c86190e4a263023403480d901c2036c0718b9103ea006c06b8411180e43245b1448389ba0b9c5cc90ed21d205c4040805701721a343bd86850ca6120a5e5c02d012d2d9e5b18b5516be2d4c1bd855303b241da241c08d010201a45fb81f103ea07dc0148191077e2f2c1e184830062025c5b3512f88a604b2896c1db0ccd44ae02b901303b630541848c04887b023420e843ca253076c891512587fa015c18e9124a24f015c892c37b06b1448e0a6901297930c2460e44f380ae42940fa8bdf032208c42798bc897ff015c205907b17fd2d6e07080db16b52ffe02b870d0d7e0d641bb8bd517fe06340ed81c4a24312e40b8808100ae2e445f1866f179a2fa406d802d0816076c1bb8149829202e288fc77b0e4210b288ec37720ed428e0ed83aca047023421ec3c1003a10f25e3c08b03ea006c5e3443d811a10f41de4bc78c86022c0f881f501ae064485144dd89ba2ec22f3c01d01ad13762e085e70102191432190ed011a10741de83c107860c5c19283f9011e2f1c11082490d5213748854bc78c8643b4046841d077a19141e0832507f20c5c00a801d00520f0c5cb8fc50bce01a42dd80d7013a03a404d85730aee06ec5d0911d20462f1c612911b180d44768858bc31802446e0fc803ca1db12e45d545e789720b342f3801b002e007406680cf03ea43b2811c14106f62d3c0f588ce971b408c05c443d887a035a2f3c4b9028602040348643059a179c87f808b214a090c0f881f5030e06445cb8c33171a104c06b85c5214703ac10f4b978116090c0fa8029083a0f025c6c057186630f45ec8bc50842038c200823103b216ec2a883ac8bcf0b342e084b900d219143218bab011a10741de83c1078600a418b832507f2023c2f38b4f1722090c0fa4b4f81021376071837b09b9179e110822701ae07d40748be289e702e40ec803102931a44851807080d313cc03480e101b6038c2f38b8d169e2e5c81285c50291444e2b68c010b8a30d287ecc4d08b22e0a86dcb67204a311a354cc29184a2d7425c86a897232fd45ab8bef097240945f6406980d213cc06980d11722179c5c98fc50ada))) (q (q (ReplayFast.packedGroup 6 0xc5c001831d209e01c460281db17b12d6e1248ba68d2b0be41168069012a13d427d84f908a6071c82d868786f60ffc02b8687049208a41ab8317063a413c61142f9869e08b4034809509ea13e40e3808100ae17a42f98695186208e417c8b5b176a1aec85d822f211202e48058c23202e30f2805c5892015422609e9089174e435615682fea0170c7411c806308a601a402b868f0d221df43b587170e1a0ec41ab835f07860dc41bb855103a2004c0108029201603c41a28c2ea177430c27a84f90bd217cc5f78be7202f143417f82ad09012d6e2e28b5a85f31a54034822d012a13d46188bab00ae0254116806909f2114c27a84fb06f60ffc17c468787fe16ec2a886868d2b02542e18bb5081a02040348695202e015c1168bd1211b1c343b58691028602e25e8c40d069e01a427c845309ea015c5e88317063a413c82b8bd506b9413e04683c0a02f0884117823317320bec5e68bdb0612022c0788c4ba062035a5e8c40d00d213e422984f500ae0d5c1af837d0aa643fa34ac5c3176a1a54391c553173d1a5602b8095045a01a427c845309ea13ec2e18bb506f61034343c22906b90be618e8357045343543844095845a190432184150846175403480d5038e08b420f8bd1045a108c20a86410c86175403480d5038e08b420a8095184a0bec1848c18812b08b420d8bab07f602041168423176a02541178057028602e4348876b0e1a1a343bd872106f60c7417c4095845a108c20a86410c8602542ea413f845208cc5e74095838e0254861869517cd02560e3822d07f603540408069028605043438095027e1aa45f382fb06122f9209fc22d08462ed420d83fb16ae04fc5aa4687845a108c5da841b07f62fb45ec813f846604fa04ac02d063a0f2c04a86890d0e1dac3be870d0e4609620e3c1c701c2036c5d182cd1895403620a841f1869402e031823901ad312e5d086a916a12d8e5b186a917dd30fe201907b201130c604683c1064a00741de86430472179c06b80e91f4115b6123856c970701a45ee84f918762e0c2318135189530b68278b7e97e7015c2a883ad03b642f25c1cc3b21062e0a26ec16f010213725eec41f084630ea5eac37d06f630fc2868c3c8eab1d543c187078f1e19520e3c2cd038d1ace1be8c4a887b10542118c4684b3015c1bd8357201610aa0e3c16f045a02040e383a7011a3f1420d83bd07820f0c0148325087a2e848528b9703ea07cc11b81f70d6640245eb8c01185a100c0ed8033211a403412c46b39f8a10341ff8c3121b644cc01990bb012d10f6034841b09f2114c04683c1064a0c5c00e80291f8a0b9c02b843d214a2e5c0fa8b99046e02e434686910ef61dac340870d22661c1c3598bd68e0f015c1ab835f06ee154c5ea443d80d2106c27a84fb011a0f041928317077a0f0c1d380570cde2fa438383770e121c343bd876b0e421a4421580b917de088421e90f2838f43ac0e384091755071e875823502de08b4040806900ae02e434686910ef61dac390870d038e430c5f68b4f17d6420c20f8b7309f2118c09a8bf2969f430c18e8b4f0e0f01a402b84f909ea114c1ab837d06f61c1a5a7c31d2186015c20a8bef06f60be61ab845321e213ba0e3d0eb046a05bc11690e5027e071c116816f01020be419cc06917ae420c20f8b7109f2118c09a8bdc85f3022c11a805701721a343bd86dd00d20ce406680d509f21acc84184631816076c17c901703e50be6348876b0d7e1a343bd868100ae00a40c38191038a070c2a8829505f22dbc1b88b4e9817302c09a8b748d67022c348876b0d7e1a343bd86dd046a01a402b8c0103b609640fb81f3004a061c0e18291052a049c5bd4259846a096219cc08b00d2191432081f103ea07dc0c381910672107c27c84f5178e19c6231852086731a343bd86b318022f0c0ed8670838f022c11a808102de015c05c86910ed61afc3868069069e0ce45ec9057180a076c0e281c7030e0024148829503ea0d7c5be80cd225d0ce6040805701721a443b5870d00d20c7419c8bcf2146035427c84f508a60d5c1be837b21ff2f742868bdaa147022c346877b0d6607c40fa81f7030e06445db803103ba069a19cc31d0116015c05c86910ed61c340348553224a0d7c22984f901aa10540fa8c07030e428a09fc08b0102015c05c822d00d208dc85f86a903e207d40fb801b030e04fc5a9833918652d4e3228641083e13e427a80d708c603c429043398d1e1df4334868d0ef61a14040805717862d7c0188338827f020402b80b90d1e1df4334868d0ef61a145a9803121f22f645aa831d027d43e602b855303b20eb25a9c68f0efa19a4346877b0d0a020402b8bc516a60c74016813f827e024a872c235010205bc02b80b90d221dac386806917da2f3487c8beb2106107c8728b72a1f301a402b831d0aa60d7c892845317de43b620a84f8a1d708b43b48bb4a1cb13e407d82952193114c829490b8d221dac35f8bf7011642945f082e7173201a402b890b046e07640c481f50386006c0128291052a049c5c1476988461da483dc24721b11da6034842309f2170c5e487691796420c2318bb917ff2fcc09a8b7297972f2c61983fd0b8230d25e5c40507fe170461e4bc9844e08c45e7476980d2170c211816f0102015c05c86910ed61c3435f876917922fac5b3824317392f2621184f908a6) (ReplayFast.packedGroup 6 0x44945d7870b0ccf1df438b425984b210ae1ff840307fa170c8044259838e109c03486450c82096427c84f50b862e64338842a885b022c11b80d6885701a427c84530b8602040b7805701721a443b5870d062e1a3c3be87170d1a1dec390868109ea13ec5eb8c3b09ba2dec2338c37070a10ac1e1842d18660ef604683bc885b0254040842d079643d45af86a917d50c5e02b837b0d2909660b781c7012a020402b841f0846106c5cc80b90d1a1a3c348877b0efa1dac39087170e1a0c5c5eb8bd917c20c743898258862f02040b7805701721a3c3be87170d1a1dec342841b083e03540648095062e0dec5ee8c330e460ecc1d785890006261a18bc08102de015c05c868f0efa1c5c346877b0d02108c20f841b012a0c5c6198723085a0eba18bc2cd010205bc02b80b90d221dac386890b21ca154c85f9077224a07645e241c7884e02540408057038e199c5ad869d18522f4c610817100ca3f1461185c317322ed405c868d0d1e1dec3be86810d4a1c5c5d7831700122d541b8836b0aa201bc1d64b5b88020ff482f469d8cce071c2e18b99222e2dc47e2808102de015c05c869d16ca0b345ad4b6586e20194040816f00ae02e4348876b0d7e0c5c0048b8106d51a767e2868f0efa1c5c04a80810d3a31245b28bb498933f145adc68f0efa1c5c04a808116b6242a617c237185d310602b80b90d1a1dec340807100020eb2617c08b03e22f0e13580d68ccf071c04a808100ae032406a83fb0cce30a45938c2102e23f142108c2317322ed405c868d0d1e1dec3be86850d4a1b3c38b8baf0006001c004831f0642051416f8bc317ce0b3c2c481ed0766193c2cf83c70ecd2f0e35481f116ba07dc1e58096975f43d41d78be707961aa45ae4b559f8a308c04a808100ae191432183170006001c18d8071028a307c0ec814f17820e2c2a6805107220fd41a3466787f6071c04a808100ae05bc5aa8b9901721a3c3be8717222e3f145b7866716b62d9687a911896b7194c6208bf5075e1aa41e58b648ccf071c02b809516aa0fec040816f173202e45b7911700d22dc45ad838506e21a443b586bf019e0c5c00482cd0cce114c1b68b818aa20bbc0e4466787f6035406780c909ba194c5c08bf5189207d4235866696e32f7c3298be096b73f14347877d0e2e1a745ad8b6f859a242a5adc16f07f6035406480950102194c2798c4121ea2fd234ec68d0ef61a0402b800300e2076434e4b5582de0fec06a80c9010210742108c3317ae08c405c868d0d1e1dec3be86850e2e1c8c1d78003059a261e5f586a903e22d7c0fb80968e470f2c5af86a9059a2faa216c05700060b340388beb03b242fc5e141c78102015c1ff837b038e170c5cc842d185205c405c868d0d221dec3b587210e1a10bc2708694885b071c2e18b9907fe020402b816f085a02e2389d0f507962f343548b54885b0ffc1bd85c30d221dac386868d0ef61c845da8713011a10b41de471387fe050c39191268d2b0d3c1ab835d062e0c7482790571885071e1bd83ff0102015c0e38c2917a605c42e18bb51732154c05c868d0d221dec3b587210e1a10bc270835c838f0dec1ff808100ae05bc2e18b9901721a542298713019e01a40e34713810205bc06a80c9027a442487e84f3217e07d422c8b6f030e43e45b846958d221dac386837b07fe015c1ae82cd0e46242a333c02502510d6e02b86910ed61c340a18356845b033c0e3c12901aa032401281f50d85050e18e8baa812b01a411681c7012a036407080db01c62e9c5d18b5104760bec0438bad061210546254095812a199c0a1835b048a436433b41438cce1a540a1822d00d2025427a84f900ce08e41ad82ff055a1c4c2868bae8e27191432086711869199e34a8143045a01a404a84f509f2136c033871306b6261c333850d16b62f568418bae96b717a42f98bd7180212048508c128ccf02040348bdb180e30d461681db1f8a05b461e84090cce42c45f7498786b6050c1168069012a13e42fa85e904760bec17f8309056e11dc5d447138d2a050c04a8bb50b860d6c3728bdb180e08941e046e58b822ed234ac0950d2a41ec372867706b51b960e38095045a01a427c84f502861a5483d8bb50806430c213845301021914320823906b60bfc14882ad211214842318beb16f608bc4c34695884e08b403480950c82190c34a835b0baa13d427c86450bea17a4320823b05f60bfc290830908ce0ada34ac143012a170c34a82210b76158c85e822517ad1a5604a85c302860d6c1e0c06900ae092417d82ff0b760c0414885510ac642f45eb81db20510d6e0a1822d00d2025427c81c705f33084841846316f204d46134143812a071c17c814320f619dc5d341438d2a0be404a822d0102015c0a18bb5081a2f4409f908c82871a5417c822d00d2025427a81c70e26050c202835b06fa0ddc5ea900b011a0f041248325204630ba1adc09505f21a54116806909f2114c0e38b5b0e2601a402b85bb0aa217046128bdb180e405c17d81db06b60c0437247138b822f6c1128c0682871a5417c822d00d2025427c845309ea071c02b814306fa402c12482fb0b760c042a885c1202e2f6c603835f03b61b96389825d0df21b9280bc317063a413c61e500b984a1434613414385f208b4034809509f2114c0408057028602e434686910ef61dac340870d06ae)) (q (ReplayFast.packedGroup 6 0x1afc12f835b22562f621adc08100ae02e4348876b0e1a1a3c3be8717012a0c7489283b50aa207a4336425f81aa015c602831d06ae2fe422c904116e9071e06a806902920bec180841d01920dec097808100ae071c0fa81f1004a06440fb82c906b608945db803103ba01c4341876b0dc2097a1adc0d5019e04bc0348057179e30145de831d0062076403886810ef61c241ab845308b204a45ba42c981aa032403482fb0602071c0f881f7083a015c05c86910ed61c3435f82c90cda403c2a881db224a2f62164c06901aa0bfc14880c9179e2ef40ec9066838f015c5f18bcd044a076c86e414988460354064837b0102052461484f30d81052620e80d501920dec097808100ae0b240e381f503220c7c5e98bfb178208940ed803102910c7e1bd812f0102015c5e4822c859310741bd812f0102015c87d822d81721a343bd87210ce210ba0e3c41d025e0204034805717c62f9c11380b906b6114c22c822d16e504be04a8069049a071c0318239025e0fec164843d222643a45da8409063e03c406b85b110cd10f616483fb04720d3c202840b063e179c2e286ba863f311461e8c3109e90b261fd83ff08060ff45ad900909ea15b46188c32825f071c11c8069059204bc0e382392186018c126809500d20c7c21e9113176a2e845d680f10bce035c4338589175510f65d68413175110b6612841318410f1e20b842118690c7e09781c70472430c04a808100d20d3c1e382e705fe410c14882ad087a10b45da869b01f616cc18f84f92176114c1179052887b0f1c0e3806904720bfc1568291025e430c04a808100ae10f45da869b0b660c7c20a841b17de30f411786668c9f193c05c45b3869e17a42f984db090a16ca34dc3c7038e01a411c82ff055a04bc86180950102015c5bf8b730bce08bc5be866781720d74327c6670d1d16ce04080fb08b22bec2d99052887b0d3c04085e90be6108c20b869d090a2fbc5bf80fb08b22bec0f59052878f04bc0e3823921860254040806900ae0f1c2e190ef01721a3c3be87170c9e1acc0408057038e430c2e190ef0d350f1e09781c72186020402b83c70d3a43bc05c843d184a1054614443d8d1e1df438b812f038e430c04a80810e161b0420a841b087a0d7461e469d8846105c62243c7825e071c11c90c3012a02040348057078e43bc05c868f0efa1c5c34e864f97ce30945da85e706ba308a1e3c417184a0b345f7412f838e08e4034812f059305bc844412f825e412c0e3412f825e071c11c8063012a01a432782c920f60f1c5da8c2918423f145a9822918450f1e86180690d8213e41668beb08ee118c5ff42c98102015c09781c70472193c61580b90d1e1df438b90c3012a170c1e38b2717ce2ed46108fc50592308a327c12f038e430c04a808100d2015c32785c321de02e4347877d0e2e1acc5f38bb518520d7427a8c3118451ace0e390c300d21b0427a8c31059a1aca327c12f038e08e48618063012a020402b85c321de02e4347877d0e2e0f1c5f38bb506ba308c04690e0878f194c5da412f838e412c09743a98842304a1aec31d21e90c861ab8007063a04845be431f87522fd2097c12f063e05bc34a841f18410c7e09781c72186170c87780950102015c05c868f0efa1c5c1ae8b2717ce30845da8fc5083e308c61482c98b122ebc1d9831f06420b3c164864f078e0f243b3435d838e430c2e190ef0102015c05c812f16de194c1668bf5083e2faa097c5c3038e0254040806900ae0dec1ae816f02da1a545da8b790836308c18e8baf0e321dac386812e86bb071c86185c321de0254040805701720d74347877d0e2e1c4c6148bb50836308c18e8bae8e27071c86185c321de020402b80b906ba0b34385d0c317ea106c359c6910ed61c34346877b0e42430c5a78bec86bb0dec2e181c7012a0204034805701721a443b5870d0d3a2ed41ae812f825e30421aec4db069e17a42f9848516f2116457d85af06b91a7604080570d3702e41668653121504be11c8063054642640ea80250aa204bc229835c8d2b05bc0b88c288ce313841ad41438d221dac3868143224d10b62e28c18885717fc7bb431780d20c5a0e3c069038e0c5e11d82fb06122e9217cc171176108a6045869b10cd071e0e382290ba23092114c1c7012a01a42fa85e904520be42e1831717523f1484182bb222a2e0c84b82950b62285218bc069027a0d3c20686bb188e179c11b90d085f3170c8748c4d081a10248679116845305bc0e3808100ae08a417c85c3173202e4348876b0e1a0c5c5e883390452071c17c816f0102015c03485c3173202e4348876b0e1a0c5c5e884f509f2114c26d806709ba30b42868bd517510c5e03484f908a613d402b8c4717061434359869485f302542f885e90192035420a841f0846106c21e900d17b630f42b885531622162417590e514ae096613481f08453170c5b881c704b2170c5cc82f904520b3403280690ca631145fa80f108590be604a80690be217a42b89117176a154c43282cd0ca630bc5fa4259838e170c5cc8259222e104c6228653188d09665b8816f0102015c05c86910ed61afc06a80c90452154c16682ef0ca62fd483881c8845305bc040805716de02e20e3c42b04b22f4c0e380690ce213e427a85c308a613ec17c837b04520c5a338c0950102107c211841b18422ed46118553063a) (ReplayFast.packedGroup 6 0xc03c8007006604bc0598677027e020402b841501f60be405c40fb80d2001c06a82ff05220bec180800300f200cc2098415025e02cc33b813f0d221dac241825d00ae076c0e3403397de090401940b3800e01e4001806904920bfc0598223028a1704148808117b60ab483d8b7f078e1a7407d816d1f7d051603c80b3044601a4003824905fe0a4417d830100ae44a2059c007049201e400185c1006701a417f829105f60c0402b8bef0116429480a81f517b607dc0c381db044a40fa003c079000604bc04a808100ae08d401990c3030a02e4347877d0d4a1b3c38b80b303d608b41668c25176a30847e28c230452162487a83b3000e00241e1814503da053c0fb81fb16ba03ac056422d83d602cc00182350102015c03c812f0066430c0c280b90d1e1df438b868d0ef61a1404a822d184a2ed41ae8c23011a40942088b9116b908b616681eb8066430c5f281eb0066430c5f380b3046a01e40978185012a01a4320822d05d60c4c4ed422da186020414882a3220e2dcc27c80fb219107ae01990c300062fbc5f380b317ee105486f40b3800600cc12381eb059a02cc61241eb848e430c5f780b3882e4362019c003046a01e404a808100ae02cc5cc80b90d1e1a443be876b0e2e1afc12f8033059a30946108bd3176a3f140ed8c2320de43d42a8831b0712307a019c25f000608d4040805701662e6405c86930ebe1cc4347877d0e2e1a343bd868100f204bc04a806903d63094610842d17a62f9c0328fc5178e076c61180c1045a0e2460f8033063601c41d7837107060f0c1b78c27088e114c23184fb09d230a2116c08b0aa20b220f5c25f016607ac5f083390459097e11a808100ae02cc5cc80b90d221dac35f807904be0b345e98bb503b6154c837425f81662e6411a80790102015c12f8bd317ce2ed40ed808b0aa60b261d6818703e607dc7c4425f800602cc11a808100ae2e6405c86910ed61c3403c81eb17c22f3412e8bd10459097606a90a283d702cc11a808100ae2e6405c868d0ef61b7403c81db03d508d60b78ba6816702cc2e0814980060b3461240b38b8201e40018bdb17de3094118808b048607c40b781f7029101e6001812f012a01a4603807904ba303c0598c0120c2104c0a18be30b1225841c7806f1521050e1208bc6816719dc5e78c0f0be217a4321834f0aa615c4588895f03b202cc0f3858903d230144e19025043502ce5f18241177901e6001812f180e097403c8c0108262fec0598c0e80f304bc5fd816f0102015c12e8c0f046a02e4348876b0e1a000c03c90c302862f8a03ccc0f180e01e420a8bd084bb04bc00185c1180d000e097800307f602dc1ff840307fa2d6c8048c3f078209747e28c23059a1da212ec40307fe0ff48048c2118662e5c3614003884e04bc32086430006175212dc1db213908b63298bde8293020402b81db05d6403a059d0e700d213e423b84631815000e00180690166092417f814920f60a741d44149825e052411683c104b608945dc8bd6845b01a412482ff0522020402b842308422f5c61c81db044a05c485880b90dc62faa0a4cc0108422ee42b683c1076a2f8a059c0030166430c83d8421222102ce00180b300d208b40a4816f02da1a54610906516f1052600180b3045a04bc04a808100ae05246108bd31f8a2ee40ed822518462f9c05c818d0d1e2fcc3be85bb0e2e031c0608f8903ee07ec0fc8b5d1782012405583c303d20eca0a4c2cd025e020402b80030166089c05c86910ed61afc116825d17d60524032856306e20e041b5832317d109761218bb90b7615445b3422d8102015c21184210d2a2f5c610823103b602e4346877b0dba07ae175825c816704bc60084211772431a001c427025e190432180030ba901e65fd90e7181d000e03c837b012a16b400182e7049216ec2bb85730aea2a3c54986011eed000e03c907b00d2000c0b7869509f213d422984fb0d0d000e03c837b025e02040348057016643ec05c868d0d221dec3b586810e1a1afc0a182cd17a6076c620901300e2154414880030b760d5c0668453023e04b45bc4143825e4312059c12f0166050c5e4822517a5050e059807906f6020402b80b902922e5c1218b9d02850526040805701721a443b586bf0d1a1dec36e8681179a2f9c0ed80710002070c174825c816704bc5fd8be3172e1da418f8c0c80f3109c09786410c86175405980d500d2108c03c869521aa414203cc41d084602cc86180d506f60d3c097809500d2015c2f485f302920bec17f830105220a74156848500f2097c111822d03d62bea12fc37b025e020402b80b90d221dac3868699064208b460e835b16ed08b6606845916e901e61a78bf517da2dcc18e807908b21a7c865835682931074211837b025e020402b814921f602e4346877b0e4210bc11682cd185108b61bd86708293107421180b321860dec097808100ae2f9c5fa8be3044e08b2059c427025e190432180b30ba904fe09f8bb481670354097806900ae108c0a480b302e21a545ef8c0d05f60bfc0ed83010522071c8918bf4838f035406481f503e2061c0fb903e8293108c06a812f010201a402b814905fe0a440e38bdf181a076c11280b90dc60b220e3c12f038e079c12f825b076b08ac5e7425f838e01a406a814905fe0a4417d8301083a0dec097808100ae02e4348876b0e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad6111905503d91ace2a683488d6303ac1f280aa8d5b15b4354c68506090ca619483270bf91a1e34386d08d4b01047d246a1859a394a34fc2851c650ae6094861f05650ac615885ef057102ce03f80b2875b016c1d6440580ca3ef2003c405000d19ce02e86728d3b01748554255880e41a2038c00304a9015e02b80708a7b180429e453f8c0214fa0e1c05b0385025e03f809683db020c0f6435980ba0d62049c07f01250ec604283b086bf01741af41c980b607220e2c05b0389048602c8120875f02141d746278bfe189a315c5ff0c55150630085408a73180429c453b8c0214ea34dc7730e991a663b986ea8d2b1dcc36546938ee61a82348c7730e8113ce3c184f28d1f1e0c36b468d8f061ab2343c76b0d6d1a1638287028d071c1437b46818e0a1b6a33ac73b0e7119c639d872c8cdf1cec38f466d8e761ac2335c7650eb119a63b2874e8ccf1d9438a46518eca1d0a31fc78d0ea5179e3c687488b8b1be43b145b38e661d822c3c7330d7116163be86b48adb1e2431f44f38f0218fa274c77f0c7d139e3c3863e89bb1e1431f44b580c64262241c08b1fa111de0458fc8815f021c05740ab810e02aa0e7c063039d0eee04683ba877f02341df41d380c6074a0e8c06303a1075603181d483eb022c0fa41ef811607ba0f8c08b03e107ce04581f286d701941b5412780c2049a096c061025901ee02f807a8153021c05440a7810e029a056c087015904ae030812a82530184094407780be01da0a3c089028d052e044814a86db01941b6436f80ca0dba1b4c06506d101ce1d38072887b000c84f442f86563ed2216c0431f35105e077905c878f000c5a643c180062d2a1dac00316910ece0018b468753000c5a2439580062d021aec003167d0d6e0018b3886af000c59b433980062cd2190c00316650c7e0018b2c8637000c595431780062ca217cc003165d0b2e0018b3c8173000c590400b881602e41d6868d0d1e1dec3be86810cd201c41a8800a8593018481542c78cca3dfa12fc5ab0431097669281511b0d096e7298e07059a390212cc649061d08a675d82951bc901ce0f5807500e640c407685f5209a0a220f5c22d00e701d411d830905f6031406580bf00e601d411d830905f602fc0658095203e01d411d830905f602fc0f5826e80e741140098073012907ae32180fb043901d603a809504b208a402f864500e6426c05f81ea84b303fc8408ff4845b000c59d422980820224322906a83d705a481a407580ea2e120e3c041051901e60c7824700c601e20c2c18f037501d65d39101170a01d45d3413f80be010c03b412f800604ba03acbab03d6190403a8313038e17d42f4822903020aec5918bb5027e12d425d8185203107ae5d58075038e1b0c5d18229029207aa0c2c5870b0a06120f5cbc902de02040f580d509f2114c5cf8bb521162d4402d80dd017213743488b6d0ed6420c386906d175108a60e38bb50ca62ec20f5c08b0c8640ec0f841c780ea1b0c321808b048607c40fa8191043e006c009909b0129052604a80b5807e017c84d4075970a02d403a8003167a02fc06585f500e6420450d40fb80863f1a05bc03f1f8d01d603a80b501a2031436181f5045a025203acba70ba217a405a85c30be215c406880c50bea01d45ec8c4320ae02dc15d8b7d052a0b341758bed04b2277a05bc181223101d62e185e90bea02dc15d80fb0d5201d45cf8295059a2dca03ac2cd00e903ee2f485f10ae22ed45cf86430c8a0fd417781c7029102de05a85c301a203140c08143059a03ec88340b5816a000c0f58b2e816b02d400181eb167902d604085c321c6022c11b81f5003607c40fb86a9217e05bc05b822903d602d2116c0ed0036004c1ca8076816b000c05a8b44845303c420980d683d7438c045823701f703ec0fa40b580062d342048b3500b602d20a4c1491425071e2a98c3516be0f2c2d789fe829328841d589fc816f438c045823703ea006c85f86a903e207dc2e1808102de052407680b6830b0b2c16386510ecd052635d907300062d1405a8143028b03c420a80d681f703b407d414380062d34097c653169503ee00d80b7802601ca05ac003166a2d1c5998b29046200dc1e580df016741fc04b407597ee2c942f885e917d615c403a8a1314420b2c16384bb096a19442c385850ecd02560018b3080fb011403e4069887e1482001c00300d23fe203cc56503a1000e0018b8480eb2fdc2a98bcc80cf40dc34040338172447c346400780ae021433a91248007000c0708ba3062e000c0708ba30006038406d80e30ba2301c61282cd16c5000e04a8069025e001c1fd80b700f2000c5da8677016603ec2069097028644340ed8066800717040978003000e01e401983fb016a02540408c0720f62f6c0ed84e703d22582019c5ad07f601a403a86e5006501e603c82cd000e05144898bb51f8a10345d441458b82052403c413f85d6276a03cc00700f2443a07dc0070006311c206840917523f1461e40b3a0c6303a03cc00717420fec5cb8bb9179501d66038be304862f1a003c12f012a01e400380b3176a19dc09f807504b6019e02b80670be217a44b085af03d21624859895e80eb04bc00380b30cee04fc5da807900060254040813d00d2015c2f885e9006603ec0a18bcd03b625842d7895f0ae20d3c3378075209202e43358f8881f7) (ReplayFast.packedGroup 6 0x19945af82c310a62ea40fb8863001e00843268ba317822f0c5db81e90b42168c0dd886f106220ca5e1c0c70042073c3d187bd04e61e6c2c982dd03d22f0c17382d10de61a442d087b7034a2f16293853a978702340458ba10b461ea25e0c2c310a62ea45d18bbd8f62219c0f48bb697730bfc1894bb781162e0c5db81511af52ede043808b1a352e760458e2c90c7031c062808d05fe01d2418c08701121ef43eb8b790deb02440d28d0e82af0a1405d86a50b460444046808b02ae0c242d0883110c62e8443741578b460c4c17380870112055c0f487bd0fae20cc5bc8091172234440ec8c4e82af09cc16e82d10dea19b42d087b710c60b740458089099605040ab8b9d17212de65bc87bc9753021c0448ba9176b13540b24ba9818e0324062801701122ea4387882897530b742cf8ba917592ec626e8baf8ee218aa5d6c5ff0fde210c5d5c7fb0c512ea62668842974f16644194ba58756162a30ac6151fb92e8e00f800f022d2e860f483ab1dce377c14a8eac973f02240b24b9d83fe384a5c8c087011602246878e0d03f6383a0b3c28502cd0b5e16b82951b752e262ad85fc85af02246fd425b8116022416b8b8904b52e362d2821a970b139c32885389707022c0448dfc970306d410e4b7f85de1e8a5bec29916ca189a5bdc2dd16992de60a0886696ef021c0448b7396e638025b3c60b16cd2dd66d381511abd2dce6c081511a3d2dc637886e896df3f643c84b6d811237fa5b3c2990c4a2d9633e877896c7185c31b4b5f803e031409347398bfe1ce25aec1511a512d6e11f819703a12d560c7857303752d4e11c8b4a96a3012c0554b4f92a224f419b8932969b16640f484e921220b420cfc19d033e17f25a5c18f03a11c0e1918702969303746284b47878a0f4c6ad4b458c1a195a5a0cf1f07023cc259fc42106dd2cf611b81ee96773e143134475889a11d419785fc966b018459a453f8a4e14fa59cc051055d2cde26a86b4966b019423e43af89720eba599c23b04dd2cc611d82fc965f022c12080d6965b09140e743e987d216940554b2b82163fd2594c05100552c9e2988b258c3a17f2591c54f0b4e16a4057478d883e0dba20cc4190f192c8624e83448b6303a405544e589ca16c432a4afb85de3dc47ba8658943708ec17f4145828a0c5250acf730ca905160a2852093fb06fc75c49db8a4a14ea3cac525204d140e28186750f29261e32f864c922709a418a490b8bd21932432c2e706211dae16d876a8f1b0cac1b547898b4a19321a6c6910ead0d0e1a1801506991e1e32d864c8f0b03ac055478380960f7c19283448f0317e42a7477f8cba19323bec4df098e140a3bdc76f171d1c8e2ca87228ee71684326476b85d60b523b4c1b505191d9e30f84848ecb187c15a47638cca145a034c66100d11d86273866b0b1d1d7e13a828a8eb3198432647538cca0c423a7c4df09811d3612082fa8e93198c32647438a5e14b40154731899e1cc23a0c26317851cee85383048e731fec3124723810a020c39147338ee21d5a398c08100fe0b8c0aa472d882a111406b47238a4e163a390c6650c990b6613982ef05b11c3e26b8fd301ae021c0b24255809602a20b9c3bd209e0c947d0406782e605b4033417382e636f40ba8e2482e705cc0b781771b7d019e0b8816f1bd5015e1ac806700ad048602c845904aa1c3c090471f89aa05a2371c6e31e120e0c78046e386ee0df478246db82f204140a3451f8b560fda28cc051037600a41a544018a3e192428c42158216051a06cc0ed008a3e6205bc179024d002e0058e408127020402d823102de2e32005c00b0802036405b80e301b639b46928e4d0006085402380930db508563718e06816f100410a80b68e1b14543264215992a036410a40b7880202dc00546d3873e01ea05bcc95016e1c32200c4011c0d1a860c184f68803002c71e85d10456063402d86a10e3e02fc0b581830476020c2008e4d0faa0c24369471f8d4208ec726830905f51b8e37190d70d41100673684011ce11b8e6e681311b0d1b4e36986e28e33135c0554717865e0cb42fe471589a60fba114c2291e251c4e209836a842b0e8403d4093842a024a386cd2501be39b2385c30b0c991c2613a82868e0b198c188470387160daa37cc06102fe035a0c0c181024d1bde2e7864c8dd73f8418146db88ce1b6a371c6e304dd1b960078fa48dc707dc0f6423d847a09ba2e9c5d30b961932370c26f0dbb035422346db8ba619320a2c23b03060512368c1830da11a1e0c581ed0d0e06a236bc11702020a1a362c5b50b8a1b12157c32906910aae15782ab0bf91b461248fac8d9f119c35a46cb9ece103c7b2400b8016390a361c18309f11b060778f9e8017381c0058e408d7f18d416246b988260da235bc413088d1ad62e6869f8b8e1932345c0c1017e0bea233c0eb02be0f9c054425ba12213a207cc2bd05fd00d60c981ba801738f40c682230016075c07c8d251c6639340fd80dd03da1b4c3458285006903e60ed86b8805f11cc202400b9c9a096c04182231c7a063435a80e10016361c07086b703f21a7a005c05b01f200bc09881371b9a3934737829f02fe04b423584671cc639c40b8800a8d771084191836a8d6b38f40c686b91a4a07ec06e86b484bb010c7d2409387d202aa01acd2504ba361c01a80928d7302d464a46b7831a)) (q (ReplayFast.packedGroup 6 0x366c0f781f71f1219340b684d7028e35d21ecc3d90d692f4e1f186b497a30dc408e8497179f12bc7274bcd86ee3c72359c01d001a1aca5d3ce0502a2348a5cecba7070a0dc408e84af17392f2e03280611b9604c46c24bc98c0a19525d3cba700be019442e8cee978716ac05283f8974f0dc45de8ba69783032c00c8f8b028d2ef608e84ae974f0de45d34bb7819e032c02f84f507812e0e632805798a205446414009976a3342000c0090002015a08ecb91023921be032886f06f60e046d4486f80ca017c636837318d51c6e263878a823b2e0c2ba886f0f95046e08e811b0e352ed61bd83811e312e0e5c1863500c638ea5d6c01d001a15241a44bab8b5219325d4c1d91c692e0e42e8b831ced2e9e42e806500be33f41bd8f5e973b01941bd8e669723186415f8828970716045af4b8180c6018409a8dc096ff39f40ee8eb496f70194031805f06f20e146594b7983ae07646654b7780c638fa5b6cb6d10ae125c40c4b6d891a124440e4b5f9082125c409486f908e06fc3f6485b90b61fc40df87ce90cf01844338e4f10db04d46e2486b80c22184433c05f191921866bf81311b89217606780cb09e9214e06780bd0b46111a426c1311b19210e02f8c9a907f0bb47f18839860620d6342879690670194725482d83b60764744482b8b5206d43c0c781050d20a6031806104ea0ada38ec225075919ce33981c48dcb3f8418246d58bee17ec0d046c5831208cc0e24253807e094a210c42106d516d606180c10b7516ce0cc81ce87630ec42da85b30e39016602c81750fa9171619985fc84a7039c03b405d80ba154c0428589031a094c36281c484a7094c0f686d50b8a16d2129c2530dca16d23f7c73b0c551fa6273866b0b151cae335872a8d471dbc39f853882ab1a8c0aa47e58c3e17f23dec59b0f791f860208ffe8faf149c29c47c189aa14723dec3370a711d563aa858a8f67192c3a2c16502c6011c055466f8cde1d123d8c61f08f51eb62d580a504351e8e02580ae8e6b3c8c66b83771e511bce2d7855484531f2400bc7ef0452005c3f081570dea031c062808b0de61ef40f482ff05de3b62379c1570cca096406480c501121bcc0a084f91c421cd40f484e310b91cd604580891c291bce0ab82ef0de607a443346f3818e031404582ff1db1005e11486f5002e055c3f487c10fae021c0448835012221ac0a08d148453005c114885289e31a4437942d783fe34e2114c84304520b743f0422982ae197c27887fd04520b5c5b187a3019202ec223848710c61f8440b883f10521eb421484c70a021cd460b84f289e313c441c47ad8b263e2c42642d785ae1eb23cfc5d106290b5e3d887ef16be031c062801f001e045c17f82d68453055c114879f10ce1ec404680890116002c25c8b6c8f3f1f943cf81e9003e003c08b8bb709be1eca3f2c01f001e1f9408b8bbc845320ac26b81570f621fbc5af80c7018a023417f8229106620fc1d584df105920ce43684df10cd20ae32f88630c9a055c06380c50b920bfc18747fd89422d8a3f9c7f31a1a0f1468447f387960f3c6f847a389ae1e8a278c4530fde055c06480c7018a13c417f87f305de3c5a3f9c4e109c621823d8c0c70042073a3d1c08d010e1e8c1ce839907e11e8e04680870046003c2bd834907e2171c1fb4259893e2d8a00bc1570fc2005c41582590f621e8a3ebc4d310dd1ec63f981410116022470a81e90ff91ea668a81fd1c2109663f08017105609643d685ff0f52210c3d884d110de20a23d8c27304b51ea600b886d0fc2005c0ab882b04b21eb4043808910de20cc0488b791a29096e1778b7a84b3055c3f08017105602340458b8109a62ddc0f482590f622dfc3d4425984e617fc0f48599098a0b745bd856d04b60b9c34082590fad2dde3f0801702ae20ac5c084d310662de45bb4b81898a1ecc430814110da09cc16e859917852dfe1d58edc90571bd442140178fc220ac3d68017098e20fa387c4d707e9005e27d82dd0192031c062801701121c3c414859f175921362cf8ba69057055c426882b0fe5213642687e084b30964048824d0405213626782dd0bfe2eac2cc884c96ef02340438023001e022468a8e1b079e0f2c70c8e1d087e0d123cfc79f105705045b6415782ae20aa437c5a3178120c62b686830f8520ae3e487e08fef021c04585a917010b5e5db8b77059a0b5a3e4c087011609a45c6479b8c96086a37ac08701122ed2372c5b30fa9055e16188531752055c37a86e50f362e8c5db46e58dca0a145db87a30f7a2dfc13984c50bfe2dea372cb9d018e00840e7808b0dca38dc04581d919111b9605d86e48f6f17fc1778f768deb2d7c16188531752031c01081cf03d21bd418487fd0f7a2de45d182d781120b5c5bb46f582ae192406380c5177118a60fe81f91a85055e5af82c310a62ea416e85ff10c620c437a882b02ae0a145db87a30f6618a4139876f0de20bbc16841578dea20ac04586630c9a168c2d081571c5a021c04581a50f361f240488d1a82af031c01081cf0fee1edc0ab8bb6905707a45bc47d78f52050441546f58176003c0448b8303d21bd45e48b91050a3e946dd8d730262320a37ac1f7010e003c0108089061619342d185a110661ef43eb81bb0dea21ba5e4c087011207f40fc8d12978f34ac0fd8e8a978707a412d4bc1811a021c21d83f49063) (ReplayFast.packedGroup 6 0x414a04bc3711f5d00b606d802d00c6365c02a800d0036076c1128097016636440fb854d037518be2a1805f06f631922a1c0651b0a019402f839507ba0d441b8801d001a0d1425ccbe70cc212e2282c7e7101a21cc3fc81e91edd12e6257863317cd0f7602f822d07ba1ad425c44fb975a1c3225cc1c506e20f741a884db00ca018435984b90a3a18bc2558457050d12e602f822d175a193431784ae87bb017c116837100ca192425c83dd17ae369225cc05f045a19245eb8c6687bb017c116864b06e2007400683450c922f041ee83e3038a136c032806106f6379c7958e1d08b212e4359828710aa115e2fd85ef09090d461a88371003a0064006845709a613541a284fb022e141227dc019001a045c032805f09f631b41c18da889f70df41ba8c6a88af115c1a881c509b62cd41b880cf017a111c1f184fb16da1416032805f18e236d41bb8dae89f70d44322864b06e2115c06780bd088e19243ea4457838a136c59a80650a8613ec2828b9d1cce019403083851be6115c41b450589b62cd42828455106d141626d8b3500c601841d8837b1d9a37dc14284591d4a07643e74351838a14145b5854309f60d441d8871d09b62cd41b8845516da2cd4318471d80ca017c26d8b3500c233ac6768c7b09fe115c42b86318a2e18c424d885e86a3136c59a806500c20d445bd871d070a37cc783845717a91c760328e6686a3150c26d8b3500c60184205837d06f63b346fb8f0d050a05d422c80e103b63a943cc806b03121c741a8811a97ab076c3e74b6b838a141426d80cf0196018402f801d0032170435a904f1fea2dac03a908706b51a261b88b6c89f7019427d86891b6a0e146d9468986fa0dec6dc44fb80ca017c27d8c6c8a870194344854306fa0dec79845439e4e0e1479245058b9e2f8c5ef43b180be32620e2c371076214140e2854306f60ddc1be8bd50dbe3d542858f5297ab07142a183b10a0a19845ea837d06ee0dec001837117d23d4a2a1c3b10a0a0714330806500c2150c5f08385026a37ca5f0c06500060dc47ac838117de3d322a1c1c5076214142a1850b17a92f46001864c8a87000c1b880651ebe0e0c1c28f4f1eb62f4435a41c58a0a0ec41b8806500be150c5f081c517ee33b4675837f17ea33825fbc05f0a862f841b88bf719ee0dcc5fa8ce697ef017c2a18be106e20de41ba8ce517eb19845f74bf38cfe2e3a5f7c6df17d32eb43264bd7803a00345eb46df803a003426983448d13019402f8cd119aa0de466941c5876214140e2854286a7161436f41c597c21f4204bc225031207fc059809706a61a2485481c497c3033c065806500c217cc2f4848109f1150e1b8806500be33f4677837906ea33e4674854317a3007400683e30689150e02f806519de33f41bc854319f114161d885050a1a144c5e84bdf8b9219325e8c05f0a870f0435a450597a20ec4282837100be00740068bdf0a860f0467c837319d20d145d686610fa9150e28283b117a22f7c1b885090a1e150c1b9805f003a00345f0822d17ae333a5f3cbad0fa92f8606780cd00be0074006801b17ce2fa41a287d5050a413c5f1832103ea01d410c8be117d7446c1ab4be980be0d743264be780be2eb46484be3819e017c00e904f03d52f8602f835b0c99211667983cf18c1150e5e8805f0a0a0ec4669805f0c6a0ecc287850906e212ac326828108ca11745d685fd19ca150c2d18827904e0cdc4224bdf80be2f440328cef003a00645ef845d08a12f7e5e8805f00ca0ec4677850506e2017c0328cd10a1e14241ca80cf019613e4232864d050a0a0465285fd0a86019402f8bad19c2018c65985c9198e168c0eb8b4e97a30ec45e883770702000c5ed8bdd8a261ad25edc0651cc92f462828bd107612f6672d837b1cb92f5e1a483450b4e1f525eac0030d692f46001837100ca007400c800d17a20d241a281170b4e3e2c28a850f1cea0dec7344bd180ca2f441bd8e5a97a339742868e60827718943bb867b02752ede0ec8e94942b189450a876c87630ec44204b9d80ca017c6494b7b80ca018c7648b7b1d8d141628280651b091f4628586b48a0b2e741d8850500de1f42282cb9d06fa0dec0308505109b21346b845059b1214346c544fb98e20de463743b189f60ec42828b9d80be3192282c4fb0a09214e27a847c8a0b125c5e88b9d076214141b8805f10a60a146534853976e033c05e844710a617343ea4bd1823a0ec41b8805f095e33525dec5270b2a14ea42ec5f70bd61202282c371023a12bc28247d5803200347c581168a0b0ec428285d1023a2f54031805f1972332c0eb87ca8a0b017c5ce885d19f10f662e486f68237089402a87d52042046c0e143b186e22ef45ce850506fa0f641d847d98a4a14e21d8c50506fa0ec45e88b9d023a018c14287d917a72f4c0ec81dd1d9a174475b4bd39cfe3a940ed85d11d1d141624b8b9d176e047403280631eb23b242e88f0903b61f6403285051eb10ec65ce8bb7023a0ec45e98bd5892a213a5e9c06300ca36546d985d11b3e076c3ec85058c561ddc33a8501098a1ad21d8cb9d06e22edc1bb83b11b110f6631587770cea14121d8c0cf017a111c2e885cd0b82018c5e98d931b62367407081db07620f646d543b180c6364c2a98233081a01846b680cf017a111c1e18853019a032c02a80190036021418e83b10b12))) (q (q (ReplayFast.packedGroup 6 0x2fe25ffc5290b5e162a565cacb0b3a166c4d74acb939e167c5654bfb8b32165c4d54bf984de2f525fbc54f0afa0d123f5c0050fd52fd602480a897df23a42688ab497d30bb41824be7849a08625f1c5970b2a2b025f0c0eb01512f6e7c2862a97af0ccc29a4bd5882210742ea4bd1811e087a0d4c59b03512f2e7a38f4306e63cf25e3c5270b2a2f0e7db853a978309242ea47e98a4e16543f44bad8c3615c25cec00510492e6e1768afa904700144114b9581a6049a5c9c025004e07d406a904e970f03440698b86971716bc5864761867a1f9a2f0c44d0055176686086248baf18441768656898717842eb85d90b1e1cac26145e189d21d847ed85e0970f07d4014904e942b28543c84b7f8bee17ac23d47198c0a1c643ab4b7b8c6a323206fc0df01652dd626f84e115a1122e245849514e92db622785fc96d712bc23d47f995022bd43fc8ad89603138c5804767889e048c3b34b5d96823352218c431083a120a39bc7370c5519fe33f86248b2314a42d78590969306442a74b21867e0fe257dc73b1ee106de1a081b70a9d28563b88b8e922709a424148b786820fe2439c4f30ef521be29388578c0a3e1a429c0050f4d20de00288128e9f18043a7480d837e42da3fcc5af1fbd1d3e2ca85270ec10176111805c8c5312643f741758c222bea090c629178d038e0ba8120800f038c003415385be054a1f4c0eb07d11a76263874e845f08bc34e43ff82fa0ffa3f3c4d717851f5633189128a7f165429f47cf81c22d2205bc105016d1cd60018fb28e3b02040428b951f8a2e4c0418b8b21862e1c5cb8b9b0be217a438e44678296009c81a80d3209e05ec03a41c38abe070a12cc65d04b10f860238466841f0f8410787350156004c00a81ef01aa0eea3ccc553000117862f084c28e6b030406181ef00520eea38ec5530ae2212238cc7710c4d1c360d2859d13b51b7e11c81d48d9f07844ed873f0d911ace0c781d28ce703ac0564001800219ca351c4230d3f060c27a468985b60b7c45b462f96ea388a2c3cb5d1c15150e30f861d06d914e60c881ba8a2b037c20180b282a7132c0a9450f8a6600aa25cc6051429120e33185d48843158c2104455832e120a016cb7f03b600b21ffc41b09e90fb626a86610f11070e2f585f10bee066411c81d0835706240e181ab0b0a1af21ecc04b014d0ec6246849315d50d7e03d8fff018600541b441c18b3614e20d4c6070a4a1a8c31340db8b363e1a01dc0bd001a1c640534005807600140e0806101b60df46e840db80c2017c18f837118fe0de41ba8c7d18f22eb431786df01b62cd4640845503521dfc42f41a980c2017c24d8c7e81b7018402f831f0a2100ee030805f000a070401d8c7300c20dc406780bd06f6036c2238dce81b70ddc1bd80db00c2373c03083e31b91036e030805f063e1ad41bd80611b9d00ee002803b0a261454030805f063e1a7a01dc00503820dc401d8bad0382001401d806100be0dc436f831f0eb1025e2a68275051900ee03084b906ee0dec6f84005800a04c41d8835f00be016404b803b0a2a143428980da807700ec2a140db81b6326a01dc3b106be001401d863506e2017c0988c97175a12bc0e2805980be025201dc37107620d7c7d7868903820ec400283710dbe0ffc1bd80bd00c6017c00e800d190e025462883d91916039411283ed068e02ac59085370a9215340fb8c850c9a00ec0c481d70a1e06a464d858708b21e6402c43ed80be0dec62883ed06e21b7c02f80950eb11a261d8835f011e1a2434bc01d019e413a344c371175a00740068345084e3ea47d746798cf218aa318c4510bf90ec60028131076118be344840b819e032c032806110a50ec6002813307610d7e002811110d50d4679b8f2f0b123b8a0e2c5150a2619320e0c005173a04445e5411b85d62fca02ac3e70d6900b60ec8e8c800b0dc41a8811b1f5e18bc0168005038a0194031806100be0154006822d18ce33446568c75199e102c0ba8459063217042e887351986154c1af90cb03821b3c62c462f800a00b42a1c06500be13ee6488c9706e6324a06dc64d09b6036a0e0c07f044a037434b411b805a00141a881c50382046c032805f072a136c35a806a82370d440e284db000a00b40e080db0235070600c800d0a26135408b81c08973018402f8c7907bb0dcc63e411b838a046c3ac41c180be21bc637411b89b6033c065806500c2017c00e80190be617a418f904f1fea121422c807110a9036e323864b0b8e1472016c3510236036c01685150a262f42016c35106e23ebc016883281b7036c1c0802d17b5046e06d8381005a171c5ed40db800a00b40328e5a805b046c1bd8377000a00b406d8dac805b046c21d802c82370ddc002835106e23ebc724402d86f60ddc001800506a20dc40168e5c81b7071426d8019001a045c26a806b8cc21472016c0cf017a2f74223400586e20074006834507ba0d440e284db06e201940308635095600142f985e9090900161b883dd06a212e4317806b00be001421d8c6e800b0d440e285430c5e01ac06d845902ea134c2058063023600b468083e507be365c6d08db7010a0c74002402d88160f0c26980db02ea046c21d802d1b41046e02f831b07b1036e269805f06360dc403084fb1add01ae1ee809706a1001611281db01c2015483c806b20ea046c1af80050382) (ReplayFast.packedGroup 6 0x34c1b5498d88da11842fe41ab931a263a0cec099009616840f880c1048602ac1f285d50cc2012c0f880c101560f9412080d50e06090c11080d103e606740c384550a9a094c29b8287051a056c25784f5058a0a4470780010126194c74d8ebf19be3bfc0eb80310355024e7548f1119fe3d247b38ed11ed638a407281dd080e024a707cdc502dd2bee57d8e0e96d7187c1a2832316d5347e13e802a882b10542234099836a026264ac24703a129867f980748f63126453c405d9e1e3bc47b28f5f00ba3b3a04cc78301311c662cb87188b9b0bbc4f140998096029464a82530b420d140148e230b9a086404c81f50eb2090403a45cd8b9e07ac3264099809602941a28029013208645308b5b03ea173406880d5044212bc02580a5068a0c9c1918fcb04a61ec424484f700022dd65ba8e128f6312bc27a87b1024e11f20b7cd1f15d5001e7988f2d1d7a3c547938cd51e6a387c119855302de001a530c2190baa1b740fa483f907e12547198a4e907f046c50682db107d297e53085af14bd38ce25c8bf305de27842d789de80033db47538f0f1eca3d7c7678cfd1ed210242a981d701c2000257dc1dd03ae32b240ec2e905b62bea3ffc005173a20743ff8df185d60b6c3144c958b4237c41218c9503e9290e5218a4e9c5b187c227827d0bf91d6626a87589c4b136c50a4e2382be3886147828d04ea0b1270ec1b5043d1c3e052870e9c3317ec1594495892a293a708c2eb1fed37a67088de89c272b4c2718ada9c2304c466f4d739ae6362a707ceb3105a330a703c04f1c0e0d12706c2ef13ad382e3db89d69c0f09d41944e058d321e423bfc4d50efd040608081030bf9380626b851e9bfb3fd40b04df784e606fc7e64df18b8608626f6c107090137ae1758b449bcf259c0df8b1a9bcb0bac2154ddf836a153a50aca151791374626a87209b9f003400e805f00ca0d2c1d24dcd8c0a2cea521c4931485372e2498ad082e705cc7d44dc987ea05ce0b983b71f61371624d89949b7f126c53f4dbd89262b5a247ca25091e290a6ddcad909222a0263ccdf118f20dec6f64db98902060423d47bd8a4e1ef26dbc4d50a411f6e00287da8b1f079c2c7400186f600022c7c3a70b1d36d67428ea30b123aa26d9ce811d3216247494db186460db22c5c5270b152f161d58ab68897138c225445b8c0a2f12225c44b08b536be26a849d00d136b626a8d5a9b5713546d4c49f0a35369616282869b430b0c1884d9f906a195a6cec0c309f1366e26d806a9b2f112c56c4b959a262e526cac6631fae0c52298c61b0bfa143e298850e9b27182c612434780a20d1c6c8c029037512fe2f284be978b16540d28bc4984b149c2ca8c248cff181433f4bdb97b614ea679c2e119e536362ca8bc49b0f168c1fc4d818d1e1bf26bdc44d0a6230ea6bac59d0b2a26ea5e2c6251f0a2f126b9cc99026237426b8c251129d140e28186589adf01340c24d6d89ae356a528c4df14a1356e2d18786931b16bc4c6458d8a4e16326abcfb70fad34ae2638adc9a4b131c53b4bfb837e1552395c72b0b152b2e5fd8aca925326240d28928978f18045e34d23892e123453a4d1f892e2a0268dc0d3088d34562268f8e98330b8460c856c9a27106c1de4d11889a17f2687c411077912c625887189a1b0e9c19a83ee9a1304540dc828c99f318345434cf384a220fa383c4f30e0d33be20d83ba93ff27fc2cf859712f927fe4ff859912e933a6674859f0b2e26ea674cab30b32268a64dc013192b00a41a24c89991213342638aaa99132ab42648ada964b14ac5924c6f98de165c2cc89a69907320c2cb85991351320e562859f139531f67e2847a916f135c2d380a1116d125624a8a468ff309441814495892a2892245c4a515d61fe457b448998fa122c2444c81898e2b8a63ecad315d6123c53c448995b212245404c758926126c54244ff9cb213fc72a4b959f8a0ef44e9cb95090926c64e985970b3226c24e9c9d30b3e2b3a638cf2f1e420f3c6ab4c6f938a167c55e4a5189c22942636c5a10f0d20e641c865698d7138c5e444b1971e21cc3b68f7309621952633c4c715c1316626784cd11b1314619283be989f011c0534c4d899e131c4784c4b91fa167444e4c49899a131c55c4c478122348a55fcabf0992131c5634abf9616133455f4c458c3a14cc2fe4c43808e03a40534c3f8bee17b461f4b05958213245824c41898e220261fc1cb0ae12bfe2718afe8e331c645ff4c3d8bfe2ec261dc61b0bf930862ca859911311c062ca8c208cdb19b43804c3985da2e6c27e8c359fca0c1251ccc35099a133c46a48bb987228e426888ba9873133426788b4986f13444414c359582134447a47578eae1a6c2aa4c3384a23e42618cadf09922ac2617c5af17fe40745a24b49969207ba616c9b3098e26d2489c5a51225238661684c709962382616cadb099e237a615c5ad049a175259dc59516761f5a614c59d09e5309e5fc83bc969314bc5a44c238822308a348c6910dfd19562d7860d0ca930960d28f86984710ec1de4c218b32262a609c4d31825307e29286071f0d307630e82b698331a1485a4c1788761472609c43b0a2d19be30d836108f50f561ea866f0fad303e3038626981b109c605c5ad0ba9301e02480ae8b8b0cc42e24c0589ce19ac5ff4c018aea160454e4bfb8b2a2fea5fcc0d50186)) (q (ReplayFast.packedGroup 6 0x26f26d3c2e70c561db47b98fed13fe17fc26f8c6f1cd226ca641c285057a05842578bf1816e35ca5e2c0c101aa111e22385d495fb2bf45e28b0297633b2c67a81db1e15122e33180010b42122c32685f10a9e2c7602c816502d2022470580ff1f82013c03a8b1b864a00aa585c5d5084e141c4ffcc831761122e26b85a1000215cc33189ff0f020a1c384828f06220c542a285fb0bde045417382650b862fdc17f8323030605fc2428da709162b1e315876d1ee62dd47f649ff8ae6198c15e8e5b095e168426b8e61098a2d342b989ff02de383c2ff8b8f1b7e1dbc2cc82dd09e527fe4ff8c8317622c745638b1b16160eac2d78f66976317fc5d882dd136927fe4ff89bd1c3e39b480a85df95c6177c5f881e915ed39b633183131d36357c13281fd03e23ba24ffc5ff13fe0b9c7fb8bf309be31bc34b8e6985ba2ec24ffc5ff1cae0bbc4ff8bb105ba0bbc4bb4e61877e14b4192854e9cb7170c1898e5982f209248474e55802600a45fb4e1f85de28326cac94f037e2b9a5a6c269043d00060008b4d09aa387a5a6c00104a62d340da80490cc616847088663010e135c01d80ab018202fc06180e91b2a03e41894b4d8002387c2d0825309ae057c14685fb0bde17e413c82750a9e12bc0258345064636e42448b1f825635ca2efc9b1137a137c16e878b0bbe18345a68b1e9c67198c13482190626389e12081f49c3f168433182531c2302543264beba02a2faa705c029004a3fd481680d31bd3413c03a433186620eea6efc2b7056605fc0944d9d8b7e08847114d1589fe0a9c68a47f985c21fe25e7ccd51df6076c75e400184a6168400080950eb11ac605f8d9c896f1bc41c684b705a51a5e4e285af1385129621d878487b711440818288876f09140e84179849216ea086c59917fd027e20f836a81373bcc3298ef08003027c5e781b103e6043426b8179000215cc12985a10a8e026c1ed86b5076e1ffa04dc09b09ae012404383ef209e1a5c7d880d5083a3ee45a8826f0baa19040898289094a122422784ff0589129606a80d305f61ac2086cbcf009205e404f8573010e16841df8785015602f405f80c301d21a2c2da836b09ea175432485471f1e2d44089810d0512058c08284a51b4f121c23e8488894b01d425282c49b2f09444aa4bcf82f2000404385a10a9e17e43c1c52f1a121e0a3f2c2db05d60c12358c4af1b2d19de13a820489ff09d43f244a584ea12bc2fe861f09ee365a1ffc6531cf10ae61668e26840b0ae41584179813e1684000852d0a9e068c0bc8495011e383c0b782e1171e36fc3b785990d1e07a410243b79c460fbc35a8357078e0ea42c48dbf02dd08be2ff8dbf0b3221ca0bcc09f0b420004296854f0ae6094c27f84d702f21ffc35a41798b42094c04f8027000214b42a7857309fe135c5e783ef076e0cc435884d707de10641ff822f1fea05e406885bb0cee12946cbce771c1639e25e7c5cf0c9a1ffe25783b48d630bdc70f8275095e17f41508e4e8cef12bc23e43ff87fe08ba27fc015004e1e1405580bf01d216d47fa85d50c9208be0b18285179d07b66648f0306ee3c1a04fc0010ae6094c2d081f7014a13fc04f84d50cc21d642f8854f077e08341088e23075201d41ab85d506b60f1c17b867704461c4c2c4829106720e540c6822f210a07b204fc4ff013e021c35885f90a5e06d43c1c28d02261ffc01546b18b4200046ef46879e2a3ccc3298f348b9b365c57144ff800216842968dde89fb1924110cbd5077900062b98000840737a46d341878c3a347c2fe411b85d6173202ec59f040d000602e81f70096094c2d0800101d2173c05583df03d63e2a000c05d03ee1ac42d08783000213543308e230ba9000600084950f06153412985a11c4212bc0af8e23144a249c5268a4b00de16bc67f40018002017408d816f00ba000408d8b9d0a9a151402580871c4212bc0898687058a0a041018253076a0ca4150818682370b842ff8b8f0ef21a1408d8dbf0b3221cc1758bf30ff213f44a7411b8a9a15140258253010e388425787ff02261a1c1da82c50502046c101c02b03420a740c3c2eb1c85046e194811b0c3e2dd2049c32316a100063c1854d00ba07dc358804b04a616840f38b5b03e600a40c38277068a0a1c14684d702b612bc71182c5052240540f880d101aa088427a836b0406024c24a8000840705bc000409385c2094c0478b8f0ede1a3c0008dbf0b32080c128894f05d613fa000c0010126382e3298e56922f0bbc17589169943046c7194afb9c22382a416cafb194220b473d4c75893231d2726c2eb0929390e77f8e9b03f23ba2720c2eb149d38f61758a449c6f0adc714c1090bf9387e3208ff30ba91a1e77d8e9703f23b8204cc03103b21a1a02ec2530132012c02e80e901560f7c0f585a10b9e3e2a153c61f16d90676089802a80bb1e0c0ce854d0a8a0264358804b010e16843ed805d09ae0cec71185d50cc20a9c6d28b5184ee09e401542a78fb6012c04382750e1238842578e0f022600ac0d0829d130a0a961758e5680cf387c25c405d8d62012c5a88345017e030c2da83230baa198427a805d058a12bc7078e4e80bb2d4406080bf05f601d42da86b10e1238840ad84af1c1e381c15282a70c3e019c5ba8f6d1ed2100c02e4d1f84f6347a711c5bf14c21932358c04b0d61387e08d81aa9c27) (q (ReplayFast.packedGroup 6 0xd123ffc27905111cee39d8626888f137c7f143fb8246120404f847e8573048c15b42a79a3e0a9a073c0e7015509ae51785af1461098e2fc85eb0569037e26d851a800f060c17d40018b4200042238007036a15cc10e821f16b609ac41f8263068201dc0da85a1043e135c13183c3043a15cc0fb803d0ffe009415c85d10b9e170c20c80d307f6106c7c58ff50e9a0f041908b9920e60c5c1d982f902e200dc06f483f8002001c0da82630b42151416b803c90471d340bd81648b7316e40fa47ff89ae0fd458e85d28f070ef403a46f78ba22d72370c52f05ad145e11b84f484c7168410e821f0a9e098c29781f482cf187c68840678b6a175201ec21d043e098c0fa40078ae6019c24380070002168401e851702ce05ba28bc6610876372428b416780ce001c2238001092a2e3c3b786f10ded00f60338447000216840b3816f0cc21d642fa8d09184e3ffc03a8317166600f41ad416780ce001c22380010b421b8433087590bea000c6848c271b7e3ffc0b38a6100ea0ea418b8e1f078e2ccc2c4803d19791b8603384470dc11bde0b2813d1c1e36fc0f4876a8dc3125464485ff1c1e0b84439859f0d0f1264556467783d20802033c57300cd04fe4308c8c80cf16840338661088e000409f843b1f423ea419d8bf9209d04fe2d080670cc2001c22380010eb2309c0b380750d162ccc09f850586b600f418b41678b421d642f8854f0cc2388c282875902ce17522efc1e7027a0b52282c5cf166601d4326448b8b3e166451f43f78c362db2033c00700021684245806707f21ad42f885050a9d019e000844700ce26f400383f7022605a2245c067137a122c19d8007088e00042d0854d0bbe0fd42e886768bbf413c06a81ab095e07c434b43f7957e26c452783f712aa09442578c091831122e0008447000e019c4de8fcb0a9a151416b81f307ee12bc34b43f78136177a16bc5a11ca90a961528f3c821b3b4c16b8e8080cf16840038001021a019c2a683f71c3e111c2b98e23095e122c14287e1045a3cb478f8ee11aaa3cd466a86b5079e16245a08a7089170004003816880cf043424580070002168403383f707ea19de35a8167872e1402033c5730916111c000816704ee09d40f982f719422bec03386530243048476a8d3b03fe3a0a0b3c5a1088e15cc003810d0916000468484af051a0a1c3f082c50a02059c2a7852d173e1e0a0b3ce070c3e019c2778b750ced043600380010b42059c086854d07f21ad4282c4170ffd04360b383a7088e18ac3b7901b0de215cc00385a10d0e17d42fc827704f209d435a854f116e176c41187db021a1412343c167000e00042d084af051a044c3f083b50d6a0fe4192904f01a6177e7fa816482cf000400384470bbe0efc0138573091616842578d9d077a0354069841b05f6059a2efc5a11cc1176e0468b1a82cf1a1c7fa816680cf019c2ef85db13111a5e34b8ed71a9607f474746978d2e07e40ff8d408d2f34bc0fd8e848cef3a9c6b281ff1e1d177e315876d1ee6019c2ed89c30d2e37aa2edc4df136914061ad807509fb2fac190448b800e111c00085a1166606ac15c80750ded0c9e05d80c704dd0ae62d085d1209e0ef419d83f8854b3d543298f56835703542454045808a3ffa003c44709aa001c24a847b02dd001e2d0800709ae13f41528447000206ac4d88a4f12aa26f412883270a9a0ae2193c4c51832293a15ccb5918062ff41e78ab4835715cc2d084d509ae001c22384c503560c9c7fb41ab89aa18ac3bc868509ae131432485ad0baa109c3f2862b0eee19d42ff81ab14be140426f8c6f19050a9600384470002168415284d5092a135c262847b137a26c47268d97057111ee5c783ff8ef21a143f242a589ae13141528a4f136225544de82511c820ae617083031f221bf42ed8bbb16b21bc40fe82d0854b192426a84d7098a18ac3bb8675095e0a9415c85ad064f12e44ff84df1c790ae631587770cea17544ff842707fe1402152c42b0b5a2c2a11bc0bf1a35041677a8d4d03fe3a42003c4d709aa13142238b33000e026c08282371fd6044c33b857316a508de2ef84af0ae62ccc78a824d047a3cd4329883e82bb09e46fe4105888e026c003842d09aa1914000827f050a05847fa81050a8e0b1415384af091235ca04dc0d1205d001e22384d71666135437085a10ae6398411e809b0f020a1c384828f1f9603640278345064617ec2f784af0dbe05746dc8489000d026e00084d5088e135c2b9823d1666191411b826f03e202ec05f80c3013508de00084d5088e135c2b9823d1666191406380d101aa08dc04dc4f51b4e05741408115095e0b1404d84890c3e1e0c38b844d08f5026e26a84af0b42135c26287830a5a153c1938b6b054a293c56389ff0136294415c47838b421e0c5fb4da782c22cac1464b338d162cca370c0f10dc108f62da823c8917030c137444780021684331844709aa122a01ed015007a07ec1ab448b8c9a17c458e8da70a9d111e000848b088e198c6d34e1f832207ca6d3c16502d23f0487b4c8385ba21ca2efce0f190605ba223c48b036a135c262848b0cc600042d085df02de383c641831506260a1415e816102f60bfc06080d50492111a641c2dd0bfe068c1268dbf19d207a47c145df89ae13142458663000206c40dc8fff19060c4417384771b4e12bc2b98aeb0bbe) (ReplayFast.packedGroup 6 0x33b47a6400980123c92774c5eb0bf217c47174c138cc2304a75ac65f1d693b9e12281d48e6f126439b8ff09dcb1a6414b42238c26088a771c1911a413b8600085828343072c0d04ed98bc60a5a30ac2730c29051633284d5028a1d4a439c5ff10e53b5e26a851a9dab14945fd4e6d8b4a1c8260bc66109a6305a676cced1eb135663318e6c83f73b946ac81fb1df916160eb818903fe00dc2c246f38b2a16744c746d98a521bca103c2e50122134436c82069a47180453d4d058a6607d2569c1b51c4129d62be80008923126c2498a7483f3348c53c849115a5023e04781f91a093b4624080fd1b713b2e15a82b7048a066275dc2bf0e113ad616182870bde18da68ac2751a293ace7f082969d5b09cc1c6469b8d362fea754c65f05861ff21ffc3ff0c5537be24c862a977f0bac5df4ddd9fae2cd26d0c1651f8205a25fcc65f1b4115962b28bf8897f3fb43c786f10e5212fc169488b85ba0b6c4454b0788362c1a049c0650125338e67283cb19c537563f98dee811f023c0fc8dd503fe3772751c71706d13a6e0098025022d3a6608a81130a1d3a5e02782ae9d2b0f4c1e78f449d27413c1f84407871e1ada1d7c407075d178608185e09b93088c6e48bfa9d23011c5f04e39808e02a2717c71706d938ae5a88de90bf9276617589d8990f167c2cd89c0990b32146438c8b03b238e2643c1dd03ae321a642ce2f190a076c7154cf78b4a33da746c025002206ea745c0431ffd0cce19983be9d0b168c3308f7e957b166c2ca8abc97172e2c587473b85d21cea741cb510519302660486509d0309d414387650366048c0154e7d8ca21a2a583c325209d0ec61d88b0709322b4a73ac4371f412c1e1d88ad895f32be42708b069ce305f47fa475797fe14a43ab4e6f81a20742736c269061d39a667e8cff0ca6337a676c7b1070233b272ac5a90a9d180e72a861b0c052b6e0f4827305de0b74168460395a62b6c24986030c561db4392844a9cc30bb43fc4e5b85ba099a72ac61d140932066408aea8e1f16ac3874e4d8bf217ac1594e3d81d20124055839109ae1d248574e2987be3142324c64902d1388e0bd81609c3f0c8c1b44e198ac62cfa707c06501ae008c1b54199833207421c5c323071515be2b5856f0bf9381e1c786b8988b09ec61f8c4486b310342a983589c0703bc03d4e01833e07d25c4c56903a1041e0838e288d831b047ca4b2986522ca2360c0150d8115862b08b8887170e2c2104cf78b461eca3d8c7b119ce0dec7a947b186e60ddc67b416f82de126c3d84dff850e3fac6fec04d022d35fe24c8ae48d7b1af46bf4df985d60bbc4ee49df85d6277a6f6c46908be17f26b3c2eb05de25c2436ce4f10da3232683c5250aad340e09a81371acd07e668181fd03f2341a681cd0303f6375a16bc4d707dd066e014819b05ae0d2a20ac5710b050f9e07583e70829362e0e882ba907f03bc41f48dd91ba12444624057826e015a67cc60f19f135de2cd89929a330b84171888c9a2f03b403d4cbd89be206a395c4d11561161e2c38d8a897b0eac2cb872b09791fa630087e8997716ac7c54cab9a2e37e40a88d76818b031c06282fa971b021c0458b8c993f054468c4c558fee0c9a5d3cba71b09314e62a8c9f18a607e462b4c9f83f607f464f4c9d9956162465d4c5598aa32740ff8cbc9bd717bc14347878b4a1e1a6edc59709a213ca626c21d01d202a2584cc4d11f2132c5844d9f85d6367c3f24dd381f60c526e4c67d0ea1369e2928b849aaf16546ab473b8c161cea6cec49915cd365e30e82ba97f7184c5fd4be785b60ba47b7830303ce2f9a6b2cded1b71355612285b28cef0b7433b42a98bfa15c40cc82a89a9b329c1be8e9e8553091415481ce9a97011c0574d41896a400457dc277050d0d4e1c08f04854f0a9c015425785de182c1118b65171d088e0df8afa82db05b40b88dd2834f190c10c850080630384111818b006207e40ee825706a6069a5e4c4df179134ee26a814681cf00fc07349af879e07f44d74d1d9bd20c9403a4d0985de09cc16846bd9a1234722c2c6bd0b0a069a38ac43b0e2934be2f68e1893bf0bbc4ef4799881a1e62690c24303e9346e209836e9a23380c0a88d209a1305446ff4cd583b6376a5d0cba1119d33462e38520995b0eac46741ef833e07ba650c6650625320e23382f898fb09cc16946d381de1b4a637c65d0a4108fe4558883037e23da0cbc197047e073a614c0c11f49309e0c28c0984ea0af402682888387070c5a9854e8c8f191c10c4c038b4a08625fec0fd02552fe612381d497ef05fc0964be985c62fa25f5c5fb0bde11fa5ddc2ef14312e7e334879296df16b44894b6d857a3faa5b5c2df09e529462ff82df09a221ca328c2bd0e1114ee29386510cd6294429d4b4184d22cd63318312963b3ec463e4b1b80a2176a426c61116de3f8a421c061108621340988dd2839340840e44835906a1f92585c4cd09e52066002881895f709cc14b48559082138426f8854958f001455fc4e110311fc627087f0955b32b42a98cd08943128459a4a5f8b2a1cfc80d89db14a316340d181e7043128be30e882893ff0294700458b8b2a162a2c6c5950b191f5e33287c0836f16ac0db43f38b2a1f5a1f8c3f30c960fc2133c60118510986133826101ad137626484dc916f013c7e58116907f010403b4345809e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7425182fc801b02f400e865f003200342e7886b022e135400d45cf88a6173a2ecc3771d85173e00e811d158e2102205c48710ce007416180bc85fb02f400e865f0c6e17bc05e801d0cbe0a2400d864b1e15007600e87ca852b169c163426f85de111a109c0bd0353199418a401d803a20da067c4db180501962cb8ba480c33a9c67e81d91d9d01663318772803702f402c800d0036193418a821304dd017e0eb8cc8807701940308456803b0074420803b00be121c4278def0eee19d43be883a819b168c3a4405f803a018402f80cf076203346b940cf803a102a066c841019e032c02f83b109ee219c14282fd16ee0a545d487f119f900ee00e80bd00c2017c15e88290c3e12a4436401d817a0164332801d0f1202f406680cb0032003426a811716da0bfc5a0401d8afa007400c85cf087e134c3e3849d0a12121c00684d5022e033c1dd803b019634ec26280bd003606ec1a586511596176465586590fc61f7c0d488428cb30b940d28c3d10e117663df879d0f6a1e846c987ba8b9f016405e86650c9a1dcc2e4800d003606ec2e74459822e0a3217ec06300c2017c6b9828519090a5605e806100be0c245bb8d73050a2ea463f829519bd09be3b981ba83bb0ddc73241a980ca01845d384590fe502f617e81dd0c6a02f40d48577173906a617e81dd0c6a1f2c05e867705ce121c002880300b218ac3bb87790cea1a143fc87ef05c606a4137885307da21043be881a84df15dc05e41a9817a15dc3ed40bd90060bac17e81dd0c6a02f4162827500c601840d482bb0c3e217c43a860d10061f9437d8f730cb2138c43441a9819a032c17d40bd8c0a07742438803017a093416d85d8817b1f2c0ee84871006018c02f80bd190a068c0d487ef05d6200a0d4c1a9100618ec17187b9183e1ed205ec2fd03ba18d40318059017a0fb424382c504ea200c03084a90c3e0aec17382db0fdd02f63e581a9019a02f4031805f001a006c13781bb190906a617e87cb03ba18d42438005100615f441288210c561de434281a9216a1f6a0d4c80305fa077431a80050afa2094243862b0ef21a143e5806300be06d4642824d060e0b8c0d488528f4f1a143fc41dd85fa018402f87a703ba20461428d728f4f0bf440981dd83ba1f2c2e7c06300be32120eec5cf03ba17442be806909a6373a2e7c1dd1082173c24c8581109d173e3e5806100be173a0eec7cb00c2017c0ee8b5f0b9f32646b98b7710222ea20eec00500b2032c05e8019001a207c0ee85cf0ba20fb43d3852109a634ec05481171066161a0eec1dd0f960bf4031805f190a204e142883283bb017c64c87cb05fa211c4fe813103ba204c1428da283bb1f2c17e806303ba076c73f82851b3127f6031806119aa378a423c7cb108e076c5c04847826a04dc17e806110260a146b4481f8f96200c06680bd00c2017c13787db04a2322c6e181351c89204e3e58063102604d474781d91d6d204e03180611bae07646ec408f98a61a5c09a808e90230a1417e4481857617ec24041a9800a209402c84af09aa198474287731022207c40981a89067018402f88279a0631cc0998c6483bb018c02f81dd03ae32e23f6c1dd03ae32ba3f5c0a50b56087a3e3c57d1b9d0bf640180cd0196018c030805f10da38ec41984870f8e1fac17e87ec8fd7018c03082b1145e0b9c3f588468f8f1f1c42747eb8aa63fda17ec2fd05da391a3e3cb9110060334065858105fa1fac2ba82ed000a018c41089fd0f8d1fae2c087ea9027209c4094f0b80b20064006877f022d3626330843f0ba9349e251811c8d03132c5b5467780c6018416282751b2d103e0ee8cb8869b0d342c541519a4e05446c444098d0219da201c403081e10247b14c2998523a2a247c48f149d3c2635884009beb187c240885d0be617ec1534c29831e15dc6144dd58c022bc2685c2db1de50a9e0b382a68fe71fcc6ea8d0b07a637d273ac5ab1ce93bbe04180851ddd3c1e17682e30d5930a60218c289e03108c27c4c299852074261bc4cd186d3bee22285d49de717fc84a4d359a6a3e9a778c4d111891c160bf870501353b5e816816098eb3fac17b448d88a631d42468a9a87df05f420d8ff5004e413a1ecc3f507b20fba759cea30ae138f630684df0cb1355e759830498fb25b41fc42d583ce0b52375c2e90dd637da5b8cc7d16e237da5d7c6011aad1bbe378872905a617947bd466d85d21bba0a9c66d02a51abe24c8153175e1aba71bc2eb1a7d35ae26f84be98d3126c4624bc198d204d46b5423b85f608ec5e04d3f860a429c5c7410f8246043a69ac09f10b912fe0a084cb097d30d61768c3483170bac69a4189831606247574d3585de2282696c55d0e0531f61748c7c8cff17e476540dd8b2a2ba2059c0dd01650f462fc85708793292c2d78a4c81330bac33f400b8b3e166c2cb800b07a20f2469f8d5d18c234d469682310131042e085814a9c670bbc7f146d98c1a1b6233bc5990ced300e3328ed687cf142c1f34505a07a141238ac5a30e292d361348c02907f16945a6439f873e20fa258c5ff096136ee2d28e329b5709f471b4ced8b4a00f2546c65d1b55112e307844a892312446dd44318b4610c2541ca8309c22a32675c04d1fcd33961088e3c99c305ec59747b199c21ec41be837906ea3392670cced19c20e0c1bf8cea99c33d2c1c28ce099db) (ReplayFast.packedGroup 6 0xb7c450489d913a22d41728982913b0b84171888e9007200c4c782e5117d200e17082e3113917b62f688029a6b186c2fc8d350f410d1619483449a9f0bac7064d3586ca15c2695cfc5160e1212259ca030996229a169c5ff0c4a1dbc378838d05a60b4425981e912f1349e24385210761319e6958ae498b3319c57448f998b223e42688ac49a4b135438f80ff02c9347e47a82e51391226616e82df1131346616d82df117934564a784cd127919be26d866e8b6308442d84c9f89322812624c4cb1555304647384d1156530161f682c518212c5e5f18b1696a316945a88b4c961735e464f8dfa955f2abc2648adc96030b6c5854af995f2137c5804b0598922c12541ca8311c51cae39588e491370b7416f889a90f3301443c82e110ed221643e8597110911660148027002a06ec22c4d05940a13344fb4ceb8e0a0c440c1848499c7009c2268db899c317ec6b24cd5850e0a3c08a87a0995f060c0bf847c8f7f030405f80c305fe1efa4b8c2db05ba25c261cccaf099e13444fd4c378c7a30e250fcc371282133c43e47018e0226124beca1f12f616544be4a1f8b32167450f470195b62932379c6f30e02299a625c28719aa0a22610cc21189533567468dfc8ffb09dc3fe4cbd802a029a657c8a5099a22aa47ccc5911f1322e6ba89b70b322bba63fc9f709a2229a639ca3b09a222f2632cb510431264e63289930b2e267a632c5990b3e29c2083c1071336166454f4c3b81d62fd260ac5050625262e4c58adb14cd301617282e31205300e48b865692cb2594442844712c12fde16f82dd10ed2ea617b8df91e292e465ad8b908203040408b4ac7958e2b9a5d2c93d09a221fa5cec5a91c392d9e2f585f90be217dc76580fd025203440bf8b669723074411c8218970b0f2c4984b81954616644ce4b77933201d25b3c52f03a239325afc07318290fee30f83fa96a32fd410d4b2f8cee14b43da4b298a5a34d256ac49315a92c6e2cb83ab18092c2e16e898a9593131c56f4ac7899a2ac255fc59b1615222e16f888a952f00a400a81ba950b0f2c5644a8389a22aba517c275057a194461382b293fb0af46ac485590aa0ada4ccc1eb0a0922ce219844301ad21d68568a5c90e3090468248678026219a435c04f051921a6746845090cf06cc146804719d9217e1448d6f0e11215613a829f207204a2109c85504262a7a26ecddb09ba237a42dc5f70ad6121242ac2130b2e29b2429c605098e137c7e7484f81fe052a002cdff1d36048c00242078b3e081a423c0fd056d211617980d69087178461d4831889a14c240cc84311891bbe7788a68888f0b7c177844709be0504377878e8f87033c54044bf85ce2d02067c819019e1f0c46284bf05de29e453b82df1ad512fe4628a7b090e29dc16f82ef0bfe12fc41884db0b36304c53447c39032033c3e188c49087133c53c47c38c561dbc37882df0f86050453b484185ca099a40cc0cf0bfe1dec45189ef10322dac419c59513e505d633081748c07166c43941758876037e2698520819f033c0b780df019e279c315876d1ee620cc25782ef1fee16b41398b67023205d426d862b0eee19d43b68f730ede125430182ef088e349472d85071332109c48946038c1617fc54c85270b5e3ab454b84490c0611fa419c2ef152a111c547453b8b2a14ea067c0df13ce0bbc4198487019d20ce53d82ef04e6182c0ba862b09b61dbc3b687d718061cfc37382970da624cc53f8c25177a26540eb826906b60fb224aca8309be138c54240df93ce037c24a816f07fd125624a8a2b02ea137c51440df93ce20cc26a8a2507fe121c61a866101bd20ee05284d702c91c6e26f871a906f137c61a48318282132c41841458dea051460140cf819e2fca414c829118920ce16d8a249053132c53b482585d60bbc4ea419f833e07ca410c6011709207e38b84049037069460f48199146132c4f543cf83b238c21e5c3cf10320f2c1e28d4e90333c6c1e98d50801b003442283c507a6317a1e7cd531e560f3c78e47858f0a1482174c2e90dca1852164ce130591204e00c82ba900717dc2fd8eb28ffb3a6c14647f381d202b2002c0051be90a9e00282a68fe3001467547e3800a33820a2c00502891f7e0028e828fb7001474045e1800a1782287c0050a1d14c600285308f97001474c47c7800a38aa3dfc0051bb91eee0028b288f73001458d4187800a061a3a1c0050e85098600282608bb700142ed47b5800a34523d0c00516a11e760028d1e8e8f00145974741800a1d02396c0050e591b4600286d08df700147eb4677800a3e3a32cc0051f25035e00280d68057001401545cf8e962fea250c2e3060d102e68c88b305ca2602204c2db05be22ca17ec59d1aed084e2cd859514e1067614f8bf6823b16ac4c341078b3a16544cf40bd817a2ef2065c5ab014a087205ec4090e8d018e16e82db130100ee2d18fa0803b001408a819c803703f40944019820e04a2006cce318b5001606580bd003a00141618b910426286c3a94005803a047426d800509422152002c005003a02f4161800d050e047426d803b157e2102006c0bd003a0b0c00e800d0032006c12c88188037001400e811d108232f400cc01d1722003400e840b0032128c69380bd003a197c3fe8854803302f400e865f0ffa15e4031885b1d790036006801910820074270811c8033)) (q (ReplayFast.packedGroup 6 0x11641a44d619a820b0c18484ab09221f1c3fe8651096a170c3e18da503e60f446b08d91851a09e458f4d618b0612ac3d885670aba10bc2488d53076a0a040808ea3008e107c1f88e6917a62d3c4848e9d1dda07f46b04bd397a607641c08e9c87a30f443e386510ffa198c2e88313165a35040ce82c3095612441da86b51b4a07cc6c883e3116e35ca6c8c4ab09220ed435a85d10b8e153c2fc828d07c237221e8cd410cc61744189819d058612ac2488da507a236446eac2811ae50f466a082c30b061f1c32887fd0cc617441898b2d0b8237542f783d09bab350416187c70ca236943fe81f30cc617441898b2d095612441da86b5051a0f846ea4dd7809e0d226eac5d11b931a5c64289089a831f1c3288663062a0c44143828f13ba17242e185d11a8217d42f785f90dae1e043268015008e372475a85830ae2373e53283689b9312ac253857512ca134c1df8009079629a26d2c7c70ffa36ea3e3ce8b0f8d364635c841306de15cc22c4b3f8ae62cfa5f0c7b10f851ffe31081008f8f1ffc6c882c3095612443e38663062606746b9435386a63c321f5c5a50cc61f0c71383eb04362f843d8856312252f8602a8be08f8f1ffc16181571b222db41348309095612443e38011163d1f1e24884ab1ae604ac0968109004e3a3406985730a8e18843e347ff9b221ffc09f4d91850a0a0c3ff87d5189615ec255886c8b9710ec2e581c51a1e07aa6a9cd53197135de1f1834298c3346c6308e069aeb01340c985fd0fe214b40dd4d539d8a0e047664d3b8a9a3412698c46702f634ec3a44d0d9cf634c40fe8eaa92cb29941b7492192ca2482653cca7196e0de46594ca786fa0e147634c5b837e29ba5e7cbcf126508c66538cb8845708ac11982311dd517662ec8c5a9a0b36441a44cbd87f20ef265ac027002a045a371c6e303b6329e76283771d911ffe3ff8275146d215613a861d05660bcc13a861d10a9328e2b187b0993b1c5c7dc8ea298c3159c38b47b98f720c940d8834898bb329465383731945316e62d8cb6869b0d345de4c5b99620dcc65943eb86863e741f5879a8bb317641c0837b1d8117662ec8ec69893316c630837318b9162665f8cff0b1233d260dc36f0f612f6e64e8cb4979b0e041bb8df2976b013c028828e82af0af40ab4ae987660d741b98394801300245748bcd19a52e6e3f08e8b051d2dee161865104ea186417882f31696215259dc9490756258a593c1e913792ba65da8373199d299606a908e946f0a1c144804d1f4527fe2b582b693c30f2c53847d382821f4a415c82b036a27766a9828e916b157c1db482996f632623f7c49b105112c6258893e8e2b1c547d88c1689bb18f426e8c4911a50f562ca83d48b171fbc51b84cb11690fce39f901b07e634342c5498b95ba132c471495b887605cc60948839106132c4ad4187964e143c0c348ab9156132c50749718116021c10e492b8a4e2cec6bb8bbc91cf16bc5fd44dd8b2e137245fc5971475228619b8a248fdf134426488b88fbf17e413c82770a9e0cec1a0802a8967094c06c821e88b732f41f843cf835a1f7a169c5d11d22087a034c3cf14160f3c0348a4d08b6239a034c3cf05a6126c53f849900d22ba21e7c3cf05a6126c3f789d713ce12cc2ca857d140d12ce45382e3096621ca3f7c2d309360f3c4f383cf05a6327c034c48700d119be311857d092118a6162882a88b70b8c39d406989aa01a21e7c9ff0c460b4c2438a43117e0f3c2be8a48879f182c313876f0bfe149c7068ead0f6e2fcc224866f07910b4e16983cf07fe27821e7c3cf17360b6c1e7ca4d05a724ac31587790d0a0f3c169891b08b609443fc84a10315116e1e7862905a624ac6ba8d670fdd0b4e31483cf0c460b1448d862305a629d44be42d38c4629d4169845b140d0b4e4bd852717b6068c4b88287187a359c138860505a518a631182c50c52262c1e7862911420b6c2598c3d0b2a281a450c3cf0c52188c162898b13ba165425988a1187918a63118a750c511d8600084390ec118a649583cf0c460b142d28a65183618ec2ca8a191bf218a260dca070c561dbc80d873f0a4e2f6c1f981a3066a032c68282db187924ae1e789d6903b3a2c3f08e208e03094c3f08168879f207431182c5079e24ac4c5860b0e0218925d4c1bf0db1262e0da8dc892570f3c31180010afa0f3e1e7892b1492182c31287790d0a34646fc830492572074495470f8fce176c387492b8c160f3c312876f0de2262c31182c50b4a24ac532c759183617d411683a31b4924ae1e78623058a24ac3118ba904ae12bc2bb8a64879f20741e74dc99c420a1c13b8ced008e1b5a1e7c60b0c4a0f3c380c76f0de21c021e7c623058a182c312876f0e7e2ef40d18da504e209dc67680b5124e0bdc30586250eda1b9c1778297079e333260dcc1b07d916360f485af0b19133655984cd15d136de51a83ab1489368e2cb89829b3317bc6704d7783460cd40654d7585c60b844444b298a562ca242dc5eb10b50ba616d82e8819f188c0674b7185b62dc26b7c6611df5066e0c7819a9ad719946db403b887600ea6b4c5ff1ba900fe322803f008205a26b2c6131b911d5e2d7875693ff0b6c39d479984ea37fa0cdc013033512f626484bc8b1f08cc3cc40cb8196163c4ff4d53809e1b5a3ffcbfd0ffe04aa6a8c2df111122fe24d8a249143) (ReplayFast.packedGroup 6 0x168433288b70a9e17dc2f885eb0a5a2f743b984830a12108418990cd09090a960f6819d0cca0af402c85730b420b242a788b7051a17bc670838b071217520f6c19d05860af43fe81ed1d0a10ec2fa90110b061f0c14685630b722ba412f8dd883db1ff40ce82a503da0a342fd85f50bde17e413c8bdd0586160c33282bd00b20c4c0fe80f50a02192c20a84630a3914065ee87210906142482c41ed833a0a941618583057a01643fe87c30aa20a041a1866502ae0c4c0fe8a651b76389c22c83bb0a022f740f685d50c96147423184ed0bb20bfc0608e390ace1f1c2c28bd88acf0d0c2b341ed8a021f0c2c183430ab6158c42185d9008e07b41a187c30acf2d3c4848bd918a50a9615e8059054a0a342f78ce104f20d0c3fe819d02ae0b0c2c185630ad234d40298665062603d45f584ed05fe03046dd80ac87ab37144de403199ce3c1474e80311dd90a961a182c3057a01642c1861b054a17cc1ae832106b63b445a781d70ad20ce2152c19d0cca0a943258cd0854b0b0c0ce87fd057a328459682a5081e389c6dd87c3093601bc4de8d4b18a50a965a7819d0e42131416187fd1b762b2c5fb8873110e25ac4b18915129225bc04883ab07a90676161819d054a12bc0b787fd076a198c2d3864d058612bc0ab82bd00b215cc164854f067616f41a083e30f4200ac2ea828d01fa11f43518312859317dc2fc85eb0a5a2ca414682c91da10a9633182bd00b2159c14685ef058606742578ce10bea0a942dec5a30e920f8c1c585d48acf198c152841f809e045c187c02706910a9618982c3095e05bc15e87fd03fa06742d1840f076a160c3e182a519461752152c055107e405434b8908833b0b0c25782c3033a0a3413c816f166a085607a8d72833b198c16184af06260af43fe81fd058605bc45b90cd00b2318c59481938b42153a0a6c65105fd016602c819d0fc23ffc03d8253002203b43248ed7062501660a684ab0af601640ce814d09560b0c5da84a706860d240d48d6d064a07aa0a6c059033a053433182c30c6e15ec2f48d6d068505360a6819d00020164331849106860ed4393414d80b2067426b80010685016602c8663032612ac1618575094e06a43a98b7b0b9601ac0c1903317bd01663318193033a0a940a281f9076a19342e4830f042a01642ba8fe912c9016610a8663054a064c0ce814503f20ed432685c9061e1e2402c814d0ace3fac20f4567842a198c1528193033a05140fc83b50c9a1724187814d0f12016408a8855083f2a5c6e742158cc60a940c9819d028a07e41da864d0b921ad43c48059029a1ec420f85751fd21acc10a441f8f622cfc3e142a5829a198c0c9819d057a0b0c000858309220ed432687890d6a17242de85a3152e1f0c3d8856906d2354c20f8a651cd20d4c0ed8b4f054905363318193033a0c043288eb5092200041da864d0d6a17242de85a30f8603863d885830aa215a42078d53169e3a746738f571e0a1b1411980e10299064e0ce84d5094e064c0ce84518af600020c9c6f7033a13540fc866303263fac14485ef0c6e1f0c3cf8b5c83271bdc318819d09aa19143318113022a0c543ea85d1152e06ec228819310d2159c1b6486989de1ec424a8e508def18c432282c304fe160c37b8bcf0f6215742b385630bfa1c5c48988688def0af40ce84d709aa08dc0968631050a07e46b946319d6a19440ce84d503f2198c31887c30dee0c52318c651033a13540fc86311b21318e2078c5d969e397a154c5f90bde17ec32282a9062518c675a858302ae19440ce864502261f2c1408c5d0f861ec42b387170c6131760af883f09aa07e426b86630b8217441898d0f0f86405434b858912112f3e16182bd0f8507b63e3802d03b60dec0f647c798ba075c3e34bcd9262241449d887b09a226be17288728b1301bc6738cbf0b1233d463189af19512ee665581d916152de6037800c8b0b17641bb83811ac600b40f68e9f1eba16143624b6599b60dcc66e4855830a215220ac5bd08290f7663c8bcd07b9256e2d1895a967f309c42ac8550b0529c633285cb062924e67fe8b53061d0f761ee8c7a8f3f198c3cf489386a231c453847ff8aa629ba3e3ccc703da0dcc662462199660dd465846158c2a32dc1c18ec28c2b0e141bf8cb087a3198c745807b0ca2030405f826d177108560fc8bce83e70b0c32f8314833b1f1c0ce8253107e1ff4328866317361f8403d82c3051a02fc13684ab092208540f983130b0e1a5c173889f1112224c305862516ca18520fec4b5165a0c4a0cec3d11a820b0c25584911b4a1f1c3fe86510cc607cc6b085a10ae6074c0fe83130906067459f86210ffe103c48c8939126a24140f4811f1bc1103e2078b791952076c747440f9d6e103c73f47ff876a1ec42a28d73009e04020fecd41058612ac24887c70ca236446a082c3095612441da8d6104da1f1c3288da507a21ff40f985a10ae607f42a2804f0ffd313e6548ea506f63a820fec7fd03a61244255854f0bf23ba414687b11266375471a8c4f1a6e076463181fd197d34de73f8d3703fa3aba6eac9731342095c4ce4d6187a2350416184ab092236943e386510cc6160c3e18d61062606746ea8dd91ae537563318313033a0b0c2558491076a1f1c32887b10ace29946ea8ea29ac3350416184ab092236943e386511ac236446ecc281009e))) (q (q (ReplayFast.packedGroup 6 0x3474583841d028503ce2e88ae880bb3f146dc80271639012e5ca8027077d003611c85b28017015c0ab82c3057a0164005827f050a0e4400681b90362153433d85d100960a541f884af02de10643d889331ae602dc2c388cd1146095c468404b80ae0b0c02c8157001609fc00681b1037219ec2e885470a9a06d415e82850346093402584871bda263409882a500ba2334451880d11a1017602e862b150101763b787750d1e1b340ef80f307160b94048805c81e726740df89728097015c02c81570ba2012c200806d89da13ac37d404b8016003402b854b09b21c2a006c057057a002c800828504fe0b0c02c858304d217242e187491d1a012c74284af02de00342fb8bad08e635ca025c2691d1a170c2e885830c3640041c8804b08de15c43e18487068e13147468333029607b43248b7911aa236444788db1b262292025c00d0bee08fc5d6400d8c3617f42ae8db88017015c16182bd00b2012c005828d00da0a54257800c80db0b0c02c82bd00ae0c24025800b051a17ec2f78277061607f40b584af031215240e2870b098a14240858335090e15cc13485c30f462cf462880f317060eb40d386050c4a1dd4333813b069e11ac1c3806d114504ee242811907d503ce09d82a5132606040798bb90592233412b88a2827701bc09d8b7307590fae5c183ad0a02069e47f8901034e22c21d6cbf70c62221a0c4c5f9032505ae02b82bd00160a34025800d00b101b646488c317422232006c5ef19c209e42b9806d06461c0c04f80d3024e2faa005c04b00ae0c2c16182bd02221ff40fe800b052a12bc0b78c990ace25544a7894d0d5e21fa005c05706120b0c185804b02d6121c45b82bd0ffa07f4088857304d209942e485d10b861dcc1368b490a9e1314056884f0a460ccc006800b054a264c0c080f303120b2655289f5152608ae30981bf0b71062630286250eea19a40c488e713cd062644d8c3c8017121c0378bf7031204ec0058c3d1ca6085659d896e82772fdc0c4800b187a0bbc491400d8a9e0ccc243800d031204ec5668a01159e069e0df8bda8277181409d418997ee25144a38907129216642584181854a2794539825714dd05ae025805900ae22dc15e806d8ae61724164854e8097015c184815705860af402c85830aa2186c13482650b9217442e1874904da131410a828d0bf617e413c8277167a1f0c2d985711a6a0d9c37d816b07d63a14257816f02163f1464c806d0096161c61081a680db3bbc6a9822b17a624846da81891ae601b40c083ad0d96100c1fe8f6a87d702b41a18052834f01bc5fb81a6842b015c16185c30ba209a42c180590c36055c15e828109060fac74284af0ffa3a5c22c82150bee17842b8804706ce3a4a2b3ce3503b238fa2b0cf4707023cf2241ce9b09690fae02b82c304d20a042e48749098a170c2e8858300b20af41f58487068611bc3e182c309f62b2c0378bf7187a2552237c55d1bd90fae140861b042a17dc2b8823f89b211bc20042158c363f0c768419d80a2341202bc19d057a0fac0dc81b500ae190418985d9200a029a02bc3eb00ae0b0c02c8157033a09fc0dc81b10cf6198c15e8285052a05bc2a684af0a9606d418982150906092435185b5014e0fc420c8bd50df211f210ac66306261acc257842700aa326410a80270e2632bc81a8587047e232c4688853119108fe2c382310dc608fc2e5885311010fae04a82c30cc60c4c02b8e8502de12bc2c1819d050a0af410a802500220fac74640f3954627cc12b8aa6815f02bc5b2837707023d02057cf3b19b20dec79c405780b2055c0ce827f01e606e40d881b5015e176433d82bd0b0a19941899003050a0b0c2a6854b00ae3964241438b98b6279202bc6650442176418985c1086a2f74288838b016e03d401387130ac20a946ea8567118a015c5d38b0b1a02363c2a9809114dd159e2c38bb1118632b4464456183da158424d88e88ac307b464c86e310fd0e2e23e836b004e052c6b9838b1a062e0c462455b87062e0a079c19d00b216141a18665062609fc0ab82c3057a160c07981ad036616942b384830ab6158c1ee8ae90f8503ce16182bd0f860674603858501e60b0c2ec8bdd0cca0c4c74680f50b06016413f8285068640b42b0851d08c607b443f806f09f515862ec8bdd0ac2117c09840f38586160c02c819d04fe1614332831302ae03cc0d681b30ace3e5c2de4567888a389c5a840f3833a16143328313050a055c60385670dee148420080f30c961b4424146f7833a301c2c2866506263a3407a82c3050a0af480185c71a621f0c1c5c49b12aa0e2c5c188e88d8b06c433dc52b07b919265fb85cb0c63221461e45d98c8230522e5c93b03da221a2dec9130ab60f722b0c64b0c8a1584241458585861614257816f076a198c26c87728b730eac3ab4585833a0a141618663062612bc0b783b50ace13643c445679d1a0852280c62b0eee19ec09c41ed974e2e0c1bb8d1103d90f761fb8831005504c61ee84fb026207b21c5c38b026237040ed8dc2871735f40ed8d78854b24145e6859f126107b66c183771b09069e61e8886833b01640ce81ed054a0a542d385f30bd217c42fa87fd0a9e0a341a0811701fa34ac03a8e27034d0a960f6819d054a199402c85a10a020a342fd85f50bde17e413c8bdd0ee6153c241850907160c4c07a84848a03) (ReplayFast.packedGroup 6 0x1f3c1bb858e828703840a141dd89f62f641c081dc847f2a9c53983ab152507fe16d84f30ada1bf43418be6826b323c09a8dc683fb359c6948e3503fe39120f9ce5f1ce60e0464c40bd817a22ea0d3c4410a41012e0f981a7009507ce79c8cd906fa3cf20d3c38306ea336a0c4cbcb03123cec1bc8f3883130dd41bf8f40815702ac0b44093991a024c72440ab815602fc7fa418195ee16bc57a416b964e2bda0abc6110cae3b943c8414d85de27620a2c14506f20e14678414599f60df47ae414385c6227a09dc2fd14da167c4cd4131989a0862085c10b15e1049e57184cb11d1042e19b8ab481c30b9417088c0817b0bb461c409386ee392a02cc56119bd015e3008bc28097337c1bb8f42806317bc2fd9046803f17d4006ce8b0fc20a32002c3d10009002e7008216800b02540028451001600343ea86511812007c3318005001a2db408980590c3e09d46048651001600c45b181851aea118415b403180b2003430f8663000a2db408982751812194400581bb030a35d42c182b708e630fc2e18314803f00840dd400d800a002c02c800d028a06a43a9801f206613b43eb805703d5007e0028059001a002c37a804b03510036006801f0af6002c3ea800d0bea002c00f828710c617a42f98a970aea01640f98bf914ca050a00fc4af0061003600587d5000a1144070800d002e2a5c002800b003e0a2400e8195022a341429c826500b2198c2e885c30b920c447c58ce5077e0bfc0c1809314f2224c1e584df14d5024e0498b6302de2d72049cded0011007e006800b000a005c1418a970f4201240498663003d024e33186fb1c460c42006c24d002e00140058059051e0a1c66a81150bf617bc13b8b3d0cc60994136800d0216024c1b183650656383c188817902f633dc7c586b7015602f44ca8b8513c236cc0d28a7a817b39245a780bd024e0f2c4d54127866e268a05ec0bd150a049c0df8d0c824f0f2c4fb40bd866e069405e8ab28217198c0d3801f94ca0c42002c095000a1994005831502160014332800b00b20c44179861f04ea30245b686510f32040451b801f056e2d4c295885b030213ac130410b800a19940058315000a199409d8131037201640058269002e0c44742814d0d8a286c0058289037201640028269022e009c45b81270fe6096406984ed07760dac23e8a710012042a0a6c00b04d2049c141813e824f28dc3828279024d04ee13480050262002c332831118960a0c50d8705027d04c602c800b000a09a400b866506223a141328259051e0a1c0a68a650bf617bc67580930dae00540a185730f8604c40378c8c82632d3c7244005801608b400240f38c8a190c03a8d1d197900160058059000a185c0798b6d181209d474d8101146e098c45a82b681e70014079800b0faa04c40f980590c2e15ec62585fb0aea08a413685d102ae069c0a18fc508b504c65da8d3b13b900160058059026219445b68c09027606d43e485830c3e05ac002413b80b204c46048b6d001604ea0c0c275189504c60058663062a0624079800b04d2005c098841903020a3c1448391012607c62e883f0830304c413480f30312310c0c0804d0ba2106469d83f0830309a40988189002e03cc2d1800b050e17e4049854f0b0504c613480170cc60624005805906ce1bec3828181051204c41884181801609a400b818900b2186c0798c43030201641b2836704d2005c14380930ba23a4a0c4c00b0cc6062418a41df8a9a160a0d3c2690cc633ac37d41898016016433184af062232bc50d41818506312c14186591aea17f407e84af165105ae13a8101146e27fa0abca6517f1050e13486630df60dac675413b84ea187c2578a3718962ca4080400584ea12bc0024131830612bc5f540f381c213640794093976a024a085c3cb030103ce2e4874881c3198c005831480db01b430a81db19a60dfc667406d80da03841c183851e050386664837f198901b61a98cca80af3f1432285e90be614348128485016e0592018c16f0769002e04a800b006200ee26b80cc8063002c1618001068600c4005815700b200ec025c4d50ba601b43eb403b80620af4161800b095e05bc01d828504ca17246728bf102c100ee01882bd05860164257816f04da099401d828d0f8617ec2f785b319c21adc6a98c9917a6317201dc28100b2002c16184af0062055c15e826904ca045408985830ba21f2c29883dd0f861ec42b481f10da900c6005803105860002018c343057a002c01882c300b212bc65086650076135428e845d08ca35540c184631ba2055c1f687bf0f66160c20a902d16561f2c127403b8586002c0188b37095d00c633183130586198c0188583001635ac0b782bd060200ec2b185d51226192c3e180e1050a3a34816816280770b0c15e8be08063002c0188ca11ba211141f68cf7205a00442528d248063198c189803b00160b0c02c86b50b0617042e380310ad2101c2ae80eb009609fc14283f71dad012e161816f18c500c6331800b057a01641548031050a400c5d6885d16fe02dc1f3816080630b0c0b782bd06020a341f0821f202a1f0c0188589169d00ee16182bd00b2104419885830c360eec1dc80271b71002e16182bd00b2015c1858309001617cc2f4864500ea012c02e80f300762c1c1eb9104807717c4321854f072200ec25740f380ea3f1416587c301e6)) (q (ReplayFast.packedGroup 6 0x106c49f41598eee19d43ba86690c7214945fd85ad1226109c283414393f6095c56140bd8a6e04c40d180cf01b60d940ac889d028609b461c80bd11762e3c61b87790f4e26a20a1c537019e050a0bec131034621bc47c41598a6e14d406780db02b205f409881a310e6307c1e7417d819e036c2ce82a9111e05f439b41598262068c31d8c1f02b10d9643e8a1f120e16244d740cf86ca04c431181a30b36307c5c7876f0e7e150419b80cf058a15dc17b89df1c8d0d9606d8364879b15dc588824116310d9600285770b3604c40d18b8f183e1db47b98a5111ee22bc13788ee81b7036c0344143913a050c39d858e85cb2dac46b4159935a0b9446b40db800a036c09881a302b215dc60f8ab082b3001421f830b1595036e03481590c1600142cd81310346307c06d85270aee2bca0acc005026215dc0d186050b36036c60f8527144104c600b809906ca04c423d8a3a8263056404c8365002e2a0c0984159802e01a413a83cd06ca026431d85930c72165c56588fd171e0a343b7877902221a3434284a107ce05621e6c365002e02646398a670b2e04c668c8872807b04c401e436586ca005c3444365879a005c439858b06ca34fa1e6c595079a005c71b8a3e879b005c30184c909a2166c5c7876f0e7e304420383650f7a0f3461786ef0aee23ba203cdcd18210f3e56184cf11ad0bfe19b8a7c84f7004c1e7427784ea36620d0c5330341071e7d280430bea071a0a9c2df02a509961b8848e82fb05f413b826509be272213bc2a90b36137c4d3417d8b3a099426f817c8483126420d416d922616b429d4017800a005c2d2866304d209ec2ea843f0f9220fc5a682690cc6169400286510baa03ac219840707420e7422d8277051a057c0ad878916820be41ad908704820bfc37c8caf0d4205b222dc83f01d602a40098dba88372f24606885287f716b43db427784ee36ea1a3c57711f50c2e489827b8b5a12fc215426d868e3bca00bc651002d05f651c8ac11a3e0fea00bc0050aee005a035c34f08f9005e00b806b02fa34545c7876f1cb624220bec0991a2a158416e890e80d7005c5c7876f00d61cfc0be89b9158e396a0bec70d04ae25da035c01701322c1456589b705ba0c2a00bc017000a116c26a843f00d6136c5f982e7194209b413d817d0df6106c03a85c91ba1122e2c4854a88a31324554440382463b2a098c04702610ffe2458da3131d0fee2cf887287bf0354376402d805a12c4652438b8bee17c433f427b89aa1d120d0c27b034103b6076821e829b0534412835513bd040e11985148133188c53a8623013209d40f8857d000a114204cc1f1051a11642b986230afa219c0348cb5022e040c1c581f1051a219c201845900d2045c07e81030ffa33b42d48573172215f43f08cb50c46026472a85f10bd6015474282bb095e0b9c71383fb04be0db412687b1081213ea04cc10300d2188c1f283df07fe12bc1fd8b750131100e0f8828d0b52219c74d813119d90ffe3308e8514c207ac2ea4131826238e406081f48717121c1fd8490868324744b08adb121907c60f8862314e907c62b9857d03e1026625c8099079107c62aa8651111607c46df8dc50b321fbc43941f18c460d040c9852d0bd617dc1ff85550716100c38a84af16520fec2d887e1022e011c38482a3163a07c420744038c561de4342862306820e2c0c9852d07fe155432884ab06da16c43f08b6702ea100c3d885010ba2103c277829d00de39a2201c605111620644398b81080616642d78d9f1301100e3f28a3087171554328888b0c0a33a41c543eb815a16d420143418b66155432886230a620cec1a085b1022e040c1fd83eb095d14c631185308b6715543118045095612441da85b31d0a13bc5ba8e768b67188c3288531916e38821f5c66109a60d042d0843b07020fac1fa43ff8afa1554328888b07fe36fc6e28599082221ca1ffc5550ca2222c1ff841118790ffe32883ff0a6116c62aa86510c4638822c7c59b0b3a25d22c4c59b0b3a241a2c2c4df0e6d158e6128ae08ac318145c78ef30ede152c133859b120d152e487859f1285116e2aa80690a6a2b2c22d872b174a095c63f445b8c0a3bcc2a5845a8aab1164034454b97ee095c44d45358aee00120ecceb11d0e0764660416982c605a402480aa8a63240c2cc892c8a43272c2ca89c88a0317043d844fb8cf228920d3c1a70fc1137601080230a69136605a8583073631f2258c02d1966075c663420185c208046c087f8890701242d8446f85b619b2232c5d50872160a185c30b1de51176305827316f9116e16e8d5080af069402b44598afa0012228c2c5105511060e986b315f510762938a5f0b9d104643f84cb1299069e0d38fa488071fcc33985d487ef05045b843f185b60b7c46043eb9f6214721f3c24d17a10e1e614838700ed0f4656c8af506aa2a02085c10b15010eee6888d82875b12bc0b78d7287230e2c303872a871717fc39c862518221dbc3b884dc870f1a2c1594381814e03a4152436585d6162a1b1c18304750d4e2f384e8868f177402b43338a4a1552198c891099626ca185c6070c16282217ecac915cd0b262cd856c8553166c2ce89a8854b16d46b742958caa16bc52f878e84cb321c55c4263890e11f424841438b3616744c140e181c2050c4c842618c02369a127cc991c8a39e471f8e671cbe) (q (ReplayFast.packedGroup 6 0x2fd409d8b7311b904ce41282f7026504ee31788c480c3018400282c5092204ec6b6815d068605440fc84a70312346c11b812d0d6a17442e38d7302be087c17b81fd0095062600282c5097209e41408b1e82a3124409d8005058a35b41a1815d00c218d4055c3ed09aa1dfc6b6815104f20a0435a80ab0f6105462e384b882770184002813b049e01ec077835f016a01147ff8011017e051c06082f5058a18d40a8818b0311093e09d824f094e0a3413c812b82560ba2127c005058a18d40308491000a3a141a1820389621e3468d8400827701842488005058a0a043f0841f196a3a6c1b681d30276080c0fc84a70972140422d86b507c2103c1274203800a0b1431a8005058a0184248841f02763a1474d81d3196a1f8414084b90c5a116c35a84c51f5617f42918203190a21e45a7848b124e0bb4410891e8407321443c8b4f0916058c1ce878b10422574271895682771f8414085a505a6129c25c820300aa04ea169c281097e18d4101c5a505a612e209dc5d1043d018609d8061051a04dc002827902560bdc41282c50c6a04ca09bc5a501d904ce099820280c30014162865b02761e243f0813707da057c0fc84a709de125410b8061126504de5fe8005058a18d43fe81d30fc20014499882505ee04d42b38cde82672f0409b813318ed04ee00282c50c6a04ea263c77f09aa131a09dc13b02ba265449984cd03f2136400281970dbe3b9c4128e4289b30014207809b035613dc24a8060899b04ec26a8005058a1dfc263c5c718dd04ee002813b05ee209426381f91cad131e146827902560ba403d896d1e1104ee248813b03f213bc24a8e7682771ff40e98d230fc2001474286ef0276131c43d89191e0e2492263c005190a174404d81ab09f2100210bc1970dbe085a0aec7e1016a01ec14680bf02b912fe32e8f80861f004418741638c022542076c0b501da01ea055c36d002a02ac0b144bd81821b72258c2f7096112e63d8862d1c5d12c66a7804a892300142bd82c4891f1da40da85f91ca90ba64138d72821b246449282e912690416082810d059a1ea223ecfa518521a9c15944039fd601340d884030f6911963a690b904350e961d282b088c328cc539820791a22684128820688b706ac2e88c1a889706d438444278c32006a203c5eb071505461dd8ba706e6054470444038bee17c4296861f0f3a100c01542b98c3e0ae20e1c09b035613e20cdc5a10386066c0e8410f84fa043a1f3c52909790f3e26f8a8e879b063c18443bf80de2a021dbc92f05c6221a198c61d06610e96331857712710ac61da87d50562001413a861f05660bc445982b70cc619446e98c0903762a5c0ca83b70a320efc1d281eb06290e9613a84ff131a11cc1d243b78cc6135c2d18e10876b09d430f8a37056d0a2e3008abe803709d41458feb003606b438443b1929e131c4a6439d8c1a183c4ac436589c2183c432878a851709d41cc836505163a346ef8ffd16960ad40688128873309d43848feb022a044c0c28dde86cb3a6c00dc01b076e211c6ef401b856a0acc737801a85e701ec369806685630bcc09282b08557118415542b984fa0ae21a0c5c5077d0c46179831085ff0bfc558433f8c021e52198cc1d01fa377a087c44f021d0c2e07783f8835313540d4875304223f040b24309992a2d4c2ea40a381460cfc73a42e58c3e09d414381ad1fd632d451b87db05af3ff415b420596960812163c1130e1d09be71390c30565071e19b8a3482e7034406985ba82db017403440a189ae028459040cd948a131c523405d800a188c05e866300ba13546d7843f0c0a1f5c69386250ede1db439f8725019a005c0d18bbd058d0336002843f0b463a140a4817280bb05b400280bd00ba005c0d186870b36307c2bb8d9c80bb121c33180050c46135c21c85a3019a3e3448583b1193e1edc02e85ad00ea17548038b5e82db188c29b80bd02da005c0d18663000a18145c78d8d0eda3dcc0e382690b4a09bc2cd8abd08362b12137c5370c4602f40b68663000a005c0d186051b1a071c13485a5171e1db47b9876f0e7e276c1e641c7971e1dbc39f86051b1a133429b8acb13b621cc2bb826e82db198c00284d70872168c0668f8d121608a43df82e5038e0ed411684a904820e4c2bb83991d1a2a5c0b682d71bd23ec44e942e58bea0a343528094858f282c56b844b15c10aa6408886c84df0b744e8424187320e743f3416d8cc6168c532830902f2119202bc59d00ad02f605e806882b316b41f940cf8b5609a421c816c817b033c05e800508720c2a06dcb6f0f6d033e5c7876d1ee61dbc37886010a6e036c0ac80cf16d621042ca897d0a4209bc4e24159817a036c2d18b8f0ede1bc43028601058e05643408b6b068205f62b1833082b316542ce87d31389036e5c7876d1ee61dbc3788159019e396c44b889504de2222067cb0901b62b6c0674159817a00142d186230a6e134c163857709b20252067c8ab099e033a0a1c883099e310206dc0db098e132c44b40db937e133c44a40cf898e22a205ec0690262068c05e863b183e18f429b8005019e18045c7876f0aee0b9205ec5370262068c06d80bd02fa09b205ec0050aee14dc06d80cf017a2e3c3b68f730552164c13486630286090424c866304d22e3c3b68f730b26056420d8aba848309044fc42a98b26250413486630932) (ReplayFast.packedGroup 6 0x82c6ca80dd04120b0c0dbc4411c7503b674580ec81bb08242ba820d15ca07c44da80dd034606da106c57b041106f60de820b8aea08220dec1bd0cb608220dec2090b0206f410681b7148e253c1048a791d1601bc10582bf1c75082e1048ffd05d60afc66641bd836e08240de82bf0412160410486190c6e0e8c1168ae7129e29e4253806f0af6082c5568cd70b8200240288275055d082e1d1822d08d6117c1c584fe836f28143598d9503e226d40da81b30416253c5728e3b041229e47ff806f0c6a06dc65c420d800a082e2c0820984122b9457581f702d9082657581f1050226d20fbcaeb03ee11ec52341f783e20be44da41f180b6253c0fb8ae50b3a06940f88aeb05ba09b20f8c1f1148e07fe2c0800483ef07c422c8a4683e307c457582e1171e1de43428d71060d07c64a782e100b615ec2ba8ae515ce015e292805681bb291c06e847b15d5037675d8a47140a1694300805b01ba07fa0f0c2e104a20bb441c41b7890e253c0b78a790aea196c5738fe90a4a28140df861303c21b24363873f0bce14f41ba8d06835f134c26a813082e30f2c4a481bf140104f61f486b70eb202a2066c413019903662c185d10a9a20b2068c39308d2117c40f40cd871e101202dc0d100b6033406c83b10aea15ec17e8c67023b42d4081c6910e1903661d88c81171e1de434280d1019a42d402d40d180b607dc26280d10ca203640818c8100ba07c463341038586261c2fa828681b3168c64440d19912168c068845918cd034626280d11902197c16189871ba608b2068c3b100b618146128c5880b7238402d8c89185a034400282bd1fd61c2460481ad08720b1a068c05b11c23224616834d01a2320402e8c6681a330b4644805b11c2131408e80a501b201d41348d590b0210c416080d1209d0366134903c80b7322402d8c81185a238431e80cd01672e3c175876f0ef21bc4342883b0606093409e82d50f5902763f58ee30f59016e61688e1098a1e1c06685f505d6219c01c82f7059616040ae40398bea17a415f8ebb08fa08b201bc645073a0f0c2d481f701b2430c01b81af041215341068e271a42147c1fc8b99074e3f1420b843d20e60d74641835b062e0f1c2068039046a02ca01bc0d921860e74233871d0bea17c42f485f3078616a40fb82cf067a0cec2598c8306420ce402d809d043e0c5c0f5803707ae2e5c39a83b3078e05c4081409da1860ce402d808b078638a404e83e5041601d41d483b306b60ff4072822518160f1c21086d1072a0f0418e83af02e2193a06cc5f1036e0e742d481b5043a2c8c12f8e2901b207aa1cec57b0ec10dee5c38ff4869b1d8419fc57f000909562c18001173a38e412a848e861b1e0c32642f9857a1f520c8c2bd0ca2064485f8e2706190186175806080370afc30c800505f215e400d42f99d520012167c54f0c8617f2110c11b02da37e20ebc3710a9e14042968420839f17fc2be8b8f13261fea097c12f039e325c1bc8c98839f0dec1be8e72825f399464983851ccd034600a802901de075c06882cf067217c42f48641002a009c01483a71f8a176c21e8ae9204a17442e08505078e15c416585530626277a068c6410c862cb425a81cf059601d45ea80d1048e08841e385d5087613d409742cf883e01d20ebc3d3002a03bc0138029073a1f0c2ba81d30672116c4f7891913e627c42ca85af0c1a0f1c2e190931a420d6c7fa835703ae0be4167833f069a12ec4f5445b802a03bc17782cb083f001417b40ef84a601dc06180ef200a03ca1cec57b15260004468814107390f4e0028068873b17c43208c8303f201dc2b985b4872f00144ea435f89c6093a14bc611052e38147f142f5906a2efa140c1b50131093e1278a87050216bc5444281849e001417a82e705ee0a041af842b084e2a2a17ac2f5049e0a041af84270b050bd61af8005144e24d41278a8713d206fc17684411d710a061af8005144e24d41278a870502112c22089e9037e0bb417b8eb88503265c1408005144e24d41278a870ff21bfc2bd877105e90a06002828086bf0014513824f19f224d400682bf1516189c3bc868506be02640da899704a2128400088c686bf093c00682bf0b050cd615f800c85eb303c54542d385de088a140c2eb144d093e2ba8a8b171e1de434280050fca289a101cc4f1a9a0e141bc8ca48403144428b41fd800a0b120fcc57d0b4207e42a7839701b217520fcc417085a17520c5c61f09010576745815c83130b8461941598b7e3f520a8c5b70ae10236043808d07e9053674a8b471ab904ee5898a17037e258a065c5950c022ebc5e384e7066a068c33580ca826b132458d413385ee01d2096c43b0cc2134c2d181590ba904361758e46816f187c27c40ab826a395a030c2510401003600282c50aea001403085f5001a0bdc03a83a70596053421e4061800a0b1431a8061000a0b1405b8d6d09220d0c142827f1d16043425c80ab046e07e40968d72821b001424882f7104a018416280b71ada0d0c13f8e8b0d6618b471784c703f2043479e8cdf1d7e3d0c0ed8eff090617442e18d5f1e8e3d241e987fe8257397c7338377193102de00282c50c6a01841428e8b092202dc187812a816f018413f8e8b000a0b1405b81f9026612e468d84b08267209417b8e56816f01841428e8b000a3a14101882505ee04cc05b812d017e))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac05b876f0e720d546ed8599134902e605c8661005a121c28d864500ce01b404c8091080230ec2e88547034615ec2be8005036a0314034888b0f6a09bc23d82648173198401684870a3610042e8809100da02642be8313036a222c11740b780da15cc0338ef30b2e11ec51e40918af629d203ec06d0ae615ec0338a7511a6239446f83ab0e3101b62bd8a7511d215ec2b98af500da01f457b859715c625541158a0c80fb15ec4aa806d0af615cc01e80590afa019c0028af7149e0b8c57a827515c62a041e883ab026a187c05c834100de2d0a036c57b00ce2ad202fc5af17522e7c2eb403d8ae615f401680670b42198403e80910ba21f0402f8e9b196a00141b581ab036a00f202fc07d012215f42bd857300be009c1b5800515a606aa02fc07d0cc200b42be80910ba215ec036857308320164033819b03d61f0420085a1000a2b4c71083eb03560c9c2a680d1165e09fc02f4091812215f42b984190af6016401680670b4219842ea8d6f1a3608943898547002a29d40548b77038a10645bb844d196a02dc0b385fd03fa11e409f40b7996a2fac13f86db0d7a393c057cc6911d102462be857300b200b42d086610b821aec70c84210a3a10043e0846908d60054197844d0c8a17f4080854f04fe04fa03ec5730af601642be802d00ce01f42008c230b82024404c854d015e126c09540af9cc6399c6df8a77075629a2048c091030233c2048ce63047e01bc10a407d8afa15ec255807d0c3e07f4725407d80b20e542d081c50af615f4255807d005a1214227844d0bee115c0338059072a168433087c1012215cc2d08005051a0a2433b80c50d7e06c418482ba81230d1408b81b90a9d01f602c83950af615f401680670b42198404880af00fa02dc3e088b705061e0205bc5a1038902be048857b0afa12ac2368059072a00b403385a10cc226341a085450a5e151c04c81c501fa1f0408b8047007a25544748ab516f20722048c57b0afa12ac02c8091015b00147104091872a151c4c68e4b00fb0a6c0fe406d8956100202fc06915ea05c471d40598afa00b42d086610ae625b468b82f3080100b602c80671a26060c03a857302e6168433081f90af601642b98173005a15f43c680bb015a019c26d819f15ea081c2e6806d06aa39aa02cc02d0ae615f43c6857b017602b426d80670b4219843588f0121da017c0cf8af5040e016428485cd00da0d547ae8f61028a0dfc03e8f5080b300b4780805921da244c27c80d50cc2019c68982fb00ea2eaa036caf5154e29cc1f38a9280b315ec03380591362116401680ad09b6168433081c30afa00045f780e10ae62bd4306805f02e62ecc383405f9e0243b42ea4059815a3892016c459005a02ec0638661016e019c056857b09da13ac2d0857314ea0fac11e819f15ea038402c83c700be019c3708b3d047a15ec0cd895502d6076202fc24d1a2615342a3818b1662046c11a814d1e7d01662be8d16805b16842b9857d054a01ec33080b70b4217540338d130176031c2b984eb0b76091c53081790af629d41f5857d00b202644aa821d005a14240ac402d8afa168420781d70d7600b41018ca706fa0de402f405989d6019c05d80c70ae6198405b85a10baa15ec53a83eb0afa13b42a3854d034616ec1238d1314c205e40c58069023602444aa80af0842118c23a805904fe01b205bc0671a2613ac2d08661087e111428585c10ba202dc28840c789d613b42d08741018e15cc15240c78af613ac276874114ea019c2d0866101ae319410682430a16175205dc7f70afa001400780bb00ee02b42d08661064e15cc06383c703f31f442ea40ad815a032405d85ad0afa019c68985a10cc207e42ea850b016e1ad20fcc57d000a3152056c0ad033e15ec2b98180833708e40cd419f8afa019c6898099033e120c2168b76833f02640da8099000a06ac034809b0a8e062e3da84f8816f16842bd85d50be201d400081f9030626641068672815b15f400286610b5a16842ea850b086a019c0568183061902b633085ad0b421754396857b086a35bc033850b0afa00042b98255015a344c0c580b7048a0c320c5c5730d822ddc3b940b78b5a1684330857b00ce1754285857d00021cb421a84f91ade15cc12a80ad0a1a344c16080b712da062c4cc8772831701d4125818b08e2067a160c5a10cc2019c2ea843505ee0c32106c30d0e8e3192103c2071605019e2bd8a75182e10ec26985a10cc208342b9864d121617cc2f885f5006e0b3c5838066841b134c2d086610c9a00dc106406183d20182117c4c5045e3712137ca750afa024437781ce844b1c4c1c48224846b2b3c52085af0c1a20e2112c32f0a9d05160a28f60840f14a43068ab715fa165c2d78754818f031c06485ba812324ec53989a111a228cc048825116b2081a10ec005013224ec53989a111a228cc048825105d6350a106c43b0b4615342b98d8700920e02074c655173e1b62033c5a307ea0f64074806680630d8430d8485006217cc2fb83dc841735b4636834283e306fc71d41c99342311c53941bd86b2154c0e4871080731c240d980390c3206b42258feb04ea196c2ba87871fd2109c0de8b8d05ca057c137879a837b1c240d6844b04ea170c2e88b5305660adc15c82ab02fe434c2358bd709ba10943a040dd8412037413a82bf050e068c0de40dd940a) (ReplayFast.packedGroup 6 0x192c029874708ca0344047828505d1023e6e4808f01ad014e325815900260a7c14e800505ce380c15f816100a6087c0888477034e134c257816f081e1a5c486890302a621da0d3c64b043e08dc09881c5190a023c48a41618c96380c1428161046e07141744161857e134c1d64159822a0582066c0112059011e35c80471c06025413a80cd205903ce1ee852b0375011e00280c50e26380c35c809504ea03cc0ac8047050a00741ee887103f1056615f80050d7203cc062810f0056012471040f39c0602540098055027903c6701841301d603c407985051bd1033622780cc81e703cc38986b904ea00143458d9708e60332079c5690e25039e07981590a861c4c35c8e03045a039c00280c5041a09d40e5856f00563df43cc41598a861c4c35c8e03045a039c00280c5041a09d460e847302b21fc41434159800a31d2079c54302b2094c03d80c306d60da407980e71d1639f2073c2750eca039c15940f381861a9c07941598a8609d411681a7036e09d42c1836d06d603240ac41b78a8609d432d85751fd20db4235845f1d95069e7dd855d0ad236ac6978c1d02fe11cc09441698d66065a0adcbbd16222714386896082ab0b0c2ba81b681cf11cc2b740df88260344630409d893a304a042c2e100ad020e134809d122502061df895480ff037c3bd807f0102020c378876a80ff01fc5c780de80ff021422c876f0de2037c03f805d01ce1fd203fc08100fe020c15e8b6d032234e43e28e1481cf020404182d8810b0214016880b01be203c5c787330e45021640480df010202145c7876f0e52076a06fc0e701ba037c0408085010605543ae875b0d0619c4425802d02b6132c26084db02d20b8c261874f0b2e305c4174169834e20120adc1a70102020c0ad415590a2212c04280830b22076206fc0df0f55039e06f8081010a039c3d7869d0e5e1a0c0b440e785be133c0d38081010a01fc073880702aa1a72073c1a70e62039c35541f58c020b220b4c0df034e0204041876b0f49037e42881a701be05a20edc69d100d07662ba884882d3037441e88050102021434e872f0d06020c3b540e78102020c84880e702b71dac40340e79fb60204042869c81bf135406f8787010a01fc041871d01ce2d5c1028b6081cf1c7470580a516d2389c0fa807501aa0ef206fc65d010a01fc04180df0e3a24445ab8bed204a0fbc3e040df8efe16042d180df09aa039c24f8335051e0a2413c816881cf1dfc40a815b03b6039c26a857503b231bc25280150e25076e06f871e82b715241a140df8cba037c0ad84d50415056e3bf84d5040e1c046d6820f02b620543e681db0b9208920edc1db00de01fc2e38c4883b7021403f8083077234f462f845503b634ca112c08500fe35146a48c5706ee0ee46a3420f89aa05946d684d5040e04543bf865d0f0a127c19a8081010608941078e14844b02040428e1a840f197406fc4a301be197425184d5022a044c3c281651ce2146a102cb9306f5069e0ff885082bf08ec1e682b28013109c32d8fe90c3216040d3822d04ea1c247f5804d02be17dc2038035001228dc26b87868013186432d8fe90b02069c116870902be0024112415f84ea081c15582d680131c247f5804d0cb63fa430c8581034e08b401e8259003609d42fb8407006a03f4092846b146e16943c3800902be12f42328204844b160453e421d86c23de210bc2dd0c0a016c2ce8ef281bf10dc06f421585e221120f9c5a31ff5067e10a81f306fe067a10ac2151921010e021822c81eb03d41928b1c81eb08b407a807480ef08b43538076842b07cc1c2819e841b113c13e82b9045a15ba103c98d0ec9080e02e8d7e832f065c36f821883f3029c12f80a883e3153459c41ed8776156c2c341e1816a097410f41d98d6a1ec201fc339007e03ba0ebc2310c420e0c1be8ec0839f0bac52941c9962e2f8c2cd8ac48387070c6de866f15aa16544398dbd0cde2b54293859502da188c42b81a30ca20b6c52141c38386124c2288ad08387016c2438174837b0d7c54941b9846606f20d8cbb719a506ae0da8286834f0e8c3f0875e82830504237419f83e6325c1c18e5c833725ec02e897e831706b410f410382061fe2030c59900c100e615f80388307137c5224171892e03720b3c2bf084d056614384030a561ed20a6c5a70fbd052e30881e0828b1acc10b413f804209ea09bcfa50b6a15dc7ff404380860e1a09ac041034d045e1cd84b281c317cc2f640d786e20f52063c0510f7102ee2bd80b08173165449540378c8200da05bca9b05ea28ca058c005145a0bac16d80b11a7e2a82058c575000a28b417580b113de24dc54e8df70cfa1e5c5a285af153d02c632d82bf1fd215d42138c01090e09643068a9500b60f3c281407d9bce2872032c52900c901b6745813680cf094c03d80450615016622081f0807b0afc30c8275008a08b45da82ae805b019c048806d013215f4016803d08b206d46088dbf187a11ec1ff403d800a06d4401402d81720244033806d0132153401e834f0ae601642be85a10cc200140da83eb111602c403e81cf005a02245d181ec816318e41c8402d8cc2019c2be857300da02642a38091000a01a413a85a1036a0fac0d881b9007a0d3c016807d016e1d9c1538117029602c205bc06700da15f40028099036a024405c888b039e01f42ff803d0c0a)) (q (ReplayFast.packedGroup 6 0x94143818f000a187c0218feb0226045400482a7165e157c2c140258c3e00640048feb004a112c3848583036630a42af822d020100967f58019002a09d401280270e1201340c78ffd00ee03ca013c015004a3fac00c82750eca048c3f0822d050e01345978184804b24cc00280890116031440087dd064e094401b401980320ed40124019800a09d4012861f0566031415b81250572006400482871fd604540218b2f0b0600d43e58473175a10542df85c104750096012802b1fd5009613a8009004e008c60e861d056605fc00c80151266001459983df0d160bec03d8249045a20b40708b250cc207cc012402f8fca2602015c00904ea0cc47704027802a093c004848d095a393a00cc00904ea0014144844b0e1201342c181ad0c3a307415980fd018a01dc0bf802b0a1e35ec00c40098072186413a80090cb615d414380050b92174404d827502bd002600a857b016224cc0028045004e09442ba80090e1a1cf431f858d1461009e00a857b016224cc02281a5000a00f4345807b0c3209d47448cc3004e0adc0c2804d10c1009e2bd8015016224cc02281a51d122a5c7468005007a1a2c03d822d07be009c30c8275055a05fc37c8e3b0e9a09247698efd031a011c025802f1d45012e77e82911df231140dc87bb06323bda023c36b0012154c77c4045802a265201ec57b0c3209d442f82b2806f385c76982cd1de9009e00280890042022c0078087018a1f7419381bb0209009600a80b10c02041c002840b034624cc012826d08c1009600a86ee803b42d41354015804e00dc00a8513007a1ad200ac01d002a077401282bf000a207201bc025057e001440e801d008a3244023801d002a1ec401e8027004a0afc01b82850b8e1d640988080806f009415f80051c42009c00e8047002a1ec401e8025057e10d435a85c70402135461d8037015e098c36d81ec808f007400a87b10876009a022c01d002a1ec4013843b004e0054022802d169e01bc6494045803a00543d8803d004e009415f8045050a10ec01686b5035e042a022c37506ee007400a87b1004e009415f80ad0876009400e80150f6200f401384350a02171c1008cff19fa194c025829f055100f600f8094804f009415f802702de00de00e80150256397c7338e0306e639ca013c025057e12ba012c01d002a024c7458708804700b42c1401d804615cc011861d008a007400a8275004a009c1168e970ebd009e00a801d0046009413a861d053e0a8c01b83291bae0a32012c61d004e0a7c1518025006f17c40a88d1c804b18740124023802a00f4011857b005a000401b403d812e008e01e8582803b0054022801d057e008c2c1802d00020eb401bc045012a12bc09786b507c622da011c023003a0afc0028e210c3a011413a8573012a3a5a011c01d057e008c30e81de8047007415f81df00a200741428045002a09d400282910aa2153418783490686067415780c7004616ac3208395063e0c6c03a8b7707521a2c07b821107ca175436880e30781007613a801d050e009e30e8045045a009613a81f0803b09d400e82b50c32077c6f5401d808a00742c1802d095e21b200ec2750c320adc7fe8eba802b009c0128015008a0c8c2a18275000a025401b801d018a1eec435802a803b0054191800504ea150c0128027003a013c023401d806e0c8c02280950a8609d40028c9d00a2007201bc3230a8609d400280371c3e03541ef8b89057500de191854304ea001401b804f81aa0f7c1b38d8a806f0c8c02280951c5a0dac295830e804f0054191854304ea001401380370246042470f842f0bfa0f7c03a4037808a0c8c2a1804f08e613fc23580f4804f0054013855d1b61009e00a8025024634b42f883230a8609d400280c9004e3ee2012c0150646150c13a80130042009401b85f10e860aba01bc025008a0c8c2a18275006e013c239846b01ea17f2027ce1f01a604a201bc0250042004c1918275009e326c1a486770e120afc2558ded1f8a01d40f5835b006e13f2027c013064621b417482bf050a1ff40008348804f1eec00ec04f1d76388200ac01d004e0cbc00a8275004600a4195805300ea0a9c196818706de034c09480c300f61c5c30c8583005a064c25684890551014e00e832f065a00540138023005209d40028fff00a601dc153818707be0dba029c2750542025438b401d800a014c00e868b00f5007600e800500a60f7c13a809501a20da200ec0e7057e014c002801d1c423a2c047401d8fc200740cf40538a8609d4029842f06d20db403a80d30ad2157440940538a8609d4066846b08be0aec06b83671bd2014a06bc41906d601d406a8198819b0074066819e808f0dac6f48046819b3a2c03d87e101863fbc023836a803b1ae43898e03012a0074023405384ea11ac6f6856b1b2d011e13a8fbb08e615a46cb401d8ba203c400280c501ce1c4c70186b9012a09d40238053003a05ec06680d701e6009481640d7800a169423240cd882603c400e87e3000a031402980e70e260afc0d0802b01fe388200ec0e701e2011c00280c50e261ae406680d7050a00740d0874d1046135c26a823681af043c76b40cd9c06025406680e700a61c4c70180950a86023c2ae810080a7380c04a80530d69033613a80de811f0a7c1744053800a039c07882750826011c35c829d053e03347018095057e) (ReplayFast.packedGroup 6 0x9d402982bd1895013605e807300ee28440268257009d01de2be803880e702f402985ff121a24744ae8273005a050c12d896080c7014c302817c80c3262c43940538502014c05e8adc80a711ec17c802680a315642ab86531db1013e29a8b0c80370b7c16d804f117223b400d88f3017a2e3c328876f03461cfc5de88f080372204027801b02aa15d445481bf11dd013e16d804f05020b7c45c833f11e5013e16e82df112900ee01d803d00722ae42cb80511382014c50882f914aa0b6c02740538f6e15dc5c540519572165c16e804f955e21ca01dc03d0c0a189c3bc86850ede1bc401c84390b46013c26b80a10afa257402890b503d22b6c52a8a110cc600ec13a8651057a0644485847d06ad014602989c105b60142029c9c1016601460418a54809f00e421c803d0c0a189c3bc8685009e16642be89c10fca295417c891307f62842027c6050c4e1dbc01c857d0bfe23b44c58b6a807b181431387790d0a1dbc39f816d0b2a2ef402781a30ca2014402988b91be242b46f288eb049a00f2029c16d0c0a189c3b7873f177a068c32885950ef21a1480d80b912520b6c8568873049a04b402d405182da1814313876f0e7e2ef40d186510b2a00e401382db1bca21cc2d785771861013e0b686050c4e1dbc39f8bbd03461de434280390bfe053c098804f098a2daa027c5a308721cfc5de81a30ca20fcc2d785770fca295a026c29100d1012e08d82f71809010e052824112b500de00e8007173601bc08d82f71999007600e80370aea29f201fc6010b3a062200ec005007e001c021874b1266012c5d4801d11460b8c4ea404b80861bf4003803f13e6233c5f48a30803b00dc2bd80b100861e3c499874b000e012c2d78bc717522d14173801c808700fc20480370af602c43008007009a012c2a8804309e6084c2ca89f3146224cc0b48a91037e01b419c8c35097e137c54c403f800e00dc01f89eb009e136c26f84e313da2a34127404f806e010c026803f13d629fc2d7857b01621494027863b0c1a1d5414a83ab00e635b44f2403f94fe16bc01b8551009a24cc2bd80b1008605a40df841d00be00fc074826914521dfc26f8a2a809f013c4f985af0a52013402580370af602c44f587e90756032c4f2404f800a010c2a8804d02d224cc01b81bf007e1dfc0278a31153230d426f8a90809f010c2a8804d02d224cc0df803f009600dc2d7857b1ada02c41098d2306a63b52026c0370af624cc02580b1009a0214003897300be267a026c005009a02c44c0804b1266018c02b404d8af600da025c4c5006e012c0268005000e25cc41282f70cb61e242fa82cb10ce03ba026c291098a010c01b865b000a193441282f7003e0b2a025c04b126600dc2bd80b1023a001c1cb404b926600dc05d80458e1a1cf437382d28087010c01b86430c961e1a021c933008a02c400280630c96190c01b8d5b009626045118a31005e069402181e913aa14fc2788d088097265453f8933008a02c4023c1a500c10116325864318da00da021c005114100e6002800700d100de00383d3006d002611380e5001100de01c8037134100f633085ad03e500e65498005000e24cc51989f50f8633cc01684df153500de00080070f8500d645f8a66806700b4491809112c60c041db883712cd00060da857d0af611642d4800112e2053400382c5035500062be80070af6116416285a9005a15cc2be80350066045c000403596b615940ea86df0c8e2f12000c57d0af600042be802d013215ec2b980331c7601f401a8e3b15ea06fc06c89f5140210a40d84035813200b42bd857300fa1164491892f076e30d426f813a806715ec22c86288027319469080130152062a013c02b01ba060c0198a4f004e0f2450a4033805603740c180271496249c01789d7037e353c1398296805f1604003402b805a29240138a4b0066293c01785a5171e1dbc80d8035034606bc015843f149a0f242ca8bff07e636da01ac033149e2e3c3b7873f005a29245de8a4c8067249c01785a5005a2924330802714961604512806f0066127c30b80ed000e275c0df80370d9e068c01c8419006a04cc0148323097e074c0e38cb08073001c6718277051a3b446eb85f303ae1ec432683e1028900de2ca8a4c806b1c4c04f84008067249c2c0802d004e292c0b3800d00b2275a017c02d130a29240138a4b124e1c3439e86e7005e001c16989d6805f00b40178581149d00be52489850b3a009c525881b124d00ae003816c804f15d401385731491009e527816d004b15dc00340238afa001a00ec1a5034618044b9800513aa008c2fa827105d60b6c2d28787098a00740f382d10d0620cc2b6401d8c1a0864126801c804700144ea81a512e6068c2a882eb05b616940cb81a3051a1f843f6800513aa183400ec8390b5e27ca00cc2f71c8d002603f8032800f001c00a80051449001e3f28007057e005437f8771171e2a02003c275050e001c0268fea800f00640c78079002a0094127800912660014003858316a607445ad8023000206d406080b7014e2e3c3bc8685005e00740fd4007803230a4116802504ea18742af85fd07b600140138019039a001c30e8275185208b42e2801500f2063c0d180250012389c5aa844b016200ac0de8351154d00ae12786090386363453f4027802a00140868a24804b005440b801904ea))) (q (q (ReplayFast.packedGroup 6 0xcdc00e401b8066006a01ac57700ed00a6002804308b201f43318269005216942bb8077087217542d68a5f0e96033c3c9803508462d0400a8315182e0b9c03b82bd0c1a0ccc71e8078806b15dc014843904d2198c2d285d502f22d02014c2690b4a012c4898443009a31942bb80771b1210cc04083a10cc60054687803516821a7c01487e300e21932026c04b0aee01dc2d282691b12244c21984430102198c02c80150c9a00d4014c07708b201f42ca82690b4a013439e89db034620fc6dd83e10051013603b863f0b5e1074032804c81031f2410a89fc809715dc13486631682092418a817301f100d601a845900fa09a42d284df0529000e001804a80fb000c5784037800600da019c003006501e6001807c80ef000c57a406d80060fc2034c00302d5019e001812680c7000c0c040618006390202ec00315b1014e0018a62809f000c55a404d80062802021c00315ed010600189e28073000c50640358006259a018c003137900ae00188c08037000c497401780062552009c57d152d000e03b80028013132c00a40038006005c0278899002e002402780608013322c001c04f15de169400d8b8f0eda3dcc3028017009e0054272800304d200e41b8843f1b1215dc2d682a5142a10ac635801303c2136c0bb83c31d0a134c0518763009a0ecc24e88590011000e2d2801b002e000c098843b0cc201e40154003802e013c68c801500c6068c01c843f00062a0c01a8872800719845c7876d1ee61dd4366804f1d0a000c0f2824d03e616b450a842b18d6136c04e81ce8037013c00b803111ea2e3c3b785ff05be376c56080410072013c17c8a5d1bca16bc00d4041809e0f4c0348a190872036a018c0310b0a0052018cb8f0eea19a400b8063009e00c41e988ad17520d1a018c017009e0be46f888bc802f00c400b80430082020a021c01700a6013c5c7876f0bfe00e421f8043155e00d427982db005500d6027805d0069014e0278b01007210fc036805d0de500c60278069002e0f4c21f87d709b62fcc1778a06803715dc58a40178072014c00d8067171e1de4342803100b6005a018c04f014a1fac41f824d10e9005e0278605002e07246858a5c8037019c027806300360be40298a5d05b602cc0e48031160a30f2029c015171e1ddc33a877d0063013c6bf401b80d2080c03480150452013c315876d1ee61b9c00d8bbb1432014c22e822309b62bfc08c8b15035a06cc01840679916019c034803900c6016c4398577009e188c16e819b04ae2732033c067171e1dbc311804f0bfe016c6bf84f316022db4331865118120af40898c2703760c446e98021056212a409482a880cf2e3c3bc86850072018c2c98acb09ae10e404680670de6198c32882bd1216309c158839880cf013c6f890b51391018e027807712a1017633082db00f2164c031404f82da00e45c780810eee19d402e8623004e019c0fb8499009d019e2d28066810b0b6c013408185f2017203ccb8f0ef21a148568c2b1bc9017603c805d0a6e020410b80838cc600e432882bd087e3a3403f84db10ca2fca040c9bb00f201745c7876f0e7e2ef40d1865080ff0af43eb879880f32e3c3bc868500e71f94013406d804e018e175806280cf2e3c3bc86851bca42b42d6824d1b11018e4398bf3098a366a02cc0590c8609a40a4821e80b3025407d86450c820c4c05a8da08083199426a800500b202d438f8135008212741cf8fc71f4a1f5c65080c30d85016626a80951cd9012e148805915e900a6014813e806f00dc025405f85ee0b141108e4680a738cc50c404f8efa005201dc4df0029006e33182690b4a106c00ac01b002a009a00dc01b00090056027803b0af61f9400a8b0d00be28444ae86ff0d320b4a00ac03b005e014c00a803b05d624744bc81030aea284a02fc02f007500f60b285df0435006e2c0803a802b00ec01e805306e200540318a0f060200ec17b891d05b60bac00d806f092e1f9437e828b13f2135c2d5806700be33343198cde80c70dc400a803b05d60c04031801a80bf135c02f8cba80a7014c4a6406389aa0fb417b858100bf1c04165405380a6017c570405395be013e2ba803a807b160400e403b809e00ec01e8ae2809f013c16d8e3715c5013e52c803b009e2b8c02e8551171e1dbc39f865103460be40ad404f95c600ec02e8537009e014c32882bd000a09a45c683a480a7006c571803b00ba19440278b6d057a06a427784a91b963ccc29a8af8809f2b8c01d805d0a6e006c0028c090ca206ec0ca8053009e257a029c61d18120af43288a2f030a0e64173821c809f2b8c01d860513863094588403b8076024400d403b95c600ec587400d800e003201bc043000d006e01b8581003501364898269026e0d6a01bc04d15c5006e0268007000a006c4b181fd006d006e0278add000a009c0038a0300360bb41828685186a136c00e8063090e05c402981f518262aaa029cc1300a5018e00d82ed060a1bfc3498c3509b600744a6806f0272047c5688063098a016c32e8da880c700744a6806f05da00fc4d9806d1051013e000804e80a72aac26888de809f01342bd89c712c615f400e8007000a285c52d8e6104a21bfc34a8573027601bc0f1404d809a001c2be8b8f0ef21a143b780530036013c039807904ce018c20840798fca2622039c95d138242d452a404f809a) (ReplayFast.packedGroup 5 0x107a001c00311c9005e00b8c02805b005c4ef4029802e353a000cd6d0001009e3168000804b196c0004023802e009a010c0010af6281c2ca8a0a803f000c471401d800621fa00ac003114d003600086350021002600680108007000c2298011001e0032001c00900060054009801b0002281c2ba8aed037e005c5038611004e0bb417182731aad006e0178000802b000c003c0010af62542001c017004e0b8c00d80dd0006252c00e801e8007006c06e8015002e00040138007057e16042ba800302822822001c0170002001400382bf083e353c1658027007e0b8c00183f70002001c15f865d12ee3e044fb401f800224f42c085750006254a00ec001093e05d200dc001002e00bc2c08005083e353c647801b00ca246a00dc017004e0b8c01d8c348023000401780010022160420f40119c8e00040ff8001005e003c002891700ca3232003c011002e001c6a74011802e004200cc0190036336c0378f428037016400e8cde80333cf466c80711e71005e0ff800080230064003c0010cba3fa42518006801715d40004005973600041298007000a0bdc0068e8b02ba1f847ff807b003e345c30b8011018202fc0a3828d0bf6002c0f78d4f16e6048444840138af60002007c5810001000e2cd803304c10006011801301ba000c02d80010cc600a4020803100ba006c6b482dd06c9000e00080290036000c010800f045206ec38440038036000401480030ca2309c1584003800200142bb8017000600e2009c0230002001421f802d0052009401c86511812004c29c8e8d00fe01a476f8be51d0a013c1a58cef1db60f1476e4025802e000400285770005008e0008005057a005c011802d00fa00e40008029006215dc02280768047000400b80290062001402d82dd0afa01f402b80348003008c2d28043000e011c000866107da00dc21f87c11a260d8c03a4001804600046b48025049a021402d804109e61bf48568026804b011c00a802300021694012807700b6010403c8d6900fa02142749091004e0bac01e80a500c100960128042808f008c0008d6900da010403384f30dfa01ca021c0230002017a011c023005a01f40218016804700c400b802700b6010460c8d69008e008c01c4047829615cc03140438062009c02380428083006c03e8595008500ae37484b70029006e01680910afa001400380010ae6005403b801b0106014c01584470081020e0188039010309440254079804e0bac2628085012235a43564061809e0824030860d0b361804042871a803715ec00d401d86ee0072038c37d003901be1c1801c80cb01bc00e405986ea0072026c0eb0279012e16d86ea8067)) (q (ReplayFast.packedGroup 3 0x1a6a006c5251ac9002600d80090b5e282a004c023001e09cc008852500260024040816305da0014148841f05c218340068119053200ac42640118b5e0024040801312d10036176800d0155002616d80130b5a16bc004800705da012c111824d0dd21a6437886ff1a12079c4e78291001e107c00282cb004a00342d28789043617545f38d7700920154026801880130034176860d0c021494008800f0062046461a86e5060a009c26d86fd071a0a4c028806b001100c6176860d0dca09cc14c402785da1aa43a840118bca0bb430680110dca0a62008c00f089200440068119186a136c23f80088023009c008402f8036) (q (ReplayFast.packedGroup 2 0x1400d80290596004c2d18019002a007c00e80090019001e00d802500260044003891b169e24f429286130012070483e80168023006c014860d0012195c008878f140e27dc010873f00661f62012c953003600b4017800500260194576834305fe336200cc0251f15004600481bf05da175c0ab87910bc6) (ReplayFast.packedGroup 0 0xf0046002c01780050036001c004802d059600040014009805e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30783 : (runProg 6 (evenMask 217) (s30783,get4 s30783 0) p30783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h42 h63 h64 h76 h80 h84 h90 h93 h94 h106 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30783 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1098,Z5462,Z1098,Z1098⟩,⟨(R u7 Z1986 7),Z6508,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7298 u16 16) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4913 u84 84) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1317 90),(R (R Z5670 u42 42) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2239,Z6761,Z2239,Z2239⟩,⟨Z3351,(R Z7502 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z5052 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z5797,Z1606,Z1606⟩,⟨(R Z2475 u64 64),(R (R Z6886 u16 16) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3618,Z7705,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z749 71),Z5235,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z6224,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7073 u16 16) u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4494,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z5499 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6576,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u127 127),(R Z7359 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z291,Z4953,Z291,Z291⟩,⟨Z1374,Z5696,Z1374,Z1374⟩,⟨Z2276,(R Z6796 u28 28),Z2276,Z2276⟩,⟨Z3434,Z7548,Z3434,Z3434⟩⟩,⟨⟨Z519,(R (R Z5098 u84 84) u117 117),Z519,Z519⟩,⟨(R u1 Z1678 1),Z5874,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2506 u80 80),(R (R Z6938 u16 16) u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3689,(R Z7745 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z859,Z5256,Z859,Z859⟩,⟨(R u116 Z1863 116),(R (R Z6304 u16 16) u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7123,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4562 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),Z5606,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,Z6664,Z2074,Z2074⟩,⟨(R u126 Z3195 126),(R (R Z7428 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4989,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1427,Z5732,Z1427,Z1427⟩,⟨(R Z2319 u61 61),Z6828,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩,⟨⟨(R u29 Z609 29),(R Z5141 u84 84),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R Z2586 u52 52),Z6978,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3778,Z7777,Z3778,Z3778⟩⟩,⟨⟨Z932,(R Z5286 u109 109),Z932,Z932⟩,⟨(R (R Z1923 u109 109) u117 117),Z6368,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z7189 u16 16) u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4624 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,(R Z5634 u117 117),Z1210,Z1210⟩,⟨Z2219,Z6726,Z2219,Z2219⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7465 u16 16) u80 80),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5014 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1515 62),(R (R (R (R Z5764 u42 42) u106 106) u109 109) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2407 63),Z6856,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3547,(R Z7648 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1799,Z6080,Z1799,Z1799⟩,⟨(R u116 Z2644 116),Z7012,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3824,Z7829,Z3824,Z3824⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5439 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1960,Z6448,Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z7234,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4216 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,(R (R Z5468 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6517,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R (R Z7302 u16 16) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4922,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5676 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2247,(R (R Z6781 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,(R (R Z5819 u109 109) u117 117),Z1637,Z1637⟩,⟨Z2481,Z6909,Z2481,Z2481⟩,⟨Z3642,Z7714,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z5239 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z6245,Z1845,Z1845⟩,⟨Z2735,(R (R Z7077 u16 16) u80 80),Z2735,Z2735⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4516 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5590 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,⟨(R (R Z3094 u28 28) u64 64),Z7394,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z295,(R Z4958 u109 109),Z295,Z295⟩,⟨Z1378,(R (R Z5708 u42 42) u106 106),Z1378,Z1378⟩,⟨(R (R Z2291 u76 76) u106 106),Z6802,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3447,Z7563,Z3447,Z3447⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5119 u84 84) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R (R Z6942 u16 16) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R Z7753 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z887,Z5261,Z887,Z887⟩,⟨Z1876,(R (R Z6324 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u126 Z2816 126),Z7145,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4571 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R (R Z5611 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4994 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u29 Z1455 29),Z5738,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u62 Z2356 62),Z6834,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,Z7614,Z3509,Z3509⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5146 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1762 u106 106),Z6016,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2598 116),Z6986,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3784,Z7793,Z3784,Z3784⟩⟩,⟨⟨Z943,Z5292,Z943,Z943⟩,⟨Z1927,Z6392,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4642 u109 109),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u120 Z1223 120),(R (R Z5653 u42 42) u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2223,Z6739,Z2223,Z2223⟩,⟨Z3319,(R (R Z7471 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5019 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1554 29),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2423,Z6860,Z2423,Z2423⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5179 u84 84) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1813,(R (R Z6112 u16 16) u80 80),Z1813,Z1813⟩,⟨(R u116 Z2649 116),Z7042,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3835,Z7843,Z3835,Z3835⟩⟩,⟨⟨(R u29 Z1032 29),Z5445,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1966,Z6464,Z1966,Z1966⟩,⟨(R u121 Z2954 121),Z7261,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5482 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z6536 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7310 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z267,(R (R Z4927 u42 42) u106 106),Z267,Z267⟩,⟨Z1341,(R (R Z5683 u109 109) u117 117),Z1341,Z1341⟩,⟨(R u12 Z2251 12),(R (R Z6785 u16 16) u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3385,(R Z7522 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z5068 u84 84),Z440,Z440⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5828 u109 109) u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2488,Z6919,Z2488,Z2488⟩,⟨Z3649,Z7729,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z6264,Z1851,Z1851⟩,⟨(R Z2745 u61 61),Z7090,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R Z5594 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2059 120),Z6628,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u116 Z3115 116),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4964,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,(R (R Z5712 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2297,Z6810,Z2297,Z2297⟩,⟨Z3456,Z7577,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z548 12),(R Z5127 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1703 65),(R (R Z5972 u16 16) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7759 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u90 Z899 90),Z5266,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,(R (R Z6340 u16 16) u80 80),Z1894,Z1894⟩,⟨(R u63 Z2839 63),Z7151,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4583 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5617 u109 109),Z1193,Z1193⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6716 u16 16) u80 80),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u63 Z3229 63),(R (R (R Z7450 u16 16) u28 28) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z330 71),Z5000,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R (R Z5753 u42 42) u106 106) u109 109),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u62 Z2368 62),(R Z6841 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,Z7629,Z3521,Z3521⟩⟩,⟨⟨Z657,(R (R (R Z5151 u42 42) u84 84) u106 106),Z657,Z657⟩,⟨Z1768,(R (R Z6044 u16 16) u80 80),Z1768,Z1768⟩,⟨Z2613,(R Z6995 u28 28),Z2613,Z2613⟩,⟨Z3792,Z7802,Z3792,Z3792⟩⟩,⟨⟨(R Z966 u84 84),(R Z5303 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,(R Z6412 u28 28),Z1934,Z1934⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7198 u16 16) u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z164,Z4686,Z164,Z164⟩,⟨Z1235,(R Z5659 u117 117),Z1235,Z1235⟩,⟨Z2228,Z6744,Z2228,Z2228⟩,⟨Z3325,(R (R Z7476 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5032 u109 109) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,(R (R Z5777 u42 42) u106 106),Z1584,Z1584⟩,⟨(R Z2449 u109 109),Z6868,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨Z2665,Z7050,Z2665,Z2665⟩,Z3860⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5449,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1972,Z6477,Z1972,Z1972⟩,⟨(R u121 Z2958 121),Z7267,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4478,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),Z5488,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6552 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7354 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,Z4931,Z287,Z287⟩,⟨(R Z1364 u28 28),(R Z5689 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2261 12),(R (R Z6789 u16 16) u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3425,(R Z7530 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z493,(R Z5090 u84 84),Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z5843 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u80 80),(R (R Z6933 u16 16) u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3665,(R Z7741 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),(R Z5250 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1858 116),Z6284,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2781 62),Z7103,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4556 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z5601,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),Z6644,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 Z3191 62),(R (R Z7412 u16 16) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4983 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,(R Z5726 u109 109),Z1392,Z1392⟩,⟨Z2310,Z6814,Z2310,Z2310⟩,⟨Z3495,(R Z7588 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R (R Z5134 u84 84) u117 117),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1735,Z5988,Z1735,Z1735⟩,⟨(R Z2581 u52 52),(R Z6972 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3762,Z7769,Z3762,Z3762⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5272 u42 42) u106 106),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1919 u109 109),Z6356,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2858 120),Z7163,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4597,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5628 u109 109) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,(R Z6721 u28 28),Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,(R Z5008 u117 117),Z334,Z334⟩,⟨(R (R u29 Z1473 29) u61 61),(R (R Z5759 u42 42) u106 106),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R (R Z2396 u106 106) u109 109),Z6848,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3531,(R Z7643 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z678 u16 16),(R Z5160 u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1788,Z6057,Z1788,Z1788⟩,⟨(R Z2638 u52 52),(R Z7000 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3806,Z7823,Z3806,Z3806⟩⟩,⟨⟨Z973,Z5434,Z973,Z973⟩,⟨Z1952,Z6428,Z1952,Z1952⟩,⟨(R u57 Z2936 57),Z7216,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4908 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5665 u42 42) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2235,Z6756,Z2235,Z2235⟩,⟨Z3333,(R (R Z7485 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R Z5038 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5791 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6875,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5214 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,Z6200,Z1823,Z1823⟩,⟨(R u116 Z2700 116),(R (R Z7069 u16 16) u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3864⟩,⟨⟨Z1077,(R Z5456 u109 109),Z1077,Z1077⟩,⟨Z1976,(R Z6496 u28 28),Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R (R Z7293 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4430 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1100,(R (R (R Z5465 u42 42) u106 106) u109 109),Z1100,Z1100⟩,⟨(R u7 Z1987 7),Z6509,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R (R Z7299 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1322 90),(R Z5672 u109 109),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2240,(R (R Z6764 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R Z5060 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5812 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6903,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3619,Z7707,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),Z5236,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6232,Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7074 u16 16) u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4498 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z5587,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z7366,Z3071,Z3071⟩⟩,⟨⟨Z292,Z4954,Z292,Z292⟩,⟨Z1375,(R Z5698 u117 117),Z1375,Z1375⟩,⟨Z2285,Z6798,Z2285,Z2285⟩,⟨Z3437,Z7553,Z3437,Z3437⟩⟩,⟨⟨Z535,(R Z5100 u84 84),Z535,Z535⟩,⟨(R u65 Z1689 65),(R (R Z5894 u16 16) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R (R Z6939 u16 16) u80 80),Z2507,Z2507⟩,⟨Z3690,(R Z7747 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z864,(R (R Z5258 u42 42) u106 106),Z864,Z864⟩,⟨(R u116 Z1864 116),(R (R Z6308 u16 16) u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7124,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4564 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R (R Z5608 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2075 120),Z6672,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3197 126),(R (R Z7438 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4991,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1433 90),Z5733,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2320 u61 61),(R Z6829 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3505,Z7607,Z3505,Z3505⟩⟩,⟨⟨(R u29 Z615 29),(R Z5142 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1759 u106 106),Z6005,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2587 116),Z6983,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3780,Z7778,Z3780,Z3780⟩⟩,⟨⟨Z938,(R Z5287 u109 109),Z938,Z938⟩,⟨Z1924,Z6376,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4628 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1212 120),Z5636,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2220,Z6727,Z2220,Z2220⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7468 u16 16) u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5015 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1516 62),(R (R (R Z5766 u42 42) u106 106) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2413 63),Z6857,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3550,(R Z7649 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5170 u84 84) u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1802,Z6084,Z1802,Z1802⟩,⟨(R u116 Z2645 116),Z7017,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3825,Z7834,Z3825,Z3825⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5441,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1961,Z6452,Z1961,Z1961⟩,⟨(R u57 Z2946 57),Z7244,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R (R Z5469 u42 42) u106 106) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6520,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R Z7303 u16 16) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4924,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5678,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2248,(R (R Z6782 u16 16) u80 80),Z2248,Z2248⟩,⟨Z3378,Z7513,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z430 65),(R Z5064 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1650,(R Z5821 u109 109),Z1650,Z1650⟩,⟨Z2482,Z6911,Z2482,Z2482⟩,⟨Z3644,Z7719,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1847 116),Z6248,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2740 u61 61),(R (R Z7078 u16 16) u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4524 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z5591,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z6600,Z2052,Z2052⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4959,Z296,Z296⟩,⟨Z1379,(R (R (R Z5709 u42 42) u106 106) u109 109),Z1379,Z1379⟩,⟨(R (R Z2292 u76 76) u106 106),Z6806,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z543 u76 76),(R Z5121 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1698 65),Z5960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6950,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z7754 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z888 u26 26),Z5262,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1879,(R (R Z6328 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z7146,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4575 u42 42) u106 106) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,(R (R Z5612 u42 42) u106 106),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6700,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),(R (R (R Z7446 u16 16) u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4995,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u29 Z1459 29),(R Z5739 u117 117),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u62 Z2358 62),Z6835,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3510,Z7619,Z3510,Z3510⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5148 u42 42) u84 84) u106 106),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1763 u106 106),Z6020,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2599 116),Z6988,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3786,Z7798,Z3786,Z3786⟩⟩,⟨⟨Z958,(R Z5294 u117 117),Z958,Z958⟩,⟨Z1928,Z6400,Z1928,Z1928⟩,⟨(R u120 Z2920 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4644 u109 109),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u120 Z1224 120),(R Z5655 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2224,Z6740,Z2224,Z2224⟩,⟨Z3320,(R (R Z7473 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z364 71),(R Z5029 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5772 u42 42) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2432,Z6864,Z2432,Z2432⟩,⟨Z3575,Z7659,Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z5181 u84 84),Z705,Z705⟩,⟨Z1814,Z6172,Z1814,Z1814⟩,⟨Z2655,Z7044,Z2655,Z2655⟩,⟨Z3854,Z7845,Z3854,Z3854⟩⟩,⟨⟨(R u29 Z1038 29),(R Z5446 u109 109),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1968,Z6468,Z1968,Z1968⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4474 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5483 u109 109),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z6544 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7332,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,Z4928,Z268,Z268⟩,⟨Z1355,(R Z5685 u109 109),Z1355,Z1355⟩,⟨(R u12 Z2252 12),(R (R Z6786 u16 16) u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,(R Z7525 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z5069 u84 84) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5830 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2491,Z6921,Z2491,Z2491⟩,⟨Z3651,(R Z7735 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1852 116),Z6268,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2772,Z7099,Z2772,Z2772⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4540 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5596,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),Z6632,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3116,(R (R Z7405 u16 16) u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z314 7),Z4979,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,(R (R (R Z5713 u42 42) u106 106) u117 117),Z1389,Z1389⟩,⟨Z2302,Z6811,Z2302,Z2302⟩,⟨Z3488,(R Z7578 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1704 65),Z5976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7763 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5269 u42 42) u106 106) u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1895,(R (R Z6345 u16 16) u80 80),Z1895,Z1895⟩,⟨(R u63 Z2840 63),Z7153,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4096⟩⟩,⟨⟨⟨Z87,(R (R Z4584 u42 42) u106 106),Z87,Z87⟩,⟨Z1194,Z5619,Z1194,Z1194⟩,⟨Z2189,Z6717,Z2189,Z2189⟩,⟨(R u63 Z3231 63),(R (R Z7455 u16 16) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5002 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z5754 u42 42) u106 106),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u126 Z2388 126),(R Z6843 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z7633 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R Z5152 u42 42) u84 84) u106 106),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1771,Z6048,Z1771,Z1771⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩,⟨Z3801,Z7808,Z3801,Z3801⟩⟩,⟨⟨(R Z967 u84 84),(R Z5308 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z6416,Z1937,Z1937⟩,⟨(R u120 Z2924 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4694 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5661,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2230,(R (R Z6749 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3326,(R (R Z7479 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z386 u80 80),(R Z5034 u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1585,(R (R (R Z5779 u42 42) u106 106) u117 117),Z1585,Z1585⟩,⟨(R (R Z2450 u109 109) u127 127),Z6869,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3593,Z7684,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),Z5210,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z6188,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3861⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5450 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1973,Z6480,Z1973,Z1973⟩,⟨(R u121 Z2959 121),Z7273,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4482 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),(R Z5490 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6556 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z288,Z4932,Z288,Z288⟩,⟨Z1370,Z5691,Z1370,Z1370⟩,⟨(R u12 Z2262 12),(R (R Z6790 u16 16) u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3427,Z7535,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u80 80),(R (R Z6934 u16 16) u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3666,(R Z7742 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z6292,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2789 62),Z7110,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4558 u42 42) u106 106) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),Z5602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2070 120),Z6652,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z3192 62),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4984,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,(R Z5727 u109 109),Z1393,Z1393⟩,⟨Z2313,Z6817,Z2313,Z2313⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5136 u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1744,(R Z5992 u28 28),Z1744,Z1744⟩,⟨(R Z2582 u52 52),Z6973,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3763,Z7771,Z3763,Z3763⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),Z6357,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5630 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2212,Z6723,Z2212,Z2212⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7461 u16 16) u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5010,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5761 u42 42) u106 106) u109 109),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2401,Z6849,Z2401,Z2401⟩,⟨Z3534,(R Z7644 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z683,(R (R Z5165 u84 84) u109 109),Z683,Z683⟩,⟨Z1789,Z6060,Z1789,Z1789⟩,⟨(R u116 Z2640 116),Z7003,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3808,Z7824,Z3808,Z3808⟩⟩,⟨⟨Z976,(R Z5435 u109 109),Z976,Z976⟩,⟨Z1954,Z6432,Z1954,Z1954⟩,⟨(R u57 Z2937 57),Z7223,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4206⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4909 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z5666 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6757,Z2236,Z2236⟩,⟨Z3337,(R Z7491 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5792 u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,Z6877,Z2454,Z2454⟩,⟨Z3614,(R Z7693 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),Z5216,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z6208,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7070 u16 16) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3866⟩,⟨⟨Z1079,Z5457,Z1079,Z1079⟩,⟨Z1977,Z6500,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R Z7294 u16 16) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4354 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4431 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,(R (R Z5466 u42 42) u106 106),Z1101,Z1101⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4917 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1328 90),Z5673,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2241,(R (R Z6779 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3372,Z7508,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R Z5061 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5817 u109 109),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6905,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5237 u42 42) u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1836,(R (R Z6236 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2722,(R (R Z7075 u16 16) u80 80),Z2722,Z2722⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R (R Z5588 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z6584,Z2024,Z2024⟩,⟨(R (R Z3092 u52 52) u64 64),Z7367,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z293,Z4955,Z293,Z293⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨(R Z2289 u106 106),Z6799,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3443,Z7557,Z3443,Z3443⟩⟩,⟨⟨Z538,(R Z5115 u84 84),Z538,Z538⟩,⟨(R u65 Z1692 65),Z5906,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z6940 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7749 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z877,Z5259,Z877,Z877⟩,⟨Z1866,(R (R (R Z6312 u16 16) u28 28) u80 80),Z1866,Z1866⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7130 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4566 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5609 u42 42) u106 106) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2076 120),Z6680,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3198 126),(R (R Z7440 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4992 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5734 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,Z6831,Z2348,Z2348⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩,⟨⟨Z621,(R Z5143 u84 84),Z621,Z621⟩,⟨(R Z1760 u106 106),Z6008,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2589 116),Z6984,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3782,Z7782,Z3782,Z3782⟩⟩,⟨⟨Z940,(R (R Z5288 u109 109) u117 117),Z940,Z940⟩,⟨Z1925,Z6380,Z1925,Z1925⟩,⟨(R u120 Z2914 120),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4630 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1217 120),Z5638,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2221,(R (R Z6733 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u126 Z3306 126),(R (R Z7469 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5016 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1520 62),(R (R Z5768 u42 42) u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2415 63),Z6858,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3551,(R Z7651 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5174 u84 84) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,Z6092,Z1805,Z1805⟩,⟨(R u116 Z2646 116),Z7031,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3830,Z7837,Z3830,Z3830⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5443,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1963,(R Z6456 u28 28),Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R Z7251 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z5471 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7308,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4925,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5680 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u12 Z2249 12),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,Z7515,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5065 u84 84) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5823 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2485,Z6912,Z2485,Z2485⟩,⟨Z3645,Z7723,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1849,Z6252,Z1849,Z1849⟩,⟨(R Z2741 u61 61),(R (R Z7079 u16 16) u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z5592,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z6604,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u116 Z3106 116),(R (R Z7399 u16 16) u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z297,Z4960,Z297,Z297⟩,⟨Z1384,(R (R Z5710 u42 42) u106 106),Z1384,Z1384⟩,⟨(R Z2293 u76 76),(R Z6808 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3452,Z7572,Z3452,Z3452⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5123 u84 84) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1700 65),Z5964,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6954,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7755 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u90 Z895 90),Z5263,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,(R (R Z6332 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2825,Z7147,Z2825,Z2825⟩,(R (R Z4084 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4576 u42 42) u106 106) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4997,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u29 Z1461 29),Z5745,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2362 62),(R Z6839 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,Z7623,Z3512,Z3512⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z5149 u42 42) u84 84) u106 106) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1764 u106 106),Z6028,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2602 116),(R Z6992 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3787,Z7799,Z3787,Z3787⟩⟩,⟨⟨Z961,Z5298,Z961,Z961⟩,⟨Z1929,Z6404,Z1929,Z1929⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R (R (R Z4151 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4660 u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u120 Z1228 120),Z5657,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2225,Z6741,Z2225,Z2225⟩,⟨Z3321,(R (R Z7474 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R Z5030 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1560 63),(R (R Z5774 u42 42) u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2434,Z6865,Z2434,Z2434⟩,⟨Z3579,Z7663,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5183 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,(R (R Z6176 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2658,Z7045,Z2658,Z2658⟩,⟨Z3858,Z7850,Z3858,Z3858⟩⟩,⟨⟨Z1046,Z5447,Z1046,Z1046⟩,⟨Z1969,Z6472,Z1969,Z1969⟩,⟨(R u121 Z2956 121),Z7265,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4330 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4475 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R (R Z5484 u109 109) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z6548 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R Z7333 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z269,(R Z4929 u109 109),Z269,Z269⟩,⟨Z1358,Z5687,Z1358,Z1358⟩,⟨Z2259,(R (R Z6787 u16 16) u80 80),Z2259,Z2259⟩,⟨Z3388,(R Z7526 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z483 90),(R Z5071 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5838,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2497,(R Z6922 u28 28),Z2497,Z2497⟩,⟨Z3656,(R Z7737 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5248 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),Z6272,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2777 62),Z7100,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z5598 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2064 120),Z6636,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3117 116),(R (R Z7407 u16 16) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4980,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1390,(R (R Z5715 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2304,Z6812,Z2304,Z2304⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z555 12),(R Z5129 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6966,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3759,(R Z7765 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5270 u42 42) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,(R (R Z6348 u16 16) u80 80),Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z7154,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4098⟩⟩,⟨⟨⟨Z88,(R Z4590 u109 109),Z88,Z88⟩,⟨Z1199,(R Z5626 u109 109),Z1199,Z1199⟩,⟨Z2194,Z6719,Z2194,Z2194⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z5006,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u29 Z1471 29) u61 61),(R (R Z5755 u42 42) u106 106),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u126 Z2390 126),(R Z6844 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3525,Z7634,Z3525,Z3525⟩⟩,⟨⟨(R Z676 u16 16),(R (R (R Z5155 u42 42) u84 84) u106 106),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1773,Z6052,Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R Z6997 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,Z7812,Z3803,Z3803⟩⟩,⟨⟨(R Z968 u84 84),Z5431,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1949,Z6420,Z1949,Z1949⟩,⟨(R u120 Z2928 120),Z7203,(R u120 Z2928 120),(R u120 Z2928 120)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4702,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5663 u42 42) u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2232,(R Z6754 u28 28),Z2232,Z2232⟩,⟨Z3328,(R (R Z7480 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z387,Z5036,Z387,Z387⟩,⟨(R Z1600 u93 93),(R (R Z5781 u42 42) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6870,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3595,(R Z7688 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),Z5211,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6192,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7060,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3862⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5452,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1974,Z6484,Z1974,Z1974⟩,⟨(R u121 Z2960 121),Z7278,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4486,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),Z5492,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z6560 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z7357 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z289,(R Z4933 u117 117),Z289,Z289⟩,⟨Z1372,Z5693,Z1372,Z1372⟩,⟨Z2273,Z6794,Z2273,Z2273⟩,⟨Z3428,Z7542,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5094 u84 84) u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u1 Z1672 1),(R Z5848 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u80 80),(R (R (R Z6936 u16 16) u28 28) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3668,(R Z7743 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),Z5253,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1861 116),(R (R Z6296 u16 16) u80 80),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u62 Z2790 62),Z7120,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4559 u42 42) u106 106) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),Z5603,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),Z6656,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z3193 62),(R (R Z7417 u16 16) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4985,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1421 90),(R (R Z5728 u109 109) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2316 u61 61),Z6818,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3500,(R Z7593 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z599,(R (R (R Z5138 u42 42) u84 84) u106 106),Z599,Z599⟩,⟨Z1750,Z5996,Z1750,Z1750⟩,⟨(R Z2584 u52 52),Z6976,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3775,Z7772,Z3775,Z3775⟩⟩,⟨⟨Z917,(R (R Z5275 u42 42) u106 106),Z917,Z917⟩,⟨(R (R Z1921 u109 109) u117 117),Z6360,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7179,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4608 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u56 56),Z5632,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2216,Z6724,Z2216,Z2216⟩,⟨(R u126 Z3302 126),(R (R Z7463 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5012 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5762 u42 42) u106 106) u109 109),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2402,Z6851,Z2402,Z2402⟩,⟨Z3545,(R Z7646 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z685,(R (R Z5166 u84 84) u109 109),Z685,Z685⟩,⟨Z1790,Z6068,Z1790,Z1790⟩,⟨(R u116 Z2642 116),Z7004,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3809,Z7826,Z3809,Z3809⟩⟩,⟨⟨Z982,Z5437,Z982,Z982⟩,⟨Z1955,Z6436,Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4208⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4910 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z5667 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z6759,Z2237,Z2237⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R Z5043 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u127 127),(R Z5794 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2455,Z6878,Z2455,Z2455⟩,⟨Z3615,(R Z7696 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R Z5218 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,Z6212,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7071 u16 16) u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3868⟩,⟨⟨Z1082,Z5459,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6501,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7295 u16 16) u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4439 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1102,(R (R Z5467 u42 42) u106 106),Z1102,Z1102⟩,⟨(R u7 Z1992 7),Z6516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R (R Z7301 u16 16) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5675,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2242,(R (R Z6780 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3373,Z7511,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z5062 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5818 u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6906,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3632,Z7713,Z3632,Z3632⟩⟩,⟨⟨Z811,Z5238,Z811,Z811⟩,⟨(R Z1842 u52 52),Z6244,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2731,(R (R Z7076 u16 16) u80 80),Z2731,Z2731⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4514 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5589,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7392,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4956 u42 42) u106 106),Z294,Z294⟩,⟨Z1377,(R Z5703 u117 117),Z1377,Z1377⟩,⟨(R (R Z2290 u76 76) u106 106),Z6801,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5117 u42 42) u84 84) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1694 65),Z5918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R (R Z6941 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R Z7750 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z885 u26 26),(R Z5260 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R (R Z6316 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z7141,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4570 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R (R Z5610 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6688,Z2078,Z2078⟩,⟨(R u126 Z3201 126),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4993,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u29 Z1450 29),Z5736,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u62 Z2351 62),Z6832,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3508,Z7613,Z3508,Z3508⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5144 u84 84) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1761,Z6012,Z1761,Z1761⟩,⟨(R u116 Z2590 116),Z6985,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3783,Z7787,Z3783,Z3783⟩⟩,⟨⟨Z942,(R Z5290 u109 109),Z942,Z942⟩,⟨Z1926,Z6384,Z1926,Z1926⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z7193 u16 16) u80 80),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4636 u109 109) u117 117),Z141,Z141⟩,⟨Z1222,(R Z5639 u117 117),Z1222,Z1222⟩,⟨Z2222,(R Z6738 u28 28),Z2222,Z2222⟩,⟨Z3318,(R (R Z7470 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R (R Z5769 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u63 Z2417 63),Z6859,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3572,Z7654,Z3572,Z3572⟩⟩,⟨⟨(R Z703 u94 94),(R Z5176 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1808,Z6100,Z1808,Z1808⟩,⟨(R u116 Z2647 116),(R (R Z7038 u16 16) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3833,Z7839,Z3833,Z3833⟩⟩,⟨⟨Z1023,(R (R Z5444 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1965,Z6460,Z1965,Z1965⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7252 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4455 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R Z5481 u109 109),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z6532,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7309,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z247,Z4926,Z247,Z247⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5681 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2250,(R (R Z6784 u16 16) u80 80),Z2250,Z2250⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩,⟨⟨Z436,(R Z5067 u84 84),Z436,Z436⟩,⟨(R Z1654 u94 94),(R (R Z5824 u109 109) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2486,Z6918,Z2486,Z2486⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R Z5243 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1850 116),(R Z6256 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2744 u61 61),(R (R Z7081 u16 16) u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4531,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z5593,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),Z6612,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3114 116),(R (R Z7400 u16 16) u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z298,Z4961,Z298,Z298⟩,⟨Z1386,(R (R Z5711 u42 42) u106 106),Z1386,Z1386⟩,⟨(R (R Z2294 u76 76) u106 106),Z6809,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3454,Z7574,Z3454,Z3454⟩⟩,⟨⟨Z545,(R Z5125 u84 84),Z545,Z545⟩,⟨(R u65 Z1701 65),Z5968,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6955,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7756 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z897,(R Z5264 u117 117),Z897,Z897⟩,⟨Z1893,(R (R Z6336 u16 16) u80 80),Z1893,Z1893⟩,⟨(R u63 Z2836 63),Z7148,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4582 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R (R Z5615 u42 42) u106 106),Z1187,Z1187⟩,⟨(R u121 Z2125 121),Z6715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3228 63),(R (R (R Z7449 u16 16) u28 28) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4998 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u29 Z1464 29),(R Z5748 u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u62 Z2364 62),(R Z6840 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3519,Z7627,Z3519,Z3519⟩⟩,⟨⟨Z652,(R (R (R Z5150 u42 42) u84 84) u106 106),Z652,Z652⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R Z2611 u122 122),(R Z6993 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3789,Z7800,Z3789,Z3789⟩⟩,⟨⟨(R Z964 u84 84),(R Z5299 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z7197 u16 16) u80 80),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4680 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1229 u84 84),Z5658,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2226,Z6743,Z2226,Z2226⟩,⟨Z3322,(R (R Z7475 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z367 71),(R Z5031 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6866,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5188 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1816,Z6180,Z1816,Z1816⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,Z3859⟩,⟨⟨(R Z1072 u117 117),Z5448,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1971,Z6476,Z1971,Z1971⟩,⟨(R u121 Z2957 121),Z7266,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4332 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4476 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u94 94),(R Z5486 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6549 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),(R Z7343 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z270,Z4930,Z270,Z270⟩,⟨(R Z1363 u28 28),Z5688,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2260 12),(R (R Z6788 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5089 u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1659,(R Z5839 u117 117),Z1659,Z1659⟩,⟨Z2501,(R (R Z6932 u16 16) u80 80),Z2501,Z2501⟩,⟨Z3663,(R Z7738 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),Z5249,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z6276,Z1857,Z1857⟩,⟨(R u62 Z2780 62),Z7102,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4554 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5600 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z6640,Z2067,Z2067⟩,⟨(R Z3120 u122 122),(R (R Z7411 u16 16) u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4981 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1391,Z5723,Z1391,Z1391⟩,⟨Z2308,Z6813,Z2308,Z2308⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z561 12),(R Z5132 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1724,Z5984,Z1724,Z1724⟩,⟨Z2560,Z6967,Z2560,Z2560⟩,⟨Z3760,(R Z7767 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z909,(R (R Z5271 u42 42) u106 106),Z909,Z909⟩,⟨Z1898,Z6352,Z1898,Z1898⟩,⟨(R u120 Z2857 120),Z7158,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4594,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,(R Z5627 u109 109),Z1203,Z1203⟩,⟨Z2196,Z6720,Z2196,Z2196⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7457 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z5007,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R (R Z5757 u42 42) u106 106) u117 117),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u126 Z2394 126),(R Z6847 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,Z7639,Z3528,Z3528⟩⟩,⟨⟨Z677,(R Z5159 u84 84),Z677,Z677⟩,⟨Z1787,Z6056,Z1787,Z1787⟩,⟨(R Z2637 u52 52),(R Z6998 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,Z7814,Z3805,Z3805⟩⟩,⟨⟨Z971,(R (R Z5433 u42 42) u106 106),Z971,Z971⟩,⟨Z1951,Z6424,Z1951,Z1951⟩,⟨(R u57 Z2935 57),Z7204,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4904 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5664 u42 42) u106 106) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2233,Z6755,Z2233,Z2233⟩,⟨Z3331,(R (R Z7483 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),Z5037,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5784 u42 42) u106 106) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6874,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3596,(R Z7689 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5212 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z6196 u28 28),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7068 u16 16) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3863⟩,⟨⟨Z1076,(R (R Z5454 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1975,Z6492,Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z7283,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4490,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),(R Z5495 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z6572,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),(R Z7358 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨Z1373,(R Z5694 u117 117),Z1373,Z1373⟩,⟨Z2274,Z6795,Z2274,Z2274⟩,⟨Z3430,Z7547,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z503 12),(R Z5096 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1677 1),(R Z5864 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2505 u80 80),(R (R Z6937 u16 16) u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3677,(R Z7744 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R Z5254 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,(R (R Z6300 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u62 Z2792 62),Z7121,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4560 u42 42) u106 106) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z5604 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2073 120),Z6660,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4987 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1424 90),(R Z5730 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),Z6825,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩,⟨⟨Z606,(R (R Z5140 u84 84) u109 109),Z606,Z606⟩,⟨Z1751,Z6000,Z1751,Z1751⟩,⟨Z2585,Z6977,Z2585,Z2585⟩,⟨Z3776,Z7775,Z3776,Z3776⟩⟩,⟨⟨Z926,(R Z5285 u109 109),Z926,Z926⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6364 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7185,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1208 u56 56),Z5633,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2217,Z6725,Z2217,Z2217⟩,⟨(R u126 Z3303 126),(R (R Z7464 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5013 u42 42) u106 106) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5763 u42 42) u106 106) u109 109),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 Z2404 63),Z6852,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3546,(R Z7647 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z696,(R (R Z5167 u84 84) u109 109),Z696,Z696⟩,⟨Z1791,Z6076,Z1791,Z1791⟩,⟨(R u116 Z2643 116),Z7005,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3823,Z7827,Z3823,Z3823⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5438,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1957,Z6440,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4911 u42 42) u84 84) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z5668 u42 42) u106 106) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2238,Z6760,Z2238,Z2238⟩,⟨Z3341,Z7497,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),Z5049,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5796,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2459,Z6880,Z2459,Z2459⟩,⟨Z3616,Z7701,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),Z5220,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,Z6216,Z1829,Z1829⟩,⟨(R u116 Z2706 116),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3873⟩,⟨⟨Z1088,(R Z5460 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6504,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30783 ok30783)
