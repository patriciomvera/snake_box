import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 1116992771199516712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477224663142154308) (lf 1117015860944044108) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906726117) (lf 127556502716436) (lf 15906726117) (lf 15906726117))) (node (node (lf 9887797112474035109892) (lf 116557292929064) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189365801) (lf 963864884029259820) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 87968782860320) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 101165808074784) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14429905047) (lf 116553870278667) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 8486529194683838267446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 101166881308680) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 936849888971980842) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1035953265466703883) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 8412724209487914467392) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 3260743))) (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 128649974579240) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398212746) (lf 9150593983432754987092) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856716849) (lf 7674638250666331865110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 94567060308012) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 720652908340805640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16510599358) (lf 828759099465662500) (lf 16510599358) (lf 16510599358))) (node (node (lf 102815008792731) (lf 131950455947336) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 1026922976333332538) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 127556502716424) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 8191237171017337569328) (lf 3326247) (lf 3326247))) (node (node (lf 12953329809) (lf 1116978477548240924) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 131948912148552) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 855785093665898508) (lf 128108474179749) (lf 128108474179749)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1008926169741606952) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8634085152666482901082) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7305631313796454940698) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1008906381149601846) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 954863182198407222) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 15569420296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 1044949473765752868) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 1008922873824018516) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 9150593969139103825978) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 720652908340871180) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 999907981276201030) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 981870486714122268) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 1117010363385823304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 882787994900283412) (lf 135805324288199) (lf 135805324288199)) (lf 3440987))) (node (node (node (lf 1188972292462395396) (lf 85770967253020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 9150639028225121796196) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7674584212968361459744) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 1035930178205564986) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 8412670160794827784246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950551) (lf 891800691847462920) (lf 16711950551) (lf 16711950551)) (node (lf 3178773) (lf 127555698212902) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 954868679756578880) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 6125012663782550487052) (lf 15101304993) (lf 15101304993)) (node (lf 3309887) (lf 1044943978355015748) (lf 3309887) (lf 3309887))) (node (node (lf 30239321546787) (lf 8486511165991677591580) (lf 30239321546787) (lf 30239321546787)) (node (lf 98530627489893313900199942) (lf 1053968763756265544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033582820) (lf 882796790993436692) (lf 131957033582820) (lf 131957033582820)) (lf 3375461)))) (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 105557948629032) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 1080990361923141708) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 108859033698324) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 126452897726504) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 8265096202707324796972) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151171) (lf 909820591069544490) (lf 5839151171) (lf 5839151171)) (node (lf 16712130793) (lf 8191237162221244547104) (lf 16712130793) (lf 16712130793))) (node (node (lf 1515671) (lf 117657073008712) (lf 1515671) (lf 1515671)) (node (lf 12953526455) (lf 8855473083357955145782) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 127555160375304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7674737340853250474026) (lf 3211553) (lf 3211553))) (node (node (lf 1297071879269629980) (lf 1053968763756265483) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 5033730115) (lf 9150611986836148224064) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 7674593209172499939340) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457353))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 8633913991695816810634) (lf 123151745384488) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 8855473099850629562452) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057856721) (lf 936849887629803542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 9150666019036560490540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531287650685304852) (lf 936825693675814920) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227907) (lf 855785095276511268) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 116557561364556) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814563866) (lf 1116994970222919738) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690001999) (lf 999907975236206600) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522857) (lf 1044943977012838448) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 8855256896282189807644) (lf 1335331) (lf 1335331)) (node (lf 42336097181763) (lf 1008922871206674504) (lf 42336097181763) (lf 42336097181763)) (node (lf 1044961022799544484) (lf 999900281742016524) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3293521))) (node (node (node (lf 11074117765) (lf 85770966892555) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 1117012562409111592) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 9150621008329054142554) (lf 7449731143) (lf 7449731143)) (node (lf 13651122103079349665842) (lf 828759098794573850) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 936845490254913676) (lf 1053942377423388726) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550824083) (lf 1035927976699035702) (lf 12550824083) (lf 12550824083)) (node (lf 14967038151) (lf 747680004065902600) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1035944471588290644) (lf 121506572230797) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 9150639005135377612858) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265145767599913156766) (lf 792710503452540940) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408183) (lf 127556906319946) (lf 3408183) (lf 3408183))) (node (node (lf 55528357404707) (lf 1053928081825792028) (lf 55528357404707) (lf 55528357404707)) (node (lf 125358554259650) (lf 1053962166686400584) (lf 125358554259650) (lf 125358554259650)) (node (lf 135805189808295) (lf 101165404733460) (lf 135805189808295) (lf 135805189808295)) (lf 3162463))) (node (node (node (lf 1138699) (lf 963856091224653852) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 864785691287486508) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292552) (lf 9150666053121420951658) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986798647) (lf 7674593220167616217120) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243039678052057092) (lf 1116994971498381370) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 8265105215404137693238) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843413) (lf 891802890870751240) (lf 1843413) (lf 1843413)) (node (lf 3293461) (lf 7674728331454972461094) (lf 3293461) (lf 3293461))) (node (node (lf 6375596055) (lf 1117012563684425818) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7896161332227578953792) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 1044949475913236548) (lf 3440961) (lf 3440961))) (node (node (lf 30239724199971) (lf 8855464061865049227292) (lf 30239724199971) (lf 30239724199971)) (node (lf 118211393151171) (lf 1117021358502264904) (lf 118211393151171) (lf 118211393151171)) (node (lf 1925227) (lf 91266847391764) (lf 1925227) (lf 1925227)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1116998268757737512) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1117024657037197388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897071) (lf 7305631311597431685142) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 774704907479523466) (lf 131950455947304) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215908654132681343016) (lf 8412679162496524402732) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698586323) (lf 936845487368699952) (lf 14698586323) (lf 14698586323)) (node (lf 3113076) (lf 8191246169420499304480) (lf 3113076) (lf 3113076))) (node (node (lf 50029725442067) (lf 125353386082376) (lf 50029725442067) (lf 50029725442067)) (node (lf 136902151184567) (lf 864793387868880954) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 114361557975048) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326241) (lf 882806693846089776) (lf 3326241) (lf 3326241))) (node (node (lf 10805829789) (lf 1080990363735162982) (lf 10805829789) (lf 10805829789)) (node (lf 97322144410151951708749891) (lf 9150666030031676768320) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134604253569890156580) (lf 7305676342096147333132) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244363))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1008922871206674472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 8265123247394833252438) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132506990739664) (lf 7674737329858134196246) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1433735) (lf 864791193341919286) (lf 1433735) (lf 1433735)) (node (lf 1080969475564863632) (lf 8412553067204515938358) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 120960574963908) (lf 87963077869576) (lf 120960574963908) (lf 120960574963908)) (node (lf 3350935) (lf 127555698196516) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 123154631229516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 1080966172667117626) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 127556905418760) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 999903583229689918) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 8264979100320919928860) (lf 3422871587) (lf 3422871587)) (node (lf 55530505150531) (lf 1080980466318344264) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365639) (lf 1044942875085275148) (lf 61029808365639) (lf 61029808365639)) (lf 3424597))) (node (node (node (lf 73735) (lf 9060286475) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 1117015860944044072) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 8634103170363527299168) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 936849887898239002) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 1116992772475125814) (lf 3422724115) (lf 3422724115)) (node (lf 12349489316) (lf 954863182198439990) (lf 12349489316) (lf 12349489316)) (node (lf 14430036119) (lf 936831191234035720) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 1044931881713664038) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084556) (lf 1117009265149542484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575611) (lf 963875879145504832) (lf 12953575611) (lf 12953575611)) (node (lf 193520556818464) (lf 891789696731086860) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391803) (lf 114361558220880) (lf 3391803) (lf 3391803))) (node (node (lf 10773348921001831055364) (lf 8265096193911231774748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026937276495052932) (lf 1035951066443415624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108013067185733798) (lf 747685501624123412) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3318163))) (node (node (node (lf 614411) (lf 1035913683047514123) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 954857684640268332) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 765688910319009804) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 7231916398394055458848) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832446984211) (lf 1008911878707740736) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841255) (lf 8855401025763917086774) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 882796790993436680) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 1035951066443415563) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 8855392024062220468288) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 7010483400919983849484) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 1044946177512521798) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 9150638988642703196188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 1080980466318344268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 127555160375316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 119852807815208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143666798638) (lf 7305658333195195957270) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 647199) (lf 819749699509993516) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 8634058105779951190060) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 936856482484977732) (lf 14430134467) (lf 14430134467)) (node (lf 2015454) (lf 828753601907441700) (lf 2015454) (lf 2015454))) (node (node (lf 85231410240267290920763402) (lf 128649974579207) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2039993) (lf 954865381221662778) (lf 2039993) (lf 2039993)) (node (lf 14832853205) (lf 936853181466918920) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 127555698294832) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 1117024658043895920) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 123151745384520) (lf 15235326147) (lf 15235326147)) (node (lf 130307497681061) (lf 7305703363693911605260) (lf 130307497681061) (lf 130307497681061)) (lf 3391821))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 1008923970718318632) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 9150611998930776129622) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 6125039693076896153626) (lf 974965) (lf 974965))) (node (node (lf 1695919) (lf 954863185889493046) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 8412580088802280210486) (lf 1499315) (lf 1499315)) (node (lf 65427317907479) (lf 107756703088648) (lf 65427317907479) (lf 65427317907479)) (node (lf 3547567) (lf 7453376408669798318116) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 128652189450316) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 9150548933142830039098) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321423) (lf 127558247759880) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 999906881764573252) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 8412580074508629049372) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1026938369496236104) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 1044943974596919308) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408215))) (node (node (node (lf 1237127) (lf 131950455947275) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1117021358502264872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999913480378728646) (lf 8855491120846208843872) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 991349) (lf 1044942876024799258) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 954865384912748602) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1053942375476985910) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 882790193923571720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 891813892429758502) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 1035933474257174592) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321425) (lf 127552744226828) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 1044942878440718398) (lf 3522875) (lf 3522875))) (node (node (lf 15369347237) (lf 8855401011470265925660) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 1035953265466703944) (lf 56629748359235) (lf 56629748359235)) (node (lf 136905372803303) (lf 891800691847462932) (lf 136905372803303) (lf 136905372803303)) (lf 3440993))) (node (node (node (lf 1663115) (lf 102263909990440) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1053936877918814252) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773392) (lf 891797396467007514) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781975) (lf 855785095008075808) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044239291965446) (lf 5100863499) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 9150566945342316298294) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 882798990016725000) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 7305703380186586021930) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 9150548936441364922432) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 720652913575460876) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 127556637278278) (lf 3227973) (lf 3227973))) (node (node (lf 127005875298467) (lf 1053936877918584872) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 1053962166686400588) (lf 44535120453701) (lf 44535120453701)) (node (lf 129758144315562) (lf 891817184522125332) (lf 129758144315562) (lf 129758144315562)) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 102259413696552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477220814650114056) (lf 1035953265466703948) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906726061) (lf 936857579513495572) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887797121270128132100) (lf 117656804573224) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416622121) (lf 1053936877918847020) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 792724801734443046) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 7305766425083811184672) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100615985488019) (lf 116557561364552) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8634103147273783115830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 882802288551657480) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473693) (lf 999900283755282474) (lf 3473693) (lf 3473693))) (node (node (lf 53328528793629) (lf 1035953267949748324) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115221553312) (lf 8634085138372831739968) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007331) (lf 7231871351402665394188) (lf 15504007331) (lf 15504007331)) (lf 3293511))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 131948912115752) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173196812426) (lf 8855464092651374805076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317723713616) (lf 1044931880639922198) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302673) (lf 94567328743468) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 8855473077860397006892) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 747674506507681800) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7305703376888051138596) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 136348502523976) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 1035930175722291258) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 107759522054152) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408169) (lf 1044942877501194288) (lf 3408169) (lf 3408169))) (node (node (lf 15100813457) (lf 9150359765465805717532) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 136347495530568) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 882806691430170636) (lf 130307497435301) (lf 130307497435301)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1026940568519524392) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 828753601236353050) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1008906381418037302) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 963870381587365942) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 7382138888) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 6494019617145101828134) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 1008922874092453972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244511) (lf 9150611983537613340730) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070879) (lf 738667307118788620) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 127556637884486) (lf 3260721) (lf 3260721))) (node (node (lf 12013887651) (lf 1008892084880998428) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1008926169741606984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 891795194289242132) (lf 135805324288167) (lf 135805324288167)) (lf 3473755))) (node (node (node (lf 1188989884648439812) (lf 85771235721244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 9150666049822886068324) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 828753601639006240) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509573) (lf 1053944576715079738) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512780695877238806) (lf 8634031089679745056822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843415) (lf 936836688792256520) (lf 1843415) (lf 1843415)) (node (lf 3195157) (lf 101166210727974) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1035947767908483083) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 963875879145537600) (lf 12819292335) (lf 12819292335)) (node (lf 123709890896033) (lf 6272586616372495335436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 8855446047466539712540) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 1080990361923141704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 891803990382395412) (lf 136355080093924) (lf 136355080093924)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 105558217064488) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 1117019159478976588) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994218402152620) (lf 936859778536783892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6346382602072256233604) (lf 126450682626059) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 8634031084182186917932) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 101166881873968) (lf 5839151123) (lf 5839151123)) (node (lf 16712130745) (lf 1044942876427452448) (lf 16712130745) (lf 16712130745))) (node (node (lf 1515681) (lf 119856096297032) (lf 1515681) (lf 1515681)) (node (lf 1515703) (lf 9150620988537844842550) (lf 1515703) (lf 1515703)) (node (lf 120410684874907) (lf 104465953177608) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 1044943976610185258) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471455674396) (lf 1053968765970890854) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 5033746499) (lf 8855473088855513284672) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 8191102043237306908684) (lf 1876069) (lf 1876069)) (lf 3490121))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 125351037075496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 9150621005030519259220) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856689) (lf 7305793441184017317910) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1433739) (lf 1035922479140667403) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 837769591081353270) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685190164) (lf 127552744161288) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260675) (lf 882806693040783396) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 117656804573260) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414162721943142426) (lf 963872580610654266) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 127556636950536) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 1044949474571059248) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 9150404801462079504412) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 1026937269984591944) (lf 46734143692867) (lf 46734143692867)) (node (lf 1062975421309026468) (lf 7305766414088694906892) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 9060024331) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1026943867054456872) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1044931880908357658) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 1053942375476953142) (lf 12416606373) (lf 12416606373)) (node (lf 16577716439) (lf 792716001010696200) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 7305703377987562766374) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1035944469373550603) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732417495893935505438) (lf 9150666026733141884986) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 101164465160204) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 111063023337546) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 1080949679992668188) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561454579844) (lf 1080983764853276744) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108013067185963206) (lf 855768595756695572) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3211615))) (node (node (node (lf 106507) (lf 963856091493089308) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 7822284272944942678060) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220488) (lf 7851900936) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986667575) (lf 1044926383752790048) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678521843716) (lf 105562176553024) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 135802505339063) (lf 8412679167994082541622) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040021) (lf 936838887815544840) (lf 2040021) (lf 2040021)) (node (lf 3162391) (lf 8191237165519779430438) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 1026943869403299936) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 8043735284817523802176) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 936856482015215684) (lf 3473729) (lf 3473729))) (node (node (lf 56628003266595) (lf 9150611967044938924060) (lf 56628003266595) (lf 56628003266595)) (node (lf 127007486173379) (lf 1117024657037197384) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 891806189405683732) (lf 61030076604459) (lf 61030076604459)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 5100863528) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 8265105231896812109908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 7305649325995941199894) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774704907278172292) (lf 131950724382760) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124826914795126824) (lf 9150548925446248644652) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916739) (lf 127555160940592) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 1044943975939096608) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 125353654517832) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 8412580091001303466042) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 15570763784) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 891813893100847152) (lf 3195173) (lf 3195173))) (node (node (lf 12953329823) (lf 1117019159478976523) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 116553870311496) (lf 13356277955) (lf 13356277955)) (node (lf 1603345245796859940) (lf 7453250294686092181516) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3260747))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1026937269984591912) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 9150566962934502342742) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506990739632) (lf 8191246163922941165590) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1695879) (lf 100064618414134) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9150422830154240180278) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 91262015406088) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 7305766427282834440228) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 125353386082380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 1116994970222952506) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 999913472794427400) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 127556101013566) (lf 3326251) (lf 3326251))) (node (node (lf 6644097059) (lf 8412553052910864777244) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021443) (lf 1117009263874179144) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780423) (lf 7453376395475658784780) (lf 65428391780423) (lf 65428391780423)) (lf 3473749))) (node (node (node (lf 188423) (lf 9060319243) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 1035953265466703912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 999900282681540634) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 864793392365174842) (lf 5570207763) (lf 5570207763)) (node (lf 1458340) (lf 963870381587398710) (lf 1458340) (lf 1458340)) (node (lf 122609976631495) (lf 127553415331848) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 792724801264680998) (lf 3326221) (lf 3326221))) (node (node (lf 120956816408716) (lf 981902375839809622) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575607) (lf 981890277923422272) (lf 12953575607) (lf 12953575607)) (node (lf 193520556703776) (lf 909804095509004300) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440955) (lf 15570763886) (lf 3440955) (lf 3440955))) (node (node (lf 11611185315) (lf 8855392004271011168284) (lf 11611185315) (lf 11611185315)) (node (lf 125358554259588) (lf 1053965465221333064) (lf 125358554259588) (lf 125358554259588)) (node (lf 1108012517094375590) (lf 101165807435796) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342687))) (node (node (node (lf 1155211) (lf 1116978478555529244) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 963864884029227052) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 891789699885613068) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 7305703374689027883040) (lf 2023655) (lf 2023655))) (node (node (lf 47832447049751) (lf 1035933474257109003) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 9150548930943806783542) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 891803990382395400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 8191246172719034187814) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1053965467436007520) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 9150539929242110165056) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024035) (lf 7231844329804901122060) (lf 6913024035) (lf 6913024035)) (node (lf 3457347) (lf 1044949476047454278) (lf 3457347) (lf 3457347))) (node (node (lf 88859811120685952419553286) (lf 9150666010240467468316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 1117009263874179148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 129207851638955) (lf 107764488110100) (lf 129207851638955) (lf 129207851638955)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 123151745351720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143398363182) (lf 7674593214670058078230) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 837764098019508268) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 9150566939844758159404) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 936859781019861066) (lf 14430134419) (lf 14430134419)) (node (lf 2015422) (lf 7305658340891777351716) (lf 2015422) (lf 2015422))) (node (node (lf 85232590831888008332066826) (lf 128651921014856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 963872580610621498) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 891820483057057800) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 7305766433879904206896) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 85766739132444) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 125351037075528) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 7453277316283856453644) (lf 125909316706469) (lf 125909316706469)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458380) (lf 1026938369496236072) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 9150621006130030886998) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 828750302701420570) (lf 958563) (lf 958563))) (node (node (lf 7600842271574581133446) (lf 963870385144250422) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532083) (lf 8855301946572114755638) (lf 1532083) (lf 1532083)) (node (lf 65426780905495) (lf 108856348934152) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 7674737337554715590692) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 131950455947340) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 8412697184591615311930) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321375) (lf 15570157576) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 127556503666756) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1035945568885194824) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 909804097925365772) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490135))) (node (node (node (lf 1368199) (lf 136348502523915) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 1117024657037197352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 9150639026026098540640) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 7674737332057157451802) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 1008908580441292858) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1116992771199696950) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 891797393312530440) (lf 15101255893) (lf 15101255893)) (node (lf 3260687) (lf 909828290939273254) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1080981567373705302) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 1053947873035092032) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321377) (lf 76973196083212) (lf 15101321377) (lf 15101321377)) (node (lf 3162431) (lf 7674737351848366751806) (lf 3162431) (lf 3162431))) (node (node (lf 15369281669) (lf 9150548916650155622428) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 1053967664244621384) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803301) (lf 891802890870751252) (lf 136905372803301) (lf 136905372803301)) (lf 3473761))) (node (node (node (lf 1155085) (lf 9060286504) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1080958476085690412) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 999883787524096026) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 882806692772347936) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 9328754760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 891806189405683720) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 1044931881982099498) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 1117015860944044043) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 8412697187890150195264) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 7305649320498383061004) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 1044949476315889738) (lf 3162439) (lf 3162439))) (node (node (lf 819750800901554310) (lf 1116987273641295912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 1117012562409111628) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062978719843958954) (lf 891820483057057812) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1026922976333217832) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1117018059967332428) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 999907975236206612) (lf 16175177957) (lf 16175177957))) (node (node (lf 95117487743109) (lf 123154362794024) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688745) (lf 1116987273641558060) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933443) (lf 101166210785318) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161204) (lf 7305793446681575456800) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7896026205551422750854) (lf 117653516124167) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 891809487940616200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 127555698245674) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293663) (lf 1117018059967332359) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7305658327697637818380) (lf 15772442819) (lf 15772442819)) (lf 3342663))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 136347495497768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 9150611997831264501844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713584) (lf 882806692101259286) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 954857688331354156) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 9150620983040286703660) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 882782497342062600) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7674638258362913259556) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 136348770959432) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 1053944574500208698) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 909835981346619400) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 7674737344151785357360) (lf 3424553) (lf 3424553))) (node (node (lf 15101075617) (lf 8264961085922410414108) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 963886874261880904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040516) (lf 891813890684928012) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 1035947767908483112) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 8486529214475047567450) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7305658335394219212826) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1035927978913873974) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 981884780365283382) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 720658405899026440) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 1026937272333533268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 8855473085556978401338) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038159) (lf 747674506507747340) (lf 14967038159) (lf 14967038159)) (node (lf 3309873) (lf 108864000081990) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 1026906483658915868) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1026940568519524424) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 999881586956746772) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 9740205152082650513412) (lf 954848891969896476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485359) (lf 8412553061706957799468) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 9150639029324633423974) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7231871362397781671968) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 1080966174479351866) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091763) (lf 9150539923744552026166) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040023) (lf 127554086502408) (lf 2040023) (lf 2040023)) (node (lf 3227925) (lf 7305793449980110340134) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 1053962168632688730) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 1053947873035124800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101206689) (lf 828747003226963980) (lf 15101206689) (lf 15101206689)) (node (lf 3375425) (lf 1044946177378304068) (lf 3375425) (lf 3375425))) (node (node (lf 56628003282983) (lf 9150593952646429409308) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768226848774) (lf 1117019159478976584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355549880550) (lf 936839987327189012) (lf 136355549880550) (lf 136355549880550)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 1333091880732508196) (lf 954868679756480552) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829174300739) (lf 1080992560946430028) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856929895) (lf 127557308121108) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 702640716170477700) (lf 126453166161960) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446957) (lf 8855392013067104190508) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 855780694075883568) (lf 6107586627) (lf 6107586627)) (node (lf 16712016057) (lf 882793495277371424) (lf 16712016057) (lf 16712016057))) (node (node (lf 12349341846) (lf 123154362794056) (lf 12349341846) (lf 12349341846)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 107764488110088) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 891806192090267690) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516225564) (lf 1080990363466727526) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5570617411) (lf 9150620994035402981440) (lf 5570617411) (lf 5570617411)) (node (lf 1603345245797105732) (lf 1044926382410612748) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3162443))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 131948912148520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 9150639019429028773972) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 7674728322658879438870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 7896044233139708969014) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916741) (lf 82464848642056) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 891813892295540772) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 117657073008716) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 981886979388571706) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 108859033698312) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 891817192172601406) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 837755297430192156) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 1035944469373550664) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062977070777794724) (lf 7305793435686459179020) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375445))) (node (node (node (lf 13221798021) (lf 100064618266635) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 1053965465221333032) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 9150666044325327929434) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 855785094605422618) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1080963975187660854) (lf 1543675923) (lf 1543675923)) (node (lf 12349489316) (lf 1080963973643829302) (lf 12349489316) (lf 12349489316)) (node (lf 14967038103) (lf 882787994900283400) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 7453277330577507614758) (lf 3244301) (lf 3244301))) (node (node (lf 87971467575436) (lf 1053958870366240852) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732417495893667069982) (lf 105558217130048) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 855760899175251980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 999913478834339920) (lf 3522871) (lf 3522871))) (node (node (lf 55528088969221) (lf 1116978477548503068) (lf 55528088969221) (lf 55528088969221)) (node (lf 125357547602052) (lf 1117012562409111624) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108013067185963174) (lf 882790193923571732) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3244383))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 9150449846254446313516) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771788) (lf 108859503460360) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2040055) (lf 7305676353091263610912) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 105557948629003) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8486466144289054965814) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 127554354970632) (lf 2040033) (lf 2040033)) (node (lf 3211543) (lf 1044942876830105638) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 1026943869671735392) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 8265096213702441074752) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 6125039685380314759180) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 1044957172494745668) (lf 3506497) (lf 3506497))) (node (node (lf 56628540203047) (lf 8855473069064303984668) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1008922871206674508) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 882802288551657492) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 116553870278696) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416439491) (lf 8855401042256591503444) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143666995246) (lf 7674584207470803320854) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 253963) (lf 136348502523944) (lf 253963) (lf 253963)) (node (lf 11216124835161333678124) (lf 8265123224305089069100) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916691) (lf 96764875882544) (lf 14295916691) (lf 14295916691)) (node (lf 1933532) (lf 1044949473497317408) (lf 1933532) (lf 1933532))) (node (node (lf 50031738740763) (lf 126452897726536) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581241) (lf 9150449853951027707962) (lf 1581241) (lf 1581241)) (node (lf 999919527894007962) (lf 12348932104) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309861) (lf 936849889374634032) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 1117019160754192486) (lf 10805813393) (lf 10805813393)) (node (lf 13624713411) (lf 117653516157000) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 828759097855049740) (lf 128108474425541) (lf 128108474425541)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1053958868151468072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 8634085150467459645526) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132506990543024) (lf 1044943975268007958) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433759) (lf 100064886849590) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 864791188845625398) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 96760244633608) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 126452897726540) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454634) (lf 9150539925943575281722) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321435) (lf 127557308121096) (lf 15101321435) (lf 15101321435)) (node (lf 3375405) (lf 891820490707484740) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 8855274910680699322396) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 981902372551442504) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 7674737324360576057356) (lf 61029808136231) (lf 61029808136231)) (lf 3490133))) (node (node (node (lf 319495) (lf 123154362793995) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 1117018059967332392) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 8634112177562782056544) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 127555698114586) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 102263641669690) (lf 1812127763) (lf 1812127763)) (node (lf 1507492) (lf 981884780365316150) (lf 1507492) (lf 1507492)) (node (lf 135804653068487) (lf 720660604922314760) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162383) (lf 855785095410728998) (lf 3162383) (lf 3162383))) (node (node (lf 120957017759884) (lf 1008923973335646294) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953575599) (lf 1008911876090298432) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 936825693675880460) (lf 15101321437) (lf 15101321437)) (node (lf 3473723) (lf 7305793463174249873470) (lf 3473723) (lf 3473723))) (node (node (lf 15369281699) (lf 9150539909450900865052) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1080987063388209224) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 855771894291628052) (lf 132506789404901) (lf 132506789404901)) (lf 3375457))) (node (node (node (lf 1269899) (lf 1116978478823964700) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1026915279751938092) (lf 11879702695) (lf 11879702695)) (node (lf 131956429430990) (lf 936825696159399948) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023639) (lf 7674638256163890004000) (lf 2023639) (lf 2023639))) (node (node (lf 10256632915856606773254) (lf 1116998270033264704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 8412697182392592056374) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 936839987327189000) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 1044943976341749798) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1080987064931844192) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 8043744292016778559552) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 7305631306099873546252) (lf 7181459523) (lf 7181459523)) (node (lf 3178821) (lf 936857581526843462) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 94562832187432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 1008923970718318668) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 129758144512202) (lf 108863999754260) (lf 129758144512202) (lf 129758144512202)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 125351037042728) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982089117834) (lf 8412724220483030745172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 828759098526138390) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105864873558022) (lf 94567060275244) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 132504104607919) (lf 8634085127377715462188) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 76967156219912) (lf 14698569923) (lf 14698569923)) (node (lf 16510599358) (lf 7674593222366639472676) (lf 16510599358) (lf 16510599358))) (node (node (lf 85232590957989897477251082) (lf 128649974579211) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 981886979388538938) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 936856480001851400) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 7305793455477668479024) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 1026906483658653724) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 126450682921032) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 7674638245168773726220) (lf 130307766132933) (lf 130307766132933)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1053959967663112232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 9150639020528540401750) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 7010483408616565243930) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 981884783385329718) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 9150449851752004452406) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 114354578161672) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 8191246171619522560036) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 136348770959436) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 675616911396077580) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 107764488454212) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 85767007830044) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128261) (lf 1053959967663112264) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108608643271) (lf 1044949472155140108) (lf 128108608643271) (lf 128108608643271)) (lf 3359067))) (node (node (node (lf 1630343) (lf 819740903416971292) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 819749695013699628) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 9150666047623862812768) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 1044946174559731738) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 1026922978950807610) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 7896161326730020814902) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711868629) (lf 936833390257324040) (lf 16711868629) (lf 16711868629)) (node (lf 3293455) (lf 936849888703545382) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1117010364661170262) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 1080969471201968192) (lf 12819325111) (lf 12819325111)) (node (lf 123710025113761) (lf 7305586270103599759372) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 1044943977952362558) (lf 3244351) (lf 3244351))) (node (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 1080989262411497544) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465828) (lf 936838887815544852) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 9328721960) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1116987273641525292) (lf 12819226791) (lf 12819226791)) (node (lf 131956429430928) (lf 792721503199559712) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577650871) (lf 891813892027105312) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 116553870278663) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 8634085132875273601078) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 936842186350477320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 882806693443436586) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 8634058116775067467840) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 7674584201973245181964) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 1035923583015338118) (lf 954863182198259752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1026943867054456908) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207784521898) (lf 936856480001851412) (lf 129207784521898) (lf 129207784521898)) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 1116994970222805032) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1053968763756265548) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 127556636950548) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293082253) (lf 125353386082344) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 7896161321232462676012) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107619411) (lf 127554489851942) (lf 6107619411) (lf 6107619411)) (node (lf 25233924212) (lf 7674728328156437577760) (lf 25233924212) (lf 25233924212))) (node (node (lf 1319063) (lf 117656804573256) (lf 1319063) (lf 1319063)) (node (lf 9076653868811560468630) (lf 8634112154473037873206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 936845484885409800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 1044942877098541098) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 1117018059967332363) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8486529200181396406336) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 7453232280287582666764) (lf 15772442787) (lf 15772442787)) (lf 3408201))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 116553870311464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 8634112170965712289876) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723467824) (lf 891813891356016662) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695889) (lf 963864887586111532) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 9150638997438796218412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685304900) (lf 891789696731021320) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3195139) (lf 1044931881579446308) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 116557292929100) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 1080966172667084858) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 936857579513495560) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 8191246178216592326704) (lf 3457321) (lf 3457321))) (node (node (lf 8265006124671624773776) (lf 8412535038512355262492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 981901273039798344) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040484) (lf 936849886958714892) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 1053962166686400552) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1035927979182309430) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1026920777310076982) (lf 12550824099) (lf 12550824099)) (node (lf 14430134423) (lf 738672804676943880) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 7231889380094826070054) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1026937272601968724) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 9150620990736868098106) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038111) (lf 765688905285664780) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 936859785516154954) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 1035913683047874588) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1035947767908483144) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 747682203089190932) (lf 127008828350631) (lf 127008828350631)) (lf 3539291))) (node (node (node (lf 1188989886728839174) (lf 954848892238331932) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 9150666050922397696102) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 7305658338692754096160) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046450943836164) (lf 1116994970222804999) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 8043744286519220420662) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950549) (lf 101166075904008) (lf 16711950549) (lf 16711950549)) (node (lf 3277077) (lf 7453367402570055188518) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1116998268757835840) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 7010456379322219577356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408193) (lf 8191291225207982391364) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 8486529180390187106332) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 1080992560946430024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 127554489204756) (lf 136355549880548) (lf 136355549880548)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 1333091880732491784) (lf 1026926274868150312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99739700883462732043010058) (lf 1117021358502264908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 127558247759892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 774698310208405636) (lf 128652189450280) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446953) (lf 9150539918246993887276) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 909823889604427824) (lf 14430150867) (lf 14430150867)) (node (lf 136905708339384) (lf 7674737335355692335136) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1269787) (lf 123154631229512) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 9150666024534118629430) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867162) (lf 108863999754248) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293473) (lf 127554758230058) (lf 3293473) (lf 3293473))) (node (node (lf 1297089473536073758) (lf 1080990361923141643) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 6644359235) (lf 9150639008433912496192) (lf 6644359235) (lf 6644359235)) (node (lf 1603345245797105700) (lf 7231889365801174908940) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3195211))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 136347495530536) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 9150666041026793046100) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132506789224625) (lf 1044942875756363798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302663) (lf 837769595577647158) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 8264979114614571089974) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832804037) (lf 84664140333064) (lf 14832804037) (lf 14832804037)) (node (lf 3326211) (lf 936849888569327652) (lf 3326211) (lf 3326211))) (node (node (lf 6862900449933387776138) (lf 123154362794060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 1026922976333365306) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 936859778536783880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 936853188446388286) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 837755297698627612) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 1053958868151468104) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 7674728317161321299980) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 1105927) (lf 105562176487435) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 1080987063388209192) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 8486529217773582450784) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 891813891624452122) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1080963975456096310) (lf 1812111379) (lf 1812111379)) (node (lf 1507506) (lf 1116992771199664182) (lf 1507506) (lf 1507506)) (node (lf 16577650887) (lf 891795194289242120) (lf 16577650887) (lf 16577650887)) (node (lf 3260685) (lf 7674638259462424887334) (lf 3260685) (lf 3260685))) (node (node (lf 120957017759898) (lf 1080980467862077524) (lf 120957017759898) (lf 120957017759898)) (node (lf 106115691405495) (lf 954868679756546112) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556818512) (lf 882782497342128140) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 127557308973136) (lf 3359035) (lf 3359035))) (node (node (lf 88255274378863047984037892) (lf 1116978477548535836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 1026943867054456904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076843046387410583718) (lf 891797393312530452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 94563100852268) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771784) (lf 76973665845260) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712130791) (lf 828759099197227040) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836371475) (lf 105562176585792) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 8634040096878999814198) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475983060) (lf 101166210138120) (lf 136354475983060) (lf 136354475983060)) (node (lf 3227927) (lf 7453376409769309945894) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 1035951068658057312) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 8634031095177303195712) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 828750301761896460) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 127556503060548) (lf 3522881) (lf 3522881))) (node (node (lf 88858040197222780681601030) (lf 9150620974244193681436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 1035944469373550668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098538) (lf 891809487940616212) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 117653516124200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 9150548947436481200212) (lf 129206509461699) (lf 129206509461699)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 136348770959400) (lf 385055) (lf 385055)) (node (lf 11216124835161333678120) (lf 8412697176895033917484) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698602707) (lf 114361558278224) (lf 14698602707) (lf 14698602707)) (node (lf 16577716415) (lf 6494001601647080685604) (lf 16577716415) (lf 16577716415))) (node (node (lf 50031738707987) (lf 126450682888203) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 102259682246714) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 882809985133166600) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 999900284157935664) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 1117021359777448042) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 119852807848008) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 7231916387398939181068) (lf 128108474425509) (lf 128108474425509)) (lf 3342667))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1117009263874179112) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 132506722107568) (lf 1044949472826228758) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695903) (lf 100064886882358) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 7822284278442500816950) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 12348194824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 126450682920971) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 8412679170193105797178) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321431) (lf 114356591919112) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 936856486981271620) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 9150422815860589019164) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1008923970718318664) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 8191246158425383026700) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359063))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 1117019159478976552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 7674728324857902694426) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403111059) (lf 102263910105146) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1026920777310109750) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 747682203089190920) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 882806693175001126) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1008923973604081750) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1026926274868215872) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 999876089398591500) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 8191237178713918963774) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 8265105201110486532124) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 1117015860944044104) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 882793492458504212) (lf 136904835916005) (lf 136904835916005)) (lf 3408225))) (node (node (node (lf 1400971) (lf 100059182333963) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1035922479140896812) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751184) (lf 765696606900404250) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023607) (lf 1044931881311010848) (lf 2023607) (lf 2023607))) (node (node (lf 10256777031044682629126) (lf 9060319304) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 8634058111277509328950) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 127554489204744) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 1044949473899970598) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1117015860944044039) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8412679173491640680512) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 7674566187574735667212) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 1044957172628963398) (lf 3195205) (lf 3195205))) (node (node (lf 127005338427555) (lf 1008900880973791272) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 1117010363385823308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129758144512170) (lf 114361557975060) (lf 129758144512170) (lf 129758144512170)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 126450682888232) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053955576127045770) (lf 8634085149367948017748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 7305703369191469744150) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 94567328710700) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 693631310173929480) (lf 14698569875) (lf 14698569875)) (node (lf 1818814) (lf 1044926384021225508) (lf 1818814) (lf 1818814))) (node (node (lf 85232590957989897410068490) (lf 128652189450312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 1008908577555415098) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101304989) (lf 999906875724562440) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 7674728336952530599984) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 1080949679992406044) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 128649974612040) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 1044931879968833548) (lf 130307766132901) (lf 130307766132901)) (lf 3539277))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 1117010363385823272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449747535) (lf 9150666042126304673878) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7231844337501482516506) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 981884783653765174) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 100060658991158) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 122052099080200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 1044943976207532068) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 963886877818667092) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 8412724206189379584058) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 693631310173995020) (lf 14967070935) (lf 14967070935)) (node (lf 3178801) (lf 936857586492899398) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 954848888547246108) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150469) (lf 1080981565829988424) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108608643239) (lf 936825695689637900) (lf 128108608643239) (lf 128108608643239)) (lf 3391835))) (node (node (node (lf 40134925950981) (lf 837755301926486044) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 9150621013826612281444) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 7305649331493499338784) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618670227) (lf 1035930175722176523) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11437512784544503578662) (lf 8043735279319965663286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761493) (lf 882793492458504200) (lf 1761493) (lf 1761493)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1008926172358901850) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 1116998268757803072) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 7674521151578461880332) (lf 15101305041) (lf 15101305041)) (node (lf 3277119) (lf 8191246189211708604484) (lf 3277119) (lf 3277119))) (node (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 1117018059967332424) (lf 56630687883331) (lf 56630687883331)) (node (lf 1117024664621465828) (lf 101166210138132) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3514795))) (node (node (node (lf 9887652997285959254020) (lf 9060319272) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 954857684640301100) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 891800695001890848) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 936849888300892192) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 116557292929096) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 9150593966940080570422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 127554757672968) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293467) (lf 891813892698193962) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 1035953267681312868) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 9150566950839874437184) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 6494001588452941152268) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 1035927981061849222) (lf 1035927976698888232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1053965465221333068) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 999906875724562452) (lf 16175177963) (lf 16175177963)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p35474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea877c1b503b91cb6396821a8db7115c2e9409d8db60272857c055215d43b6063844f0175430e063871788a202ea377c71701051b9e40386e68db3014404e80510db2209437790c301e943ae1fe862108d543a63bd86bc8d5b014403886ad2199439e40b87710ede0dca872c05b0b8a0fd2862c38b2189416e82d809ca063099c81850e38efa1e3e41b878ea1c301dc13980ba884301e4210505d854602ea3bfc09d20ba03da36ac09d0daa1b6441a88250d7a1dfc031800707c1109603c8424a1bf016c13a80baa1bb0ffc23450d982c601b486c50db85b61c7a86cc0d505b641ea86bc0a7055d43562c581dca1a700e404150d18d821cba866c43900a20e2c86650cf80a243361fe83e2a193432404e50cb8f4211aa864c6d90d82019236fc6df0139431e02880f6a18b17ac20950c385ae07ea7ddc54d1f75430636087a4a17f1b5404e5035a06a07c240dc83d1036192285ec62f055d42ee0288207007a018285cc6c10e8142de10482610e3d42d61b48296a08b1534237471f80a241943e8871f03de00440029044a0cb014436286f320c9416e82d81f28ebf201c3af50b38c5e0aaa824c09d2092063a858c22f054d42be06a816100de0c8416d8119214242b682f86faa09b005c04e904d0d4d1cc63e887308ef320943bc47858ec61e1238bc71701391b5e36b809c9f7702742378fbb0da942ae01d80510276018c854c6e301c9429e83e8188a0a706d482950a580a201fc03190a38d821b32850c0d501e9085e1908216a13f121c29384f6a04f016c813509d80de085a84dc20d0e4e20ba84cc28906e51d4641e8750a12f01440ad818901ea425682f870aa1271eac3b186d2a1231cc43e886d0a11f02fc12582a6a0eb01cc05f824b20e942364158768a117071c169508984ea07ea341c683210f1a44414883d10751c9e40987268d6f1adc3da502784ea409a7f2c47d0aa11efe41e87be8ecb0a3c1b5474f8e9e211c3b2482b905a20aa36ec6dd01391ebe41e87ae8e571cac7f28290a10b0dac35dc6bb0e9d1b8e37188370d7d420e10c872d813a41343965081906a1caa83fc1af0b6a07d238dc8250e3541f638586c1904a1b0283bc055041241da83dc053013a417407d5079908e1d3a83bc03b00c11b2e41b86caa05b40b41494fa18c921a447d08818a073192481c87e0a0eb0124045506980de01540d7906904321c64839c8370e59416e82d871aa0e30154834505782b204f404e80810e2f1b5441a86c88d6308dc14946ad8f0a027435886de8d4b1c5c38f86a50d5a1af43c19056a0df1b6404e5057a0ae0192836c09d07c61b64835c8250efd41a60d781f0a0cf0e2c25b83e6a0cb018400180f4a0c701e422680baa0c3417404e5059a0b2027282fc8250ddd4176377905b904a1b6282cc6db1fba03d23a2c6ad0e89415e00383e28dd720d4375505580a600f4815c061013a40ac35e505384fa016c17481fa8dfb201c37e5041a0821c5a828c16101e9413e41a87168df320dc37c477b906a1dea826c8370dad412e383818aa09340ac383413380ea04ca823c0a3054d1bc637888070e39411607a806120871bac820c8350d7940fe0c4903d81ca1c2481dc8370dc540e64238818a06701dc81950378d5a1c7a3fcc83d0ff140d638f809d0d5a1b72819c27b045104de03a8136a06306bc0f7413781ae04da817c291205b027439f902b906a1b52814c05b04fa409e0da81fa9023189435ac6b510211d3603a81368d731ae43a65025837e070432b46b78d6e20c23b2c76506d9408e3308680a04306540aa501f818a069a80ec66707ba12f280dc2b9059d40663ee86b70eda0db235dc6bb0ec9405e2a8865d09021f643d884a8a02b06dc02481dca0271d943a3c8470e8d404615d900f86320b3a806c315059d402e15d82ce903b207432447b1905a1ec23dec7bd108e1c02804c66d0d35401e3e287df0ead40163d69003908e1ef2359c6b30e960b82800c4f71fff19243e0882d10393ff63d687b7908e1eda7fdc2a5053a02ea2c4c02f006216227fcc27b04493fde13c82269feb1a047f9c54f08fb20ac41687d888eb11d4053847c9fe3197424084a69fdf007401883ca9fdb06e40db83389fd70cdc19c8fe980ee06dc13d82269f6f0e6c7db4fe780f2114c1cd84249fcb20d439f4fe388ae05f426b85488eb720d43ad4fe180ba0fc433c83ee9fbf1e047eec8070de13f6e1f88fd98b7a170432b4fd785760b327eac0ad016600d27e9c65b1fa3164c7e7c6910fca20b441f41bb837206ec32b4fcd80ba114c1f74fcb88a23f260b985488f9320d43e44fc78aba3f16228847a9f870abc7e0c0b5034d3efe061837b055d3ef6234877b1f7720d43d04fb98cda19cc2ee4fb780f2114c20e45638ac61a527dac5570d293ebe03c83951f5d3ece2278fb180ba0e4c1f84faf889a10727d6c44f07dd3eae348836b107620f43b34fa983b6075401a4fa788163e9627a8fa38d221ef47d0c84710713e7e0de82249f3b1964341858f1f3720a43f1c83d0fc53e6611c8f978d221cec40988409f2b102c27d46858cb2198c3424f9381ba04c2343c6590d0d3e4632c86650d093e3e249849500693e3614686269f170ad419f83249f1306f413c82029f0f149c7c2c48709e93e0e14682389f03079c10646818cb21a027bfc46308ce30027bec3dd0801) (ReplayFast.packedGroup 6 0x2328b0c0c522c146561f190e900c9067622b816d09a64654283819d0a911c5e0b980c50e2d469e0a0807ea34b098c1b48348a34715fc2fa51a184c60da436e87610691467e21580450105467628f8154a33700fc1fd83e31b7743a40314db39b7616d46d9519984ee0dd485e453d8a7a125c286519782ea035c09751958a0e3e4a8c9c6750d35464606d82bb025d131e082918d098e14328c7c36902ba429a242c16705b603d210dc20904ce06bc028806f007641dc06686bd0d7e1a8c8279081207640c4838821b0cd20b6416d8571064e03a43a98485100d46362668104a317077415e82cea31301142168082a29f18048a75187825e04cc06e850ca207161c88151858a421a528c1c6770d3146061cf839d0cad1cb6037826906421cb2820d04103e145fe22783f0a2fb201c3e084f4a2f706ac85d904103dd45e615c82cca17b031c85e4f4b887e3d2a8bbc43d0fbd45d602c817b017545ce33a85370d3945c601c83ff085a45be03190a3010145b6809836aa2d70124047504b8dd6412a8b4c5790b49459e2ff85f8a1e30164878462d8c5a1a528b2c24d0d29458e135906ea2c315740d3515f82fe0d928aec32102c604628adc11921b3436437d5159854e0abc3038258a2af09dc0bf90c2a2ab0e1c1f051538d961c221c8c3910ee5454622b84d707e9453e2bc85faa29b1b94366514ba0fa062a8a4c3930992115c1f7512da25a03928a3c61f0bc145162168080a2870b5c1b25141a0061f542a7513f8072018289ec2cb0cad44ee07b86f103e944e62278476a26f18a434a425184a21a5289ac327226741e4411513180660f32897c1bb03b944b637586e0a25712dc07d51298fbe412a865c7df2195449e3ac8648a07b40f40c550ad81ee42b408d51258fa21862355c6e70d55448e1c983f6a2430aec19c511f845e023a88ec3231f41446e1c18364a2330c7408c51178d82019288ac38707c5444e33a8698a2231dbc348510f8b420f3a886c7bb1031442e80184f4a21303540ac86cd0d921b3c82f86f70e1a03d408c818905ae441e18e836706c943d603f90ed8d9a436637280e4a1a71ae432450cf8b42431e1c983ce8e5701bc11881ad0e554316348876f06d90e661cc83970cad42fe0248251011d42de117808aa16b05943ef50ab80c2410c82850a58cea14dc34c507f90761f742a75069818a11da833c79d10750c1626883ee85ff0bfc32783048db3016c36c472b84be1caa377c06b0ddd40d602a9034a0b7015482d4fdb80ba3f6a356c4410d591a9602b86a4a0ab056c82a421780de085a822c43d20893f0e13190b4908f01c4862484584da4362421c05720fd21062219066907f033c855483d80d6429241cc0c31f8520de0ad90f4906b0174876482d82b6431a412c15b216d207621d90ce902701ac869480b84ce41a2032c05100c90186028806080c70144031406780a2019a2c8c65b0b210466036811883df01540f7408380d6020a10cc06f0431046e036811a823f01b408f43e380ae0f8a03fc06b00fd1046038841087c3015c1f043e780ae0f9a1f2c05707c90476036811c83eb01540fa41f180aa07c20f9c05503e503ee02980fa81ef014c07b40f980a603e207ac05301e9103e038840e810301ac040480988ca10ba255c65d095512a632e84a8843701bc10d441380e2104a253c65d094d164e32d85928b1b196c2c6458f8cb6163a403c82d10391fc641687f08e9720b43a54725905a1c923f2c82d0fc9200e41e88388f3320f43cc4737907a1cda354c8250d511b9641286e48fbf20d485f46a3906a1a8a3c6c83510051dc641a878c8edf1dc43b747598ee21d6239ec7710e791ca63b887288e0b1dc438247dd8fbe1f723e2c7df0f891eee3ef87ba8f6b1f7c3da479d8fbe1e723c5c7df0f150e4640983908ffb204c3fe47f390261fca3cdc8130f351e2640987888fcf204c3f346af908e1aba3fbc8470fed1fb642387ec8ec71d8c40547d38ec61f4a3d5c7630f551f463e888088e2b1f4438a47cf900e1f3a386c8070e191a9e41b86a68eef20dc3bb4713906e1c4a348c8450d2120ee4218690907320ec348482390721a42410c8410d21207e41f86908c93208c3244819904219223b9c81f0c911abe40c864887231dcc1c840178d5e005a355c6ab002d1aa635480168d4f1a9c00b46a38d46005a853c051214d4416190816304d20d22818c0552061414606a805320a1439622790e4a113016c8444ff780ee3fda7fcc0771ff13eb602e8fac9f8f03147e3441d80f21072049c0730125023e039808e83f7016c0fd441f80f2107a211c0790845080e02d820283ff016c0ff41fd80b607f2100c05b040108b603b822c844b01dc112422780ee089a114c07704513e7e03b8f9e845701dc11543f180ba0fc2082c05902090236039808c811701cc045409180e602427c9c0751f2504c603a8130825f01d4097413580ea04d21f9c05d07e50fd602e83f487df01741f74fcd87363f327c4c05b1f111cae3958218a14f429c03051038b0a00d2880c03b215241da39dc8130e7543fe1318369052142560b190a1212a0622850c16300aa0b6c8504fcb8aba3f2a87ec5a1079943ee2b2847a87ef01741fb50f98c06095a3b0c7d10ec11e5e3b18796a1ef1b2437bc8350ded43d606680f487a300c41e850f380ea05e486150f182de)) (q (ReplayFast.packedGroup 6 0x4a1e18a92869cf301e403a8e78a51f199415a928ea52b01e403b85f89bab194c16942e18cca0b826b3c56d0b1d22c68f780ab01520d946ea885d11621964401876706da06046b352938ed220ac3434dd58cb2217c07682b50cca0b846b8c8030e91359e03980751ae2359a359c0ed0d653686332928e9ae336846ea813f1ae138f63a887489acf359c71e529180e601d471d8d6502823722947c2e10d024a3635c88328d67044c19386b30ea54a2e0d786a2a26b044c89a52898072018c851881291a701cc03a851f0332054242fc8d310be47be0398075020e0532469c8af005202a408280ed0212234c27288e90cca041c34088270e8e4a1c8f782e0a50f0acc1674917922e207a726d1cf094d372e32c86829acf372c0a08d669b4304ec09e8d4c91a7234c45780290152041405583651c9a368273cc4970a7e1452726c139015200a408280ab06ca027c8b981a69b4301cc7268da1067e4a1a6d0cda1027a39e2943ce4d00e645cc46d81871ade04fc6e94e4d80ea38ec7268187067e45cc46d528584f206f40fe5283a08603d2940c1b52036422293fc27524dd49f6025808e946728cc51383b7142949ee31f8645097949e61099277904641e419252758386071432b52738cae071419c527180de097c36e526f836a07f2871c44107160f9c8718412a4db01540d586a2a4d711141c585b507cd49a62da83e4a4cf03543bf526580e2110c3ef5263817e090c047526182ee0cc4097525f8bd2089a92ec0c302e202ea92dc0c324b305cc05d52578c5e113c23c525584e60904929c1b7044949460b89230a49f15b47ce524d8b263e6c340494b892e252a925c56d0b2124ce91180bb00ea0ce247bd24b11ee0ee4499524b87760ed448852498852109c6a752478cb249168438f90a4870a347d552418d6a20ba6ddcdbb07c148fe20e85fc8dc703943718062a47b031405e8d549bd309841328de8a47700e42148080a47313cc20750918466424291bc7630e6548d60d7909180fe424484e523382c2035408c523184ee0d92917c277054d48b62418fa6a457428c03f52298fba20ea913c4390efd48962f58618a44701dc13d80baa443187c30d521f8a36054a90ec0db065e14fc3a6521b819a035469f521981b61d3290bc6a70d7d485615d83648eff014c3bf50d1a1a24272909c233242306bc84e520f809a00d2906c25f035a08c410c520b8c420a5a904c4d1240f05d406b8104a40b1324901c45707e947a622991e89b8b37142648dc2a0c3056c83080f8a40305dc198827b06c947fe1988ff8a3fb0cf41088334a3f7093c158c0bf011d0aa615880a5055147e61a782c1066947de2b5858ea3eb120425451f38a3a1a528f8c4970a1d47be19e838086531a443ac8328a3db15a42fa51eb8bfe1a528f4c39b07e10f4e3f287fa87930f2401083d2a3cf20848f2c6b50c4d478e060808ea3c3012c8efc3950795477632985aaa39f1ed441d51cb8f5e1f8c2c68645094d46ee0ec82d2a11b0aec169505d862a0b523ccc7990fad264e41087fd0be1263e32885a70b4a01341cb83ca93130aec4c0c221067125c62bc85f492c7146c4a549598fae153a4a5c1290a1d11f623e8680926f20c434049178f6212a2479c8290d0122ae2be857b0069222e248850c90e318fc34047038c9a143227ec5170d2901a63818069131e13f43e187fd111626248e689810d2a182443888aa8e0713f43e2870312e214744a5865d1075222e034898f0d2a21c430188aa90e313f43e1873b00d601bc11d828b1115215e14d905c80d323cc438870312e214e429d84fd0f861ff48dd873b0f8220ac42b806900d601bc2ab863504fe24dc34d827701760a8c11d88aa91e713f43e086990cbe19b48df899290e313f448b87c2900342341b644fd8e0625c427e86990c9e23cc381897110e201ac03786950c0e46ec45588010e7a422c11e49178ffa46ec34a4537851a08ea27ec06d00e2149429a853712c6256424384fc91e723cc48b8962926f197c33686811325245e4c791cb0cbe19b44c9868110521e6449b807100d610c42318916a3971c0c4b891c78a6a1a62479c70312e201b403891b709f6252c24384db12b121c603680710a2e147443848df862a0e0a438c963236e252a3cfc2210bed1c0e3cf869500da01c4035870310e2148428d894b12c624dc8db87c30f36472a381c8df11e6471c381879b00e201ac49b91cb8862118448b48dfa39e472c46f91db86a21a6a8ecc79b0f85475e15d8334a3ab0a8431a51cba39e01b403791cb0652474e19e869aa39701b403887570eb21f14348865d0c7a252c27d851912c51e7e3cf898f237618143fb89810cb6208a3ffc1b7044d1e7e3ff879f126e01c403591ca8f3f01c4037879b0f3e260430089890be218ec410479f8f3e1cf4035806f239a262430191d311554736038806f23711ffe038806b0ffe1e748e651d3847a072c44551d18d0220ac3fd51cf8cda264c32c865f0d05473649b91cb88ca10c28e4c697066d471e036806b238b061c0a151c3a13e47063e091bf90561a028dec45108e602ea8ddc07100de18142ff8981131246e62b685f0a36f120c27d51b58cea1a828d9c0550f0641ac81b91b1a0de00340f851af80e211143ef51ad80e602f405d51ab87260fba3f9c5b90ee71fcc3b951538312454c03f51a98096) (ReplayFast.packedGroup 6 0x24fe2848fb69273099c0fa493182ce03ea496c16101aa04ec85649298afe190c32091a30bee101410884f5200e0c92492c8210ffa17b23abc7570f8a13da487c7fd0f85242602d81fd005602ea472c8290fc616323dec2b5022640020a1c4f70f7a050a470c6730d3123761dc88db8ada163246cc51f0acd235e185901a91a319dc1a9869c919f125c28691e909b1232e1db858c918f05c491144a58c8a12942c848c38f3a1fa245fc5a70b4a01348ef48bb80fa22e6410879b086922d615f82d29013419c40448af8c1a15bc2f643d1803a0f42454c1cb051208fa44dc04b0125224e79e8d1507f63d122fdc01b116217ea433ccef1dae0fec76c45fb862a006c2fd88670cda17ea433d2990bc21a3a2fdc01b253217ec45885de8bf702ac01581fb00364a6418a85fb119e224c44c89908bf7006c18a807900ee226c2fd8867111a223c453c60d1ea517ee463801b062a01e403b88a71e0a3d2434088290fc617ec4c585eb1ea517ee03c807300ee453c30185fb130609642b481c70b1d229e00d8315015600ac0fd88991ea601e403b860d10ce232a44dc0ab005607ec18a899511a2225c44cc1e71dc1219e30185f88953006c457831505aa071c0ec84a909d6491c47444a991ba236446b83b91fa5054682080648037054400d88e90cb24914457401b82a2226c4578315003600ac43384ed0cda1a3c25488e1113212a4470889b0156027c03c807711ca21e415588a70516079c766914f1d86238c2f58ed2914f2374472889b0156027c00d802b10f20aac0ee828b0396079c74b48998bb623740ee88790396079c74c44a991b6226c05680ab013e006c01585d90bae21e446b88e5055611ec46e81dd0516072c2338ea4833f06941c0415182a213b40a8819f25760c54456887500e601d449e807d254a22644b44151a576054418a84a9254225a4456807300ea229c9548874914f24f4039807500fa22660898d6490d719a42b78fa089bb19cc34d44a9a576054418a893d12a225f4056809f005a006c967892482a30c54056809f00e600b400d84a9114a21ac0a888991cf211dc1e584dd1286243c4b0893109060ed42538da30f5a400c27a84291e6d137618a84a9114a21ac0a880ad013e11dc26e8903125211842a787d7192e200a44cc31509522294435815112ae24fc26ec65d00e601d445b81810299054605680a900e601dc03a92a10a4213740a888a70a9236a47298f03064208cc79883791e2d21ae45284a9062a22a495084dd113221aa454c4a91152139443548a9914a12a418a88a909ca226605680a900ea254c2a4889891530c54039802d003639e4453893f121224b403e83b50796368a452c66d1147149434c486f8ad6196c7d044a9895212cc05680a90cda21bc03980750a3647ba254c66d0951227e1c5904c9133044c72944a9895212cc05680a910df152434c48678156218e01581fa89530c5403c807509522174289451588ca41fa254d2a1095219ac15a8073005a006c03b86930796145448788a910de250c49883b500fa1974240896d1b1e084c4b94515a54212a428a88a511461974240883b0f6a129c1da889e8a2b0c5433582b510c6217428a48638d264a8403c807712521974240883b1f421ed42b491f50bf6218a28ac07500f2145429292a100e601dc44c886700fa22d432d8c71128e084c8a7894c916b20ec3ee854f08c2240a44cc3150cba120441d87b5094e20ec3ee88210e7601e403a82cf05aa19540e385150a4a22dc2a78181085a0e0c13f823e90c7197441d87dd10c624e410992af18ed12a695d831500f201d44688899118622d445f92a1117239e445d84a90a4a145442ec655059d12a632e883b0f6a01cc03a8481116e0604254814d10ba04ec94848b580e601d463d885d255222d245bd2290aa122d645c88c3015a027c016801b116a22dc967c477079611841da8f36a59b01cc03a815298f7044c27288c309e202b405480750a9222ec84f85270f8a31ec41d4899862a4b3c0cf885d02264b3444c52cfa54a22fa966c07300ea359403e88b6a59706941c152958bfe4a52964c3bb0b1925b603c8077229e17ec4b68569258f0eec962c81925871ed425352c18c0a1a5295fc40b1f0d4af61dd84a6a577196495cc803256f20a434352b58afe17f2959c2131e094ac68e99278a55f01e403a813b059e154432a8dd38a4a14526e4cdd31b9204f46a548b180e601dc30488b0a53301cc03b82a125314ab63498256a55701cc03a92a98a42054a0cfc07300ea067a952c51725494a9e30d87d10db9051634887050289231e3328661118d4a9603c80750a6a14420cfc51f033e0542951c40b09e94a8603c80750a321aca943c483095147be0cb815090bf15b4109840b0be11ace248851285c302a442f91ef05c24a1c01481051cf2139443a88d112d20ad408983270eb21acc31c86908d67217c94391ef05c202a4014810509ca21d446882b51cf21acc4b4529f8a4a13da943c33d005202a49438104a53b208435a862298ef01dc03a832b18ee44ca94dc6030d294a6630382568eab1ff43aa48119022208294bc821251f1f9c2c642e1815200a408282e1067a4a1e33a84cd0d3922c60ec825885c347bc42f80ed05c24a3c42e42e190be22c401480a9250e041473c80ed0cb2200c34887490eb20c9c08982e1117d))) (q (q (ReplayFast.packedGroup 6 0xb6c136906090a7119c230893500ba34a44298c6d00b633cc02c8ccf08ba02cc057804f004e042c65d8ce1019a056c95784b30a9213c468f90590dae1b7c16c878f0ec634b430c861b0bd215bc74b8489081e107c6924d1f80b6017468f8cf2a55f017402c8ccf02b6033402d8cf30efe347e1378d2c8ba319cc2e8493588c2347c49a52a98d2a453601380190c0a0f3249ac05b07fa33dc8338d3b0b6a24d2833c67320cd387625684ee9a3f0fe41fe845d08ce03c405980af004622446868d1f1c3a3ff42a4848f229a336409892678a4212c28a6c059199a016c678804f00da0584691826f0b6a4a9a7fec4910a3212c21efc0b3004e0f7a70ec3f900b20ff466684ef021612cc66f8cb902b6033407b86f30fa23872761c38b081d387602d8cf11a4609bc66ac5b50c352246013801911220f2a657c16124cd328628c8694993f013c16d826d109a4182448c89111fd25fe4bf8cb1193a04f4657497f92fe328409f8cd492ff050409d8c9e9123009c00c88818b3a0f32430c081229a039a1efc5ff083d03c64408861202e1a3407883df09d6224247fc4af0d29224605880a100ba016c013801911fe343c76c8f35079e176c44882af1da523fe05880a100b6009c00c83fd07f233bc68683cf0bb622442d082af1d850f7e346805d004e006427584e512aa23fc2ec85db07bd23fe44288f10162028402e8975055e0a3c68083fd1e250f7e4b783cf07ba0ade79a8d0e81e325fc459901709ca241c33584eb11fe120432e890d0d1a3ff4428805d00b601640278027003221ec70e85d90bb6245448883cf03ce15ac76c8cef1c2e3b5c1ef80f1103200fc15b921700c53876430901712fe22cc43d84e5120e19ac27588ff09021974486868d11d63ff434488810162028402e805b00b20abc490828f1d92387446682d9103217842b485d2a3eb00540029194a03b016466950178632466a444c96f21ee22227fec0590fba154473bc1810219218618b84eb10c2466a651c03f00c60f0c3bb86be931b15ac2c6494f85420e0a430c8611102009c00c8ca319720f3c2eb85db09ca39dc233898d129d39de02e895512de0f746fa498d931a256c240901d1ffa47d2651c86100b2243447f84e5021a241c0c0901690c3328c01d8059021a065c0c088810d120174027802700324aa473b85d7079e3cd4428890d11fe018c430887b12221afc070855112fe1f5c45991cb03c20ecc3534e778d12328c954888100ba009c00c8e6b119a0f3c79a8e76a5530164272803b1102017402d804f1c2e3b64642843b07fa214447f8063120e39ac3608481097622cc079900f202241bc159865311aa0d1c16f87490ba63b8c40d85b11229335e0ad87de994722040578059004e006495488ff021a065c430897f201e464465188cd079e23dc6864ca38142016c00c8cd7027e023465152a99102016c0138019255233bc68683cf1cd62332954c88100ba0fe46874cb980ba32e4952c3fd07fe37ea65cc05d19760fe465c4f3587fa0ffc79a48cd919a22444425291804e00642ce83cea3df01747bb83fd1a71477e18b919b8cda1a3a88bc6090d2922462ed887b08ce22420f6d0bb0d7a07b43ef497f8ce20c344a448cd8bae176c4bf911708ce23340f3898c9d970e1c8cd4e9b80ba016c6798e9b04163b2a74ec05b19ea3a741058ece92ff175c4bf51a5a1720a4a88bc8c103ce25ba87bc8c112de079c44250ad8166028423b5091840a3422833c05d00b61742820c5210795400619e90089307260c6724f3d84820a9a798c51b0d293c5e02d805906ba0b041834f0380b634d477b82071d813b0e67382051a013a8610482071d4139de43d897f9166079c48a49598c1207648ee82cc9293016c02c82b90605220633684eb09ca0c6444086989113017402d83dd1de9221e02e805b0aee173a440c0b3015e152433680a100ba009c00c868f1d86220423d8f3f110e22241e78e7711060f7443d48899a22017479f8f3707f621ea443cd1100ba3cfc02c8e29016202840278027003208241038f151d5e0aac120824b045e09347808da70d2a099c01c84ff0a020f2c7a38e511e6e110421581610ddd220605980af0a923b0c336868f014201740138019004a17642ed83cf110222240ee86070d2a13fc23b8f471e7e344479b84410716221c8cd4889804e00641e78889110e24544a4897f077234341038eaa910f009c00c83cf110e2562444c05d1a1e081c75648878b6a01744494881804e00641e7805d110621ec4408889110e0f741dc8f349da7017468782091e25256602d8059120e23fc48689151222199c32e848103ce15ac45983030566206c4ac4ec38166028402d84771db93a5e333910d203939de2eb88889cd7016c02c835305fd394e361878107fa0f846d1c00700c5363e0ae91a49a2b098481a4c978d4a07c263dd01306d925860b2813f09e6451487b896098ef146c0aa4c718356265613781f09323445c3d247798ef21e424c5c5c524dd260e73b82091cd525f613c81bd048a3fdc2ff82aa92e70e5420e496d81860de42ad81a692c3033c09f811a92af19dc34d495384ca41ba4a6c5070e991bfe81281fa82330c8411986ff0232000c008894c8dff1bfc37e87310d9e085c002807e92a301bc0368cfd066233724a6c25f2121251e02981690db9250e24c83a30cad) (ReplayFast.packedGroup 6 0x38126e0ce071b8237b4847c55f0d2937b68568dc19bda0ffc6e0805d1c05383616d88249c13452c0304e079bda0ffc6e0805d1c0637fc7034dfb846e020a6f6cdc11b6e01746fd4de3905e1a1a6f0c52d0fa61bd26e0c1d11b6e0fec1fe8de300b2370425b84470166028402d8059009e37f46e08de1215a11e40b4855f0c5e3acc6f68d4f00d63c826fac55f226d378e1fd8e011b6f02cc0508027003236dc1e5889119820ff470684e908ed376e1e6859d1b8723fc1e54db79bea074402e8f5f1c0636dc2a6810b1bb136de02e8cbb1c0e382421e80591b86016c6f180270032042c6ec83cd1b6e168442a8ddb040e4152704c05b00ba378c1378e08a0af084c7c54ff380ba0164328864b09b137d66fa8f5f9eae3afc34a4df580ba32dc6fa83fd1bed3d5e01380191e7312bc1e54f278caa193c26c46b78d6e129a790c20904c21f7c3bf86bd0006018278bc05d1a553bfe0d790349de7099c8384ebf816602848a684789d7b081c8bd4eb984fe082474d4eb584223e2a759c0191966478a4a2c71b03e1249e05880a1055d23de47b8927076e2512707c6771e2d381634a8dff816602846f7c62908f137a674283fd1d0d37967ab91991e4135ee0138019079532fe79b85591e7132ce30386948b2b017402d8594871f0b6c7ad41d19af6017402d802700320e3c6f18cbb1966380c65c8e0703a20f342d08cbf1bb507461c7805d197632cc7018e071972016c6f18027003213a426583cf03a2376a6dbcc6b197132ce02e838f1c0a15646bd838f1b6e017465d805b1bc602cc050847b0c5e37746f7438f816602841c783fd196638347078cc38ab211da659c38f1af632cc8568cc29bbb08244424cc387f60ff46fe80270032330c87e8ddc9987016c6f28cbf840e2212659c38f07f60ff402d8027003232cc2ac8de51bfa13a426583cf1bba07462c581d0996737fc635c027003213a41e5438f997e0e3c27080f0871f33046bd8cbf09c625e442a84b300b632cc02c8cad18d632dc027838f197a10ec0858cb102b60e34661438f896632d46f441b1836606c4357438d8b6a09bc837906b07ce004c1c7838d20f60b7416c86810d5e209a6f4c10b196132fe65f8de90aaa15642748cbd1972330494886949bd30164656805b197e35ec05980af00ba03c44aa854912f213bc1ee84bb092214644b784b10ce63304340859590521f8c2e983a70ad216542c6896a9af702cc050854b05ca35ec23b8cbc996b0164656815b0166028423d805b1966017465d804f0c5e32d46618de9089216d474883e7001e004c3bf4e918f0241ac7ee906f001603da727c7d10c3539162bb85a699ef424467b478b8f1620c2720cdf90d29384e2f385e50aee16aa6fcc0b1014218ac2f38609055537ae03690569b8b09b486d4d7b85ca02cc0508d7b08ee38326dbc05d1c0d35ee17280f10166028402e8d7b1c0611ec02d805d1bc6380c3178def041222526bdc2e5004e00641fd90ad1bfa0f3402d8de501e216846ee8207112b22547f986869a3f35040ad8d3c92db3cec1fd8f42926b3cfc429c3fb1e6d074601e81d08997009c00c910e85cb017449a82e51bea0b9402e89351a1e3cd47a080591c4e016c76c846108ce03c4057803b019a132c35e86bf0d8a1bac365903b0e8a121479688531b4a347c086896d028e04e472780e702c2128c07b8d2d896613ba68fc05d00b63b6405080191e263b4c130911f0525214e02e8d0f007602bc0128081102604e40a0813f045e39f472791ff12da3bfc1198f12899701746878f4300b63b640138019217643f475642e5926a017402c82e51a3e38ca172c2e501e2119c23084ef10a632e425784ca90c3028400c808c90a70b940788461126a214c27784a30216028402e80190076033468f8e9102b621846db8d2d1ad704e40464d2d80b60174779803b0162039c37286e70e161b0c0c490bb20ee0d9c75e908f1e4d21860a088609a3f0b94078846708c213bc05980af0a92124428c84b10997009c00c84cb079924ee49d8e41027e35d249dc141027635aa265c6950c0a24ea172c4b310a60ffc49a845d08c2017402d8059004e006401284df05ca0f3c65c8e2b1dca042c0668e85105a1bb47ee86cb0d8642ec83b8eb51e3a347c0ee42e585ca12cc1ff805d00b601647af8cb91c563d84772810b0996130c0668e85105a3f7436190bb1d6a165c89e4d1f845e092c4098dac85cb12cc02e805b00b20b948f78ef51c6a381c26584c302160334749882d1fba1b0c85d8ebf0b3644f2172c4b300ba016c02c859502160b9470c8ef31cce378c26584c30076033432b882d0dda40ec02c805d00b6386406680af00460aec0728139027604bc72242e58b4216542c5805d00b20b946e28e13007607460d5820721761afc38981d0993f212c3ef42e58216162c259805d009e34b464f822f1bd642ec75e8e5f1bb6132c26180cd20ee195c4168ea30dda1b2c40982e51af63acc8f08d1f00e23ae2172c0b1015e0b941ba92149bd7017402786bd0d7e1bac38980f701f2002c0018011019a1f7c6ed81e3039d327e05880a100ba37ac35e90bb1cbe376c83b8ea3054e0c3c1ba8c9f1d6537ae02e804f004a1bac07b80f90016033406a82db0fbe373c6fc826723fe37aa696c10b015e01740b3816102b63a0c7208e910996130c90e86569a3f)) (q (ReplayFast.packedGroup 6 0x16470880cd00b6440473341b183a2005c01d805d00b601640d8821b05ba0b6404b815b02ba389c70c8e311c3e0ffc22e9077041238ac71a86bd0d7e1a34827903b1af6128c073801101a207bc6d084e912f10b6600b81d100ba016c02c83ab1de238c479290770412098442582d88757005c0e8803b00ba016c02c83ff08ba062c38586c10dca01841d5857520ee386477284891de915d602e80591e3a3ca470f84898996033422fc4a301cd0eb602e805b1da63b6216ec2dd09810e3e85f869485bb0b7422e801707fe0eb410d81d100760e3c066815b207911762a5845e871f017402c8027003238ac71a868d2082390216ec3ad043606c400b81d100ba016c02c8f3f1de238c4066857505ba0d9c1ba838f212d0b7602e845d1cb602c405082a7055e181c02d805d1de202bc01186951eea146c0a4826f0e9a36d418e806b05b9117602c805d1c6201b4919831d08b90eb610d81b1002e074402e805b00b2212408683ad09123bc47188e5b0aea48cc18e845d06ce0dd484a8f5a88bb016402e8e3100b63bc401d80b1015e013c34586bd05b21bac136845d106d1a2e02c805d1c62016c77880b1015e028485d8ebb054e092c92a822f1b6a3c2403f90af22123d6a2bac0cd00764362244c01707fe1a2c27484e309da219443488730902198c35b8680881b1ebc25343ad9092005c0e8804f081a0ffc24483ad0d16152c3c5815f087a44a2244c05d00b63b942448ef4875b008c02e826d0aea49841d6457580ba3d547ae84899eae1a34720440d804602bc097831d1092017402d8ef105ba09b41338f5b24c23c2216ec05900ba38c402d8ef1007602c405082d921763aec16e8391862a0a9a16ec22f049609046da92351e110b660ad80cd0076013c35e86bf0d861bac3ef903b0e1a20b4073818b0966128c2a5852901e213ba10dc1b1002e074405780a100ba016c02c8023003204e40a0813b04363bc47188db51cb6056c045812f045e0c7416c907504863aec78490bb0356099c86842d9804602bc097831d00b20174718805b1de23c943dd90770412436c35e8f5b210249849088f08843707440a0813900ba028402c8019043602346ae421b827207440a0805d0142016c00c821b011a361210dc15b03a2033409c8023002e0ffc3db813b028200ec02e804f10c231cc6d28dad1b721a347ab8e411b321eec83b8209104a436c35e86bf05ba0b646d586eb24c220b46c8806f043607943ef8489081a15d41c847bb80ba008c130826d04ce3c6c9308ef88f6f04e402e80a10032023449d478b89d2138c276886510d221cc24086630f1312f43dd89368d17117c43644c180b2043222ed1431eb506c60d8815b00b201740af8e330ab242b20d8c0b3014206c423b4401a0be033441b81e10d510eb613782671e190eae75c805d1d36081c75141b188ba06c42af8eb28363005c0e8803b0e121b2c22d805d00b6013c8ce83ad109213a427184ed10ca21a4439865d0902198c340882f104e1e243db840109820ed41d580cd09721a9c0d88d8488bb152c0c583ad815e04e4011805d03a20eb449d81310a2e050434a8db90ab237b21d6c13910c1005e02e81d11a1e005c0858ce108ba152c02e8059199e056c06680f720be1c2c0508019075a062a22ec05d00b2333c0e88d0f002e042c670815b019a03dc82f870b215a349c22f818b0272050422e8ca688bf1534172445d80ba0164667815b019a03dc37987451fba016c67980a1009e0064045822f08ba33ec345824308ce117c682885504c2027222ec05d00b2333c0ad80cd01ee417c38586ed20e6016c67980af004601bc13381af0efe427422e831d031604bc09d8cda8d17028400c808b045e016c02e8cf30806090c6748d05040a098414944b982820202201c0a10032091c04541e580de06bc35341b3804e006428e83ca802f01740f28d27002e343c0e880b3015e02840138023003213a4276810b0366155428b851f1a5204c41e5841d011a336c68d8d25194e011c4b041b383a2017400b8ce103ca028400c85670a4a35ec68d81b3075b04e40a0808d194d06ce0e8804700ba0164667815b002e152c066805b19e631b4027818b0e161b9482f80e7106e12041d582d905ba12f43dc87bb103620c40d9868710b61aa20f2cf1703ca0c4e05080b308f107966fa80178166028423b805d1a1e042c67080270032349c3c5854d002e1a3434584eb062642441e788871111005e02e8d2703a2343c02c8ccf021633843c5854d087a12d425c815b019a016c6798c6d12f2100c1d3804721221a0441381b1002e25d4231892e802f2154027861f002e25ac2ea896f21ee221416b81e520b1005e1db83ad08da1eac00b478b80ba12cc05980af1a5203c4172854909de25e424885190cc612c41d384038d021e2c20141d180ba07446e08e05197232dc65d8cc100b2042c6568cb1096e32d265bcdc1196d32e66db8dc11971443e02e8cdf99be338c1fc8ce0a12301746958d2107f234d2703c3f919e9341e65483f91949340e68183f91a0d38166e08db703a2381c65c856519ca381434a85251bd93ace05980a11d6611e2703c1d10a4a06046db8dc11c0a1a546f68cc091ef02cc05084790c0a23da702c55f197137fe02c8ccd197b0fe46684cb9997232f26f6c6931bfe159a669c059199a0fe46688cd30abe) (q (ReplayFast.packedGroup 6 0x3bdc34683d900c239041c78e9c87b30ff41fd805b08be3ba21c8c3fb07fa013c1eb839107b21a34244845f1c823c7a244d0bb0e29117e01d80cd0d7e40ec22f43d987fa0fec01d80cd1ed23c0c1ec8ec087af056c06690770412098435e86c10dd6413c41683dd07b646c21c8c0a1071d0e361fd83fd0076033402d838d072236bc6c48dbd09121a3437386c31c8241dc6ce439187fa0fec02d83d71dee0e4477443d7828201ac01d80cd009e1ba4030912d02b600ec0668837105a078c0f083d707b641321c6c3fd0076033402d804f0f6e1e2c77b838d1d811ede1fe805b1b1235f410390bb0d7a1bac827882d07ba31c46df478b8d1a0ff401d80cd02821e2c3db80610d7a1afc375903b105a039c25987bb894613ba3dbce411d391e2e34683fd00760334027838d0dd241dc38ace411d491ba60a0803b019a42a21c6c06b071915861fd83fd0076033402e805b009e37a47348e950ac235dc03583911cc20e360d5838d21760f5c90b4561814215841c78e608ac3016c734803b040e0f660d58560871b06ac103806b21761af4375904f24da03dc1ec809703e107ae0e880170362132c1fd810b00ba009c00c81eb1e7237a20f5cf570362005c1fd83fd1ed21a3402d8ee902b6074401d80cd0166013c013838d0a36148420e84ef1ec612cc0388441071620b43bf86ed0dea1a9c3c281eb07cd0e360d8801707f60ff47b4868d1932016c774815b03a202840278019011a36bc035814110da21cc34388310fba153c22384b7071a3daa265c3fd07f6042c05980af004e008c26585170366147c2aa8131083a3a1c7b38e571ec612dc279892c899713b4274854b07f60ff408586e9099635ec7208f68899700ec050805b004e006473a8f2b1e3e3b3c0ad83cf0996162c7528207217606ac70486bf027205043898d9d216e073a374c4e907fa0fec374827f00b6082477b8e9d09963ba2374c4e907fa0fec3748d7b1ed11ba601d80610d7e40ec35e84e309d20ff41fd810b019a016c02786e90912212c4418ee91d0e0f6c1308cd68dd300ec03086bd209e1bac066805b1af60ff41fd8ee91d0e3adc130882d03560f740f842ff86e6154c3ee876c836306c417f8d11002e0fe468688911a251b462248cd48d6f010403580cd02b612e436686c920be1aa43ef81e901e91a2e0d986948aeb18ac34a45618142009c00c83cd011e117c2c5822f0dd21c540e741b1802e0ff40e8805d00b6006401281b10ac224d476e8f4f217641dc7578f1509961684257916503b915860e881b1002e0fec05980b10142017402d8f5f12da3b5c85d90771d563c441d6d0b30c5e09341b8d08f08f50d2631784788363005c1fe80b3014206c47a78575098106c644881b085ff1a2c260421b82d212dc07b41b18d7a1bac00b83fd07f6074402c8f371c4a03340d88565197e39ec25b882c8363005c1fd805b1dae0ff479b86c50e8a1af43c6904f016602c4050805d004a11ec30f862f11263c4422485b504ca082414990710c2e08bc92f8efc802f02cc050805d002e06c41a4821b1e6a15d479f421b80ba0d247a181d100b201741a48e27019a005c02d8ed90076086c35e86e121761224756421b8692005c0e8805900ba389c06681b10d163cfc1b8855b1e8205a421e82ff0ac20eb4789837904361a521d6c05d00b63b64027820904c2327a1b8c017069201740e881b100b2389c3458f3f00b63b6402783711e8205a421e86b71e260eb41309077193e1af235bc34903a2016402e8e27019a06c43458f3f06e23d040b4843d05fe016c76c80af01420de410d81a702721adc07b80f509660b5c47f802700320f3c46684ee8d6f005c1a4805d03a200ec02c8e27019a016c76c86ed1fba40ec36180e72176128c2658eac85ff016402e8e2700b63b6402782ff1e5a09b416d884d20b10dc61a4805d03620164713868b1e7e016c76c852501e20b944bc86b706e20cf416d82ff11810dc602e8f1303023cb41bc88f125260dc235bc01700ba0d240d8868b1e7e1494172805b1bba3b62345c0b3014215d62b2847688bf02840138019011a0f2c09c845e8913132c25180e8875708dc03f4391804e006487e4349821606c216cc28d06e5093e7b083ff1ee5086e05880a1004e00648a682ad0c120f320d8c01703a2017402d81b11cfa399c10d8e7305b20d24127824b1cbe081c0508019011a0174059869510fe147c23b888508c23a3a1a4c0a10032023a16ec6950c560aaa16cc05d007635d416c82dd0d9a01fc11780b101420e4216ec2d900ba016470880cd00b6399c01d86c10dca417c85d80e7090a397c2518e831d26132c8cc8e8507fe3a3a16cc05d1aea016470880cd00b6399c01d80b1015e02840118139127604bc18e82dd1d06059c13682db090a436c37982070ec2397c1a48367054e08bc12082d91cd90b7601180af025e0c7405880a100ba0dd49308e6d21620b6602d805d1cce06bc133806b009e009c00c909d0e5e1cc436086a90da242ec4098e5f07523a4c87e8e848437074402e805903623844066805b1cce005c057802320ee098435e90810dd61214741821b02720b646ba893b24c204bc736831d24250b660e880170362017410d813900b23844066805b1cce41dc35e86eb090a1b143a282610412028400c808b045e0a441b6876f00ba31fc348421b80ba) (ReplayFast.packedGroup 6 0x18a3c5c2bb066d1c5606080908e2708c487f470fa3ea325a374c1af12711b4629f91f08d6f3d247a985eb1e091a2e1dd924a8c5b47dc2c7856d180d093e1fe824e8b3b19ec2bb85ca8b2b0ce41208fea8ac30eec1dc8a12899736c469083ab80720eaa25dc0dd1299122612085a108bb06dc0ee440d8922143a201c657073210062c1803487bf0e4c7d643db8712109c20743d9837a3fda1d5d22b00c10e468c18364871f0c6434741eb854e181c15741d18a3e32ca0e7c03b00c106ce0cb83808363192c328902504ea07f2073c6610ad6239434040278b6a265200bc05901ce06c400b81b3039e009c0858cc4804f016405980a1004e00641fe8477071e376c71b41cf8366039c0d8801703a20e441fe803b00b202cc050805b004e006423b838f1c3638dc1e583cd0d1a12bc2c585a11c8238547108207035642ec35f86cb0e2607ac0e7911f1abd0e460738059036606c400b90ad071e33447ab901d08ba1a347208ccb203a016402d8cc9004e00641e685a1198e081444241eb82820eaa0d9c0e7002e06cc0f583fb0abe016405980a10d2a3afc6f78e2e83d706cc0738017211e3afc66941b381ce06c400b838f0366407434681eb002e039c345838e8367005c073838f00b20ff471b81b3004e00644408694871f01646ff83fb07fa38b21c6c14701190b9624184a6852b120c20641eba29a16742f341e98d1a179a073c29518d60a5407384df1af5039e00b81d1036207ac14a838f01ce07a47ab838d05ca119c25b92a912b50e3614a81b1021607ac00b8ce50d1a25544bc83dd09761a044b786730b2907a60e88017036207ac14a838f01ce009c00c845d12aa0f744b781e908c60f344ba85d520cd07a600b81d1036207ac14a838f01ce117449740e7804e00641e6810b019a016c027802700320e4403580411ebe34bc67a8ce308820e2c0ad81410796128c27484eb01ce0e3437086eb0d4607a441b43d7a452154a1c8cf5f19523d5c0508019222e023a1c7c019052a009c1e680b3083e18046e143718a1204c2189c54b08ed0bae0ad877e852b07ac14a80b3014211dc2af84e90d2a02cc050847911ee44dc6904295802e07ac1c783131a0609840d8810b221e056c0e880cd009e0f5c30f82951a3a0e1c02382eb07b20e441b8818903ca1a9c09c814119fa06ac683840319d50f660388d2f07be18d2175c38f04c202c4057802306ce0da468c83d900e201b44a88d2f19ba1d341b2850905d61a621eccd1d008e0e1c0ad838f019a013c1b8903b03ca33f420080e486e31bb41b886d6852b005c0f5838f0626340c13081b10216443c0ad81d1019a028400c83f908ba0a541b383691a2e12240c5813902820234683429584c2056c0278025031e1c2c387839120be1d14037806d090a0a5467c8cd91a2e08bc8ff43d7802e07ac1c783131a0609840d8810b221e056c0e880cd009e0f641eb845d031e0e4418a884e87af0e3c130810b221e056c06680af00460f5c24282db0de6417c3b0870b1b1e062418e8139027604bc66e43d79a3a011c1c3810b221e0e3c68c831502b60334027884f0722062420083d719fa079436b43d983d6005c1ec8449087634da1ecc1eb0626005c68181b10216443c1b4836707b2341c1c7826102b6074405780a1009e008c00c83db07f2117468b8489031604e409d808b19b208bc0979261063a33e40d7909d0e6249c2244c15b019a013c385839120be01bc036883719f2336422fc2d724010f6e085910f06d20e3c13090910d1a056c066804f1a3a34641c3804707b60e4436b81e519fa10040c5854b0719100601181390276498466e43db90b20a3c425438d819a1dfc3ef84b30dc20e321ecc01703d60e3c1898d0304c206c4085910f02b60744066804f00d601040a083910316117468e838707ae1f7c35b86e1076a039a1ebc4491a6d0e46385870720be1f7c1b8c3db01ed0c4e0f581b10216005c0e88313221e42440ad868d1bf20e441b889271c2608bc1b3824b1a0e01040a091528723005c0f581b106260f5c224838f0b6a187c085910f02b600641c883d900de01ac67c926319490f66137804f254d0e4600b81eb03a206c4189909107ae11241c785b50c3e1a34085910f019a0fe41c38e4107b20e4425b821b1fbe0f9a1c8c01707f207ac69985550722225444243d9803201bc0358cfd24c632a21c8c1d1002e013c1c843d79a6e0fe4691439184de16d42248387008e1004402861a871f016c7038cf0862702cc05083910c5a0c4a1b8c0b101420aaa0f5c38f03d6005c1fd81b10216016c1b88f5f1cc90dc61c781eb002e0fec0d8810b016602841eb8f5f1d161a343178df906e10f5e0f58f5f071e07ac00b83fb03a206c408580cd01660284738907704c21af4375878d04363a242ac847b1d1a187c36843918abe11da1c7c1eb002e0fec0e881b1009e0e3c1eb90ad019a02c401380190a96156427483910796056c06683d920be1c2c0c5818f02820d9c6d890bd1b2d0e462a5815b014200647af839107b3086c2428de51ed90e3e0ad81eb002e0fec0e880cd00b642b42ac84e9071e0f6410d8f5f1dd50f662a580a100320e4682f870b1ad6062a1c7c5590a96056c0e880cd002e016c6bd8d831dd60504825821a871b1eec07341eb802e0ff40e8803b0362042c050805b099607ac2b0838d0722))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc146840b05a63fac08785f10422475c19e836b1f561d9c31e8f5d8f7e3e527abd0011f553d564cc82bb1eae40445368a8508ca0b4c4fd8feb051e3d527abc65d13320aec8088f5716ce0a3434882d30e7a071c7d58f831eb70cf410891d69eaf0aec2328f2505a628447f5828b1eab043c74d91e50f853c96232865d051a479a72dc28f14d126667348999202230ba4ccc2bb1e0639d480882d313323c940ea8e870a4e396c61f8f498932332a7a0d2410c4d3ce633c8657093612647d482d29e5b450427a4f25890619747d38c109e3f11542104f1d8932195a78dcc1b0cb2491446b8ade9e2f0aec18b82ce90230a344084f0d861a406a784d00309ed3c0e0ed82d29dfb18144c782d30cae15ec7d448158fba205277cc46508c22d72775c46508c22ec2769c5251d9f0cf44a84ec18816229427c4ebf881622ba75dc28d0c493ae6085814e9c6f0d4471b4eb788aa107a603c339066e09ec6034eb3876a3fc2355c6ab01c90c1e7ff8f94820304041834ead835a1aa4397909c8eeb1a8c3ba83c29c133824087883b0f8a3ab47524d758ade329435782111ae93abe292869c9d5b149465b4ce38c0a338a3cdc483076a118420584a7085e1e6c3d94eab821e0532752c48309ed39f66008e7d18863e5462d4ea3829e054c05e808e9d3b102c63f4e9b89063e52603cc07044e3a4e00f80330795255e1ae89569d1319046974e878afa15ec72d48958a7e2252742c28b23cd3a0e144836a9cfb310c2418c209cf712046974e7580ea00ac6fc4e699cd2148415d82d30b461a52739d09f0a4e4502738c4211cdb11546934e698a420aec16784b1259a0b4c249849503aa076c01a80a10216023c0aa4e678ade18342f747d58a9e1f5427c4e6582e2053a730c273017e0aaa72fc48f1995396e1638035024a37e2726c0a70a910b1e16382c90069390603892269c6f0cdc32791da9c6b02e405382aa9c6731a41468aa695d309cc11343d98cc61994574430785820d7433b83d9060d389e05c85489c4b0d4434e4e219046400c7ca4e1f872a107a70dc52722823e1a70cc46508c22f9a70ac40b181521a61a7830f10d1384639c876906d60dcc19e8181066a0554108807b04753826160835d066d381e401876706e52c1e3308665160d381633984029bff0e542114dfb8b06195a1ecc3d9066937e619c833704f6089a6fac4610a9d37be05b81309bdb01f48e24de58c0a15dc2ea85a49bbb19e432b435985820d6419a4ddb8cf6100a6e1c519092201342584dc185123eaa603cc07044d36fe30391d486770b0419d4dbd838e3e726dbcdb711b536e624088dd877223746dbd2c30fd136d62418daf890230ca6d5c3bb18fd36963e887829b43065c0aa4d9d83f6174a6ccc3bb07722e7a670cce10841301e2be8c069b2f31543e34d91877634ba6c4c44d084136163f287689b0701341e74d7d890634ba6bdc3bb239535de0e58f9c9aeb0acc19c4d6b9aa212dc6ab4d5f842246e26aec4810d5d34de2b58d338cc23e72697c65d1c9934a62ec868e9a4f19b434c4d258cd2348e32d86829a3b012404944338776197441d881f12721e743f28433046a1a2a2cec5d519c6174431b859d204d346e34785d917b1338605c80a719c1346606382a69a2f0b041a7833699c30a9c6704d0f9f2e08f2683c07d1a0b20ec3ce84329a070f2c2d54cfd8092023267dc187218933e613f825499d708141b54ce9867a1a7a672c33d06d5338e2bb85d50b4d3386226863499bb127c096850e99b7113420f4cd98776039a255d1cf0955335e1cd8453083d33562438fa099a715b4668cfcf0b1d24962b68924999719d432b4cc98cde174a23ec47d0aa1331e19f8800998b005c49148eb802e23aa65fd007065532ee3318682996f0d7465b4cb990ae18d265bc6770d41220e33985770ba518ee3da87e88be3220c31d863d0be2243c27d48839046264c8018882996b19cc2e94cb18cc247444574cad82ea035c0984ca9818a11ea653c56b252d32962b78992993f031c1574c99830e27c264bc49b0cad31fe24191b7200a129a62ac76f06d52bf662a8afd113229323ead0030fa931ce888836e98db15bc8934c6b900e1fec2f84c07836e16aa4cac3b91fe125e61f785d292eb061c400c8011f2125c60b680ba92df014c830496d830e0f5a4b5c65b1271258633191be92b706f413c822c92ab02d409749518cda1a724a6c1871721252e0b681a6927315b44c9411984c6046249bc04d21f924d60be918c8e5b058c396492d887e43aa426c0c31099093e22d824e8087010c6fd41e580aa079247bc44924d123c6063925691cb09dc92e48cd818e42ca460c041234d085e1348216908f1104423484384d6210a420c057108120f601c883c90ff146443f484f837e213a244c04d09110f6e21c83da86e305e41b844b9808212e244ac51b1295224e0b99160906f014c41b48918c0225c225dc179097506c62df81b0911309e47cf48878842107c2488395096122162da870e9107191427d488188ca153a43fc129081921ce2eb868f0b9a172c13e82e908ae13248d585a910db06d40fd486985820c02432d1c11f0d21861a9895690b720343124859839647da42ac27504011b5636a8001001e36ea427c2e703fd21361bd81a6909706d40ff48498af218042d347bb8c4e490434347b7a086) (ReplayFast.packedGroup 6 0xa548088aa118a619745c4883b0f8a1e74623848315be30e433a8787067a3eac1448a5495bf0aec79c909e95bb19949264ad3a12611a255bc3512325173e2f385ce8f0f1e2c0878ab7107504061ec87870201297e470863322ae18c23c3c67523b61e1c52f4ad18fce378a52fca5f23252ade34e87c5253d2a2e5138a8494bf404444a8a5f1536120c55388dd14f92a262a2869894bf404419e82bb0cb6297c8458cd29503196c401882319a620343fb862504622db252fcb8f1f560a2452c410187b2225415d8e7d020127f609091d71c1213e249cc82b1c21040654083d9020224e2218c4310d0d24e64fe91d70422225432d8ea515c62b7c49c840b15a127f615d89fd1516297c2b686651b7a0b4a4fec33d0cb63a9455b8fab051227f2540c3d9202219d48ed8a8f0cb6474c5b98fab051228da1ecc3d910cb0aec80644338412463a218cf9b1acd0f663ce84310cb64044432843311ae0f64341443398b6310c54f84331801219680884311842304c3318c1f0ada2a246bb8a3088631e7415d865b202210c446b82d3038e3fac0878ad315ba219432d8a8095bb312c45e8bfa95a73a9473d872315de289c569486597ee289c61e44318f3a0aec32d901111ae0b4c7f5810f10ca2b749228c1b151e30b42188bf290cb2dcc5b48b6b16de2d84331840b10c93bf608581549d4b196c9224e878cb64ae273dccbb15cd2b7656f8a8115b939d6094878b05762d9434b89629a5319bc694495f92be492a734c3bb07722e82707c63b0d15365e3da82e49abf0eec1dc8b9898ff47642174c19a2161f82603c09d0f9e14b2543c289150e3842219c40b086519c6338830d1a510f5e23283d697f3121c20585271e592fd60e382cc96db15b42f74b65a4e637e25b1cfcf11b52c1e39e87ea95ab439c313476b851a3e343b5836a950f1f946b34a838ade19a430685b983ce16e2540cfa3213d29fe22a8548946b00cc25046b38a4204a435947998f3210ba513c40b07760b9463f87b3021e1ff46af833893330e641e6498f877639ea4b3c4870cd63e824b2c3bb1af924be6fc8339005e24ba4afd0030fc125068c083f6925f00cc25092749257196c66948ef87760b94464c63b0b2522f632e8fcf0d1522861dd8db68fab04a47924295852a1e7609482bb1e491dae35a876a8f0f197495c47238cc6470a2f8c0b708ed0a564cc8e690576301c09082d3038e075427c82950be2307c54e8b83149a19743ce45f19cd2266415d8c0702420b4c0ea84f9052a043c3918941151230645f68b6d146222f42058289184217c432c82111f560cf48eb47239cd2266415d8c0702420b4c0ea84f9052a04947818e750cba1c8c4af8e871f5222f46218cbb1e9230c2391c2bb1cd2301c1698125021e1c8c32e82bb1e0639d47ad8c01125e3a1c7d48cbb1e922fd2391ce690576301c0878f031cea3d7c49788bc89f30d448eb8b07044d0a5615d8e6905a6071c27c829516de2a2c51a9011051230b432c8f56852b13e44cc8e69052a2fe44b288bd0f0d0a5627c90110e462a0c5538687052a29e2391ce69133213e480882bb180e0b4c0e3810f0faa1c8c5b247d589f240443ea8b8f0d0e2d6c14ac829076a0a523eac65d05760b4c0e388c90f3a296227cc9991cd222848088f1b09f239a453f840b0576301c0878a7108c21f54739852522262a1a27cd0111cd20aec16981c709f22fcc5b08a270cb21e761448f5689f3404473482bb180e043c21892bb16e510c620585f10422475c19e84310cb218f451b8f950512365a218c803104620ec7d5876720061e74119836d09f2153421848bd8cda3bf2450c65d1142404445e8ad517f522f64cc8e690f0f0aec16988bd0baa165c32e880310521e1c3438bcd18920ed42308f7d1a5e30cc23f8cca917b197447789671c1e491445e48ef8cba200c41482bb180e0b4c0928f031cea18147438fa90b4a263c1d38399199634bc32f84810d0230ca450c2bb133239a460382d3038e04940878f031cea3d8c49588ef0e462a144508e871f521a1c41487bf213e3d2454048ef857626647348c0705a604940878f031cea2d9c4778e871f521a1c41487bf213e3d245b147238cba200c41187231052400c752852511c232dc3438a2f18162b6c1448f8092570aec603810f1e0639d430285db12553bf62ed82bb180e049473a8efc925719744118d7d20060e9c752909f0b4a14947438ff312553d8e15d89991cd2301c0878f5a9ebf102c30285db18fe0e9c2d28e87114a03c27adc65d1f463a6a603c605180d21ce2bb88729e73043c792cfeb05a539f671b83510242475c58382271c1306dc1694b0781723c92464c65905763c0c73a9245103e382446491bf1d0e198c5838f3915dd339623291e695ab491446b8ad48f770a3c3dd4999a57639a44cc8ce51c6e0d4478b810f18ba316c6218c011cfa102c3e187fd115e137462b4ce5933239a48088c5d153e30845c2865d051a200c4118767200639f40878ce50f15266615d900d13313c968c98e338a921a7a4ccc9991cd240445fd8a9b183631347928b7e933326647198e3706a23c5c0878c69181e119473991931879205640a854e9c670aec7349011185a2a9c5c7865d1c660b4c0e38f579f563d6c7cc4f55851a3d5a4ccc2bb201a39a47aa899920222a3a4cccf5513320aec734901116e6)) (q (ReplayFast.packedGroup 6 0x452e26a84d324e9432602890c8a28b40940ff51438b8a3ec28a0d00b1ff144f601d80cf0276046c81e80629283213c1fb894100660bbc0ff512b80ee09e405d511f88820e2c1f04229819e056408d41c5845208940e285f4a223035c1b8510f82d244aa885c0c1089a0234010841ca21315e42fb440d8a321032757c33d1d5d44062bf879e92c7193c32681292392258a245c0cd091612fa483c017120d43fe089909ea1fb0ad416f507d831241f403150f787f63da2875ced9096e3b7a873c6611b95436e15a833f05bd243600b890ca1b313fc2fa479f8c061e7a735c3091cd5394e21d8e52a1a3099490550b78bfe17da57bc51b15ed3fce28b8ff29827146c60941ed80aa07b2859c65b116d41660299058a15f05748d04f4b88723d2a748c0531d2121ce3378872a15b056c79c509787fe425601f80628e3b1c743618061000a07c26ddce5307fa3f744168013000636ea657c06d195d12ae32e84aa9e83196c401429f853e0a6405d45678a2e159a2c0c58107dd2bbe7a0868095c70a3c7d547af89da1ebc5864ad991c213742ea91570c65297e52f84dc8f5f13a42718ae315962bbc331868110521ebc7598ad8a127071c2c9509186ae0d5405d45678a6a159a847c1870aa141c612d8259053208b2833c5f71112174a830c07500f2144a823c33f06d53c761638035024a126c78e457b8af60f142d25043829a4106903810ca07b1be435f501d889a11da73ec2c71cf90b161e382c49cfb14847c78e7d0069342e2058ca49a073b541038d0a8afb15f4681500789320e9278ec0ff01bd19f633e8f1ca00b076c73d50018b420e927c1cf830c693fde10982389fe714cc8f84fd5878a124c2584f57836e3d5a64bc679192d340e3028d029ebf01e47af4fa382fe0cda7cfc0a101620a9a609c12718253e6e13982289ed702e47b54f8384e617da7bec273044917c605185f09eeb02d48234f6b814e0a9a022c045228908ae0db822a9ecf11dc31a4f6382ee1d3254ecc33153a30f27afc39500693d6e211857b072a16aa681c01f0066340a7abc0b904493ce606680f69e5b17ac10c4f2587421072790ccd314493c6e22b83f09e1312dc6574ea58a36127c0938ea51dfb3adc2894ea58a363244287841f024e3f526d7c7c31b5e306a750c1230a1d39f609280df020e053a73dce2d059d39d633d82c30cad38de3fb85ee99cf0e4c7164cd399a6339c7508e989c5b0af415f8034858b0f146f142c385860b126eec4971921334e6ee8cd2858b0b1401a4e2b88a211da708c0551e41382623085529bc722d416982bd00693776105820519dd36f60918191029d35de6898f191aeb08247704d5d967a3e2c57c4cd39d923a8468046d580ae1b52666c5211df9324628d850c98831a3479b4c319922479a609c49f0a1d2e0e043825696fb127420f4b7584e60aaa5b7c48315152d9633c85cc96c338b466683fd1c55227600b889c95ef04a428943ab846e0eaa4afc95f1f292b9e1c983f2926711c4239893295a315b42f64a9786a20cd227bca9709ed2a762058bf6953342645124a9789d2040254ac35d09b913de74384f69523120c2408b7489ef0aec27b47c787761f1a27bc4f709c60402545cf0910452a1e583823e944f147c34a4939862e0e02497d03923ed1f560cc88d88f8f0ee45d1479d87761f1a27bc7d509ee19b43ce87c3127219b4339865f0cb624bc5438a27181620843f38859145d2a1e5f98c2b08163884411810f1ae91e76336879d1836263c6194939951e2a2c553492f985a364460744f7927240443e187d50cb620ec49787c5021e228c27b49398faa24e460d8c33131e2fea49cc4ed02011f1e1dc8b968f87120c2438c168f3b19b45fd429586be1a6a090c90f1f2904060808295024240446298659248a235c57d47878cc21a0a090c2bb0f3a0aec09044f98cb232ea090c8d709f21e1c29081210cb2040414a82d3038e3fac08784df0f861c8c5bb8a911006208451d87670e760a2484c823f030201ec0aa47c389be14845bd8a9715ce1a0449c8a4289f31e1c2488e7482430404808829505761e1c1698feb0252311c090810f038e2a8427c8a5517120a2426f8c39213e1f0c3e3873b0ede08e48fe836a82030aec080487f9ff60e0a200c6790cae0f662c0840082032a1c54c83d909e221fc54e81010a420b4c7f58121149a13e45c189390d0d21fe543856d05a6071c56843d995322bdc54a8c4110fe0f6257bc4df02012a565438a990f0e21fc54a8c310cc62bdc5204b03809a0f3401981dc950f2a64808878705a63fac0948121038e148454f8c5b09f229445438b8495ef15b46bb4ad195a2163a43fc129066e124443f869716c92a663c382d31fd6048409484f916060b4c7f5810f15321c8c46b84df0cb62b849228aee95332c0c1698feb0252071c29088d716c22a645be8a4715ee3e4449cc28912712d8626f924f15cf198c3328ae689f313e41a881b706692c0e80882d31fd604a4087865b1606312c4119003213e137c61e4b0385a62b860e3892a95bf35743f04ad78e6e1d9a4fec4990b0237723cece3706a204a44fe47878f0e0a54080879d0cb20a5456b924511ae2c0a56bc29511ae196441d87c5103e491415d8adf15ea0b4c7f5810f1d362b5a56fc89512c22baa3ced24711ae2b823c3c10120220a5461282bb201a) (q (ReplayFast.packedGroup 6 0x4cee037826920dd4ce621f8d5aa66f081c6a582ed1a89483e1cc920ea66b016c8f280611a8600dc0da803f006a0e646a753339a964cc61768d3ca65f18846ad4d059a92082c1328621250a0a4c1188d4699b73414237472fa47a3274402820b007a019229ec1f7037e06f40da825304b20cd429e80c306f207aa29ec1bd036a09643018693037e0ce41298d4703ee07e42d78033005e00ac02d8155026213c43978d55018e430c66d88631aae354c29e81051ab634f42f584b721c51cbe0de802f036a09646a08609045e351c0fc85af063a06a421d8d5b04d61cbc1fc91311a9d4cb61ba8d4a8e5f015c037909d0e5e41cc83586d707ca056c259932b820a34f2994c1b5037e0b4a993c37b1a9520161fe8c9c8f1b4c646a281b50f1a1e84402906b0fa2112402b83fd08de34142d7928524de351c13e92711a9a059c69e81ff26230bb46a54d0587fa112440e90cd07ca34146a9852b2622355a399c5eb241a1ccc3b19224a46f21b46a1421984d6086491b8616a64b09cc153865504820b4a991d1bf26430ba46a5531fa0a234fa30ac32d014e09ec1208595055a17a430f86151ab53bfe0378efea63b0b5c985cd472587480469f4507809a055c0af815d02b605646ab8d4d1a7a34fc2288559099a016403a80d70a92481c34b850705e606ec985505b83e6416c827800125854c6e1048c9ca633327498bc26f04120ff4442531584c2015481a86dd205a06a40d787d1045e351c30b91ff1ff217a41968df8a62705ac0b18d570a1234fa0a8c001001a0542988c43b2626201483583e3070e4c446a7531384ca188421d861aa623482c2848d3f02c2432e9868d3c9a0b003c13286210876015c68290caa61f082c6a14d0587160e1c6378d04a61b04246a5530b873200d2984c5b5070e11241f34e138c12384a983c08702a94c1605d869908a218d26e4c2b524f135966b28dc8a607133c2628656a04b134c26a90249d43146c7504e0ba606382c2158d54a60710b42138d52932326448c752ef80de4bba29cc5390d314c0622587de8f47109c8c785eb0f461e3c208518f884e463a97fd28524fe0962912c26b244904ae095878aa48b1dfc7488eb180260f826f8ceb11dc2081c6894de7867205dc19a4cab9b3e49146554cc19be233041048de6a5fb036c09752fb90b2285297cc31716994bde18b8b4ea5e30ff41fc8d20a5db13fc90545cba5e215dc33992ed0b954bc62bb867325e2172a6cdc07d1b354bd615a833f24f1487e0398075243d358e1098d62a5e718148f94d6380f201cc03b807500fa364c6b1840b0226238a978c09f0c0a44e431852ef84d24162976c0ad005a42941f749258cb62492975c21319494ba632786530b9538de7fb82131c6e1cd2973d0791f15227e220889e9b8f061c7034d6d827e35b249dc93b1b8d4b9605580a900360d92971c13d0315448603b807522414b86339857f0b9537ee3398dfaa5bf01dc03c914ea5bb096405f808ca5b714fc8894b078776236a2c8c23f160e164296cd29900354b5e0d284eea5ab03340b480f6a5a714247e44435886a230c2c947f58d721fd2874d0e9223d4b4681c858ca59f05fc91152c38d7a01825b2c5e716c933e6110822303b916e633485b886d70cfc7c5836b042233e2957c33f1f554aa67e68cc8a54709f481481fb037e0b3294fc27d0dfd0e861d0850508494a5e1a8837ea52749d411348f3a39623ca948c6570ba649b6812926ca263007c8984c4198823da2939c5e71ed149b613e82f103f549a62648fcc9c8b18240ec8e4490e740244398d2695b317543028ad90c6143f622a91a29f4705e47d14ddb8ce61732161c2c31bb53a7e24b8f2499ef079c87e4ced9d3e33dc6764e9f9d3e08241038ea69d3f3a7c1058ed0831b15340c6525f80a2097c04e50b9a3ca082c85c4ff58cc6149c7fa525d8a2e147c0984779871210443bc83c2a4af01248f14c19890615b41dd858d08163062925c487254538ee2bf90b69acb492c71d8d64a49705046b24d61828204ec6b0488588922212842c66903ce436a71fc44f07e937467c5833f210908167588f19040a3b826e7d0910d3935ce32e88029ad335a409f813b1ae535a66b481411c7d371e6e38d509adf35bc6a24dc79bb204f46e74d6f9b8e04f46e84d659ade04ec6b24e3b827e38ea48fc5eb123d218e43180baa48b08246c651e5807a4792920c03d00c51d0e3868742a46b082438e522b840207f41779024a45300e403f522781aa03da90bc0d50235485693a8224a42711542848972a42313c4297520b88aa25ca8fed2751ff142e685c8290a093098c82451ef8b4207a24bec97d0d2947961058060a3c30e2c22083e2a3b700e403151d99b9619943318ac29c3f113470f51d58c0e29f403e8ba2a3a704bc8e4c01d2391474615a83268e5735246a1872b1a8d472601883cca38b01bc12f8231205d470e2bb85d70b4d46fe0de827903f546de229839b07ed0056007801520693ade1ca8eb6a213180488451b18c0e09528d3c5170a6a143a368c5190da146968d28064a343149c2a8518f887211aa8c6c6750d3214fc3b9c455083916de3b985b6a307106c286517b861245e2380c2b5238a0cfc3809079064d45960268f5e9bbb14fc6ee4ecf900622dc3b385251d9e0db28b0ca1f14421834511515389e6390a8a6c16d025d) (ReplayFast.packedGroup 6 0x16bc1d68d4504ea215415782ab25fe18242ef83111a950eb62da8d5a86b73a441f0415781de3512054cc9d02ae0d6c6aa83ad1aa202a46a280b707fe353c7d891ab229216bc25984d11aae356c69e873f04de4d646578d4d02ee34fa0abc35b1aaa055c21c8d53087a355c1d692691aa1055e64e80a91a8a055c0368001001634fc0ba81771a7a35343db848482af356c1ad8d55075a35440548d4500aa055c05b826f20de1b0484b80631a9e000c1c983ef09661dfc784c4d11a793836031800707c50eb60548d45075a34f40bd8d4d04da055c0ba8d3f00da0d6c6aa816f1a8205f46ab8055193a0ff47dd861f087641bc8358e0d0e1e0f8c10383871a86352c6ac91ef1a9d38361ad8d55075a34f40b78d4102ea34fc03681570152351402a817b1a9a09b40be8d57193a0ff47dd861f0b5e35644a885e4908b0fe48aa43ad86b6355421d80a91a8a055c1d684b71aae05fc0bc8d4d1a7e486c13682db26e90eb61ad8d55075a350421d86f39b7632721d6c35b1aaa10ec0548d4502da05cc0b88d3f1aae353425b884486b732740548d4500aa055c6ac835b1a9a05c40bd817702fe350469e8d3f2436355c03683ad1aa21cfc3798fdd105a352c259919907be35246a782610412250601f902a8de735641ad8d4d02fe355c0bb873f1a7e01b40548d4500aa055c36190bb1a8602740548d45016a099c1309106875b0d6c6a681771a7e01b40bf8d5702f634f490d8d59015235140ab80b5088e12dc10d8e111e123f746a482670d86351c85d88cd1a850d6e6ac80a91a8a055c05b80a3016a09b41ad8d3d02ea05f40b78d3f1aae350403683ad1a9218bc37989410e0e063c2a5847a928302a46a2805502ae1f7c39fc44b1ab51bce1b390bc875b0d6c69e816f1a8205d469f806d02fa355c0548d4502ae02dc051820906d20eb40c7854b08f602a46a2826d00aa055c30f8fc31ab64c0439f43ad86b634f40ba8d3f00da05f46ab80a91a8a09b402a81570e0e1c343ef871d088e16bc4a08d5086b702a46a282db04da356405b80a3016a1bcc1ad8d411c1a3af46a483ad1a851bce0548d4505b609b46ac8157016a1bcc3b091590412352485e834d86ce0d328acc0a91a8a055c6e251079a8e3524466c2411199409693a822c9283110c2c1d1e91aa50d6e0b7816d263e34f2054c0a92622409217ad3211a9902a669e8d5b193a055c9b9932901520004001803d20b2350c132826b0b0635241ad8d46815302a4994815705ea0184005928285eb01440548157265242ac8158d3f04e205dc6a641038892356a054c157016a32746ac80a924de07f494282011a86351c16b820b266e356c037826b1a9234f46a5937905d242f44a08d551a82441c0b6921b20b102a66ac8c9d00a2055c05180b50b5e17142e18d5b1aa211248ac8d3d02f605d46a68d3f04e201b476586d70dba353c83987d10c36187c05481fb237e06a46a38217045e0a2c1558d48815302bc05481f9266e0bd4081920f1a8545666ac8d5b0b8a354422491592646355c0bf817326ed456664e80a3016a07ec8df81b51a86082c6a4915926f332746a5820b1a920dec1ba937792823502991cd51096e356c2d7815705ae03e437a878507ce003c009905904e209ac9918d4ca6e7112422584451aa2355c9348d52a6530b5c812c0b5265207ea4a0cd59193a02d44a082d703f6080400f8033038206fc2d785c50b86195c6a88d5b08923b2c6a784ad079525066ac8d4d016e02d46a58d5b04e24dcc6a885c503fa4a144a08d47096640940378d57089625ba9b9c15704e211249b984b71aae05e469f921b26eb01b482c53739d2225bc0379371801e351c1f385af2509160e6ac8c9d1a9a02d40da886d131649bc6a8867b1ab609c422485831a7e4dbe0bc86a0a6db47946a146d9a37e01bc6a346a784820aaa2c1c0d500da055c05a86d887430b5c0fd435ba04e0d6c92a40ef8b8a3562015c1bd1a8e01bc0da8d431a7a4db413e84b71aae05fc0d485af1ab6112401583a11aa603bc6aa923d018e35046a4820b20a90e8605381bd037e160c0198dfb0a0a48fc1d0402b9a8634f425b8d57035200ac01280bb08a211546aa8d53193a03be1c58057007a4334356877d01de1a9a9b6c1bd26d7351c9b4c26b1ab54d9e0bd8104a6474c8c6a3536584e2356a9b1d1bf1a8d4d8607a815b021635029afc4551aad4d7613a927f04024cdc6a150f1818643c2953c5af254e355413c8d4704ea35246ad805304ba02e405292710fa2186c9adc61f08f14a9e13c8d4700de09d46a48d5b00a6097421f8621254d0c166ad8621087e16bc12e80b909660c1469e805302ce4d646a282791a8e393c938535982ce014c16d913b20de41ec38d801103e944ee005800d22754d5e13e93191a890c161f683049fcf01bc0d78d15a6363452299cd5b0172029421f8449089611146aa8d511aae354c1f68fe70afe38ec91f853308f53f9e29f8fe6a6ab3f6c6ac535384a608c410589f4a6a30da43ef87070dba1d8416b82ed1b1e441469e831d1a7e41640c480cb267d4d3e0ad815d269b34f417b8d4ca20f10e421d843d1aa635446ab9025236d42e612f82312172441c84e534b896612dc9954fbb887a3eea9a4cd4b20a6350a9a3c01103e14d1630f82a8a6870ff42ac8d54a6830c7499fc139025d4cf60ae82630fbd)))) (q (q (ReplayFast.packedGroup 6 0x35142da811f1aae03ec69f803100de01c40348d471aa6115428484250be632d214bc29707424c3469e827d1a9a059c95343a1823e355c14b82791a8e356c03782f504ea35249868d3d00a609f46a681670dbe1e5c30a87df0e0e02e4065802f01520e846a083692706059c25985490a96063a30ac0fb1a7e03dc6a884f10a12211c6a943a1852e09e46a3806f05ea4c3469e805304fa35340b386df0f2e356c05c811f1aae03ec69f80f71aa20e84259855b04063f246a984f1108d0e8614b930d1a7a09f46a6816704f2351c03782f5019600bc9c1429781f634fc06e8031003a008c014802f03f607f49bd8e7484071154969411f805e047c6a2829704fa0e8408f8d45052e09f49868d3d02d203dc6a884b701f634fc06e80db05ea032c017910f0dea1e1483d806f00e2003c6a38d5307ce0cc42d7895b040617cc17c86568b9316bc0fe42979a9a03dc6a880cb261a34f414b910f0dea1e1482f811f1a8a05a425b805305ea41ec99d9370852f047c6a282d7261a34f40b4802f03fe4a9c0fd411f852e352407b8d511ab616d42e4930d1a7a05a425b80fb1a7e0bd4054811f00de44ec6a3935905ae35346a5837506620d922e4c0f71aa24c3469e80cb04e609dc6a38d4d05b61bc488742979ab64c3469e816901ee354425b82f502af16d498d8014823f4c3469e82f502d203dc6a884b701961dfa00ad1b3002a0f9a07dcd5b01f635149868d3d02c203dc6a882f50b6a112408f8297193a0b6c2e48d4c823f03dc6a8844901f635149868d3d02c201b402982f50dba40dc08f8d492636009c9bf8c9c823f4c3469e80fb1a8a0a5c6a582db1a9a03dc6a8844902c20bd403680530dbe1e1436e87d10dae1be40ab85b5019600c4054837506ca0c7430d861d023e187c2f484f1193a0abc64f80a71aaa10948668d52852f03dc14b8d5082af03dc6a88449261a34f40b0806d05ea032c16b905881f703ec30a802f2702055a38ec4510ab2152230ac0f70a67040c6a840fb805e03ec13e932103f503ee2d78d4d1ab216fc07d80f71aa2356c14bc44902af4c3469e806d02c2032c17a905881f703dc6a88d5b08924c3469e816100da014c17a80cb006200bc16b81fb237e1b5c36e80b91a8e1be43e88321023e13c491f84251f86354a07bd30d1a7a00c407b816902c2355c69f845726a903de9868d3d01f6055c6a28d4b05b6353464e80f70a6616bc16b805305ea00c400e8023005202a42e482971a920dd41b28673058e18541038d591a8616f432b8d5b01ba34fc03686dd0fa218742f485948c2b00c40148023003a4c3469e80fb05b6353417a85330b5e03dc64e85c905ae02a46a582971a920dd41b282c700a63bfc6a392011a7e037c036849b206a1b740d587d11a8618541f7429785ea03dc29985af193a082477f8d47261a34f407d82db1a9a0b5c6ad871d262a0a5c036836725851c766ad80310c3e18846aa8fad214a11d214bd315052e00344a287408b9309dc13d8d491a8e082477f415781de14ca07bcc9d01ee14cc07d930d1a7a35642e28d451ab60b6c104843f1a9a35242e48d5481ef026421b85330b5e4c3469e82f5019600c41f784b301ee3f7438e8156926300fc4c8893f1aa514ce01883f1261a34f417a80cb086e115c2298d571aa605a4038877f006212cc1f940fb81f6115c6ab930d1a7a10dc0b480cb05ea114c6a9807120b103ee64e85331a9200c41f7849b09660fc49868d3d019613246ab816901f63f742d7930d1a7a0bd491a8d450b8e036c6ad8d3f089632ba299d3871aaa00c41f883ef004600a40548931018e20d48708532a70f00c41f79387271313246ab538780620fc42d783ef093612cc9868d3d05ea032c0b4843d20f601b489d8d3f1a8a036c2e35385a2863562498d30d1a7a032c018938504ea09dc1398d451a9a351c1f783f1096616bc49886f18de21ba29c2d30d1a7a0bd40658031004600a405480bb018635040ad905900da34fc9aac0db01ba4d529c1d07b27030b5c0ff537f800a40aa9bec805110a3272298c5310139466622a8d528b93352c8cc8d588b8f171c2e48656a6f716fc6ac42f5a6f2097401781fb26f2356c13882f4a6f34db46a2537789664dd68d58d50a6db09bc6ad53038d32192c2fa45318f9e14c20e0d36d037e0704981536d80660fca9aec15f1f754cde2f58d46a65310fc22484451aaa35446a9807910694c7e937936ca14f056c065800324364cfc853531182ce014c98f93230d7a1b0437580f500164c42991d0971a9e0e6403183fd1aa235640d885c526060fca98fc16700a6000400180f520be4c466ad9301887e09c4837527580aa351c03786bd0fbe352c8f7cd4d02ce45660848d3ca20f16d41f148cd84e62332187c30f1a95368e6d190bb82d2057c69e81071a81368e1fe844900ae09ac037809d0fbe1b7c7ee86bd0f0a42ec6d185b51a8a49fc42a8d4305ae00f4032935d1a7a12dc758910e9b4701bc135844900ae1b7c3c287df0d7a0ff46d150bb80ae1b7c3c287df0d7a0ff42d78da39b4620721a7c27505560abc21d84550f6e354c86687830fa20d3c6a3826b1f8717ac30e434f84ea08bc22a8d53219a1df48398fc30f0a1b1c1fe8241237e06f41228d4321fa41c401e834f00ca353499b82711a7a059c3564fc3a50a07f4796cd4703523a461358f2c8f6f) (ReplayFast.packedGroup 6 0x354c22a8d571b46351c99280290cad07e664e83fd219a41ac3d2918f1a9e12bc1e441e1845e10dc64e826f26fa081c6a182411a8e368c0d781e0815b091408f81f91a8a02b46aa82691ab50a5e9968d4c84d33274137937d040e350c6a5824106ea351c8f78da30d5a1c5a056cc9d264e350421b80b9016602b402880150152430c226936d1ab6355c6a9815f00e241bc835926b061e4d2a0fcc24505421a4c08f84371ab24bfc6ad82691aaa0a5c0fc82dda37e409c12c41f9993a1a4c00a80a903f23b2c6a7847524ba147468b83c90b4241c2134cd59193a0d3c6ab8da31a8e0bd48df4245823e02e46ac82ab1ab632743178d5507fa187c7b5843700a209146a282171a86352c1bd83751a823534174815d237e351c92086c12675091664e83fd086e09bc6a5837b06ea35046a6815d0d5a354c22a8d57208a393c3d4421790c2409a013cd510172356401382dd086e02e46ac8c9d00a20054054822f0d2a18ac0f58245049a351c6a1806f035a081c6a28d4b1f7e0dd46a081551a9a057416082690dba215484487310a7a085c37841e18432355c2f59198804f10dc6a88c9d023e07846aa83fd0d4a47d46ad80271a8a0cec6a984551aae368c4be8d46867710dc6a8811f193a07846aa83fd23ea1a946ad80271a8a356420284590aea0d3a0f0c11f086e02e405980ad1ab202a431790c3089a356c1558d571aa608bc0f08d450e32350c4668d470bd6202a0f0c38b0eba0f9c3be878120e63f743af876105ae0cec0f080f91a791d8684491bf1e59078619d81e105ee09c46a6475d802a02a43ae4719845e31c40d5871920e63a4434a82451a8d1d061fe80648697116c1ff8e0b13220e24032860d0d7a1dc420842998e82353208fc11f1a8a35646ad85b51aa20a644788d5485330a646ad811f1a8a16d46a885af23d2354c222807100ba09bc64e805101520d2c13990e1054e115c1208d571a86081c01e90bb20550d2e6ac82991ab6047c6a285b51aa216bc8f48d53088a01c41378c9d1a8e06bc14e8d4f07263ec41f98f1b1ed6355c1178e910e62251c784429d8bd6116c222803f07fe382c1c487790f46162c8a34299823e35142d782990c3e0a741508d5b04de16d46a880a926520d9c64e80510ec247a422b8d531aae01c49968d4d02d6027436f875f0ec60d2c30c9225063a17a47cd8d46853316bc6ac8299055609dc80485e485330a646ac88350f6e354241acd590b5e1794054876108ae349a3b0c05d017600b41f8411f8b5e356405482751212047c6a887b70c561d8497f8f6a8ec349fc8bd88548ebb352c25b93312695047e13a811e8eb74ccc9a5474186f2350239fc23105251c5e9af8d528de713446a846f1825e34fa30ac43b07f24452212cd452632356a1d0c15f1a810cee0b4816b26990b066a582c11a9209d4134806f269e0b5c02d80a905da0ba469e8d55067625bc977921b00ea43cc41a8d6a867709d417ec0a92652356a160c269042201bc9a782d700b6014400a80a904fe0b041058d4b1ab2350c9a881b5086e0bf421280630676353c02683a0884b10dc02d8015006e00fc6a783a19ebe450c6a984411aa10bf61b486bd05fa1d6c18e8d8e86770fec39f8d511aae171490242fd802a02a435e86c30eb61c348828189267e34fa160d34f05ae352400a80a9264235341b482fd0582352c17682ef05ce34f499a90a725050bf66a68d4700ea34fc19d832110f10b069a782d7002a0c741608d8f0eba1d843609065266a0bf469e434d90aa031c6aa82f59a960ba616b82ed05d20bbc1738d3d2622353214bc0c70afe02e422682ab234609142fe425b8af216aa0fed2611a7d078616b862f05ee327c1a68d4c8383171408fc1c103f903ee301825a81ef057c932402985ce352a00ac0f71aa2040c6ad811f1aae0e840f080fb1a7e03dc6a8930d1a7a008c00a8d4921e6355401486f31a8100a621283a1023e355c01180fb1a7e00546a490f31aaa07849868d3d052e351417a80f71aa216d49ac8d4d0052496c1bc80c3100a327422a8f6b055e23dc1038d530c3e1e0c6a187d104824cdc30b44258742047c6ab802301f634fc00a8d4921e6355407b8d51052e351417a937c802b03dc6a882971a8a16d408f8d57074207849868d3d05ea008c014931b002a056c6a08717193a4c5c6aa43a183c20a5c6a280f71aa24c3469e82f50742356c2da93591a9a09dc13d8d491a8e4c6c9ab8ef31aaa1c843c2926b2612354c7d78d4e8743356c07d8d3f023e355c2848d5309e2078414b8d4501ee35449868d3d05ea16d49ac90e31a9a17ac13d8d4683c303dc6a8930d1a7a12cc14b8d45023e355c07d8d3f0196008c01481e102b6059c0798d411a9a156c64e82031ab6354c2da838b07421c5c6aa881d0f023f749b08d4a8743156c05280b91f920d54093894a83c30a5c6a280f71aa218546a681e104ee09ec6a48d471ab601bc0d785b51a2907860f083a11ab507869868d3d052e35142128d4b05ae18546a680f71aa203ec69f805305ea02a436f86d70ec641cc1d686f103c24c6c6a483751ab648041b28d47063a427430d822f26891bc614b8d4501f634fc9868d3d00a60bd40178eff206a351c0d5833123fe48046a19255045e0d9c8178d488c2b4c3469e82971a8a0b6c212cd5b261a34f417a80cb20b20e8607b8d51052e)) (q (ReplayFast.packedGroup 6 0x2b46aa8451193a07dc9a1847683ef00640138d4504c2327410488851ab501a66ad80690b5e327400c80271a8a34f40568d5504c2082405488850892055c00b8eff096e351c6ab845124461372034c019004e35141308c9d041201446ad85b5089201a40d8d37f206902b600c8027084900de98b8d5a804f006464e802704ba09e413e8d5b1a8e353401b8d55087e18840d88d5107fa02b46a1878d03ee16bc30d41f7803200dc6ac827f1a961a342f185e503c3181431a41b1806e355401382791a8e356c05c8c9d1ab2450c2e28d4f23d20a746a940ad80de014401e820b046206b403286bd0d8a42043a2920d213a009414883430c1e1f7a01bcd59004e09e46a38d5b003200dc6a885c521ca45fc8f4839f1aa617f42f580ad109619f44278d4a815b351c13f8c9d1a86094c10581b0806f009c13c8d4700de09f46a68d5b04ba006464e80510892078401b8d531c3e0e547d785e922120f34989804d0dba350c398920c806f009c13c8d471ab617ac0f080ad089209f46a680b90156006413f803703ee350c395873306d2187c87d8d4083ef16844258f0d0bc500de02d8c9d002a082c6a18d4b036a212c177803683c332746a783fb015a009c13c8d47003209fc0f0884b26a6350a0f0cc9d004e09e46a3827d1a9a0b040e0cd41023f042c6a540ad804e356c22482791a8e01bc13e8d4d04ba02e4055805b003232742d785c30b7e07dc08f8d530382353c01f838707f602b48ca41c188f238ec70f411f9ab6351c037827f193a10142f5838b0bfa02b451083fb1a9e047c6a18253036308c44fc411f802a00dc6a540ad8b5e112464e8051002a082c6a18d4b006e353c1fd83e320d6042483781671a7900de165920e804f016c00c8c9d00a202a40138d5520c6354c03880ad1aa200dc220838b041635646a18d4b1ab649bc829886d05da0b9c17782650b5e16fc6a68d3d0cae059c837906b07c60f9c42083fb0966355c6a793430d1a3872056c0271aaa016c054844f017600b46ac85c522fd00de0138d5500b602a420280371aae114489580bb1a8e356c2f580ad08a2327423d934310f902b66ac86290bf2223a01bc0191ab642ec132838b088201c464e8051002a02a4837906b006e21043ad83e6806f099464e8051235e1af42d7931e804f356400c8c9d0382354421d80270b5e356c1328621015a00dc1058d430f1a186a01bcc9d0e8200dc003803f007a20746a78d430f0616840da874503ba08bc14940ad8c4210ec64e83fd0d7a1b1c3bd87ab19b5009e0e08d51003209fc64e926f1a8600f410587410d8a1d146828d5a804b097c39f40199a92356400c80251a8a09d40e04025804e355499c8d5b1a92047c0128d4704ce327402881b100de41bc38d86e9015a352c00c805d015207846a98079017609dc6a682db22b107866a4811f004a351c1338c9d00a206c403786df0ec63f0a0d8c0ad004a351c0d78d4b1a92006402e811f015202648f7827706ea02ec15782a700f2356c30f822f1aa617ac10c40ad804a351c0d78267193a352c6a48019023e014405c843708ae114c6ab8d531ab602b408481691a7902b62f5806f0dbe1b743b187310c2e3a4430f822f0555009664e80ad1a96081c6a180271aaa352400c805d1ab2014405490e1004a00a4244845708a6187c1bd83751a9e355c6a98d5b1a8235341ff807104de05747dd40ad9a92006402e811f0152352c0d890e1015a10dc22b84531a86355c6a98d5b00e231c4137903703f106c66a580271aaa352400c805d023e35640548d4700de099c779871b206e07840d880bb086e115c6ab81f98212251c69e41b19a8e01e444681b11aa507866a3806f193a014413b8d5b1a9a47bc98041b18b7a17f46ad85eb111d02b60138d551a92006402e8d59193a02a487080250912114c30f8d4f1aa600fc1ff8990804f35246ac88f1003335640138349004e354408f8d59193a02a46aa83fd087600646a990cd20d61e940568d4700ee438486f8d45036207e430f846b1ab64924137937d0912081c6a141b180b234f464e81b10d5a09b414b41b182b6059c14c40ad9aa2047c6aa80ad036235140f090ca836302b41088d51023e32746aa80191aa643343be878f004e3564054805b036209d443190df0bfa47e46ad807504d617ac4238d3f0d5a045447140ad842200646a98d51193a35541fe80271ab202a40568d450362437c2fe891f1ab502b608f8c9d219a1df483981af04ce1ab46a58d5b23de3a4413b90b0803335446aa843b193a0ff4013811f00a20054054807921be351400c80ad03f2351c1578d4b04ee356c6a691ef267641ac38d83e5108612cc16b82db265507e6054892721c102b601380a900f2437c6a28d51015a356a0f0c43b193a01446a583751a9a47bc16d933b0e361ba2056c43b193a0ff408f805104de4df41038d431a960dec1ba8d411a9a05740128d4724ea4cec8358e0c804b09cc3534019804e02a403c90df1a8a35546a8811f1ab232743158d5b04de4df41038d431a9602b41508ffb06ea009400c80591a9a077469e82db0b3a0c2446240ad9ab2356c6aa862b0d2a3274137937d040e350c0148d471b46355c21d811f25da3b2c6a7402984e63cf2013cd51023e356464e80b9004e1a4c12280ad217a0abc6ad8d550c3e07846a281b125fe0b742e185d503f2) (q (ReplayFast.packedGroup 6 0x350c0d580050d7a1b0c840904f0e1a07bc16b8d4b00d2352485c8d4700ee0d9c1bb8d4102b6062482a813900da07f203bcc9d015200dc6a181ab003202940068007000a1af482781ef05ae42040348d492172351c0f8930d1a7a01dc90081ed02c234fa01bc00d261a34f464e805118de00dc1b380050d7a1b0c0ab870d1a82056c0c487df00da0512002c007193a018404a80010009055e1bb8d4a806f01a46a48007001a4c3469e8019193a01dc002815b1a8248f404a86bd209e055c01b8d5082af00649868d3d02b6350491e81691aae058469f8007014e028404f8c9d002a06740ab81b11a9e4cbc49841b1809a0e4c01a81a9037607c426a85af2245055e00c930d1a7a056c6a0923d02d2355c64e83ff2292353a04ac019261a34f40ad8d41247a05a46ab8c9d212e019c6a7880522923542002c0691a92001c9868d3d0032029c64e80510fbe41bc8158e110d7a1c6c00284b300ce07c41ee85af07ea354203bd30d1a7a3274037806d012a351c69f845f0e3d01a6003800d261a34f400c8c9d018635040ad871f1a960b5c1ba800b00de01b4985400ba61a34f400c80c31a82056c0638d55014e327402887df20561af4001803f00ce1dfc6a783fd26ed001e006930d1a7a00640538c9d00a208241038d491ab2350c6a580c701860dd46aa8d4102b6002c3ef906f0d7a41ac84b80691a9e001c00190590efe079c259881d26e9002e9868d3d0032030c6a0815b00de01b498e800a80d300640538c9d212e018c6a783fd0b4201346a890c709be46aa006d30d1a7a00640538c9d00a235340b3800d1a92031c6aa80771a8a0b6c75e8d5900d2350a03bc00d1a9201dc6a68c9d204e350c01e8019069a4c3469e80c71aaa059c0289089237e35640df8d470b864cec3609322801b01dc64e800d041608240ab8d43036a3512006cc9d261a34f46a68167001a37146a2400d80ee3274006803d1a8605460da8019014a07ea006d30d1a7a35340b38c9d00a2003481540ad993a00fc0a8400d80ee35349868d3d003202940378001001a351c0568d43036e055c0a886bd209e06c44368d4483630b6c0f741578032029464e820903f635120a8c061193902b603b930d1a7a353464e820b015a351416d8876815b1b6403bcd4d00ee02b46a240f58ab6080a056c0ad00da34fc0388d5300de351c00c80a71ab24a146a585bf0cf60b9c32b850b1e4902b616b930d1a7a059c00c80a5193a01443ef906f0d7a1c1c835905f02a202b407a8d491a9e07dc1058d591a86262c9378d510b5e18520a8d30d1a7a059c00c8c9d00a200540548d55247a031c6a08d4920a20da48578d3f2682062207ad30d1a7a059c64e805100321f7c35e80a70142027c00a845b015a35240648d4b05ce0bbc0798d430e5e4e146a840f3836a483a056c2f5193901de16b930d1a7a35340b38019014e32740288dc51d7a08246a18d591a92031c6aa806980161f7c83790590d7a1c6c0018011212e018c0fa8d4f07fa16bc7d88d50801700640638d55261a34f464e806f0016351c07a84891fba353c3619096804f16842f0401980d2354403b801908ae42ec6ab401980d2354464e8019004e35141048077015a34f40b38d4d015201746ad81571aaa488c6a3815b02a206c435e86c5209e1d148188ef321a203cc6a585af236e448c4008d5324920c645fb40ad82a2055c6aa80ad00d2354400c80271a8a098464e8209002a02a408282d703621af482781ef03e600142d791b72246354c6a7834b1ab506c60a881571aaa01a46a88c9d0032009c6a2820903ee46ac6a7415180ee01a46a881511a7a05a49c4415180d21bca03bc1571aaa02b40348d510032009c6a28261193a082403b8d4f007e0ffc864815100e216bc2c1407780d235441c981f91a8e01dc0ab8d5500d2354402e8019015206c41f8922301760fbc1828d4c836301a46a884531aa601c410c83f30b5e06c210cc019004e35141308c9d00a202b40348d5108a6354c03886df0ec608240ab8d551ab61884816822f017207e46a386190bd21314267929283f3055c6aa80ad00d2354400c80271a8a098464e820900a23bfc93885af0fa247a46a98d5b0bd6188430c41f7807e0ffc032415780d2354422781570b5e38fc0fb8d5908f244e431481f91aae057c2b18d4083f3135c2ae8d1e8383056c6a0415782ae354c6ad80691aa2113c054805d03ee07049118d470bd6009c6a280ad0032098464e82091de61c843b1935b0c2d07de0ab8d5300e206c400c80271a8a09840ab8d5300e2327402880ad00d2354410485af1f6625046a741b1815a00640138d4504c232741048051036107066a6816702d634f46ab84dd22a1055e0348d5123d216bc01380691aa200640ab8d4d0736113c0568d4504c23f347f084b326b234f426b86a082af01a46a8839b089e02b402e8019004e351405492231a8e3eb48f485af1fce13449348d3d02d2355a056d3731ab501a60fb8015015201a405682d702ae34f408284cd020e0e846ab415780d2056c0e040ad804e35140568d55075a327400c820904c207cc390876300d2356c38783fb1a9e3af46a185071a82041c69e81691aae48847e34069804e35141d6801904c232741048015015201a40ab84b3020a0b5c82d415782ae07de22381f71aad055e00c80271a8a09840ab8d5a83ef) (ReplayFast.packedGroup 6 0xbd6243811305e91e8e3cc856b20711e662b588ca8f1b09d42e947898bca2122176c2ed06d91e0e089874e8f03044c39f477d867e45b4842477998f642123bac73f0ec738f484247618cb62d8a3a7c33f0e9e1cfa3afc65b19f51d7623286268eb70cfc3aa475793420a3c4f947558226120c3ab91d08e870134867429185221d0c0c7473f867e4742399cd730fae19741da84610956154c0a088b88e63061c45b472fa39204ba395cc5d129a27ca390c8cf0e3f13348cb91f08e37193c32a90248e3303649b3412f825e144a38bc663090e149c3c4471388c22fe204cc52708c20262387c52708ca0262161c4df07de115c47083f281fb03f416146f382b24b8a187c57f061d1bc60ac913c8b9717542e546e980de497a2f7c02f0bdd04660b181188db3110476142f788762112122c2f704891aee1218e608d5b091c80a46a78afe376a352c2a12361019601c8064845304ec11446a18a32222a33ec60122d1192633a8a888c7717fc8d1413782ea04da311c0c12351186632e92c48c2f19bc4bc45ef803a3a922f6c5ff1f05172628d8dbc873b0e4c1ce84b08b8f113c17e45c39bc23ce22dfc0bd23510e3605e838c815b142405645bd82c2489a005c24b001516a611992288b3b012c1ca83cc856f113423c427d856e3cfa100c27d040110962b584248b07238413984dc8aeb422c2c945638cb6371a2b0c3bb11e515767448dca85ff061c17f453d8ad600dc31d92c88a67196c8f3450b8c0e4612283c65b051e381a26bc56b0ae61dd226ac19b0705117e3348cf688b33f943424425869e3fc21d6c6211d010e8674a868d1cfd0e7e42c8d8521310dee32e891686ef044c5454375856a44d21b7c65b0ad63f3c465434f8c7616321a6c1e71de90d2e2488dc3225d0d2629a8d26868702ec2a083430d264c0a1a1c5110a1a461c32686511c4a32dc35092010bf90cee2a08698864301f47cb823e861f468c2fe860311110c2628d81291d450c1632d865d17550c06037908285fb159483442f9861a45e217ac40b024217b2178c11323a103ee1a980fa85df19746398ed3116d0bb680982de85d3061c56a425b8c02096a173c2b510350b7640787f10b710b067348bb1076e2fc2155c43b1b750a760ad818a853315ac3338648852f149c83f42798ce614e2134c05d19cd04be097813502f21432130c26104d228aa13ad18107dd09ce13e915e84d328cc13083b5143909862b08a3284a719cc34e424582f609f41b24231889a107210cc4432471054e0248152840f01c444f420382e2069c052836483fb084c73341fb99ee1fd42dc41f98bde1d5419241f7915607d60ec807683e707646f141f1a3020fca0f7c2b3211507b60ec8693058a07068ee82d2837f0cfc7c586bb06dd06f623087991c1106d62ec8a5e8363340478a83ff1e2106b6017801d03b906ae543858e833b1194311415783b642320a8ca470ada290a0a2c681051e426a08fcdd50b51040e7998f050642395207dc2b922f60c241bf9281060103e60eb908c81e72aa454f8465150903be03c845524b102b60bc8a7e81530a841bf409b8c0e11e204cc40b18fe492a04ac07d1a1d01de30485aa80d3193c326926705a60e9c849403789024af2015c01d1d4500966e1908c8033075c16940158cba2dba006c60d0ade38da005c0bf22d5001e13a902710c20a9a002c04b1ebd000e00282d7000e3514001936926c5001600180051a9209946ad400580064dac0068d4d000e3514002930d1a7a327408f8019002a02a40de800b1a7e42ac01e8d4320a609048a0400da6ca000a005c33124c247fc3a6851b260d001e9b68002800b000c9bc8003000a4d946a640058006026c0054003803200140038003267248f2003c0251a92327410480071a89000e002802b1aa635040818d51261a34f464e800d1a8a000c35e86eb209e3f348f484b30b5e4d1c416402b888a356a001cd41001a35149868d3d193a009400c80c91a9200140818d5100c202b40018d4f1f660f7c2d784b3246a3f74416400d801a00640529237193a00946a4800d0032029405491e50d7a1b1484087450056351c38980691a9900ae0068005020635440778f88800f00946a48005193a001c9874025800a006405282fc801b001416b800d1a8a4ce49868d3d003232746aa923d018e35044128d48801b0b5c0818d5101324c3469e8019193a001c6a193391aaa031c6a491e50d7a1bac07c84b321ca3562003c019014a35644c58532800b00340028d45000e002e990930d1a7a00640528c9d03f608048148d43041635246ac80c7018617146aa8d411aa200ac6dd4007a61a34f401b81c1006e025436287450d7a1dec9868d3d02c234fc00680051a8a001c0058d49003248f403b82f105f205146a880f31a8600946a381bd066247fc07d895a804b4cbc01240f3803248f405280a1013e00540da80f31a9e172430a414580324c3469e81691aae058469f9205033a171a03bc019006e025435e9081261a34f40b08d3f001a00146a28007001635240528c9d002a02a403b8d4700d24d2203bd26103364802034c1ad217100de00680051a8a001c9868d3d193a01448158003007a41646a182d702a1001e00a80a900de01c40368d471aa634fc0de833123fe256c3a686030a061a52002c00d261a34f400c80a5193a00540548007006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x402c82e901b111607641d381c700222aac56e8b20802321f418a900b20ba21e480d900d057e013444581d9074e071c251888d0cca1a0441887dd249a2cbc2308e09002206044a78474911b2ac4926866309be2ab2445d05d009a21f418a900b203612a480682bf10f222344458035002e223a445d05d009a0e9c275831520160f14597888b14ca2c845a184611366196445d488f91aa00d2446d05d10f2013486a488b862a406c29084df1d46065c8204885876e493243ec3152016406c55784eb248e2d0243cc2bd201921de7e6889081bb0374751486d8cea0a548c986310c661a641b090c290c742448c9484f867e33dc9469022909310a440943d391b60f4c568484780ea25c2422c73d1fed210e2298e9f1f990d6e1478a14801f4914007835a8a0b141422a8f2490833a342168d78906b102c6d5482d8dc62096144828f1551207632d865d1849206e037806b00e2364a405cf8f09611e4e02b844920d91b9e2438b6a893f195c24ec49f093a00d21d6c3ad1cdd1b965878b91067e2d2a371ca5b13f60a3450846d5887e188423742ad81860de415646ab86ba1a6a263c41b058d121605b841c883311cc31a44158146029429a83910d3d0ea661f83dd18cd0d0e114903d039d0c0625b85c285c3156423a4245844243e20f2c12d093e037a0bdc06d216905b60bb832f25f905265ce8bef0772300a08cc0a3016e11ea075cf6f1e0e17ac7b240e58c9a192c28786930bed01861a992e480bf10641a140079bee03ac8058007232e3944067806d00b2406c16a82cf05c206e415f805f1e2a41d492a90271b4e3c0476e8041027e06bc02a806101ca0e1401a804d1e6e0e1c79f811909a2041208cc17b02de0e047ba40e5819e01b435540618082016411781d71c5a0e1435486cd00fd017e16782d5000e402c80d82e101d6465c72880591bee017c797806103ae40a47168edd070a03946fb803b1a21039611780cf0116369c1238f0103ca1afc83b8d108117033c0a44061859e001c02f8f2f0c9e195416a8df701d6402c8cb8e51019e022c8fe8da71e02010409f823321e9017e16a8df701d6402c00391971ca2033c036826302c6017c0458da7008204fc08c8f0111123b7402a8f5101ca1b8437b87df235e046c2248f4709e23edc79f405f81d6402c0038df700be465c7288d11107e0182003c0eb021a001c05e8cfd05a9001e16a8df71b4e01040868e29019a03ac8058007045e0b3c15f914d1ca2052609f90f4800f37dc6d38041021a38a406680eb2016052478a80c3000e3b740b88f2f090a1bb481d80e5027e39440b6821882e305c41bc827706ca0ae433b8302829337dc6d380411c52402c0a481b71112494c7fc8edd016a3cbc16d82451ca204fc066912d20a109160758219a3220b3a0a4cda71bee0434075900b1e02052409f8e51229a036c1674149846637dc0208e29019a43d2045c0eb00920914045412384320532075c2cf057e0b540dc80eb1cfe406c09c900b1bee344401d83a91e5e057418086e51c521b8c17081370a36055402482451c5a01cc0a48137126a3d3490384d11e7e111c2598d110246131c8b284151e6e02ec1fd825d0da91b960ae80cd01ca40fc37083690dd63c5424290271db90c066fb8d110076016400b8300875303ac16782bf20160ea42e2c14d02aa146c7b143a9a0360b548148edd1bee344401d82cf057e04e412283a91e2a41dc35f903b01ca03340678e291ca2481c49a91128867065c1c143a98092092c0474245a01637dc05280a3017e02f478a8e7f1a2200ec122813920360b3c32a864f0dfe3b74219911b1e5d091605e8e7f1bee344401d80bf1e2a402c1d48e29232e3944067813b02b2039481f86e706ce0da43618f2f20ee091476e43a9817a39fc6fb8d11007602fc78a80a3014a056c6fb80cd2016406c16791911ca204ec81f836706d20d94797430182720c02075c1071bee344401d82d5203604e48058e29019a03ac0cb80e51ca21b8437386eb0dee1b0c1d48edd214241dc79792511e290ea681491bf1e5e457478040eb9bee00ec09c80cd01ca1b9c36186e50d9a1b8402882cf0c9e195416a901b2016051c6d3806b23b601fc040822f01d6171478a8f3724aa409c1d48f0125163b72371cdf7007604e472880cf01ca1b9c361901b059e0afc16a806300be171479b83fb1e7e134408281072086028c8b545c5837201340ee85a11e9d0c066888df71c520334371421998ee04da075c0cd0082039437086e50dd61b3403f82331e0222248fe8edd090a3cba02fcd11059e0b540eb901b20160b8415f81d30022128c0ec8df700be3cfc1fd83c91e6d01860838e7e80bf00ec00b8e2d070a0afc268826924120e6c08281071e6e39447a3817d1cfe0ed40678f4d0276086407286e70f2500466fb8d110076004407580e9027203340678e29232e3942008c22f1a2200ec37286e70d9a1b0c02f8e7f0022369c03f8139027e45347284011845e3444123824b1e023c5400881ce80bf1b9c36186e50d9a08bc688803b118201846d3824704963c0478a8011802e017c1048f4f1dba40a40ff8f2f1ea2171479f83fb08923cdc7af8f470bd600440b1816b02ce39447a68e29099a481a008c05104be1ba418086e7002203a2402c06f04be41ba3fac0c708f506ae14481cb03551ede32786530b99) (ReplayFast.packedGroup 6 0x15ac66a48b3877612ba194cb97162e044c194489f877622768738bd8911f09ec1e486950c0648541128fb90d2e007c75189c1137e27144de83bb098f3db47b284f31cb10c261dd8ca68593024c44d804904b5079616480ff03c9009600b8025098e0c222d3c5e50b4d22362f288be8f8f2ecc3e38bde9117005c24e91830069221632591c690fb005c881487b994222fa43cc28d13e9217634d91930d3e193c3258337015a17d2428c5850ee518ce2ff86328e4f33a41b645538fae423a260d0190aa511f62bf86030bfa222466440f187f63ba200bc0f1002d0f061c383c0833f0c540cf4059881632c200bc0171989008e28b92c0802f005c01181a50e4e130200bc85d1a5a241c011801710a2243401183150cca13040c0847d0a4a0164167485d89f2137c48348519cd622ca405c48106f5016e02d82d28f170b4c32a92668e4f0c54011405d8a4e0dda02cc05d00b23c9a2b8d1eb02010d3e1fd8e8e83d70ee42b5834f132902ce03e823e81630aec54b40af8a461a52050c983028232aa02dc6550961013e2ef8cec804715c41858571002e008c18c89228047005c45988eb0162028433f8665009e008c7cf81eb1016008c7cf80b1014207ac00b804f116619943408829105e1f8c393805b122202bc13f801710f602840e380291f02359c48a8e3b123502be00b88b30cca23ac0118f9f0d0220cc3b788290ea202c405081eb10a1016e0ec85a70ca646ea011c01710f6013c45988eb10ba227414480230cca23ac02d80590d023b44711883305b63152011c01710f623ac44e86650cfe02cc05780230d0220cc3b78e83067a0cfc46a84dd0f16178c960925d0d3e464c280854890bb005c02788b30cca23ac33f8607068a202e340882910661f8c3a8876f101621461b5908d11a9202e00b88eb038e076448885e31ace246c8808e3b1d6a23521a2c6070c65013e00b89211166199433f88eb0162028402e805b009e244443d85e7055e0a3c6768f291da2342457781c70876079c765924c809f005c49088eb002e22cc43d8f91051e20a441788330e6e1c9c35a876f009e423482388d4809f23ac147801710a2013c0e381d9041e227411f8ebb1f1a3a0c8ed83450d824c023d1c47d1d5e200238dc7b30ad64a3a38bc15f0315173e42e92668ae315c400b88b301e2331447580591cee005c8058cc711a903c633684ed114603c22b8c6771291154667c91d689af15c426b44c7825215444c084c715ed154632a849d04460ce2257c65b194d12a68cb8869240d0cce32b8333242910d634985f4873715042064151a1221a6a055c0110156403415f865510f2417418a81510962013401a8fd5231505461cd801109be403427484eb0ca60c5443c905d20161a4c28c84af0b4a077401082c325d20c5480d905d1096194c2d281c70c9e1a6c7fc8719020604346bb81810c6611d42fb83eb144a45840a843eb849e34d487b8f7282a30544330866513fd05460a885cf07d6293c57e8a8113ed0fae23e924f0a4e28f20a8ca4302a229146998a488737004405584df201a193c27582bf0ca6195418a901b20ba402c1cd90290e32040c21a84b10d260e0c1aa8357034202ec98285e70bca3ea41f58cb4886b01342d0918a873740340b8c64f0d3502662438af2802302ac26f900d09d60afc43c905d062a402c0eb81d9006a02641ce839b0a4205c405485e7002105c634983150ca6406c82e90290e32040c1c181a119fa17d414b92ac820705c40864011862a402c80682bf015621e482e81d7006a02641ce85210a3204d4008843506fd02668068655057e417418a81d90022193c2758653201612a404c92550496154438b914d06f2040a38bc315201a193c15f901b09be04349b3869a8aa314846d04099862a403432a864f0ca613ac055905d03b212a480d92e910960afc43c81d709be13a480588df0342065c6bb869b006a33f40c086530132180c2fa85f7082e231a04cc655038e193c14b92ad10160e9c8b2812f0d32149404c85cf0b261f843f490030fba15445268a391452492c520409994a2296451f8a251492026451745cf949628745158a43147611847fa44a98bce178c94880a88157403432784eb0ca6195418a901b201600b4055801b05861bfc2fd88b12532173a22cc04d231510d692a8102852f09ec38d401189d2403432a80110962146434984df24ce21f418a900b09d6194c82e843503b625642d2809325762ca459989b716722cf453384610a4e01f422c8c75052d116623a862f07063f2c6d44435a01a195400884b10a32137c43e84eb20ba071c15983152036402c254843508b611645a18ab316522ccc59c8b3d0cb60edc33584870132164c3d18b490fc22d1c801863b080a3e1a22cc4590e2e2cec7fa8b368e2f1c5c5568b2b0cca221238bc6631fea2214596445996363fd458e4435862a402c80686550022499c15f84b10a3204d443e84eb20ba071c80d843508b2491c55544598962146426f92672016001c23089af16562cb429387170e4611641fc813b1be510d65a18b29166626dc23083b7086a395c09f8dfc849f093c9788d2a895311d400384a9162e119459344a988c2119c598401190fa0c54805901b0952403432784eb20ba194c32a804d04d2222c0ec801116522ccc230800708ea0a8405486070c664a442f14011862a)) (q (ReplayFast.packedGroup 6 0x84410981c70d4a29ba1bbc5e308f90d8e00b8b9709062c5c47d8ba3111e238426e8525067a05fc26a8b9f10460ddc83c89bd1b96190c3328663064a49e455f8b95042229bc1b186490c0e215c5c180ba89ab1374339857f09aa18ea2d9c80722fa1d4c20283250422459a191c5ff0afe18ec87e8fb706461072246c56b056a19a4968432380663672136c26d178a2e9c5e6879d0ab909b6182832304da25945d78bb3081620ec3e28787175a238429284f50c82372a1e9c40b07a509b61368059060a12345d986910eb21e1c5d688e10c76137471d8525080a0cf41088fa50c8e0c9226acfb7080e4a42246c965064511f600b85ff0c6218cc94a93030bea455c325869a864709b402c830517562f7c241832317b6102c7108fa70a4a23845ec86610ade4474652432397be120c2ff878717b2238431d84dd0a4a101419e84f512524702136c05916422ca458e8b1909060eec1368b2511422c62136cb1d16320b943da883120463e445918aab0ce615fc31d81158572101c32b405984da016408a8b17173e2e6c1918b4d1256071c18b82d4877f005c34d835702a20a7c26a432397362e84182892b038e0c8c8cd88c514250c8e34682d4842b11f4312411584da0c144388115174e1e741914117890236da08ac87104da01642d98305114613845d884e111fa24042058823104224944b590030d6a183c10a8ec11a4e045408b852509ea3e142468ba5214a2ea4404875d077e1aa440248a390e209b45d78d991af921c61368059060a2eac5ed8bc509061c6e4528fa68b672c945908b19163a13864528c1880b3016495d8ba288fb0a3c509405984da0c1402c8ba7175e2ecc205847d175a19cc41190030d3214947c28ba517622e9c5d7840b0d32429478f8475175211942f38f7a88fb32c45d8432396c62f2202cc30504da016423e8322898f228c60c447d860a208440f87e710560eec46d92c910e22fa2204c8a116b50c8e5ed8bc509063e9c170c52511c1016602c83bb05c22f340738bc685c3120c46688a117c101665e28bdb17be2f7402c8bd884db0c1413682e1064610245c98b9b173a005c5cb810f00ea208400a87e70a4a47dc4a881c71ec600740188de288130b8423e8409169e477c13682e106461782204c47d04da0b8419184c7081111f613682e106460f2423e83bb0b6613845e545b392ca11f613682e1021e2f144528014881309b4170832311be2c5a191c66d1a4e15fc25d81792432195a170c4091172223a136c26d0c9a194432a8323080e0b8469391a3061e137495a847d0c063fe48c0914b08ae185a170c323060a238c19188df05c22354263cbad060a28542f084c723350b861368323080e16cc46f847f060a22ec1dd82e117c61c6c25342e187760b8447948bb91762f122d9c32304da101c2d9929b11d523ce2578bc691d740246938ff9098600bc51a48df9642237c58c4323864610262f384088b0f35ec95b4409a5c21a9c7db830e8647223c1918408880f19342828698864709b423f8d910b0d09b61368693080e0c8c2bf91a31f6e1872191c407060a0c8c471cb171742284c2f0919b25f223161478fab067e0c3455f4323880e0c141918b19175a28542f0919b25ee131e4118747210a0c345604323918a0eec26383231795131e20388c507760f2426384e1978e26343f487b51fe22ed427084751786119462044c792ca2312170c3bb0792178426382e10aaa0b947b487b308ca1f9c4c68bd091bf0eec444c88916392316136840716422f1424183051176101446f48bb89062f6445d8b570cda1a6c1a98ac7056a19a434991ed1f4122ee5ec88230e8e178450e919b210a0c34563440784da1a4c20386730afe468c34d889f9f6e4a42203c88f04da10242ee83c90b0e0eec72c88bb118a0eec44f8113080d23165f58cd917c5101e25789c70a3e11d45e884651ed109b6182826d080a3edc4628e6d083a0e8c30e8407172e2e4c24188df914a3e9230ec66d0cae33249369008880f0c14203929b14e2402419e861d11ab0ca45a7461da4862ec2203c61d080d0c8e1918be28c3b0eec94d861c880f0c145ee929b080e29d2466c3bb064523161368fb7119a2e8c6e58661118a2e72466c26d1f6e22e4462c5e725c122e645c8bc5174e22ee5e68cd9178d22e620489650b0d227e1dd888996460c8e4c68d970fd109b6182826d256a0c8c94d85b3172e2e4c5378b9d113e2e6c18288210fce216413045b3a56a4a6c44492b5060a16cc45c8a71175a20843f392fa91730eec44fd1cf05c918762578fd314ee072c50f45b3a56a0c1453a8bdd080f3d545ab8329862e17848cd432384da4ad444792b50792222418285dd0b0e10242f4848307763c1c2638e591eca101c19483230bfa3dbc2b4858504d64b4478d8f610b6618748f0432996523364591426d8652402419484dd04da223e5d190e7173909b6194929b09ba09b4444cbc5174e2f1c3ce84ae84db13741e485dd0b0e09b4204cbb321ce2eb2136c8890bd20eec7ac8f65098e3bb4203840904da1a6c7b7867524063d842da91070c3b369430e4587913a2f7a194c3290cda4a6c8fe4329911e09ec19e8211060a0ca494d8225038637ec2c38bc5174e22cc5e3458784f608942c381c307920c142ee92151996197c33b8697098e1f1c44f8ac116322eac5d68ba5056a) (ReplayFast.packedGroup 6 0x19dc2879201216d0a8e2ff8cb306ee1a7c98186990a06039410e83910be218d4151863086ef32cc27f863b06ed0d6e5ef84f9177214fc470889c864f0c3c07d80ed00b20c1429a8517058223841ea8cb306b60c9a1eac6750e410d6e29a88e1058215741ad43278a2e14d45ed8bd914ea15bc1098993080a1c0c8e3430f80b24b6c277832701f6016429a88e1061e146c076830511ae32cc852835b86b6207c41187b120f20ecc1ea860f84263e2c25ecabf006e2b0a1eacb9f006e2ef21adca7d14ee349452e4327861e0c145ab8bdb104641e402c851b01f603b446b8cb3158e415c53a430f80b2146c8f580fa858314d48e388850d3e193433b90b72402469a10ac56b0cce24ba07dc305042a03ec5c98ba91dd62144292907e81f7085407d82c101da016418288510a4a14fc2a0835b062e0c3c5ca8b990c1e12041ea89bd2166208c48b8181027641e4193833d12710f5600b88fb0cda146c0cb8151070602fc0aa430f8a4a0eec6bd87b9097a2efc240803711421ecc5f387e7259226342b4927b17c60f54664830f0c3912f66bd87d70f720eec292866d0f6e1d745db87b309021f9c45092c9131a2f4c2b4927b17a20f548048cc925220c3e282830e86b70c145ee8b9b0a2a2f3a10ac4ed058103ee1608059060a03ec10a8bb11742207c3d88037177e14fc693421580b20c144288535100620341ad830500b2214407d853f103e1ec410a83b3969a00dc5a8421581da0b0407d805910a214d429f85430a4a0c1440f87b110061f5c3ae8b95173222dc0c2881f0f623fc41d9848110061ee410a900911ae23e455f8365056a19ac12e886f0f2612f23aec03711022eda1adcb93169e2ea41ad875c90a3349c1604215903e1ec401b8803101a085231fc3bb090236dc5ad40fb85820c145ab8b9b17ba200c40684ed179e03ec3ae455d8cee471a192c1a50acd0b0616083250792157423a863f108b2e8c5f587c717ae1194939463f858209b402c83050606372c40f88d10c7e198c3f2853f25922e522aec059058214d4468826d060a0c0c5d187c71a5e207c32287e525910c0e40f8dcb0fca18fc33292c9157d0b06182830304da2114428887117d60b042ae487180b20c1440f87b105f22e8c3e38bd71012119401b8405178237744b689cc90a32d342c38b5e908b09b418292b900b214d43e384af11c22f923e2c8d7158d03b63e280ed108a2c6459083c9162e0eec3368a03062e466c430869b0bb22aac59181e725463b5a422cb210f8a03b402c8b1716322c441a48b1f1a4e35ec3eb85250a7e423c58d89ad0902146c45091eb16491fee24088a08f8b03b45908059164e2c643e28b168fd3072c49547c586922c7c3dbc3bb23961f5c45288808f3b0ae413a42ef85120bba3c3c1e705d91c6e893873e8d5f0acc80745b98c9e194c15e869b1ff242da116c22d09c309ec34d42a3802e0a8c2f188e109ba18ec71d8455259d13562bf9066891b0cfc921447d8c8e359a203c33f19f50d8e19f8ae2864b2ecc430924715810c469238ac686074ae45d942f9860a4ae2136d2bb17bd03ee1478a1c81db0c1495c8b2880b30c1402c826d0cda03b417c8311173e2e5c58b8b9317360c0c07d8abe8607120c181840717390c0e30783030cd2402419e847c862309b402c80ed05f239c41828311174e2c645d58baf10c2005c205866d142a240c560832508fe121c5d2864910c6029437f8363175a23842ec83bf899217421b1c1e7062e3b6a192c0170816240c1818362862309b402c80ed05f239c433683c9060a0efc07d8017064a0c445e4856d0cda286448583bb158a101c5e3848d03ce263423f84810fc245145da87ed1dce192443185b9014a17ac8128ec686230eec2708a2109aa2b2c1888353015223bc0e58a7889ab120c2468be1080f17648ef43bf8cda2f145908bdb0906102c1df830310c22b1a1dfc3171a350c0e2b7830285f319b42ff92950d36349c1ab83550b66045494d8dbf038a148c2288317077d03b61368059060a03b45cb8b931736120c17c8b9f1a4e1354203867117391aa642c81cb0512191e42287ea89ab2c5c3368abf097e2e742ec85830f6e174422b84c904e912fe15a886a85f319b434d8d2702fe16cc13d836509ca005c33688fb0bfe349c34d817f0b6609ec08a81c50a92029c982925505f1101e40f87e523ee071c17c41c5802e14e48de8cb8822b09ec0e2840723f903b61368059060a04545d38bab01da2ebc38d848709ca2e921b1cbad036a2384303852514e20c3627a890f10bd0c0e15a8669114a45f2076cb190cda135434d8d27175a0cf40bf85b3042209ec942836501da191c93b40ed9a4e1494336869b067a49dc1598643061a0c0c07684cd174a12fc3dc87e317ea47da08ac26d00b20c141b1811512ca2f24253c3bb16c50c9658e84e1164904561dd866d0bfe135434d8d27067a05fc2d9821104f60d9444481150fc21fa483c87b5064a191c2534115a59215a408a85f486c72f14241836311c213542928fa717b50d8e5e2848306c61c6c5ed436397b22f141b1866709ca2ee21b1cd270a4a19b434d817f09063c341b145b3a2ce214485b4363867a2c845638365056a09ec2d98569216d09b602c830504da0d8c5c9447d8ada201c3a9847d0bd60c92307c2b510c22afa23ec8070d5e1fec3f08b6d1ace))) (q (q (ReplayFast.packedGroup 6 0x194432a878c836705dc732405f89d2016602c805f1e2e06ca182c131035a4232168c6490c8d09865e78bb90e462f120d9c05900be2adc277805900be0d440cf405f84c2017a048c0bf012106ae2b5806180fa06aa02fc05900be2ecc18290871f22408c5608a951759017e0d98b5714120c145a683bb00be29a46c8881f0956072c3f284a480bf06cc5a6805900c2017c5ab867709ca2d44168863e8cef06cc5af8b5700b219dc7a088288cef408c7c88b59152a2ad20d9c2610365005e00b884682a3005c0a8449f802e127a24ec017093919c600b886c8023005c00840ab802e02aa07ec01701f907ce00b81f283db005c0f641f7802e07da077c01701dd0f6600b83d88803005c2004647802e218a320c01720c5001600b80048c77005c907461d802e4592307c0172609164600b88aa8b0f005c56c429f802e0a7a2c2c017212115d600b8e7a8abb005c78e4543802e39f2287c0171ebd13de00b9004894f005c71642c5802e0b12212c0171265102600b8de28807005c43f42c7802e0b1a1d9c0171c090e4600b84028693005c4634325802e496a18dc01724450c4600b88e48617005c42b4303802e46b2177c0171f5102ee00b80ba806b005c01a42a3802e3e3a0efc221054506ce02f81df00c2016418282ef03660c0c40f8691100620ac38287d7061629f45eb8ba30f8e27346838ded1b2235f48478405021e11fc6e98bcc861719d48118f910616149429f855d1afa1aac562430b91c232dc564430399664b6c29141b380b219d41828bdf179e27140c381b311c232dc5ec8ac70cc21e8a177c05903be225417787c71afa2f32177c2ef00b20c144ab830285f30534198869a85df01645ef895706210b463cf82210ca6192c8b38339015a1a620efc4ef00bf13b402f41458ff21fba02fc06100b2017c5ab8b4d0776138c5a883b3084a1eb45ac90030ce6238426e8295238e14941ae8b5324960c8c5ad405f828a017c0308059060a0f240ef89cd17461f1c805908d0616071c51282d10a2e2f34177867311c20a54292832318322fa2177ca25159e2f942f1884b03ce3bb2168ccb30d2a47ac53e91d517d20a242b68590854716cc34c41df89c6207c4b08b95077642340e38fd2828b017c03080590a3e07448f584f680bf2f7c18284e300bd01860308b4f00b240445d88bab1766016446b8ac1211a179c50a8665038e34dc7ce8145175a15b40ef86a7175d01860308261a02201620dac5851e91018603083c908ea0be442240ed979e03b45cd406189c601820a4c187234225843ec40fb830e0f5a076c4650f762872030c06101da2f042c38b9481db018402c82bb01da13e45d140ed877600dc3d987e70ae901861828bdf00bf32ec5dc405980c2218400b805901f6017c030866d06764b6418d81510146068443f406181da2d3c03089bf00be016418283491752061c76740ed80be139402c81b505de017c07d8305064a129c02c80fb00be0bbc0da851708120c9424083910902017c076830504c2207c697874b077605248428f0d157d06d60308059054606d2130c4811442287c2b686671f420acc18c8ae105a106d6182805901f6017c17781b50692102413084a7972a129c5de440991c2176426e85430ce20d942c180a504ee174489c8636872310245a6426189020c1440f8d2f0fca0eec130814910b232cc537435b8a6a469c5be8510836b005c17780fb00be17fc94a81b5060a32cc1c842ef80c2017c02c830516ae27142768bcf05de2ee429f8951067a33ea177c01701f6017c48982ef0d2606d45ec83050902199c1ad8bdb0ade1abc7d0435b81f6017c1778059064b19b434d8d270a8613fc8b3827b1e1a0d92177cb5701f6017c03084ed179e27140c38cb3143a0bbc53a41b38a4a22da030c0fb00b2017c336833b01da0c1428d8cb303662eac030851b196629c45a786910e7a47ac5d78a1503960c3e1448ff6836703ec02f80590a3632cc336833b061e018618d81b300c2005c18d819703660d5c43f430f81f6017c02c851b01da0c14187850f0a3632cc96d835b103e208c3d890790c1e2d445ca8bbd064a285a307c0371e1a2d343078b9e8a1f005c182805901da03ec02f851b061e32cc2ff929525b606d41c8c35b103e1f943d8839110b209844c6435b94de263c539432583960a24323868a861f32cc5ab8a7523d62f6c109882320f23e2c3e242a38a7e23841ea405f80b20c1402f881f10564b6c5d986851749017e02c92db00be0d6c151405f861e0a8c07d8059252a4b6c02f832509dd12f67e685d2864b005c94a85350d3e0c942399090861f005c15180fb00b2146c18784970cea14fc73c864911c23a846e788cf0336042443f430f80b203ec151830f06b703b4182832710c20c0c5e08be90a1e2b3c240856d0f6a0ad43358818864f2f7c27c8bb8861f146c8f542a380b20c14187832706b60a8c25e853f11c20c1440f882b0c3a0c143e38b6317d118768118587173912f640187d7103e1ec4415850f20460e444708525076612f42aec3bb1abe423c4de42a3860a016407d830f064e0d6c94a805f054512f640f8d2f0f6219046e5850e85474b6c2ff82a3097a207a02fc0170172029c05b805e897b1ec425e850f974600dc5e044bd8f6220ac7c89023097a19dc3ce84d507232e7401b8bba86ef1a7c34c864d0c96) (ReplayFast.packedGroup 6 0x135c5f48c6909c6316c2338a5905aa07647428aa689af038c4f8831509de0694965819f02db0b540b690751ac904660718be9185a0b7463040e389d60c548cd80e3004a218407185e109da1a242728315059e0b5432a8653057e071c08c80070c8a119c61a8c1f18a20ee4464899482330464082810d195202e422786ff0ba5038e27283150bae21842c689c9177a2ebc48c891d17ce2b2c5f08a210cba120433581e7059e0b5415981c70b4207644258ed714f2377c7d0828b0642038c07084d68b1b13b418a8475000e1634322cc591c3230322c6c46708c62ffa16ec65d10421f9c1dc858d0c8a34ba0cec2dd033920be23a80068b9f26e40898b7a8b5b12442d683950a250b967ea85ce83830b941d381c0905b079c6c6482b867e33ac86d44f589064a1c1728e9b081613d402380cf02ca456a158c577056120768e68ad1237209ac75648198c9e0a5c34d45ef8bde127457b8963093e0e8c01a47e384a233323f0c6730d66195a352ca910d4907b62b692d0803307b445881d9003246ec7ea83c7094d1f6615a92d08b9f0bbc16245ad89223bf420643d387760f4a1a9c3c506a511fe23f91a68b13075416943c58b9e4aac1e284f68af70f142534547a05246fc8eb44598a2e32ca1a9c2d508b2173a1a8c589199507de2a38352803322d40fb80770ca600620f9c8b10c1215ec2d683c703e50c9e1a883268f8b198442742c5858a0a8a359c64f0d650a8e95582a2855b09dc15645cb8b96161a2f7c0310bdd196632c881c852f0cb414b471985e61c620fdc66903f51eee028902a840f015c10347b99bca384a14cc65b05311ede0af9176831b057c0c641ed916207b20fbc8b103ed13de27b82d4858b4aac16244a58c9a12923d9cf6d1eee0fec69c47a38cf2194c3d184a68d67195435991a68b0b02dc2c245818ce616023d6c019133116061ec85808f470fb42e946e786c23e8c12946a58dce2da206ec69301ba195a158c673093d0a8e3c5926703b60a8a125c24b05610c2e15d830a8ba3181c2e886a4880709048eb430b861609046f3419b8c920b44051819b08051e766b78d611ada38e23c9c56f081604823c6c53f0d311d766e586638cc2198a034c48300d105b60b682ce8e470eec30c472182263a72090c2b502411c160c390988cc7198c3328aec8e07174412a42a383aa0a8a359c53502da1a72357c0c119f91aae8e380ec8d174ba41d9468789360bba342c2b500bd191e0d084028b37166c323465f80920552323c4ad0cad17c62f8901e8ba333f412b41a7814e02dc0d345b3806600840ee448f891e13622c2cffd23a610322c0c2a30cad15c624886568abf17442e684570b011516349855f0c61100624c8400897b12f48d1405f8426017a29dd1811fb504562ff81150d35124e470849309b9016613d85b2804b01642758024892b17fc42e448d8a4e121c3de4121842631aa073c113090e0482012c0e70049017e2058487022632fc27d402580be12545ef865b16be009402c82bb05a6071c274853b17ae273467d8821067a1f9c26e91f717c9017e02f849517be009402c8b5f0cb612344e68b29104641e42a28a7d139a196c5eb88030ece2d7c0c38a988a8b181c46b8ca1159e1e045e6448d9652148428588d723d629f4567848d1b922fa229dc50b0a4215c227cc1130e45125602c88d709be4762090c12110bd045608a85b2804b016405580248367044c2438e2080d3044c7ca402580b200942758b5f09be1252012c05909d6016426f806900b213a401281b30cb64ae45eb818707ae2e8a012c0252576273225dc465137909b633983d90cad06ce0d9826c892b13e45a8449382fe389c1b2405b8962016c24a849303ae074c01a43d58a7e0f52246cb2916be0cfc567439b814a3f021a9c54501750c9e1a992e50b0903b67b1874d0a761a72012c02501cf02ac02c402581ce404402c84df004a01a65f584f9177d0096073806900b213a40808521259a137c0768b5516be2d445a68ef91fea00945a940ed81ce016426f806909d20c9c32d85e701da2e8c5eb882d19c903b602c908d038e402c27481010a421a1c69b88330ede042c0aa80490d5a43bc8eb86a7067a29dc7418a1e80d3039c0768beb00b201a45ee40ed80b2039c27484df01da2d545af8b51169a0e6c77c8ff516a503b602c80e70736016427484df01da2e8c5eb8bcd1782119470d8e730816043c4c48be881db016427480ed00d31a1c41487e300d10e6e29081290d660e6c94d888680d3148496682bb01f24234034864703a60a8a076c0ed17bd10c632d848c81cf039c0d9c4eb00b1039e02c81b30a42039c32a84bb1d720b3a073c0590366149402f852109624524218865b01ce2fac5eb85151745039e02c852111ae12c41d3868701ce20a43f1875100d2164c32381c705aa3ae42f3810f25d22b24591873f16b110c60d9852500be2f7c5ee8bcf0d0e20c43ee8881173509861098dd08367235c02c852100be137c0d9864d0c9e192c32f84b105a60b3c75c81c7199a043c2ce86ad0d42098403485fd0fc21f9c2189079105e1a045af873f159d09861308bde8cef0b2c22c41b383661a72323c52109620b4c1cc84ab809a0f320d9c8d700b214840d98365014a12aa31fc04d199a0b52255c5210d2a1a6432782d3059e42fc666443196422ca42188b24894b)) (q (ReplayFast.packedGroup 6 0x308a071c3bb185d006e46b80e3214a064c18a80e30036066c0d0824b83b20b520cdd2990335068607184e503260c540718197015604342f384d108ea0682081c2d503ae15d200dc8650326065c18a83830036064c18a810309ee008416a810d0496048a081c10303260c5421941038206038c00d8193062a066a081c315059e41741348677204e194c14f8103071d0a8660e83b517f90a7e40a85e71992178213ec3b707722fb20c9c19309c6038a134ce350fe9064e43080e309ca064a129c73318b906861e4881483270a8413f81a1062a038c05583290bca215416a900b059e071c2fd92550ca60afc12991e904d2064c0ec914f062e179413e4193862a402c2fd82cf05aa038c1c781d7094e13441f4810d03260a7a129d255038e21542f2827f04a6076c0ec82ef07b20f3c8a782a5062f0c5c35b8be111322b2a1ecce350bca19f480385a508421a4c1ea425387921912081c3152016038c26884c90206094a1c7ce350b660fc2150c1a108ea0c5416a83290bca212c6bb82a10d110a962f282a486530c54167864f0caa0ca494f869a8653038c18a82cf05aa0684055832903b6076400d87a2865311d42f383c9071d0a9623a83288543118c00341a190c20682137c67907b2174a134c55f04d106860d082a501c60a8400d82d084cf09bc1338f0e8343218418a83830342038c94b92d905a121162648cd70d4105b60b68a588d0f332c7a486868d1328948738a1e8143028466043fb83aa15dc2004003927625fc1fd8d6900061a2409e8dcc8803325c20080348fb34a946fe83fb1c051a266eb83fb1bb119162f184751029118e231846108ce28b2231ca4f08c628a2071c0e3015118ae5f58ba308ca2f5a30cc3ef0c2f115c47045fd8a420f22071c19701c502a605580a88ba33f346c483ea84fb11d413e458da37e4422193c32719dd153e5b0858d0a9d006e890801a8a9f32f4667438f84fa00920d2cfcd0bf9067e71d91090bc502a605481a5033e417427680e3034217fc80790110ca617d42fb901d24aa18d21bfc45d059906960d2905c864f3b641fe8edc862f266c50a89f514260a5e32e8320834b219414b81a4859b17dc2fc807910f90a5e07192d701c60a5c18b837f01520b340ea81d90b2e167c7fc85f6859b1a2414b80a90bc215fc18b837f0342218480786550c32185c1a486030e050a5e05492552212179c430900f204e194c88485fd2552178211ac6030bed085e0f3879c815302a40d2c315059e193c1c7819fa5ae038e18a8645070102a618a80a90a9e0c540cf82cd01c618ac34a864f015213bc2aa8698833f02a418a854f01520c5410b901b20160b3c15f8845033e13ba054c31501520b5208cce991b0208d476240a981c6176c2ec83150d1202a4807918b0cee00841f9811907060dfc0d08025064e1a6422881508233038c2ed80a9062a40443448861023206b4422869a81530c5407182a1129e02a40d0900f052e1742078c0f10fb1038e18a81a501c521169b381028233409c814837e81c70464071467f8b8209d22a7d2cb09dd0d5e3068624834b19fc277819f034a191208cc1190cfe4b5c42240eb8a9e03ac1fd8356908b046418a867f09de19140cf481587d600923edc65d07ad0f3e30e839503aa0f3a3ecccf519e20fe46794645859e1c640864617a05219bc8c580210c2e18664708457252103c607883ff07fa3b92078c0f11de116de01d8039000516361ff83fb1c61157e02682d48a9f34c467f85eb1a7511fe51f83dd14ad0e9613c83ee86af3de47b885eb1e1509f67a78d1307fe3cea0a8c27d02a2214c68843559e82216a194cd131e9e0ff47a142198ca60e920b6ca2f0816292208cc11909da067c18a92cb034a08640b689cc8433067c1ab831510ca0864430832909da4b2c1aa847f0ce623842aa86952546157c2cf82d488ff13b418a81a52596067c23f816d13b511fe2768315034a4b2c0cf832910c2219418a847f0902153c4d589b713de273c33582b50ade0ed430c454f862a05b223fcc2b17e618341ee84631ea63d144788f5086ab0d5c1aa827908fe257459c829f0bce40cc9598a9288ff0cf423f44d784262a3a23fc67311c2471c292847f0902237425dc9eb16862c143aa8c4688ff19644ea8c25166a2b9460d856d0cd61f0c3de43558bba39541aa8c17167230e44ed811311ba11fc6194355914e30ac6dc8c5e865313b40cf8315259606940b689f28233046427742e188c2304208cc8610231054679a83f91a190466432811905c205444e189e1134a27444eb89e3136215bc3068667056a197424083dd0b6d05463368699062a466c432866d0a4a481419485fb0d360d540a8838304fe135c2a784670975135e4d489cb13b227b44da89d3056a12042b7865d1d2d0b8608c8315233621943368d27240a0ca42fd869b06aa135c0a8c31503420b3c16a80ef02a107ee2b7860d03f5054632a8653057e40041774119862a466c43285d7004a04640a882e1134a27444eb89df136219ac32e84810ada0ee43ec454f902a189a0a8c9e913b236e44e94119862a19b447082cf09ae195432981a10232115c1f7802d02a1135e49c816d07050b8618a919b0bae009423382e10fb61ad4313827f11c20e0c7e3800685c3466c2eb802508ce0b842a74119a5221a6a071c0ab062a038c08c8c2d0cba) (q (ReplayFast.packedGroup 6 0x479c0c387569247238c3b58aa08d4b1a945c48a1114da26ec5b3865b03960c841458b908d4b157c32d869105b21ae43ac8187118e26844db908513550ee63ae88f3062a13a432c86450d4a1964348875907711a965088a6d157a2e345bc8b150d4a08560e5821491e70b4c4798922924f27544db89ab0cba4aba492ca63154a299c4d189131535248e18a81c705521d7448d888110e20034490c5e5123f11d41f4891e801b296452b89fb140e1b8c006491f851e3caa48ec10b0141246e30085790bea179433e89731eae4422479c2d3038e0c5444692bb110221c447984e911d6197441086910ffa1d642c988c71d7e23f647e8b4892330a2c48bc1e700fa35fa446c5790c0217d48f9888c922b306c5728c2b146e2cd4489c1130ee9244664c8c5a908f1214423490f93ba27c492589da86ff06b41bf490d8c1a15bc0ce40b3954e27c40598c0e921715bc090490980fa302a321c64300be199c3348af281cf2a7c61b8b411886316c4f280e71801241e145800c902b30dc621848715fe315c5a08c530cd2105e15a886e842f294457f8c57042e2792194c1d50af2442419484171029240e7ea85b286c330841dd8c0082570d8409542dd85ba0092316cc63154217ec5c48b430c5a2c120dfc9eb18c62a842fd8c5317122d0c5828187051a06fa480cb0f187e31a461782f1056a1204335856d224d23f63d789f10f02312a27bc4f7166907b632d8abd16f22dfc5c7866b090e07b247dc673238d191655088e30c8923e633984dd04e6173247bc5830d4d21fe43f86ab029d1fd63fa8b3e91e7312459e8a9b18960a3400648f1856a434a475cb3515ca2dcc5478c2f09ae18b2474cb4b15521b9493c8c6885331ae414c48e58cb22cd45728b7309ae126a456c65917122d0c62f8c25160a22b46308db50cd20ad463648e3918a2e2227bc4f715c9237e6238c3911ba149c629489d93de30ec62490ff18ad1f1e6338c3f169630bc6318b0f05e2120444e43b9918e00940f587c7095e0ee459a8ae50f02306a178c9f316961b9458782f1189923765c488c503411f1e5a18b050f02311a25dc65d166a30ac60b8c1b17660f7425d8c7889c313843a0443388661f1a129c2530049236e4dd8b67170a2dcc3998b5e8bbb0eec56d4253879211d42ee84331ed23dfc2ba89f304a6304246ac823094e41e42c988bd0ced017e02f8b4691a32d1c4f78c3b18922c2c60586851549233e5898b3f030e26ca466cb4716722ccc5a1853d1669232661d8c2b006e302a463cb4713de31243c08b0a81c7038c6084215856a08521bacb89168627ac5828c4706ea23165a1833f160922ee23a8150837b061c0de48b9971231845a18b0525ea2a822fdc5fb18c1226644c8eb3187a22e457948ad915a2c122c2c4910a3216147fe48b99526415c59c48b5980a31845a189eb160a311c55086851871017e4f78c3b1892302c02f8aa4915b31845a1905715411ade5f28a7d17662fa430686b691570f2401285dd086607ac7008e59027e36c2453cb89171a2d9c5bc853d16e5229632c8fd083d727bc4ed89d503d627aa2afcc05168627ac5828c53188e2a8403e855e90eb265c43a88e9115a24f46b1896889374b9c411435189360d4216cd0c505b21b92451c65d19f5217e5598b0514c62be442f8b0c913b0ad43ac82988f2729b455e8b8d16ce2dcc58a86a516fe2e3c334865d0f2522665728c2d151e415c59a48578a6a304c32a864f10ad1c8e2b584810e45223e1dd895e9113192c85b488194da26ec55e8b6716f22c545bf8685171d21fe2ad869890e331a46088b0f187e2aa44f98c4d0d0a2d2a17ac60d05e921b64d58af916162c3403e840b1b651e6632d869110421d643f3859311961e642b68c6490c731a43b08c6290c340cc34d4783988e27ac5a187831609217610981be90b72d0419f8afe90af1aac8d340f3a53a2044079484f9ff21a6a29bc6910e7a1d6429b8a671f16298a3a6cf630e9a05e434f42d98d2243143b782d914ce0cfc53141778042192c42793030bee121434f4133826605dc9b744859ff209ec1b280330909105e20b85f48e831a6c8af8698807b00f43a04853878e397a428c64f0bea1acc9058698909f1dcc2fa4847a4161a7a194c5ff0652045431a864b1efa42da18dc361063520569298ff9016a38ca194c11504620ca20cdcfcf03351fb63f688228cc319846e547f5867e2bea3d1cb3f1366423c58943d58a320f52332c67525b6045608a86988cc319843328e8716011cbe29a851707b2222a1a7ccdf1bd20ffc1a74701816a089c6f346b78cba2042344cb3506d62b9233cc8030d221d9c3ac836a8cef30b45478b3515ca415c5b9464598c6490c5c4462d851a3742315c9a313e61dac4dd45858b0a1cba2bdce3f0c610f1e1e3857a8bf72d0c1098aa08b0b37fc75b8585110d164e5998b6715b62a1482b8c0e89af30b426b8b348433195410c4575984230bc2328bf28abf044c3804435a5ba0952219c433086a309227bc73f183612ee08989d48653192c19444a7985a303c4c78c3c886b0ed41dc8c0488670edc1dc8bf287e310d409743e99efe18aa1ecc51719b90f3e2b5838f8cb63342194c5ff0be90c5e6b391f718c90a966da837a853f164c8fb83bb181109a63aa8c42834312ec612419b92563f4c31691f70776309a0c9c65b0cba) (ReplayFast.packedGroup 6 0x1d7410a87c706ea190c1468fab10223a9c8f38ed11df6392c21f81c900aa1cb202fc01b003e017c08f81c70596096c95d819d09de181415f864f194221d467082ef078e0864190d2030d31067695d819d06fe003212dc01f0b72194c300811f057e17d496f82ef0836246a08fc05f003e047c27792bb0ca6067430285ab078e4a8443a419d8caa067428c9061078e3ff20ced2bb06ee06741ad411f8b721e2202fc01f057e1acc08f825b257621d4177805f0a3a3f5212dc11f1a3a007c16581c7057e1acc09a85b90c0247cc3ae8320823f007c15f86b3026a194c327825b2576047c43a8377110214e430285ad07ea16ac1e387c309761d8a08fc01f04b61acc08f805e84b7194c300885104b5047e33e92bb10ea0f1c2f2811e8cfb4b7c1e3825a8c4b12045fb40618cb22e24508806116e5039695d8a8f0cba0392130c1fd171d028647582610cba02821add2bb161a2e3c3ad89f0863f0a3478c405fa57622041bb86430bda19743b1831f06b621c43028ce100bd0d6e144835b104117b648a89d486430a5c19085ad924a29b2190c29705520c8414489271b2a3924645813d05b10a5e51b8a2f0dc627ec14b89a08ac3179433e41ab968e26dc59981ab1629150662989eb030e2e2229ec9dd00fa2fea281c1e7081601f46c3419d90e223442b7860d03fa298c54f819d150907f6145860d0c4a203440787f90fe207f45418ab286b71ad41ad8625042618345a3435b8e761ff411d8e671211007e00f82ce805f4aec130802f01c901860308a6c853f196442581c71a3a1d7445388210fce13fc1ad8c2f053e318a27fca37145e295c52a853d147d101e5818ffc8773298c5728adb05120a5a1bfc37f16962c3c61782b50cba23a21bfc37f14da2e3458a8907171d0dfe154828f124e322c0504321864226ea1adc2a9051e0d6c49341bd9b96294451789a1142206f451243778d0a27ea006c00d14b50d362f68a1080c32af45c68b79162a0ad4334856b15be2162017c2891b8e0d32011ca590ec2295200fc3b9005e0184011831506ee19642b0801f257622e407281cb11a90d365a0834d18b503965318a67134629b42038a9e803f0c54030802f0772150416985ff06fe47ac00f850309fe1a7c34c8ff901c915862b0856394aa28fc517898f146d158633185630d0220a441888330fba1dbc2d6864d1416283c2b08a0c8c9b423c0c385250e4d16b67a0899c8ac7292c5148561146115062ff91670bea192c27043778a3216141bb85e30bfe15043198631018e11da1dcc061004600bc1dc84ee8abf26ec130c9a305120982286caff18ae1dd45a0449b85123742242d2bb1422126c4fd43b98c0a3282017c061004600bc160c5df062a0aa43ae83b90582196445388cd1006207c32287490fca1ec4464908510b2298a1dcca5114aa28444d086e30ac50b067fe8b03226207fc676402f80c2008c160802e86e74aec55e8b8d17222a0c5c740a1a5760b64395818710b62b8a017c31525760aa42f28373014214647fe85ad005e043c4dd89b713de1dd44d540a18bca4aec15488eb11b6197448f872b05b100be28c84911ffa16b4085889b014207fc915802f12a90dce5288a1113421b8c512846305fd0c865b98a6d16ce2e4432e828b06410d6e1808c2f0dca228c62e4301851e0c040c382ff06e615d46b9876686032a7c57f8c57122e3002160c6010af201842f2887b0be9008e27883150a9614d428b84e907720b0495d841508e20d6c90380231c7e0f2421985e31ec238047b68e2f088e05a418044158216159a1dcc3150123145c29a91c7021619342b3850d089a105423c4061862a0ee4048806101690ca655e8b8d06522de21a6cc570d52314a194c3dd069904565248a5114aa268451f865b0651039e31986311ed63dd4063922f1c6502d601992bb1102157c321865b01ce1a14144869104c21dbc38240338bfe045432590b70bea121434f84550ee6152401980b50449018618a83b9012205dc95d88810c861a142748659115a1d8c18f856d03960a2423e8061166505de2ff81150c9605dc85b845d05a509864db89ab04c227c2194c5270e610c7e3ab8b4881230c7c18a83b906521814670831525762204321868505a6071c425809113ba27944e789db139a1c4c4f84091a576220414480910eae3fdc1098735200641e42c98f8b1aba2bfc95f8af28d0b292452c89a1147e28045038685145d1d5e3ab8b0c8653181418a832904b6442442388908eb71d5c5a445ed949228dc4d08a010eb6281a18fc3b925760c542f6888125e60c7c321405f8f86212c02f47c38c0a15f47ad81ff00bd1d8e4ee89cf13b626dc4f789ab13e21f0c20586671215017e3218289122a024444c82b50eae415c3b1805e91332b3c56d8af9161a1c861da87208eaf312c4898c6481232d1c5598b3d16662d240f3840b00fa3b340488d868c8724944fd431f9102126c18f8289124d0c7e440849b0512245432e8db510421a4441d8fab0e761d643da88fd118e164c321856f113201f47d08b29063e08ea24dca59146e280450382130cba126a2f6c891221215e430284850d3e482c2d592531f6a17b21dcc31511e61d741dc839f902a08541cf8024842b2dfc5c48a1114da2af45c68b79162a121c32d8214873f1d5c52d8c6715521cac1cf8c628eaf119c491865b05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x15f47ad81ff00d22acc44c89aa80d302a4070806913de31243908be480d30ad432e856f05ce201c3a487c1210a2dfc03489ba81c32d1c59c8b3d1652079c20583b507ba3b9c5738eee81532ccc4e78c0b16ce244c5fd4091a576296452b8a01140e26845088a490ade0ad4089871a805f005495d805f0046007c04880a9033a196401788030fde20341b980e116162c34587828f06ad038695d811f01c1067695d80a90c1207640c18ae515fe26ac5878abd15b6197407d4183a57603840c1865d16e627546178c210aea0a3c17441839006208c3b387ef20f20dac1b9412f971e30b46078c5b18d224443ed40e1966a197407040a980be296452b8a01140e28fc51b856f056a120432e8fa08123008c00a80a90d66024416740a9a576017c10c8daf0cba04bc1ad82350ade02a45798ab313562c3c56d82f515f102a605482b503ce15bc3f988070c1a1d4c17840a981522d1a097d2bb14b2295c50084bf140d008e00f8011003e008c65985190c0e47cc95d805f002a006409a818306b606ac32d812f0ada0acc0e4819d15e6335457c41c9968e2acc59c8b3d090e21aa0d5c2051685060e50381ab14a9008e00a92bb003e13a4008802280c331846318c5318be2c144868c048047006402f8023005e060c5858b0d161e2af43068060830700bc32d80e1023f196c401881f0e921d9c3f787e506e620ac18b40e1968e2d24054cb4b0fda2a0a017c02f1685008e00c8a51112e008c5038a5503560e9c28c805a80c30a3c1aa405d83ce0b6c5718b8c805f31846318c5f160a238c0fd4015803e180c030801509fa00bc659805d01520cf400d86590eba038408f8b0502932b94585830915b5047e02f8659056a047c02f82b5030607240f78c01139e302c5b381e7029107be1dd8d91194e120461d41c99842275467d8b728307295c51f8a370e4628ba08fca5518be15043c38b8881c326dc5a18b41166a2ccc58a8d7b0ece1f5c32640a98d361a7c32590d880bb02a40df91ba805f00bc3ae805f003e005403081a10cb201745828ae515e62c2c240856b071e07bc7d0405d8c0613f402e40b594aa02d462f405d856a196427f805d01c2208440f87e70f6223242b5886f25921892070cc53130a27ac62f8c39130e318c602848108ca34bc1eb851510163e848f383af077a060c29480e10ae60a14826405d856a19646158c21182e15d4612856b03ce200c83f8fa10e9212d4171402f803e01843ae81a111990056030801f023e07240d092bb005e196400a8daf00be01744f784171355017612d87490fde0a345798af900ba2bfa146c05f056a0a3414c829f10de30ea14fc05f056a01741464299856a294462b8c3703ce15ac2dd82e3096e1ef2146c86f1891096e02f87bf113a15ac1738af315f243fc57f402f91be00bc18a833d02e20b3a00ac9b7167a2ce45a18b41166a149c15290b3027600520e4c11f00c2007c2918cb2834307643c4411f80361d7408f80610392068410c820500be36bc32c87c704b62c2c4598ada84b70ad410e83bb25a215ac11acb8d2266231a10ecb6706c628ba10cc5ed16e507263ae8061023e19645a38b43166a0c2459941a1823e007c30181a10d2906fe329864f0e82087485b41a18bc6151208fc01f0af208d410e801b2376193c3a04061803e004400f86031942047c159801f0032180c8f9806100be04d40df82050cb606745798af9161626ac24390ff0ad63ffa0cec1ab00be06740e4805f034106ae02f8a0103562922102cc4714aa27ac62f8b0512262e220dfc05f168e2cf459c8b43090e21ba09ac1351681047e00f86031942007c00c860323e6018408f8011025f196c0978135037e2bcc57c89ab00bb121c02e41bf826a017c15a819d035606fc0e4c9bb13b627bc2438299210906fe02f8135033a068632d8113037a2e340d08b78837b061c3a741ab8cb6295c51f89a1034315ac246419d856a31244ee8b7f1492079c19f8149830e0bb209acb85188629444f281130a1904be5a3856b05a6071c1c7411f988e29545a189eb18be2c14089900d016b1dd45c4406180c2198c6914061803e006430191f30022198c03080b5025e047c15a8b13119e2002097cab9025e2bea08fc11f0d02209c3a382df03ce2e1c4ba89e6823f2e0462787c5167d02d633180b5023e2ae4097c9a715ea0524575411f8d02209c3a3811f025e2ddc19f8b36825f20c43ee88290f7e149c84f87a3067e173a08fcc45167642145bd40b58fea2e02030ca43133a281451d84f91495007e00d801e80bf017c57986671615017e334866b187500be6298c39188e149c0d0401f80be007c327811f026a4aec05a833b025e121432c802f00c104be15f86550a32221c09740b5833a047c02f80b4833b047c09a92bb00be06fc3cc8024826b047c02f801f0caa193c8a282bf0ca616e415485df026a0fc420282c10eba067414f820509fd06762ef82a90c9e0d2c0ce82050c7229445178a5b134203ec508419d8bbe0aa4327834b040a3ff41d381bc826b047c00f85b900be1d741cf411f80be007c359811f257622d444083770c860d6c14481cb08fa06aa08fc01f0d66017c32a85b90552177c08f875d042a190c09a831f0f8d04d628e84b105aa240c255411f80be007c2dc85df05520af4359864f109e17a415f81350caa451416584e90cb2) (ReplayFast.packedGroup 6 0x5600d801480ef360c169404f94ae28045038a59146e29240b689fb0cd215bc32e848302410056027801525762e4200ac04f00224aec3728b0f169627cc00a8c5d19f606f432e810f022630bc3688c4c809f0044027807701424aec04c8b8f17122d9c3b083b716bd026603b92bb0022013c05090a5013202a432c881f028a1f94088836315b62c145838ae48223268451780fb14a102a6008804f257601dc85280a10cea02a429f88450a321c7c24740a98152196c2a0878281530264054828f100620341f48626815328044d08a5514a20cfc3af40a18afe160c5b24077a57601dc00a88db002a4aec03b88f5009e15dc008885303ea28440888085851629b203bc0a9051e4aec050804f0aee004404281330c12076403b88b107d2214c31391e7101a205c32e87510ede1a22099c28f02230aa40e44085809e00448b984db067a0214055cfab0cba23aa054c0a12576268444b804f0aee004451780a9022229440ec8077144a214c3998a368153013c00884db010a1212050c04f0aee004433a85831122174c1f6918c809f004495d804f0dca319c5878b4b14b62e440f38669056a429439582ec809f4aec027801101522af450880ab0c1207640508133214a060a055d2bb01522d9c5c68b8906de2d7a054d2bb009e0044055828f015218240ec80a1214a04cc0c18ae515b62bfc32e8ce4826707642f281f281530a3c0548b0b15b62c1432d91e70612119457284db15fd02a614790a501520f5412940a9826a06ac05484650a6502ae95d804f0022295c5008a07134228bc19f82b5015618240ec80a1214a2964528856f0c1a07e40c3821104aa09fc41c8c8118e502ae4d08a0714ae295432d8823061241e451b83d5040902860d0804f8022013c85292bb01422aa45878b4b14b62e443958c6905122172050c011009e429495d811101422e341308a6c8143004402790a52576044426f80a0809f005495d804f0dca319c5878b4b14b62e443958778809f4aec00a81110552013c5c68b8514da2af45b381e7051611948f3865b190616345c4404f802a4aec088828f002202ac49382a90cea04cc24b914506023474164804e826704d410c81870cba0b62055c015257600441ea80ab0d4a04d2088c2a914a2280450389a10dc6284419f818718e631f41018c8c81cb137c00840ab8af24b7c4298560802b138c008c01501ca004447084dd02fe02ac00d83648157181c052829b04f61c0a008c13309de00540728011023e00642c24099940e26dc5a08b4b16862c540c38506802304cc27792bb002a039408f81330222004400c80ab0cb61a44411875920060bc432d81cd03f6051404c89dd13ca276c293890e813306cc0898f950e7e02620d9ca4906c62be20a2ca5906c62c32055cc5313d62c1462380ab022606f45c44111a5760054072811f003208bc50389b716722d244738b3d02222d0a099c01511f60054072814502664aec04286590366070400d8901039a129c40f86910ada1f943ac84f7259207ea0e0c01501ca051409980850cb24aec00d8374810b19cc722860903b21ee4749822d04b210d404291a8836736bc5a48b35167a2ccc32e88a1168618240ec91cf038104ce00a81b30265073610e8abc8367124444287e082674aec0728015028a006413c84210ce604cc0f7865b045e06cc0e68c4d161e27cc61f8c691822044c24382b50cd615b418341b3a576039400a86730266051413c8421003208bc0f781b30399087615a865b043a26ec5bc8b8f16fe19ac2b68113090e0c1a0d9c65b002a03940a2823b15e61ebc4d58af903662b6a11dc01501ca051400c801b056a196c10e823b0cd628fc1b18b788477196c3488759103e1f9411a88fd0ada232c01242358cb62e3c5bf856d1f42121c5bc420594221e0452441cd940e26dc59c8b4911ce2cf4088cb33090e102c32d882312561d8471087f7039a0ec4088881c83df31845a189eb188e3014089840b0bce39720cec19d0b1a220a0a2c6730afe180c47091a309fa1374282889e823f19cc2bf86030bee46fc25e40e58036047c00a867301ca137427092e51c76161c95d88e50cb24aec16e88b881cb047c0a292bb03de121407280a11721039624280e511d60284145865d13762af458a8b79171e1a4415a821309021cf43ac832b047604fc1bd41ef83de00520fdc21d15b5067643b85e6828b047c00a8673238e0aa40f792bb0ce62184099819d03f623ac32e84dd067a05145718a6c828b0a2c921814483f72aa45a589f318d22e44626821302260a24723414593762c545c7814516fd07be339857f0b06038443b85d2823f006c08f81ef002a1374972858711c205fc1b280b909d216142a441ef8156047c00a867303de3ff42c292a10aee0f1c2b841ef89d2047c95d837705522204438828f039311d41f48c30833b0aa44fd8a59140e26843718a49028b084c0898e46823f006c00a8673023e138471d411f802a01a633988f700d2179a070c8e10afe179c47c40698c0222447e684d4805f28bc5248a5514b20f4c51b40238ada15bc529401f915e051454140158036007c00a8023005e01a4277409196722d245a18b350ff62cca034d2bb00be116410c8daf0cba02441ad80690356038455989ab15b62be4089883481c322840544069a576017c6d782190cba02441ad860703b2)) (q (ReplayFast.packedGroup 6 0x149419e849309be196445c806916fe2c545b38b7314da2e3c241840b061901a632c880310461d9c83c86770b2601a47418a9b245a2a9a04cc04f257600cc0508b8d16fe2c545b38b8914da2e3c2058098814302ac050865b16862c142fd849b1541028645c8803103e208441187490fca1ff483c81130b26217c07190570141038e5a3885914cd02ae52b8a0714aa27ec0b68a590133196c975404f806600342dc81768067003430280332376076432781bf1032095414d87408067004400692c10a42181451385cb00664aec0278b8d16fe2c5455e8b6716e629b45c7856f0906102c334865d0241013e00686050022289c0198ce10b964aec9608521009e04e405584e101c6200c411874920f2044c33b85930132028482b82131616342c57c40ab801a18140088a27006633842e592bb2582148402781390c9e0b4c0e3822b0156038e32e8c1b17e630b426b840b191102ae401882110461d2439d90790cee164c0898099061e0286552908514c502664119003103e1ec407640338cca00ca034ca01140e28444fd905714b10036008800d0ce602ac05a92bb00d2047c05080f301322e445bf8b6717122e145b98b8f08ca102c1dd842f11862c1a04cc09918c6038c4314099851e196409c80e50cb220ec3da8823200602640a480ed1665052632c80991f56231419f85dc81e715fc30180f28143196452d8a2f146e294452a83bb0ac62024050816c823f01a495d8011001a19cc05580b509be4aac290811f00b60e9c070818302922c5455e8b89056a07b20c1cb4b161e31346318c69187e0ad432d856d12cd0526072865b18a6311c6028c390e1e3182072c28f01ca238c7d540e58ec2479c607846518b5038652d8a2f14a2292451f870f14b101a695d80ab00d2196407088b901ca4aec0558011001a01a432c88210ffa038441190790b26217c33b883b0f6a400c40187670272052407682b5067e1d9447440e181560384006414f8bce1a9a0a4ca01140e158c4fd905701422962034d2bb001a02ac26f8149162a2af45c48b79056a01a433582348293004429084df25760034055814900d218b432d882110460b6439d87fd20f206042c98155029e217c03d810f11521cfc53341498306296a05ac51f033246740a786ab057e0b4c12881ac81570044006867301ba15dc95d80b501562e445bf8a1116ce2e145b9865d029218245af80f30f362e3a0a4cb6708ca3a1453640aba576004400686730aee02d406e80ab0c1207640798f5b029206ac6348c11189a3174617879b17d506ae23a83e9051e189c35a88210cba326c60d8bf3081630b20a4ca01140e28dc32e867881e719cc2c191a31f6e174a055d2bb0022003433980dd0156296c3728c2f155219746e040aba576004400686730aee02d406e81b3051e02aa076cb3d09ea2d22055c139037a070432e80ab01e6208c8f382d902ba09c483c843f0b2611944bd89772251037616283c505460b2c2cd40b58a3e289c88b887f003a0afc06e4015968602d4582400da57600440068015171a2dfc58a8abd16ce2e242b58669056a196c0768b7309064b1a076cb890cb62af458a82b5171a19a42b58b7f11ea137c2908b79042a121c02d83a725a1005600692bb002203b40d58015029230446178c630776072a0a4c28f0cb202647d588c502920cfc5998309168d005632c801514a906ae0d585df09be4aac290805b074e07240e5cc67095e318a0e4c1c9051e07340e58814839b196c6498b0518be21540f38c8683973eac8f388c508ca329c60541c994ae12bc52a41ab8552177c0e4891f030728045038a55086227ea076c00d2576004428f819909d2234c0aa814f03060224128840905a600c432780ec830719642ef82a9079210cc7918d210c8a1b8c10588a4801b4aec0e582a9030600345c88b8d170a2af45088b6714da079c232828b03fa479c5c7858d190500360c1801103964aec00681aa839718248dd81d90ca6169a0d5c1c9036606ac0e081bd0cba208c07987470c1a044e0898b4883572d1c5858c2b03562a920e4cb4b161e296c3728c6715523a0c809845e838318042bc81bd0cba0b644118181200641e444885f7080a084429b8d5d00f6120c75584fa837b2cd45728a8f0aea0cfc3b541b39402281c51b89fb03570cfc09ac65d2485003695d8011058a0f142908019026a071c75c82a9001a043c49081a083074aec008851f144e066427490a5222e18040a78daf055223ac0278793021e17940d081830d6d06865a58b0f0eea319a0c1c65d051e34bc8f383ff1a11051635b8bea826b0b1400c891a82272c348428c6482232c148428c5e81cb2e3c50887e914d9026659a92af15c901663a080590d31005652b8a2f061228da008c0110cea0054072878d0131039632492d905a20c5405186468133005407285cb02264aec47085250022138c26e84df11ba0d3432c833d0a4632cc4728183026a044404c8abd14c6072c1dc40998eaa026209acaff04d22d02072c0150022138c08992bb026a19d407282190a4632cc242835b030616b432e814503420ad495841a195b61ccc5674183a576157a0a2cb33167a1e6c5944113802a004433a87412326044c13d8e3a826717fc31a4113802a004433a8741232609dc13d91090bc618ca088cb15136e33ec5a040a99ae2421204cccfb16fd) (q (ReplayFast.packedGroup 6 0x90422880eb0f66312c61e852718b502a684682bb2376007c15d912123920d141858def0b29013e027800c80c300340088015003e4aec30382bb237613a40308025079215ec2198f61015217447b240a9953a0f746248e1518c901860068011009f0aec8dd85e2805f27ac4ee89cf13aa223c4f8401f844222240ef4015803e003415d80112376177c846884b01f2013c95d8061005e00542198eed01520fd41f980a7016e00c40468131115502a601284330cb2071c0148f6111560ea4656819b15c638bc16d8b04805f29640178a5b0c1a295a030c2bb23760f22027c2bb2376423407c8221130215446f3813106be00c41e8802507e600a41228c9f07d500a635783ea803f003415d80112376177c84681c709d2007c95d8029004a024403083b7009d028648f872b1305024608a8a1080534aec0708fd300c1007e84680f9057646ec11089810c0615446f3835f026200c401482af193e007a014c03104ae1c0c357801f814e0fdc01291c907d5004600f800d211a212c68e80ab25760284349802919c2024429180af13762d9c5c68abd14da004403e81e71b0d024627480908053003400f908d01424aec0558d1d109600a40548523092a02bc19889bb16ce2e3455e8a6d16f22dfc5c2807d03ce149c3ce8d8b034e3f22050c2bb258247ac0198feb036e0266380830481234aec055800d211a347442581c7003e0aec04c8f751ed600a47f58421060a04c40ea8fef15d20fd419a835f084a02d413f809117462b3c53e8be5179a140c5f4409181e202cc048807d014102ce55281e714c5028611f886d0e72079c3d88c2b1d6630ea014c00d0132423442591eb0bfe02a40148473034618c405084890662178c4488fcd016602d64e689ab01ca27ba059c0030f3a2b3c0f38be481330aec04c80b3066a379c019835f084a0782059d08d05763fac0db8fe90e020c1405092c0813302648f540afa57602ac006908d038e0aec27480b304fe02bc19c83350066043c19e910901c63eac05a87670c7a27744e78f5d13e103960f380f0816b038c7d587670c7a1cdc3df80e5047e01f429e8bf7213e3002057c00d003e13a40598f751ed61524805884d04fe4aec055908d1a3a212c0e381b715d217fc24a80e726060cf419884891f6e085c07187690eda1c943ee820d016a27344ed89dd015e273a05ac00312760bfc0c38ba317ca16d442040b3801a007c27492bb0156423415d80b506720cd46f38033021e04c419e81e10062442411881c701c61d9c39b87bf100618f40728289192a323c11c85eb016503965538a9b1f2a2a12071ce8306da268c0c38a9e816b003400f84e92576423468e82bb036e02d47f582270e020c1405280b90c0a3d9a05ac00d09d2423442585ff092a18cc31a833d0662116c2f885e3042e224420284c1030e276c70d89dc815f149c6fa40ab801a423468e81c705764aec4fd89a1149228bc5088a3f14ae01f40558a5109d228dc05783391bce04c40188fef07e628941da83dd1b5902be51b89fb145e28fc0e38211047a1ce43d88eb3144902ae24381870a4e050c0878339066e084419e823d15ae0db2054d109006502862aa869e813317fc3198635083211c42ab819f06361a7a024c9bb16ce2e345c88abd123229b200fc2a9001a0aec84681c7109634742f2804903aa007c3808feb257632b409880310846026400a8019904a00641088335067a324c7d54015a5762e3400a8b9081330aa40b689fb134228bc3718d9a80931794006908d1a3a212c0e382a9057606b43ae802b0066084400c920726ce0cda019c2bb0672379c182402b855227ec4d08a2f0dc601f46cf401f803e223430080ae803f1794300857911fe169200cc01913762d9c5c68abd14da01f4416401980322aa45878c670512079c7684019851e388c7688c931f3201745314015971e2af400f801196ce2e3c2058b7e801b003496d8011009200ac00a84ef0022003428d819910ae467412882d2802b0044006851b009200ac659921f09d2124400c805b0bce47248988033006a143c1ce8c910a26149408792bb0d16179c012847503fe005432d80890652068428683e90a2a3bdc048cadb03ce302a044c46308fe3dca019c0890c7d00ae048800d00221724015921f0a360d4c6668033014a0d94172840702e20b4a048c4ef002200340cc88570ace467492b82d28057146c093802a80d30af42c4405f9842314c62d8c3706c2045a006c0110092003202cc68705a5013e1e78c0a8067023c93e8032809340340cb831520ba0afc1c1838100161712019c0490f150036008800d0066013c30381d10a16016495d805f11c21374249817f0c920d9405282771ecd017e32c805f171a2dfc58a8abd16ce2e245b9856b090619a415a92c680bf1964034805f0142024460580a915b5024604883091616319433c81c71179024657280a91855017e0488b33166a2cf45a18b490cea131a02cc00d009e0044285803301e606fc16981c72576016402f8b7f16ce2e244778b7280bf017c6d7865900d2026405580b518162b6c2b588f1210902d602f8daf016a0eec7e940b595ca105c61540ab8cb202866b8811081332ccc59a8b3d11de2d0a02cc67500b2464a034c65914ae28045038a37149229542b58669056a120c7d0404f8066004402792bb013219cc47084dd016a) (ReplayFast.packedGroup 6 0x30413381af019a16dc0ad82068033003489082bb0022000c16784e3020200ac0da801505a6137c08580251b06006432884c3098a42dc47085df08ea0faa00cc1b50672049444a86750cae21f432f86930c9210742fc40158022000c00682bb05a6151c26f81390cea44840db8015045e03e48dd8241048e157495d89fd073210cc2f18eed1e46348410484ca802b000c006801105760b3c27182d322420054080802b0d5a19d4261810b029a0cc434e401585760b3c33a8657214a04042bc86ad02160be2001c011001a000c00a80f9211a074c29f84970cea0aec890900b03ca00d48c0810909b1005600682bb002219d400180151bce0ce47c986570ad242340e380b1066a46ec19e80192576137c32c838f006d005600180190022005465984df0a450056001800d211a075c15d91bb043e46fc0089121002a27f420080350ca203fc06f85e706620efc8da4015801a0aec00191bb04424aec8468241048e075c0e3900b043e46fc008912106a200d400a8f490ad2177c1c7891d13d5000e00682bb002219d400f84970cae000c19c812d10ca00a495d8335067a006484684df038e015489081570b21007e00688650576000c19a835f067a379c19c8019002219d48908033195a3e4c805908d02ae016437f83fb0b2e166433884df2576008c154810b13061cac00f8c931c463b447d5805d157900a6006800300224b6c15d9121005600ca001c00d002219d414a80030ffe4232001c00d0022000c8908675237e0aec2ff86710d3200ac2f1857f009e134c65a4003801a00a401791bf0022003415d91210056000c2bf8b64805715e402c4003801a4234111802b00520cc419e8865002219d480582bb2242130c266810b0992179432b80df0af218ec01286ad0006093c330862a805f3fa4846402ba2260042014d193002100662718011801a219400682bb2242004400c82d30252146c4b183391fda054c24f849d15ee17cc2f74019805200642774029801a402c01780110a3232cc00c800d224200a40eb81d3093a151c95d80490576016c01285e708ea472430e863b07662b9c08580890d420ca434b840301410066006900b0092006495d8011005e00a40e385170a6a003415d84fd03a6075c89083d9093a116413685df09d200ac12682510a8e24740f5802480ab196401b806100a900de0348c52805f003402480290022006495d8077005e0aec0e3802b0cb200dc19a805f067a0184034c9eb19f62e22030c92b1e822e3c3b380e2806f19640e3821100c2149402f803712563d044f88553171d00de4f58aa1012a3012017c12b057614d427e860b00c20cd41af8425082a402a015ca59145e295451b8a3f1c1e00da00cc0490022003415d80191302180c096908d03ae01a200cc07709de012401785ff05520034008812b005206b40828d1d0a8e071c15d853511c2177c042801900550216008853511c201dc33180490cb21a0a03bc0110092101c014402f802213f40174069801a33e41664055946e268450888a314a1012601481d900aa004400682bb1fd6448409682ef009213bc28c8fd48093015495d802903b2076c049800d2242004415d8feb240e07541588547038e13f42cf860509d20a5c154801980320122030cfe90d3d0156006802903b6075400891210e5e1804017cca109dd00a6846800c803f209404240118022003415d82d3003e00a4277900b0a421f8a00fc029001a0aec008801f05a6040401784ee809f15fc3538fd9196900be80585b3035a4484290802f08ba21f4751804f02aa023c053923e809f051c666402f8a42042c32f4029801a0aec00882d3003e00a40e885b3035a147c0cc84e9233a197c25091e30d5a07740dd87d50d2e0cd2014c00d0022147c15d82d30052094428f819902a900a600682bb00220b4c00f8a270c1616cc0d6851f2242402c0cc919d0cbe0f340f4802524ae1ab443e81a507d5007e008801f2582147c29084ee804727ec51b8a5b026a284200fc00d0046004415d82d303b244840348f03003e13ba011c00d2242004415d82d300d23c0c0ec801f0a8e289c0cc86010b3e16642d1919d2576495c04788d9014a1ffc19a86970b9a07c41f5814516bd007e29089030a85005652c8023071e2952008c00d0022007c88092bb0ce60aec890900b211a46ec0e3854703a6075c0148cb30c0e137447082950dce3c7c00a80250a92148c04880a7086e069c22b8451094616043d6808d0c1e0d3c6ce80f1019609fc12085410ad20154084881b0b1e153c3f5815b0e52083c2db87d901d21b8437587df03c620da014c00d0022007c88092bb057646ec84681d7038e08bc03b809900c219cc027908d0576448413c86e7052a02ec0d18daf038e009421982751d1638040148db100820504045802e813342340eb81d3057646ec890858109d200c404c802508ea18641f54099857646ec33987ac80ef003400f82bb2376179a030c12f125619645c48c0518c627ac07d8c52809f0aec89083d100ee0e5c1c8401f802219cc006908d003e172c26e88e1052a00cc1918fe8803f00342a3801f006606dc0a782bb013237e200fc00d0a8e19cc15d857703aa195c00f819d0d4d007e6fc87011f25005630386970389004600680110576448484691bb002a181c00f92bb00c2013c05480250af60fac6c483450616)))) (q (q (ReplayFast.packedGroup 6 0x29c00080231db23b8401383f5094a3f62013c4cf098a14ea011c0a3014a029c01b8edd1dbe153473183031b0233bc01c80c31d92031406e8edb004e11942168ed71dc60e544b98265083e008c8d28d75126e334a011cedd085a3b5c764822f046e08cc03e8e991d8a01340db845d004616846bb8637133d009e05180a5014e00dc76e854d1cc60c0c6c08cef01863b2421e8027045e08dc1198e991d8a1ffc77185e904ca188449691250f51009e05180a5014e00dc76e854d1cc60c0c6c08cef007201440618ec9087a031440986cd0da641ac36087ab01f2019401e846b0c3e0a14377852b05ee0f9476b85af004d037601b8edd0a9a398c0618ec90146029405383031b0233bc21e80c5071610a406e88490d9a1b248358771223e149c20740dd806e3b7421480c5014a08bc11b82331d323b143ff85e908221e443b886c10f420194145846a80033b7c0738ed900023604048c0371dba10f40628cef01223b6c214846901e21e92048cee301ba3b2467780c31cc6015c06280371dba03a4048904501da1e92048c0dd1d92030c731815f19de00dc76e843d018a029c30880911dae03c43e6852f09e225ca078c0c501db1b048ed40e999de398c03580371dba03143db86bd23b5037601b8edd018a1b543d286c1016900060008ede807b33bc669803d1d31000605f8ec9006e3b7406280dd017a398c67780371dba0314076800081cf039c0788edf01ce33bc0748edb012e00dc76e843d01e61af43e492111f6d03ce06291da81d300dc76e843d018a03cc3d286c101d23b2405f80b51b0103e66ba806481e7031401b8edd08d210a4078cd8101db02fc075cec901d3099477140e7806e3b7476f80c5018e360405f80bd1d9203746778e63006e3b74062800180a21e943d086c10f6e000403140e5818a00dc06e8edc818f00dc76e8edf087a0314053806b018e385c02981690fbe1b7c3d087d308d210b42148ed71db63edc278852d096646aa063c0a7014a027c0638e6321e233bc76480c5006e3b748ed86c701c71eac06ec6d51dc5031e03580371dba3b7c21e80c7096603743db80e180a233ba06ec0c5006e3b7405387a108d210b48d58ed6818f3b7c0af806b006e3b7421e80c501ba1f7c60387a109e211a421480c681bb03142688904818b031477040c79f6e3b6a062c0c5014e03740638ed71f62170434c40df8282412c85640c7806e031c76e40dd806e3b7406291491dae031e1ff8cee818b0c9c01bc0371dc5030622e8ec48107162c012403799de03046c08039006e037c433806301be3b6422480dd1dbe031c764826519de01440608d8100d6031473186bd01061f7c0ac8e4281bf037476f80371dae031c764826519de01440608d810072031473180a70146132490283ef0e3a3f342d7838509e23b6c222842b1bd6103c72187950f2e020c3e886d3227e186c145919e81bb031c764826519de01440608d81007201ac0628e630896057c36b87df0d961c1c3dd8ddf028223041448188816b476c67740838d7e1b2c35e80371dae031c764826519de01440608d81007201ac0628e63016a4cf43ef8ed502b6385c06b808308563b6c2849111026e04e42d480b986623b12041c083010208cc09c92611d8902d622484451db224fc76d4037806e3b6422480c71d92099467780510182360401c806b018a398c05a80b90dae1b2c06e87bb009a35d42d083cd0b6608bc4608dde81bb01ac677803919a61eea05cc0c51cc60304051815f02ba05640ad8edf1daa390c70b871d240e14041ae9021232d02d60628e63016a057c0ad8edf099a385a05ac0371db211240638ec904ca33bc0608d81007201ac3dd8cef018e3b2404f8d7519a6168402683cd006209bc27285e2816712e46ef4037818e3b241328cef0182360401c806b018a398c053809f07260f7c7f084b3229213442628edf1c2e112c0af87bb05d6334c06581bb006d02c63368d2722be1a6a057c5090ee502ae0379162815313ac50a405580aa000a024c66f0091015602a9011164d0156057801b16ba02ac7868acd067e288c4e58025030e02a41b68a7b0ed20764304874b23860152054c01b16ba288c144877d01522f8a057c02b17a902ae00d8b5d0cda009406e8bb10cba288c34886b91e1a0c64566804900ab42145f1401580060c64012800300362d4450b80ab1776466c2ed8bbf051e406c561805503ce3b2415481d91fae2c6c030833f002902ae00180a990e60092050c3fd013316dc03140958cae06ec06d861c8127015c038844120dd02462168fbd0c29022e05280a306c9022621c842721b90216197921880ef1bac3bd84b7088e3ac410d406980d20a3c1458a6a80d32a341448b7080c348c413b80a3055d017e12682a880bb40241398d2680b702e486b40598146464202ac2012011013e76c84471dbd01262eb868e806f013401a403387d231741708bea8047146c6098022805f13ac001402b89da000a011c023111500a613e82a0804701d403c8510803f098c1b48290803330a460a83dd176100566818ea8802305a42e1400391ae000a006c0a31c99000e00691210576004433a800309be0b3c1698547002a0ce419a812506be006407c91bb03a618ec2ae89fd0932250c8c092bb0cea042c08480250bc610cc26c83eb1dda3c1c7178e011a423a2c7b28f6103ee) (ReplayFast.packedGroup 6 0x3b82011c5db2335007e2f285e30c5e03b2006cfcd1db500161b386950096000485f8e9924fa47ec1248ec919a647147624001807236046778051017e3b240028edf0046398c0af80371dba1534006843d00020314051803f1d8a00f4117824719a6019c00f86bd0d861b1c76a870d0f5602140c790451c860a1c0bd403f80a2057c2a6843d00de097c374880526ba1c34360818f051e019a01ec0391b0233bc02880bf1d92001476f80231cc6057c01b8edd0a9a10f400086530c9e195405281c3044a0ccc1968e431daa01b41b490488073377c01b8edd000a3b7c0118e630a9a10f406280410282010c76b803915a6020201cc00d006e3b7405384290071008e0028edf0002029c05180a50606030c6c08ec91bbe008c37d803f045e08cc01e8ec51c8605940e18225027e033c88c403f80461b3405180a5014e0c0c6c08cef001a00dc76e918910923b5c01cc9731db5008e05180a5014e0c0c6c080f119dd0036278800d0046390c01c80e71b0100e627880231c86003405e80c91cc5008e000800d02720162006c0371dba001476f843d018a00346c0803f1cc6030c6778ec9008a008c0838e170072485c0438e42807300e4028806b0df61bf436086cf013a0194140807e810f030c7648cef018a00f441e4023800a008c76c8edf000205940b4816b1c86385c76a82f3241101160068d81000a3b7c0228097018e024476c4045806e3b7406280051dbe10f40068d81007e398c67780c31d92021c0218ed70a5a0114059c1071c2d021e01c87cd0f961f3c36086cb0f4e019403f828b08dd01160028edf014e12cc25b91ab1db1010e2168ad3008900fe0028edf02be00dc76e854d0316001476f815f006e3b742a6843d0e0e003e3e4852e801b00dc76e80051dbe10f400080c5017e02f46778ec91cc601442a6800d001e3b541b4818d01d21c1a007c15f0e3212cc29687d30e22062a006c0371dba001476f80bd1cc6153405f8ec9018a385c14e80e30e21001600080c5006e3b7400780431cc603640028ed719de425401f86bd0d7e1b0c37b86cb0e1a021c72180db008a41f40c58d810a9602fc0068ec909e20da408d8ed501aa02ca06dc0431cc6021c72180c98276377a043c0051dae031401b8cef212a1af43b8808700023b7405180db02620dc40644087810e390c09c80051dae000400780431cc6036406280371dba33bc84a803f22e21af4361907d1b021bdc38680bf03163b242a58369001a3b5427887190236035470b40878272001476b8001001e010c73180d90ca6193c32a80c5006e3b740528cef00a242548b886c11b0202fc06e80871d920ccc49f8ec51db610e44024005800a33ba06cc15d02b63b54059c7191c2d027e3788e42800b010c731809f1c2e056c0288001006e3b748a48ed9087602cc05f8ec901b21b044028ec503860394038806d1db6390c06d800481cb010c73191491db202cc05f8ec900a2027c70b815b006e3b7421d80d90d8201f206cc0c501e5027e000800f0146036415c81048087039476b809f014e02941928ec901460c0c6c08cef018a00dc76e804308523b6c1ca80af1c8603e4073883c81f30004052809f045e08dc1198e991d8a06e402682c70449010e06291db0d7e1b2c00080a52512010c11782331d323b140dc82bb0449039605380a501460c0c6c08cef006e3b740728e4322e2039e09f8dde81cb028c05280a70606360401b8edd085a027c1928ec919de003c01e88130d921dc42ad800d015a032627880c8807b0004329864f0caa02941178233007903261ed8eda801f00dc76e800f087e3b8a01ec3331d89003e2598001006e3b74051800f0992133476c8e1719de394c7ee85bd243a390a007ced5013e029c052803d1cc60c9476482630966031426484cd1db2385c0b3800e807b33bc01b8edd099203fc76c402781060f0a000c0e71b0200dc76e80271db2000406280a7014a027c67780b31cc60c940648ee1007a03e40728ed681f300dc76e843b0a4a03141c391db00721afc36387770f560f0c8598468807b3b2474c803d2146010a072c5a10049032604f80a7000202940138ed901ce02cc73183251d9233bc6c080c5006e3b74214842d1db63b5c1ca80c90d8203e449b803c819300040738d81006e3b742148edb085a3b5c75b809f014e02940138ed90166398c1928ec9018a1e94072846502660152059cd8119de00dc76e843b018a060407880ff01921b3437d870b0f4a09fc8ed86bd02023b5c05984690de610a4084ce4324263b6a059c06b006e3b7421d8057190a152c00684f1016610a476d85091c8604f40ac8189023a1f7c1a08faa8203476c35f87770d7a1dec01c842d05ee12e440583c081cf031467780e701e7018c01d8dde81cf00dc76e8001004e3b6406e8ed70876031435e86c50d8e1d143d580e708de03cc77040ff896613341558e1681e702f473180bf1d9200dc76e80c500aa3b8c0798edb0b3a168495d85db1e4103ce1328057235e0614868802501db168466940e7817e3b2401b80e71db903a619e8369267a0df447640dd817e3b2467780371dba3b64062803f00c61af436386c10f560374073c6211dc5037601b8edd0ef60bdc25980bd1cc602fc764843b00ae03148c7846f1db6152c0568e4300da056403ec9531dc5009e00080a71dc2132433f92028003)) (q (ReplayFast.packedGroup 6 0x566ef8edf19de00ec03186c1003a004c76c80091b02012c00a8e1702b600fa00acedf003a00246c0804b00e6005c00a80131db2003c76d84410716377c677803b00c61af43bd83e30cce1b0402b8071190a00fc0ac80d902ba390c76a80d7240e0bec77183990b6200d40d486a301a2034c886848a807f003c76d844100ae01c403e8ec91dc602ac019d2631d8900266ef8141001100c60318cee803b003c76d80131db20e2c76b8031003a1afc84a8cee80633b5c0078edb0a96156476e802780b233ba00ecddf008e003c76d8001003a38ac76e401d8eee109c013401780263b640078edb1bbe12cc266911f0062385a009c1810002004c264800d240a00040098edd22923b5c00b80490039005e264914909de3ff400b401d99de0ffc01240179fc60432009c4571985003e007801324d23b7a007c00f1b0200cc7318ddf0282013c00440138066398c0af800f1b02377c0a08009089a00047e684b309a2385c18980de801f00cc73180131dae377c00080411dba005c05b843708aa3b7c01f815f0a9a062c09c813b011a390c677801d212e003c098401780823b740198e6300263b5c6ef8045002e12cc26484cd1db2385c21d83f922aa00c67ef90ac802f005c67780411dba010c02280331cc6377c018854b015a20fc721403180823b740098ed7212e1b0c386843b00ae01140198e6300f2377c0008065017609740268e430a1202bc210803100420e8c3a6879f011d01360368159027644a2022c0331cc6010476e80131dae000476f843d02be153401f818b027202346778021212e1074007c6bd09e2003a01fc0131dae1c2c360803e8087004c76b83f9002d01060198e630002013c0229138806701bc76e8033002e02cc21d80330082004c76b8cef212e1af437586c100a2000410d8edf0ab602b40778e4304ba01b40b0906e8083377c06680b28067004c76b80330d7a00fe84b8cee806712cc0098ed70ef61bac17b8ed90992020476f40179f9a3b62009cddf006636040098fcd1db2005c0048141027e398c7218cef064e026435e81071c2e01dc07a8ede802f00cc6c080131f9a005a01ccddf02de05d404f8e62806f43a4031401199de004474c80010c3e18bc7648cd31dc609948f286c50e8a1ac41498d81045e49f2008c0010b4200dc238862900221a5201bc5a10792139c01b401188ee14741e440099dc200247648cef008601ac0268ddf010e033c72180cd1c2e1684008883d045e08cc0604011809a01d4193803f07261d0c1f99207095a03f2004cddf010e033470b80430022016c1178009064e00fc1c98e3507dd002602d822f19de010c035804d1bbe021c0678e430012032c0088edd008245bc8ed84290d823b6c1ca850f015e06dc76f8ec5087a00e473182ad1dc63b540b580aa80d70044035808900b733bc6ef8087019a385c0678e430086004403d883d064e00fc1c983f307de481c083867b00b621a409184a8811308bc03d800100d62dd408c40879dba377c0208cef010e3b6c876923a810f33bc0218edd1bbe010403d80131f9a3b6485480a080873b7476b917119dd004630f8edd1bbe010467791711dae00448ed916f0d7a1b1c21486f70f563b6c03c80131f9a3b6421d846f0a96021c76f80ad2416390c27882290086398a043d04500ee02cc73140119dba33bc8b88ed70c3e0c9c00891491dc23b6c7a58edf247610a436686d320be1eac236854b01022b9c2ec808587260b0c27740819bbe12cc26892d51c2d01ae6778e991d92334c1d54033800201e41ca810324f9004e2598ddf0026004493484d11dbe385c0b48f391fba1b0c05a401380263b7400bc44d009e0bf4731401399de005c76c843b1bbe01041ca84b300c61af43bd83e1002600cc70b84cd1dbe00e40358e628073377c0a0854d007101ae25983951db2005c6ef804100c610ec35e877b07c2004c05980339ca63f742de821b1c8602bc76f401788b60c9a008d2691dbe00cc1ca84531fc247a47e680011f6e335c42184f10afe02540088edd056e11dc67184db079100462598ddf000210f42688e170022153423080171cc636040a391a8802f01ac6ef8001019a05a43bf8f3904ba1bb400b86cb0972398a019d26923d20e542298fcd083e15fc0008fb71fe610348f8913907960f243498edd009a470c45f92bb0baa00ca021cddf027e033c35e86bf0dee1b2c021811a80df113417e40439bbe04fc000816502c63b7c76a845506920c440214067800244e471590ea809f33bc0338ed9089a377c000806f0d7a1b0c3bd870d010204e40a08d81011a442c31187150042142476b8867083e3b7c027838700ee0f8470b84b302ea465c903864104420d62040c44d000211dc2a585590316057c76f406f9bbe00ec2268001039e018c4338479072a3b8449b862f19a5019e6ef8e43019e04ec0ac8cef007601bc38587090d821be4031811b00ce219a037cddf1c86056409d844d00020c4c0c5406789e23eba006c00d07260e9457340659bbe05f40b981791c2e398c721813b0539003676b854b1dba33bc0068059a12e430404440458ab242944708e3e8073476c01c86c31dbe1c3438b40439d8a16a4764403f89a20c9a01ec1610dd61bdc3ef9051246609741a382d7063a0d9476a4039a3b61afc36186cb0e1a48ec37981088017002c6f840378bce) (q (ReplayFast.packedGroup 6 0x194c00d801505aa0024272866d09d6065434c8fc50db63f24798805f196a1d0c00384670002118a006c00500060c6416a84e52336004433680490b420c8445d40058016000c18c82d50272006c8cd8011004a16840ec859f08ea0aa40028695000e39bc788800d029645c46ca400f9a4e000a005c0030632006c46b801300160aec00480030632006c00890091a4e022c0308fc5075a0e82005d00f0005002646b8011001e000c18c801b002a005c0058049003229840048aa28033004400183190cda13ac272801b001e005c154800b00920c8400c865d002a01540118abb003e0082011c319001e002418c801b2022003c0248b8b05124abc5a2402185123c4a00fcb0907ba2bc200cc01900d23c4a00bc0030632092c005c0030632006c00b800b00270e6c009400b80060c64272866d059e043400e86550ca6002a00ec2cf021a0afc49a401780060c64272866d201e195432982bf002e043449a800a802f000c18c866d09d60f24008919b08ea403c32982d50bc2006c00a8055001e13940c081910d32149436d85491e62017c00b80018052000200bc193116d001600280550516396a00ac00300ba151c7eb401180060c640084013a01602c2000c0010361004601780150022116c001801302a2000c694866d09ca0c8200ac0032336176c1e440118006139480480110e32403a008c0032336001c80484e51a4e05fc38e86291e62006c449810c800300041048d0c801f4aec52d831900aa00ac231882e800b0094001831905aa000c002801b002a0764008859f0bb601540078a27143633945094015800a000c32e8025142a0c641e24005803600140158a1b13362824001801300aa02a432e80fb1425004e01180248023405c001400f80aa21e4504400d9a021a34684400b8d3a1c6432b400983ce0002002c319000500060008edd000a00242e38e628003003c76d80011dae0e2467783ff084e020c6514001800a0e4c00084b307de2b9c30b80048003377c6778051000a0024731800f1db601c40008ee3088a002c76e800d2292134476f8e17010203340b486ed20be390498080ab0d9609741328ed51d8a3b241bc82a7045e090c4248d80801b0034002839307de115c6938084801b002c00290a50019002e77080050002113c89c801108f100160048e63020e3b640078edb1bbe33bc01d800b006e002c6ef80051c2e03340078edb1db20e2c2208071064e3b8c00b8edf02d2086c37686f50f1e1e1420883e70c261dfa005ccef000a385c0078edb1db211040048e63096612dc76f800b064e0f747e38fcb1dc2187c27880150db23b8c72787948017377c01d800f1db63b641c58441002e3b7403186bd0d8e1dec3b887ab23c21044235860d1dc5001670b80051dba3b646ef80cd001e3b6c22080091cc601c4000856508ea38ac0338edf02d21dfc00a8ee0800b003c76d80091cc6000421484271b023b5c02585bf24fa0e3409c814b1c86058476c800f1db6001482f80931dc609941358ec904863b12002c16108b6377c066800f1db63b6422080570012398c038821b1dbe05cc67783270076018c002803d0d790026070801300163b742a6800f1db6110c0af8071003e44a409c800b0012360400e8ed7000246a200fcee304ca3b2400580091b02007476b804b04d600ca00ec00b00263b742a6800f004e3b6a005c01d00163b5c009800f1db6377c00f8d81085612e436480e101ed007e005801f1db2219c010401f803a003c76d80130886057c0388001003e13440408e171fba014c04e4021803a377c0058ed7008e004c0af800f1db6024c3608030803f3eb4010844f003e44e4513808c803f026c8f1401d99de002c000801d10ce3b84227801508f10076005801d0966097476b80130302000401a8ed9089e3eb401680bb003e043201ac00f1db6110c7658ee30c223b8400a8054803f003c76d817522a600e200ecddf00163b5c023800f1db6007470b8cef003e3b644338036803f0974000844f09a23eb401691751daa09c4771401d9bbe42b46778fdd0d86417c385825d1bbe002c76b80470026057c0008063039e219c770844f002a11ec2a5818f06ce0a0c85e8ec8802b18bc075400b8302043400a800f1db6004c221815f00e2377c67780510076002c7218ee1006a007476c84f1071632b409b803f0f7644a4049854b0a4e41ac1f385af003e11d489b85db0bf900fe771827104d602e476a401d803a33bc770800b1c86014400a800f1db6004c221815f030201c401a8ed900820f7401f91290dba152c3e884750c3e186c77140419dc2002c7218181007e003c76d8cef00a2004c221815f00e214c201fc0d71dc60994138826b1d923b54762862f0662498435d8122806b13441ef400b99de377c01d8051002a003c76d80130886057c03884f3068608a437e86f70d9e0274383825d03120d9c1418ec9217a3464005822f00fe360200ec015006a390c03a801d02ea33bc0078edb0026110c0af8ddf0002014401d80630d7a1b0c3bd877101ee1c3412e818b0176113c7718ed90716447c8f085270c26104a00ec0131bbe385c677803b00c61af43758077003900d6009800f1db6377c27986f119dd00768568ed909660f7a00acddf027205043118d8080273b7c0098015064e3b7c00bc4510ab2000423b40159dbe000400a84511985) (ReplayFast.packedGroup 1 0x2b11ae000c18c800f0002060400e400180060c6446b8001003a003a000c01100060c648cd800d0bc2002c46b8005201e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35474 : (runProg 6 (evenMask 217) (s35474,get4 s35474 0) p35474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h52 h54 h61 h64 h68 h74 h76 h84 h90 h94 h100 h102 h108 h119 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R Z5100 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5736 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z2803 126),(R (R Z7150 u52 52) u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4150 u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1183,(R Z5259 u102 102),Z1183,Z1183⟩,⟨(R u57 Z2086 57),(R Z6345 u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7452 u28 28) u119 119),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4475 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨Z2325,(R (R Z6829 u28 28) u68 68),Z2325,Z2325⟩,⟨Z3451,(R Z7647 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z758,Z4675,Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5632,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R (R Z5134 u84 84) u100 100),Z1058,Z1058⟩,⟨(R Z1921 u102 102),Z5772,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2888,Z7243,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),(R Z4210 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨Z2131,(R Z6716 u68 68),Z2131,Z2131⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7512 u28 28),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z628,(R Z4502 u100 100),Z628,Z628⟩,⟨Z1461,(R Z5526 u100 100),Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R (R Z6861 u52 52) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z7709,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z801 76),(R Z4919 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),(R (R Z5660 u100 100) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z6992 u28 28),Z2602,Z2602⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5165 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5819,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7300,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4342,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R Z5444 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2213 u44 44),(R (R (R Z6746 u52 52) u68 68) u74 74),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R Z7559 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z663,Z4562,Z663,Z663⟩,⟨Z1555,Z5570,Z1555,Z1555⟩,⟨(R u127 Z2441 127),(R Z6886 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3547,(R Z7751 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4994 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R Z5678 u100 100),Z1734,Z1734⟩,⟨Z2647,(R Z7045 u74 74),Z2647,Z2647⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4074 u100 100),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5858,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7406,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z447,Z4404,Z447,Z447⟩,⟨(R Z1364 u28 28),Z5467,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2274 108),(R Z6786 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3412,(R (R Z7595 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1595 127),(R Z5598 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 Z2493 108),Z6919,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3611,(R Z7801 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z919,Z5037,Z919,Z919⟩,⟨Z1787,(R Z5698 u100 100),Z1787,Z1787⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7099 u74 74),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R (R Z5115 u84 84) u100 100),Z976,Z976⟩,⟨Z1876,(R Z5744 u102 102),Z1876,Z1876⟩,⟨(R u126 Z2816 126),(R (R Z7157 u74 74) u119 119),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4170 u84 84),Z290,Z290⟩,⟨Z1193,Z5270,Z1193,Z1193⟩,⟨(R u57 Z2097 57),Z6469,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3105 108),Z7465,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4480 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u90 Z1421 90),Z5500,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,(R (R Z6837 u52 52) u68 68),Z2336,Z2336⟩,⟨Z3470,Z7668,Z3470,Z3470⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4695,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u1 Z1666 1),Z5641,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z6966,Z2556,Z2556⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1073,(R (R Z5141 u84 84) u102 102),Z1073,Z1073⟩,⟨Z1928,Z5780,Z1928,Z1928⟩,⟨Z2916,(R Z7252 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z324 71),Z4228,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),Z5310,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6726 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z635,(R Z4516 u102 102),Z635,Z635⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5530 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2406,(R Z6866 u68 68),Z2406,Z2406⟩,⟨Z3515,(R Z7716 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z811,Z4963,Z811,Z811⟩,⟨Z1713,(R Z5665 u100 100),Z1713,Z1713⟩,⟨(R Z2610 u122 122),(R Z6998 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3899,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z5170 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5830,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7343 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z386 u68 68),Z4354,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1280 121),(R Z5449 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2220 108),(R Z6751 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z687,Z4570,Z687,Z687⟩,⟨Z1574,Z5582,Z1574,Z1574⟩,⟨Z2449,(R Z6890 u74 74),Z2449,Z2449⟩,⟨Z3574,(R (R Z7757 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨Z871,(R Z4998 u100 100),Z871,Z871⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5683 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2659,(R (R Z7058 u28 28) u74 74),Z2659,Z2659⟩,Z3750⟩⟩,⟨⟨⟨Z194,Z4086,Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5235 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u8 8),Z5869,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3033 57),Z7418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4416,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1372,Z5474,Z1372,Z1372⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6799 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3418,Z7607,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z723 7),Z4644,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5608,Z1614,Z1614⟩,⟨Z2507,Z6924,Z2507,Z2507⟩,⟨Z3616,(R Z7810 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z928,Z5044,Z928,Z928⟩,⟨Z1802,(R Z5703 u100 100),Z1802,Z1802⟩,⟨Z2719,(R (R Z7106 u74 74) u119 119),Z2719,Z2719⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5125 u84 84),Z1023,Z1023⟩,⟨Z1894,(R Z5750 u102 102),Z1894,Z1894⟩,⟨Z2832,Z7195,Z2832,Z2832⟩⟩,⟨⟨(R Z297 u102 102),(R Z4178 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1203 u8 8),Z5279,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u121 Z2115 121),Z6513,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7471,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z606,(R Z4490 u100 100),Z606,Z606⟩,⟨Z1427,(R Z5509 u100 100),Z1427,Z1427⟩,⟨(R Z2345 u125 125),(R (R Z6843 u28 28) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3475,(R Z7689 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z785 76),Z4700,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1680,Z5650,Z1680,Z1680⟩,⟨(R Z2585 u54 54),Z6975,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5150 u84 84),Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),Z5789,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2925 u119 119) u128 128),Z7273,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4320,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),Z5425,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z6733 u68 68) u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3328,(R (R Z7529 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z647,(R Z4528 u102 102),Z647,Z647⟩,⟨Z1487,(R Z5539 u102 102),Z1487,Z1487⟩,⟨(R Z2427 u63 63),(R (R Z6872 u52 52) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3524,(R Z7738 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),Z4972,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1718,(R Z5669 u100 100),Z1718,Z1718⟩,⟨Z2625,(R Z7014 u52 52),Z2625,Z2625⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5176 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5839,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7357 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4364,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5454 u102 102),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u108 Z2224 108),(R Z6759 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3378,(R Z7586 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z702 u94 94),Z4584,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1583 127),(R Z5589 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6894 u74 74),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3591,(R (R Z7762 u28 28) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R Z888 u26 26),Z5014,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1763 u102 102),(R Z5688 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2664 u119 119),(R Z7069 u74 74),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4103,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5248 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,Z6053,Z2064,Z2064⟩,⟨(R u121 Z3048 121),Z7436,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z509,Z4442,Z509,Z509⟩,⟨Z1378,Z5478,Z1378,Z1378⟩,⟨Z2295,(R Z6810 u68 68),Z2295,Z2295⟩,⟨Z3427,Z7613,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),Z4655,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5614,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),Z6937,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R Z7821 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z940,Z5052,Z940,Z940⟩,⟨(R Z1814 u100 100),(R Z5714 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7126 u52 52) u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5130 u84 84) u100 100),Z1046,Z1046⟩,⟨Z1911,Z5761,Z1911,Z1911⟩,⟨(R Z2849 u63 63),Z7220,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4196,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z5288,Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z6609,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7491 u28 28),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,(R Z4497 u100 100),Z620,Z620⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5522 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2380 126),(R Z6851 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,(R (R Z7695 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z797 76),Z4722,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1695 65),(R (R Z5656 u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2593,Z6985,Z2593,Z2593⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5158 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5805,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z7294,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5437,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2208,(R (R Z6740 u68 68) u74 74),Z2208,Z2208⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩,⟨⟨Z652,(R Z4540 u102 102),Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),Z5557,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2435 127),(R (R Z6881 u52 52) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3530,(R Z7745 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z4985,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5674 u100 100),Z1726,Z1726⟩,⟨(R Z2635 u52 52),(R Z7020 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5188 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2024 u119 119),Z5847,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7375 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4384,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5460 u102 102),Z1355,Z1355⟩,⟨Z2241,(R Z6771 u68 68),Z2241,Z2241⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R Z5593 u100 100),Z1590,Z1590⟩,⟨(R u108 Z2485 108),(R (R Z6899 u52 52) u74 74),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,(R Z7774 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z908 90),Z5026,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1768,(R Z5693 u100 100),Z1768,Z1768⟩,⟨Z2697,(R Z7075 u74 74),Z2697,Z2697⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5254 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6265,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z3058 121),(R Z7444 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4471 u100 100) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1385,Z5486,Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6821 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z7636,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5623,Z1640,Z1640⟩,⟨(R u121 Z2538 121),(R Z6945 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R (R Z7832 u52 52) u119 119),Z3635,Z3635⟩⟩,⟨⟨Z958,(R Z5069 u84 84),Z958,Z958⟩,⟨Z1819,(R Z5728 u102 102),Z1819,Z1819⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7138 u74 74),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5103 u84 84) u100 100),Z969,Z969⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5738 u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z2807 126),(R Z7153 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4154 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1187,(R Z5264 u102 102),Z1187,Z1187⟩,⟨(R u57 Z2089 57),Z6405,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7454,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z531,(R Z4476 u100 100),Z531,Z531⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨Z2330,(R Z6831 u68 68),Z2330,Z2330⟩,⟨Z3455,(R Z7649 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z762,Z4676,Z762,Z762⟩,⟨(R (R Z1658 u94 94) u128 128),Z5634,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6963,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1067,(R (R Z5135 u84 84) u100 100),Z1067,Z1067⟩,⟨(R Z1922 u102 102),Z5776,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7246 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4212 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5304,Z1224,Z1224⟩,⟨Z2136,(R Z6718 u68 68),Z2136,Z2136⟩,⟨Z3317,Z7515,Z3317,Z3317⟩⟩,⟨⟨Z629,(R Z4506 u100 100),Z629,Z629⟩,⟨Z1464,(R Z5527 u100 100),Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R (R Z6862 u68 68) u119 119),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3509,(R Z7710 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z802 76),Z4935,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),(R (R Z5661 u100 100) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z6993 u28 28),Z2605,Z2605⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5166 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7322 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4344,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5445 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2216 108),(R (R (R Z6747 u68 68) u74 74) u119 119),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4564,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1556,Z5575,Z1556,Z1556⟩,⟨(R u127 Z2443 127),(R Z6887 u74 74),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3548,(R (R Z7752 u28 28) u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z854 65),(R Z4995 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5680 u100 100),Z1735,Z1735⟩,⟨Z2648,(R Z7046 u74 74),Z2648,Z2648⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4080 u102 102),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z5860,Z2042,Z2042⟩,⟨(R u57 Z3021 57),(R Z7413 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z458,Z4408,Z458,Z458⟩,⟨(R Z1365 u28 28),Z5469,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6788 u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3413,(R (R Z7596 u28 28) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4631,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),(R Z5599 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2495,Z6920,Z2495,Z2495⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩,⟨⟨Z922,Z5039,Z922,Z922⟩,⟨Z1788,(R Z5699 u100 100),Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7100 u74 74),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R (R Z5116 u84 84) u102 102),Z982,Z982⟩,⟨Z1879,(R Z5745 u102 102),Z1879,Z1879⟩,⟨(R Z2821 u102 102),(R Z7158 u74 74),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z294,(R Z4171 u84 84),Z294,Z294⟩,⟨Z1195,Z5273,Z1195,Z1195⟩,⟨(R u57 Z2099 57),(R Z6493 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3107 108),(R Z7466 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4484 u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5501,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2339,(R (R Z6839 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3471,(R Z7671 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4696,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u1 Z1672 1),Z5644,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6968,Z2560,Z2560⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1074,(R (R Z5142 u84 84) u102 102),Z1074,Z1074⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨Z2917,Z7265,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z325 71),Z4235,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R Z5419 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6729 u52 52) u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3323,(R Z7523 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z641,(R Z4518 u102 102),Z641,Z641⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5533 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2408,(R (R Z6867 u52 52) u68 68),Z2408,Z2408⟩,⟨Z3517,(R Z7725 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),Z4964,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R Z5666 u100 100),Z1714,Z1714⟩,⟨(R Z2611 u122 122),Z7002,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5172 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z7351 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨(R u90 Z1316 90),(R Z5450 u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2221 108),(R Z6753 u68 68),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4571,Z693,Z693⟩,⟨(R Z1577 u63 63),Z5584,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,(R (R Z6891 u28 28) u74 74),Z2454,Z2454⟩,⟨Z3575,(R (R Z7758 u28 28) u119 119),Z3575,Z3575⟩⟩,⟨⟨Z877,(R Z4999 u100 100),Z877,Z877⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5684 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2660 u119 119),(R Z7059 u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4088,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5237,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u8 8),(R (R Z5957 u68 68) u74 74),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3034 57),(R Z7421 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4422 u100 100),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1374,Z5475,Z1374,Z1374⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6801 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3422,Z7609,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),Z4650,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R Z7811 u119 119),Z3617,Z3617⟩⟩,⟨⟨Z930,Z5045,Z930,Z930⟩,⟨Z1803,(R Z5705 u100 100),Z1803,Z1803⟩,⟨Z2735,(R Z7111 u74 74),Z2735,Z2735⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1032,Z1032⟩,⟨Z1897,Z5754,Z1897,Z1897⟩,⟨Z2838,Z7208,Z2838,Z2838⟩⟩,⟨⟨(R Z298 u102 102),(R Z4180 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1205 u8 8),Z5283,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u121 Z2117 121),(R Z6525 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z7472 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R Z4492 u100 100),Z609,Z609⟩,⟨(R u76 Z1430 76),Z5515,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2346 u125 125),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,(R Z7690 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z790 76),Z4703,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),(R (R Z5653 u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6976,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5151 u84 84),Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),Z5794,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2926 u119 119) u128 128),Z7275,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4322 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨Z2189,(R (R Z6735 u68 68) u74 74),Z2189,Z2189⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩,⟨⟨Z649,(R Z4530 u102 102),Z649,Z649⟩,⟨Z1490,(R Z5540 u102 102),Z1490,Z1490⟩,⟨Z2428,(R Z6875 u68 68),Z2428,Z2428⟩,⟨Z3525,(R (R Z7739 u28 28) u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z827 1),Z4973,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1720,(R Z5670 u100 100),Z1720,Z1720⟩,⟨Z2630,Z7016,Z2630,Z2630⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3931 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5178 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7359 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4372,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5455 u102 102),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2226,(R (R Z6762 u52 52) u68 68),Z2226,Z2226⟩,⟨Z3380,(R Z7587 u119 119),Z3380,Z3380⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4592,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u127 Z1586 127),(R Z5590 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6895 u74 74),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3593,(R (R (R Z7768 u28 28) u52 52) u119 119),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z895 90),Z5018,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5689 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2665 u119 119),(R (R Z7072 u28 28) u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5249 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z6073,Z2076,Z2076⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7437,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z512,Z4451,Z512,Z512⟩,⟨Z1379,Z5479,Z1379,Z1379⟩,⟨Z2310,(R Z6811 u68 68),Z2310,Z2310⟩,⟨Z3428,Z7615,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z4660,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6938,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3627,(R Z7825 u52 52),Z3627,Z3627⟩⟩,⟨⟨Z942,Z5054,Z942,Z942⟩,⟨(R Z1815 u100 100),(R Z5715 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,(R (R Z7129 u28 28) u74 74),Z2764,Z2764⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5131 u84 84) u100 100),Z1049,Z1049⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨(R Z2850 u63 63),Z7222,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4200,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5290,Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z6653,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7494,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,(R Z4498 u100 100),Z621,Z621⟩,⟨(R u76 Z1439 76),(R Z5523 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2384 126),(R Z6856 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z7698,Z3501,Z3501⟩⟩,⟨⟨Z798,(R (R Z4909 u84 84) u100 100),Z798,Z798⟩,⟨(R u65 Z1698 65),(R (R Z5657 u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6986,Z2596,Z2596⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5159 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),(R Z7297 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4336,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5440,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2209,(R (R Z6741 u68 68) u74 74),Z2209,Z2209⟩,⟨Z3341,Z7547,Z3341,Z3341⟩⟩,⟨⟨Z653,(R Z4542 u102 102),Z653,Z653⟩,⟨(R Z1499 u125 125),Z5560,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2437 127),(R (R (R Z6883 u52 52) u68 68) u119 119),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3531,(R (R Z7746 u28 28) u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),Z4989,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5675 u100 100),Z1729,Z1729⟩,⟨(R Z2637 u52 52),(R Z7026 u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5190 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7378,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4396,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5462 u102 102),Z1358,Z1358⟩,⟨(R u108 Z2269 108),(R Z6772 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3386,(R Z7591 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4610,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,(R Z5594 u100 100),Z1591,Z1591⟩,⟨(R u108 Z2487 108),(R (R Z6900 u74 74) u119 119),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3606,Z7777,Z3606,Z3606⟩⟩,⟨⟨(R u90 Z910 90),Z5027,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1770,(R Z5694 u100 100),Z1770,Z1770⟩,⟨Z2703,(R Z7088 u74 74),Z2703,Z2703⟩,Z3761⟩⟩,⟨⟨⟨Z247,(R (R Z4142 u84 84) u100 100),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5255 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),Z6281,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3059 121),(R Z7445 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R (R Z4472 u100 100) u102 102),Z519,Z519⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6822 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7641 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),Z4667,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5626,Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6952,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7835 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,(R Z5730 u102 102),Z1822,Z1822⟩,⟨(R Z2770 u125 125),(R Z7145 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5109 u84 84),Z971,Z971⟩,⟨Z1871,(R Z5741 u102 102),Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R Z7155 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z285,(R Z4162 u84 84),Z285,Z285⟩,⟨Z1189,(R Z5266 u102 102),Z1189,Z1189⟩,⟨(R u57 Z2091 57),(R Z6409 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7461,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z545,(R Z4477 u100 100),Z545,Z545⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2332,(R Z6832 u68 68),Z2332,Z2332⟩,⟨Z3458,(R (R Z7650 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨Z768,Z4685,Z768,Z768⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6964,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R (R Z5136 u84 84) u100 100),Z1070,Z1070⟩,⟨Z1923,Z5777,Z1923,Z1923⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7249 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4216,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,Z5305,Z1228,Z1228⟩,⟨Z2145,(R Z6723 u68 68),Z2145,Z2145⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩,⟨⟨Z631,(R Z4508 u100 100),Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5528 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z6863 u68 68),Z2401,Z2401⟩,⟨Z3510,Z7713,Z3510,Z3510⟩⟩,⟨⟨(R u76 Z803 76),Z4959,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,(R Z5663 u100 100),Z1706,Z1706⟩,⟨(R Z2607 u122 122),(R Z6994 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z5167 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z5823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7325,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4350,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5446 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),(R Z6749 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4566,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,Z5578,Z1559,Z1559⟩,⟨(R u127 Z2444 127),(R Z6888 u74 74),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3550,(R (R Z7753 u28 28) u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),(R Z4996 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5681 u100 100),Z1746,Z1746⟩,⟨Z2649,(R Z7050 u74 74),Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4082,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u7 Z1139 7),Z5229,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5864,Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7415,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4412,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1368,Z5471,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z6791 u52 52) u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3415,Z7605,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),Z4634,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,(R Z5604 u102 102),Z1600,Z1600⟩,⟨(R u108 Z2498 108),(R Z6922 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3614,(R Z7806 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z924,Z5040,Z924,Z924⟩,⟨Z1790,(R Z5700 u100 100),Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7102 u74 74),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5117 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1883,(R Z5747 u102 102),Z1883,Z1883⟩,⟨Z2826,(R (R Z7165 u52 52) u74 74),Z2826,Z2826⟩⟩,⟨⟨(R Z295 u102 102),(R Z4172 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1197,Z5274,Z1197,Z1197⟩,⟨(R u57 Z2100 57),Z6497,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u108 Z3117 108),(R Z7467 u119 119),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u74 74) 76),(R Z4486 u100 100),(R u76 (R (R Z593 u68 68) u74 74) 76),(R u76 (R (R Z593 u68 68) u74 74) 76)⟩,⟨(R u90 Z1424 90),Z5504,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2342 u125 125),(R (R Z6840 u28 28) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,(R Z7672 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R Z782 u8 8),Z4698,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u1 Z1674 1),Z5645,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6969 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,(R (R Z5145 u84 84) u102 102),Z1075,Z1075⟩,⟨Z1937,Z5784,Z1937,Z1937⟩,⟨Z2920,Z7267,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,Z5422,Z1232,Z1232⟩,⟨(R u108 Z2164 108),(R (R Z6731 u68 68) u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3326,(R Z7524 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z644,(R Z4520 u102 102),Z644,Z644⟩,⟨Z1484,(R Z5534 u102 102),Z1484,Z1484⟩,⟨Z2423,(R (R Z6868 u68 68) u119 119),Z2423,Z2423⟩,⟨Z3519,(R Z7734 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4967 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,(R Z5667 u100 100),Z1715,Z1715⟩,⟨(R Z2612 u122 122),Z7009,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z5174 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z5835,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z7353 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4358,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5451 u100 100),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2222 108),(R Z6756 u68 68),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4576,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1578 u63 63),(R (R Z5587 u100 100) u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,(R Z6892 u74 74),Z2463,Z2463⟩,⟨Z3579,(R Z7760 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z880,(R Z5000 u100 100),Z880,Z880⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5685 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2661 u119 119),(R Z7060 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5245,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u8 8),(R Z6001 u68 68),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7427,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z493,(R Z4423 u100 100),Z493,Z493⟩,⟨Z1375,Z5476,Z1375,Z1375⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6804 u52 52) u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3424,(R Z7610 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4652,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5610,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6933,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,(R Z7815 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z935,Z5048,Z935,Z935⟩,⟨Z1805,(R Z5710 u102 102),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7120 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R (R Z5128 u84 84) u100 100),Z1041,Z1041⟩,⟨Z1908,Z5758,Z1908,Z1908⟩,⟨(R Z2847 u63 63),Z7210,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4182 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1206 u8 8),Z5285,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u121 Z2119 121),(R Z6529 u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7481 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z615,(R Z4494 u100 100),Z615,Z615⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5519,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2347 u125 125),(R (R (R Z6847 u28 28) u68 68) u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3495,(R Z7692 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z795 76),Z4704,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1692 65),(R (R Z5654 u100 100) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z6982 u28 28),Z2589,Z2589⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5153 u84 84),Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z5798,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z7276 u52 52),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4324 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5431 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R (R Z6737 u68 68) u74 74),Z2202,Z2202⟩,⟨Z3335,Z7539,Z3335,Z3335⟩⟩,⟨⟨Z650,(R Z4534 u102 102),Z650,Z650⟩,⟨(R (R Z1495 u94 94) u125 125),Z5549,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),(R (R Z6876 u52 52) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3527,(R Z7741 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),Z4976,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5672 u100 100),Z1723,Z1723⟩,⟨Z2632,Z7017,Z2632,Z2632⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5181 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z5843,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4374 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5456 u102 102),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2232,(R Z6764 u68 68),Z2232,Z2232⟩,⟨Z3382,(R Z7588 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4594,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u127 Z1588 127),(R Z5591 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2481 108),(R Z6896 u74 74),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3594,Z7769,Z3594,Z3594⟩⟩,⟨⟨(R u90 Z899 90),Z5019,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1765,(R Z5690 u100 100),Z1765,Z1765⟩,⟨Z2693,(R Z7073 u74 74),Z2693,Z2693⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5252 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6081,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7439,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4464,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,Z5482,Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6813 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z7616 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),Z4662,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5617,Z1637,Z1637⟩,⟨(R u57 Z2524 57),Z6939,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3632,(R Z7826 u119 119),Z3632,Z3632⟩⟩,⟨⟨Z943,(R (R Z5061 u84 84) u100 100),Z943,Z943⟩,⟨(R Z1816 u100 100),(R Z5718 u102 102),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2766 u119 119) u125 125),(R (R Z7130 u28 28) u74 74),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R (R Z5132 u84 84) u100 100),Z1053,Z1053⟩,⟨(R Z1919 u102 102),Z5768,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2851 u63 63),(R Z7238 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4206 u100 100),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1217,Z5294,Z1217,Z1217⟩,⟨(R u121 Z2126 121),(R (R Z6713 u68 68) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7496,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z623,(R Z4499 u100 100),Z623,Z623⟩,⟨Z1447,(R Z5524 u100 100),Z1447,Z1447⟩,⟨(R u126 Z2386 126),(R Z6858 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7705,Z3503,Z3503⟩⟩,⟨⟨Z799,(R Z4915 u84 84),Z799,Z799⟩,⟨(R u65 Z1700 65),(R (R Z5658 u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6987,Z2598,Z2598⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5161 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z7298,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4338,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5441,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2210 u44 44),(R (R Z6743 u68 68) u74 74),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,Z7549,Z3351,Z3351⟩⟩,⟨⟨Z654,(R Z4548 u102 102),Z654,Z654⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨Z2438,(R Z6884 u74 74),Z2438,Z2438⟩,⟨Z3534,(R (R Z7747 u28 28) u119 119),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4991 u100 100) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1730,(R Z5676 u100 100),Z1730,Z1730⟩,⟨Z2642,(R Z7029 u52 52),Z2642,Z2642⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5210 u100 100),Z1129,Z1129⟩,⟨Z2035,Z5850,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7386 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4400,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,Z5464,Z1361,Z1361⟩,⟨(R u108 Z2271 108),(R Z6774 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3388,(R Z7592 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4616,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),(R Z5595 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2489,Z6910,Z2489,Z2489⟩,⟨Z3609,(R Z7780 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z913 u84 84),Z5034,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,(R Z5695 u100 100),Z1773,Z1773⟩,⟨(R Z2713 u100 100),(R Z7090 u74 74),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3762⟩⟩,⟨⟨⟨Z267,(R (R Z4144 u84 84) u100 100),Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5256 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6305,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z3060 121),(R Z7446 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4473 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1387,Z5490,Z1387,Z1387⟩,⟨(R Z2321 u61 61),(R Z6824 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z7644 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u94 94),Z5628,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2542 121),Z6954,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R Z966 u84 84),(R Z5092 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z5732 u102 102),Z1825,Z1825⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7147 u74 74),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R Z5113 u84 84),Z973,Z973⟩,⟨Z1873,(R Z5743 u102 102),Z1873,Z1873⟩,⟨(R u126 Z2813 126),(R (R Z7156 u52 52) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z287,(R Z4166 u84 84),Z287,Z287⟩,⟨Z1191,Z5268,Z1191,Z1191⟩,⟨(R u57 Z2095 57),(R Z6441 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7463,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4478 u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨Z2334,(R Z6834 u68 68),Z2334,Z2334⟩,⟨Z3469,(R Z7665 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z774,Z4687,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6965,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,(R (R Z5138 u84 84) u102 102),Z1072,Z1072⟩,⟨Z1925,Z5779,Z1925,Z1925⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7250 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4220,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5308,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6724 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3319,(R Z7520 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z632,(R Z4514 u102 102),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5529 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z6864 u68 68),Z2402,Z2402⟩,⟨Z3512,Z7715,Z3512,Z3512⟩⟩,⟨⟨Z808,Z4960,Z808,Z808⟩,⟨Z1712,(R Z5664 u100 100),Z1712,Z1712⟩,⟨(R Z2608 u122 122),(R Z6996 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z5168 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4352,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5448 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2219 108),(R Z6750 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z7570,Z3359,Z3359⟩⟩,⟨⟨Z680,Z4568,Z680,Z680⟩,⟨Z1564,Z5579,Z1564,Z1564⟩,⟨(R u127 Z2446 127),(R Z6889 u74 74),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3572,(R Z7754 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z864,(R Z4997 u100 100),Z864,Z864⟩,⟨Z1758,(R Z5682 u100 100),Z1758,Z1758⟩,⟨Z2655,(R Z7055 u74 74),Z2655,Z2655⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4084,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5866,Z2047,Z2047⟩,⟨(R u57 Z3032 57),Z7416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4413,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,Z5473,Z1369,Z1369⟩,⟨(R u108 Z2280 108),(R (R Z6796 u28 28) u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3417,Z7606,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),Z4642,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5606 u102 102),Z1606,Z1606⟩,⟨(R Z2504 u128 128),Z6923,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3615,Z7809,Z3615,Z3615⟩⟩,⟨⟨Z926,Z5042,Z926,Z926⟩,⟨Z1791,(R Z5702 u100 100),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z7105 u52 52) u74 74),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5121 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1893,(R Z5748 u102 102),Z1893,Z1893⟩,⟨Z2828,(R (R Z7170 u52 52) u74 74),Z2828,Z2828⟩⟩,⟨⟨(R Z296 u102 102),(R Z4176 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1200,Z5275,Z1200,Z1200⟩,⟨(R u121 Z2112 121),Z6509,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7469,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z599,(R Z4488 u100 100),Z599,Z599⟩,⟨(R u76 Z1426 76),Z5506,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2344 u125 125),(R (R Z6841 u28 28) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3473,(R (R Z7687 u52 52) u119 119),Z3473,Z3473⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4699,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u1 Z1675 1),Z5648,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6974,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5146 u84 84) u102 102),Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),Z5786,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2923,(R Z7270 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z327 71),Z4316,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),Z5424,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 Z2173 108),(R (R Z6732 u68 68) u74 74),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3327,(R Z7526 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z646,(R Z4526 u102 102),Z646,Z646⟩,⟨Z1485,(R Z5536 u102 102),Z1485,Z1485⟩,⟨(R Z2425 u63 63),(R Z6869 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3521,(R Z7736 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z4968 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,(R Z5668 u100 100),Z1717,Z1717⟩,⟨Z2613,Z7011,Z2613,Z2613⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,⟨Z1118,(R Z5175 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z5838,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7355 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4360,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5452 u100 100),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 Z2223 108),(R Z6757 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3376,Z7583,Z3376,Z3376⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4578,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1580,(R Z5588 u100 100),Z1580,Z1580⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6893 u74 74),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3589,(R (R Z7761 u28 28) u52 52),Z3589,Z3589⟩⟩,⟨⟨Z887,(R Z5010 u102 102),Z887,Z887⟩,⟨(R Z1762 u100 100),(R Z5687 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2663,(R Z7061 u74 74),Z2663,Z2663⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5247 u100 100) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u8 8),(R Z6029 u74 74),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z3046 121),(R Z7434 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z506,(R Z4426 u102 102),Z506,Z506⟩,⟨Z1376,Z5477,Z1376,Z1376⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6808 u28 28) u68 68),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3425,Z7612,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),Z4654,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5613,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6936 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R (R Z7817 u52 52) u119 119),Z3619,Z3619⟩⟩,⟨⟨Z938,Z5049,Z938,Z938⟩,⟨(R Z1813 u100 100),(R Z5712 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7121 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5129 u84 84) u100 100),Z1044,Z1044⟩,⟨Z1909,Z5759,Z1909,Z1909⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4184 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u8 8),Z5286,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u121 Z2121 121),(R Z6549 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z3256 127),Z7490,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R Z4495 u100 100),Z618,Z618⟩,⟨(R u90 Z1433 90),(R (R Z5521 u100 100) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2377 126),(R Z6848 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z7694 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z796 76),Z4716,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1694 65),(R (R Z5655 u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z6984,Z2590,Z2590⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1088,(R Z5155 u84 84),Z1088,Z1088⟩,⟨Z1977,Z5800,Z1977,Z1977⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z7285 u52 52),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4328 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z5433,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R (R (R Z6738 u28 28) u68 68) u74 74),Z2207,Z2207⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩,⟨⟨Z651,(R Z4535 u102 102),Z651,Z651⟩,⟨(R (R Z1496 u94 94) u125 125),Z5553,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2433 127),(R (R Z6877 u68 68) u119 119),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3528,(R Z7743 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),Z4977,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5673 u100 100),Z1724,Z1724⟩,⟨(R Z2634 u52 52),Z7019,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5185 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z5845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7372,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4376 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5458 u102 102),Z1341,Z1341⟩,⟨Z2233,(R Z6766 u68 68),Z2233,Z2233⟩,⟨Z3384,(R Z7589 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4596,Z705,Z705⟩,⟨(R u127 Z1589 127),(R Z5592 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2482,(R Z6898 u74 74),Z2482,Z2482⟩,⟨Z3595,Z7773,Z3595,Z3595⟩⟩,⟨⟨(R u90 Z907 90),Z5022,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1767,(R Z5691 u100 100),Z1767,Z1767⟩,⟨Z2694,(R Z7074 u74 74),Z2694,Z2694⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5253 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6245,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7442 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4470 u100 100) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,Z5484,Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6816 u52 52) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7625 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),Z4665,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5619,Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6941,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7830 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z956,(R Z5066 u84 84),Z956,Z956⟩,⟨Z1817,(R Z5723 u102 102),Z1817,Z1817⟩,⟨(R (R Z2767 u119 119) u125 125),(R (R Z7132 u28 28) u74 74),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R (R Z5133 u84 84) u100 100),Z1054,Z1054⟩,⟨(R Z1920 u102 102),Z5770,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2878,Z7241,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4208 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6715 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7499 u52 52),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,(R Z4500 u100 100),Z625,Z625⟩,⟨Z1458,(R Z5525 u100 100),Z1458,Z1458⟩,⟨(R u126 Z2390 126),(R Z6860 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩,⟨⟨Z800,(R Z4918 u84 84),Z800,Z800⟩,⟨(R u65 Z1701 65),(R (R Z5659 u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,(R Z6990 u52 52),Z2599,Z2599⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5163 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5814,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7299,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4340,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5443 u100 100) u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2212 u44 44),(R (R Z6745 u68 68) u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R Z7550 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z657,Z4556,Z657,Z657⟩,⟨Z1554,Z5566,Z1554,Z1554⟩,⟨(R u127 Z2439 127),(R Z6885 u74 74),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3545,(R Z7749 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R Z4992 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1731,(R Z5677 u100 100),Z1731,Z1731⟩,⟨Z2643,(R Z7030 u119 119),Z2643,Z2643⟩,Z3735⟩⟩,⟨⟨⟨Z157,Z4068,Z157,Z157⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z5855,Z2036,Z2036⟩,⟨Z3018,Z7404,Z3018,Z3018⟩⟩,⟨⟨(R Z436 u74 74),Z4403,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1363 u28 28),Z5465,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6785 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4622,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),(R Z5596 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2491 108),Z6912,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3610,Z7800,Z3610,Z3610⟩⟩,⟨⟨Z917,Z5036,Z917,Z917⟩,⟨Z1779,(R Z5696 u100 100),Z1779,Z1779⟩,⟨(R Z2714 u84 84),(R (R Z7097 u28 28) u74 74),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4146 u84 84) u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1182,(R Z5258 u102 102),Z1182,Z1182⟩,⟨Z2083,Z6321,Z2083,Z2083⟩,⟨Z3071,(R Z7448 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z523 76),(R Z4474 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨Z2323,(R (R Z6827 u52 52) u68 68),Z2323,Z2323⟩,⟨Z3447,(R Z7645 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),Z4674,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5630,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z6960,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨(R Z967 u84 84),(R Z5097 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5734 u102 102),Z1831,Z1831⟩,⟨(R u126 Z2800 126),(R Z7149 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35474 ok35474)
