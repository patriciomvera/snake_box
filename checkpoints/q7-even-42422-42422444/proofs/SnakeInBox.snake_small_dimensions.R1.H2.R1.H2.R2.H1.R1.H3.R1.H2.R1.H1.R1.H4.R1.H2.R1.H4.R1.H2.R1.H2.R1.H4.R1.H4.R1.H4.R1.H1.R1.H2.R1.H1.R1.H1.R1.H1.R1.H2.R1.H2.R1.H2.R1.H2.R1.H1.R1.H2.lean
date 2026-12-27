import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32135 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16107266160) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 136355146301546) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472097415308) (lf 1130534358689366042) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 7969876226739257507860) (lf 811059) (lf 811059))) (node (node (lf 1946263557) (lf 9150503880653881835548) (lf 1946263557) (lf 1946263557)) (node (lf 16040452267) (lf 1080969471202197568) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068487) (lf 1130531063375659082) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 8560199061995336056858) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584825526706189451290) (lf 8855446079352376918102) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160269275294) (lf 738665111048454152) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 7231979454286396899370) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 105565599039546) (lf 12819095703) (lf 12819095703)) (node (lf 6912794691) (lf 1130507969201946632) (lf 6912794691) (lf 6912794691)) (node (lf 1925227) (lf 8781695088973470040072) (lf 1925227) (lf 1925227)) (node (lf 3441009) (lf 8781623065464292442182) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335443) (lf 117654589980683) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 954865382295502906) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 137999850012710) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7453232285785140805654) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 7527082322370501181480) (lf 1433739) (lf 1433739)) (node (lf 864788446912512144) (lf 8634040108973627719756) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 729175) (lf 6493884492663606050824) (lf 729175) (lf 729175)) (node (lf 3227925) (lf 7231916400593078714404) (lf 3227925) (lf 3227925))) (node (node (lf 188437) (lf 8265006135112823734324) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 128649974808666) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 7231889363602151653384) (lf 7181459491) (lf 7181459491)) (node (lf 3457357) (lf 7453340386469849055280) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 12885721152) (lf 2617548835) (lf 2617548835)) (node (lf 7047159879) (lf 1130496974353940492) (lf 7047159879) (lf 7047159879)) (node (lf 9224444023324234498218) (lf 7231799293808627335180) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 1053944579064422538) (lf 9150639005135377612858) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14430134467) (lf 1130507971886301232) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 8191210135125922136086) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 8633913988392851816488) (lf 9731940489) (lf 9731940489)) (node (lf 837768498751226002) (lf 9150639015030982262860) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159866687700) (lf 7453151213295266594824) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211559) (lf 8191264186018032074788) (lf 3211559) (lf 3211559))) (node (node (lf 6862900449933387776138) (lf 8265096207105371308084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047702576) (lf 8855491120846208843872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 65428391780423) (lf 7305766411889671651336) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440987) (lf 891817185193279550) (lf 3440987) (lf 3440987))) (node (node (lf 6778331173) (lf 123159530176596) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 1130512368053829652) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7453250294686092181516) (lf 7449927727) (lf 7449927727)) (lf 1138695))) (node (node (node (lf 79174032212100) (lf 10469802012) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 8855392024062220468288) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1130531062570352702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 1071939182068891670) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 1053934678895706152) (lf 12013723795) (lf 12013723795)) (node (lf 991285) (lf 1053958868151599188) (lf 991285) (lf 991285)) (node (lf 14832803997) (lf 8781325793804024987656) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7305793449980110340134) (lf 3309873) (lf 3309873))) (node (node (lf 14832345229) (lf 1080962874132348980) (lf 14832345229) (lf 14832345229)) (node (lf 15235375299) (lf 137999716098084) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 7969885227341442498568) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539301) (lf 8560181070686570725444) (lf 3539301) (lf 3539301))) (node (node (lf 783718705347707014) (lf 15704342618) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1053955576127045770) (lf 1130525562327777302) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792661942320) (lf 7969669061156398088212) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12886040640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910252602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 864793389076840506) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 1130507971080994852) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 8560181044298291658772) (lf 2056437) (lf 2056437))) (node (node (lf 702640716170477700) (lf 963856088204754972) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 8855491103254022799424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 138004279394384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 6494001601647080685604) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 12080414772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998013082) (lf 1080981565830103126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457315920) (lf 8781388844198808289288) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8781505956480817807402) (lf 3522881) (lf 3522881))) (node (node (lf 15100797085) (lf 12482986042) (lf 15100797085) (lf 15100797085)) (node (lf 963883583311200390) (lf 1130514566271811592) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098570) (lf 6124985642184786214924) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539313) (lf 1071967769371213898) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1089541) (lf 128652189450330) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 102261427224634) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7583965261) (lf 1130534359494672422) (lf 7583965261) (lf 7583965261)) (node (lf 958565) (lf 7231889371298733047830) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 102265856147496) (lf 1695879) (lf 1695879)) (node (lf 1080969475564830864) (lf 1080976068271882316) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6510288981) (lf 7453115184498247565320) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 8560081973902582349860) (lf 3293463) (lf 3293463))) (node (node (lf 172041) (lf 8855301945472603127860) (lf 172041) (lf 172041)) (node (lf 106115691405487) (lf 131948912361562) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139264581) (lf 7969759126551875895304) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342673) (lf 7969876242132420296752) (lf 3342673) (lf 3342673))) (node (node (lf 6644129827) (lf 136352327729216) (lf 6644129827) (lf 6644129827)) (node (lf 7047094341) (lf 1130514566540247052) (lf 7047094341) (lf 7047094341)) (node (lf 16175177963) (lf 6272586616372495335436) (lf 16175177963) (lf 16175177963)) (lf 3416479))) (node (node (node (lf 188423) (lf 7896017197248293535772) (lf 188423) (lf 188423)) (node (lf 4094042155) (lf 918839883140268096) (lf 4094042155) (lf 4094042155)) (node (lf 12544308436063486623812) (lf 138000521101360) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147497) (lf 7453367393773962166294) (lf 8121147497) (lf 8121147497))) (node (node (lf 11879456905) (lf 918826689000734760) (lf 11879456905) (lf 11879456905)) (node (lf 4094074917) (lf 963886875335639124) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905995) (lf 8559955857719852957704) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 8560289139485441769508) (lf 3326247) (lf 3326247))) (node (node (lf 837756402512576650) (lf 8855392017465150701620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 131948912361572) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 8191210127429340741640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 909831583702794302) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063587) (lf 131955623329876) (lf 99517145063587) (lf 99517145063587)) (node (lf 99739700883462732043010058) (lf 1130525562193559572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268750) (lf 7453277316283856453644) (lf 131957436268750) (lf 131957436268750)) (lf 954848891969896476))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 963875880085143616) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1130525565414785092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986864223) (lf 7453223280784909303834) (lf 7986864223) (lf 7986864223))) (node (node (lf 1220629) (lf 8855446054063609479208) (lf 1220629) (lf 1220629)) (node (lf 1405189058732654632) (lf 1080980466318491732) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332690034775) (lf 7231817306008113594376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 891803991053746214) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 8634085131775761973300) (lf 4228112411) (lf 4228112411)) (node (lf 5704884293) (lf 138001460928574) (lf 5704884293) (lf 5704884293)) (node (lf 66527500738601) (lf 7969903241739952013320) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457383) (lf 1044942872669454404) (lf 3457383) (lf 3457383))) (node (node (lf 95668720124038) (lf 15033221216) (lf 95668720124038) (lf 95668720124038)) (node (lf 42336231399437) (lf 765696606900404250) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074417) (lf 7453223277486374420500) (lf 132507192074417) (lf 132507192074417)) (lf 14228217940)))) (node (node (node (node (lf 1335429) (lf 112159514902604) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 8633941019886220738618) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 1130525563267301412) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 8781695095570539806740) (lf 2056439) (lf 2056439))) (node (node (lf 918820095354028164) (lf 1008892085283848220) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583834161) (lf 954875277900152908) (lf 7583834161) (lf 7583834161)) (node (lf 9076798001593970114710) (lf 1130534363252768862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248516) (lf 136351522422836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499771) (lf 8855491115348650704982) (lf 499771) (lf 499771)) (node (lf 123710025212121) (lf 7305658325498614562824) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293511) (lf 8560172049193664806954) (lf 3293511) (lf 3293511))) (node (node (lf 15101075613) (lf 128655343566906) (lf 15101075613) (lf 15101075613)) (node (lf 963883583311200390) (lf 1130531058946473992) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407546245347) (lf 7231790286609372577804) (lf 131407546245347) (lf 131407546245347)) (node (lf 3506547) (lf 8560289168072744091736) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 136348502524004) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915941000) (lf 1008908577824047162) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 101553901350691461298487312) (lf 1130511270018580522) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 7231916392896497319958) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 117659019165736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 8634085144969901506636) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 5682263782215928414216) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 8781505953182282924068) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 918833286070501428) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 1117024657037197402) (lf 105565935583390) (lf 105565935583390)) (node (lf 13134550210374361710628) (lf 7305703361494888349704) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473749) (lf 8781650074967428808752) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 123158993305676) (lf 15235063971) (lf 15235063971)) (node (lf 7046995977) (lf 1130534357749841932) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 738667310071709708) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 1237127) (lf 810733701679185948) (lf 1237127) (lf 1237127)) (node (lf 4093992973) (lf 8855355995265201438784) (lf 4093992973) (lf 4093992973)) (node (lf 12544308436063486509076) (lf 1130534360165761072) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905708437736) (lf 891795194960723990) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1812127763) (lf 8855355982071061905448) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 116554944168020) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 7010438362724686807048) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 8560054953404329705510) (lf 3260715) (lf 3260715))) (node (node (lf 1279055281468424204) (lf 963869283015376948) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 13356277955) (lf 1117024657037197412) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7453367386077380771848) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473761) (lf 972881979022901310) (lf 3473761) (lf 3473761))) (node (node (lf 92370051022980) (lf 14362116182) (lf 92370051022980) (lf 92370051022980)) (node (lf 113813212455107) (lf 1130494776001740822) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436039342) (lf 7231979437793722482700) (lf 131957436039342) (lf 131957436039342)) (lf 12080701492))) (node (node (node (lf 614411) (lf 8855274910680699322396) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1008911876090445888) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1130522267014070342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652382) (lf 7453340374375221149722) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5704687637) (lf 1053934678895804456) (lf 5704687637) (lf 5704687637)) (node (lf 33539064422427) (lf 9150666041026793046100) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 7969687068957837836296) (lf 6376087639) (lf 6376087639)) (node (lf 3277113) (lf 8560199068592405823526) (lf 3277113) (lf 3277113))) (node (node (lf 6375858207) (lf 1080962874132430900) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1130480481410842632) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161833) (lf 972852292208951304) (lf 7584161833) (lf 7584161833)) (node (lf 3457387) (lf 909835981749305414) (lf 3457387) (lf 3457387))) (node (node (lf 22542605918217) (lf 835684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 1130511268944838682) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 7453277320681902964756) (lf 132507124990128) (lf 132507124990128)) (lf 15033491552)))) (node (node (node (node (lf 1597575) (lf 116557293060180) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 918836584605384762) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198023) (lf 1130507971215212582) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 8191048005539336503318) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 1116978477548732444) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 9150539935839179931724) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882133) (lf 5682227753418909384712) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 765702101975515172) (lf 3244303) (lf 3244303))) (node (node (lf 963857191810515078) (lf 7527136372163099492404) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 1053965465221333082) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095064) (lf 8191102041038283653128) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 7969903260431649685546) (lf 3490121) (lf 3490121))) (node (node (lf 123158188507292) (lf 116561118134336) (lf 123158188507292) (lf 123158188507292)) (node (lf 4765294601) (lf 1130485979237498892) (lf 4765294601) (lf 4765294601)) (node (lf 131407411962059) (lf 7969660049559096819724) (lf 131407411962059) (lf 131407411962059)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1117024658043895920) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 1053944574500454458) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 1130522265135022122) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 8781442895090918227990) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 11275124776) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1080976068271964236) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 6493920521460625080328) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490077) (lf 891802891542118436) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 8855355988668131672116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1117015860944076896) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 8191147077034557440008) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 7969876249829001691198) (lf 3424599) (lf 3424599))) (node (node (lf 12013887651) (lf 131955086458956) (lf 12013887651) (lf 12013887651)) (node (lf 7047159817) (lf 1130494775867523092) (lf 7047159817) (lf 7047159817)) (node (lf 7584211047) (lf 7231871351402665394188) (lf 7584211047) (lf 7584211047)) (lf 3441023))) (node (node (node (lf 139273) (lf 112160655638556) (lf 139273) (lf 139273)) (node (lf 1351112876781551652) (lf 8265096213702441074752) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 121510599237829) (lf 138001460625470) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056427) (lf 909809593470238742) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 954855486825070632) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 1008922871609426004) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305045) (lf 675614716265152520) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 8781442903887011250214) (lf 3457325) (lf 3457325))) (node (node (lf 10537361549) (lf 1008905279020679220) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 9150666053121420951658) (lf 13624729795) (lf 13624729795)) (node (lf 7584161895) (lf 8560172030501967134728) (lf 7584161895) (lf 7584161895)) (node (lf 3391845) (lf 8781695118660283990078) (lf 3391845) (lf 3391845))) (node (node (lf 10846892702916925472774) (lf 136353804124246) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 927853687049044106) (lf 1130511268676403222) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856913457) (lf 5682272796012252938260) (lf 62129856913457) (lf 62129856913457)) (lf 1053941277911760948))) (node (node (node (lf 1663115) (lf 9150449837458353291292) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1116998268757950528) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 138002265931850) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 8191246166121964421146) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 9150666016837537234984) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 1080981565830021206) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162911) (lf 6493992579054663139336) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473723) (lf 7010555475006696325162) (lf 3473723) (lf 3473723))) (node (node (lf 1826975) (lf 1116991671688282164) (lf 1826975) (lf 1826975)) (node (lf 112163408068740) (lf 1130493675550572552) (lf 112163408068740) (lf 112163408068740)) (node (lf 16108036264) (lf 8191327221019652587528) (lf 16108036264) (lf 16108036264)) (node (lf 3309935) (lf 999907975236288582) (lf 3309935) (lf 3309935))) (node (node (lf 57727649128487) (lf 15704342630) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 137999044706330) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958547) (lf 7453340371076686266388) (lf 958547) (lf 958547)) (lf 1106022))))) (node (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 136355548954736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1130494776941264932) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 8560172037099036901396) (lf 679987) (lf 679987))) (node (node (lf 5167620109) (lf 954848889621086236) (lf 5167620109) (lf 5167620109)) (node (lf 12819226791) (lf 1116998268758032448) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 1130534361910591562) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 8191327230915257237530) (lf 3260675) (lf 3260675))) (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276699) (lf 9150593984532266614870) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926440472734) (lf 7969732104954111623176) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309887) (lf 7453340383171314171946) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 112162668904506) (lf 14966579351) (lf 14966579351)) (node (lf 6912925767) (lf 1130511267736879112) (lf 6912925767) (lf 6912925767)) (node (lf 61030076801099) (lf 5534689831825006821388) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457393) (lf 8560289158177139441734) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597587) (lf 1117010364392734806) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 8855392020763685584954) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040845519) (lf 1130522264866586662) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 747680006884605974) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 7822230227550390878248) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880040) (lf 112156897656908) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120901719) (lf 7010393326728413020168) (lf 8120901719) (lf 8120901719)) (node (lf 3162391) (lf 7453277329477995986980) (lf 3162391) (lf 3162391))) (node (node (lf 188425) (lf 864790091213045812) (lf 188425) (lf 188425)) (node (lf 4362592315) (lf 131948912345178) (lf 4362592315) (lf 4362592315)) (node (lf 15772442819) (lf 7305676339897124077576) (lf 15772442819) (lf 15772442819)) (node (lf 3490125) (lf 7969849220534656024624) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 12885737536) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 1130500272888872972) (lf 5973270537) (lf 5973270537)) (node (lf 9224444023324234301610) (lf 7453160222693544607756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 7084360458003596869660) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 9150666026733141884986) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 963886882651390098) (lf 1130511270421233712) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130775) (lf 8560145016600784257046) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 8855274917277769089064) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 9150666036628746534988) (lf 1482805) (lf 1482805)) (node (lf 136354006221012) (lf 666607517010395144) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227943) (lf 972867685371740196) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 954862083760619572) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575601) (lf 9150639026026098540640) (lf 12953575601) (lf 12953575601)) (node (lf 65428391780391) (lf 7453340364479616499720) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473755) (lf 7969885257028256448574) (lf 3473755) (lf 3473755))) (node (node (lf 55528894308389) (lf 14227898452) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 1103492969312894996) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 7969759128750899150860) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 810733703893778460))) (node (node (node (lf 756683911430455428) (lf 10469818396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719399) (lf 9150539929242110165056) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 1130534361105285182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 8191327228716233981974) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 1080956277062582312) (lf 14161207443) (lf 14161207443)) (node (lf 532521) (lf 1080980466318475348) (lf 532521) (lf 532521)) (node (lf 14832738461) (lf 6272586614173472079880) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 882796791798988838) (lf 3326257) (lf 3326257))) (node (node (lf 990878240020267148) (lf 1116991671688183860) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 137999850315814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161893) (lf 8191246156226359771144) (lf 7584161893) (lf 7584161893)) (node (lf 3359079) (lf 8560199085085080240196) (lf 3359079) (lf 3359079))) (node (node (lf 783718705347707014) (lf 16107044954) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 1130534358420930582) (lf 1679437) (lf 1679437)) (node (lf 1657386792259289136) (lf 7453178241490100633620) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 13691314252)))) (node (node (node (node (lf 1106053) (lf 1053944576715079738) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 8265006138411358617658) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 1130512369127571492) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 909808493958610964) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 85768618590236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 9150639008433912496192) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 138004682096720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248530) (lf 12080431156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126002723126591642) (lf 1117010363385938006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556818520) (lf 6272640657369000624136) (lf 193520556818520) (lf 193520556818520)) (node (lf 3547567) (lf 7305793452179133595690) (lf 3547567) (lf 3547567))) (node (node (lf 15101075615) (lf 123157785346106) (lf 15101075615) (lf 15101075615)) (node (lf 113263053914246) (lf 137997836746760) (lf 113263053914246) (lf 113263053914246)) (node (lf 1630363545429098538) (lf 6272559594774731063308) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 1044953867785797712) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 9060532324) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957412) (lf 1053944574500356154) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192781) (lf 1130500274902138922) (lf 62128917192781) (lf 62128917192781)) (node (lf 958549) (lf 7453250300183650320406) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 105564391079976) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1117004865827717196) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 630578719991365640) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 7231979450987862016036) (lf 3162395) (lf 3162395))) (node (node (lf 5972860937) (lf 9150449850652492824628) (lf 5972860937) (lf 5972860937)) (node (lf 106115691405471) (lf 136347495743578) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139018789) (lf 8560054936911655288840) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 891809488611885104) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 116561923440716) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 137998105182220) (lf 5436383241) (lf 5436383241)) (node (lf 15906726093) (lf 7453178237092054122508) (lf 15906726093) (lf 15906726093)) (lf 3441021))) (node (node (node (lf 319495) (lf 810733700873879580) (lf 319495) (lf 319495)) (node (lf 3288686605) (lf 8265060184905422045248) (lf 3288686605) (lf 3288686605)) (node (lf 12544308436063486623764) (lf 1130522265537675312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121032793) (lf 882787995705966614) (lf 8121032793) (lf 8121032793))) (node (node (lf 1450129) (lf 8265060171711282511912) (lf 1450129) (lf 1450129)) (node (lf 4094074901) (lf 8634040113371674230868) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 8781650068370359042084) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 9150539922645040398388) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 136347495743588) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 8560145008904202862600) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375457) (lf 7969903271426765963326) (lf 3375457) (lf 3375457))) (node (node (lf 99517145063557) (lf 136353669906516) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 1130534358286712852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436268718) (lf 792710505600253964) (lf 131957436268718) (lf 131957436268718)) (lf 1116978478555529244))) (node (node (node (lf 106507) (lf 7084387479601361141788) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 8634040102376557953088) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (node (lf 7986864191) (lf 7453232287984164061210) (lf 7986864191) (lf 7986864191))) (node (node (lf 46732801122323) (lf 92365822656552) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 1117009263874326612) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 7305604282303086018568) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 7969885243834116915238) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 9150593965840568942644) (lf 6375596059) (lf 6375596059)) (node (lf 6778626117) (lf 138001997799494) (lf 6778626117) (lf 6778626117)) (node (lf 7047258153) (lf 8191264170624869285896) (lf 7047258153) (lf 7047258153)) (node (lf 3359083) (lf 1071964470836330564) (lf 3359083) (lf 3359083))) (node (node (lf 1384489) (lf 128657893703776) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1130496975293464602) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856689) (lf 7453232284685629177876) (lf 132507057856689) (lf 132507057856689)) (lf 14362402902)))) (node (node (node (node (lf 1597573) (lf 112159246549068) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 8855301948771138011194) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 1130534359360454692) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 6272586621870053474326) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 8634085118581622439964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703057) (lf 954875278034370636) (lf 7583703057) (lf 7583703057)) (node (lf 1777753) (lf 1130534363923857512) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 8781397866791225835556) (lf 3260685) (lf 3260685))) (node (node (lf 5838659603) (lf 7084387492795500675124) (lf 5838659603) (lf 5838659603)) (node (lf 4094124061) (lf 9150639020528540401750) (lf 4094124061) (lf 4094124061)) (node (lf 15101321437) (lf 7453232278088559411208) (lf 15101321437) (lf 15101321437)) (node (lf 3408201) (lf 7453376411968333201450) (lf 3408201) (lf 3408201))) (node (node (lf 15101075601) (lf 131953878499386) (lf 15101075601) (lf 15101075601)) (node (lf 5436399685) (lf 1130534357481406472) (lf 5436399685) (lf 5436399685)) (node (lf 131407546245323) (lf 7305577262904345001996) (lf 131407546245323) (lf 131407546245323)) (node (lf 3252619) (lf 8781650096957661364312) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 128649974824967) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8634085135074296856634) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 7453277321781414592534) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 11275026472) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 9150593979034708475980) (lf 3959840803) (lf 3959840803)) (node (lf 794713) (lf 6051198663690790535176) (lf 794713) (lf 794713)) (node (lf 3293467) (lf 7305793448880598712356) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 918833286741590068) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 123152148234336) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678058756990325784612) (lf 7453277314084833198088) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490133) (lf 7305793463174249873470) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 13691027532) (lf 11476983971) (lf 11476983971)) (node (lf 7047159889) (lf 1130485979774369812) (lf 7047159889) (lf 7047159889)) (node (lf 62129856929895) (lf 7969732107153134878732) (lf 62129856929895) (lf 62129856929895)) (lf 3359103))) (node (node (node (lf 1368199) (lf 8633886960198017777692) (lf 1368199) (lf 1368199)) (node (lf 4094042149) (lf 9150503900445091135552) (lf 4094042149) (lf 4094042149)) (node (lf 121510599237843) (lf 1130511271360757822) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905708437720) (lf 7969885235038023893014) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3422773267) (lf 954855486019764264) (lf 3422773267) (lf 3422773267)) (node (lf 134152566751396) (lf 1053958868151517268) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224209946) (lf 7231799291609604079624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 7453277330577507614758) (lf 3309867) (lf 3309867))) (node (node (lf 10478020865789331144716) (lf 8634040095779488186420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 1080992560946430054) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 882780299124572168) (lf 7047274597) (lf 7047274597)) (node (lf 3490145) (lf 1044939574134571070) (lf 3490145) (lf 3490145))) (node (node (lf 810740302977712260) (lf 14362132566) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 129206509478091) (lf 1130496975025029142) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344681134) (lf 7453340366678639755276) (lf 131407344681134) (lf 131407344681134)) (lf 12080734260))) (node (node (node (lf 1155211) (lf 7822284264148849655836) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 105559827890240) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1130525565549002822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652350) (lf 8191210137324945391642) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46732801187861) (lf 1080956277062680616) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 117654455795798) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087583) (lf 8559982879317617229832) (lf 6376087583) (lf 6376087583)) (node (lf 3326265) (lf 972868784883367974) (lf 3326265) (lf 3326265))) (node (node (lf 1302683) (lf 1116991671688265780) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1130484879457419272) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032745) (lf 999873890375827464) (lf 8121032745) (lf 8121032745)) (node (lf 3506539) (lf 8191264204709729747014) (lf 3506539) (lf 3506539))) (node (node (lf 57727112241189) (lf 15704342628) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1130512368456482842) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124957360) (lf 792714903646765076) (lf 132507124957360) (lf 132507124957360)) (lf 15033524320)))) (node (node (node (node (lf 1204363) (lf 116557293076564) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 8633995063081749282874) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972619) (lf 1130511269750145062) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 7453223278585886048278) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 1053928081826037788) (lf 1433745) (lf 1433745)) (node (lf 106114751733905) (lf 963882476483821644) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973401685) (lf 6051162634893771505672) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 7969759141945038684196) (lf 3260687) (lf 3260687))) (node (node (lf 117657878806662) (lf 7822284277342989189172) (lf 117657878806662) (lf 117657878806662)) (node (lf 499765) (lf 1080987063388209242) (lf 499765) (lf 499765)) (node (lf 6913040483) (lf 8560036922513145774088) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 8560262121186212380714) (lf 3195211) (lf 3195211))) (node (node (lf 123158188507280) (lf 117660629778496) (lf 123158188507280) (lf 123158188507280)) (node (lf 5973352519) (lf 1130488178260787212) (lf 5973352519) (lf 5973352519)) (node (lf 131407411962027) (lf 8191020978444014092300) (lf 131407411962027) (lf 131407411962027)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 6641584557038233780252) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 1080966172667330618) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430150867) (lf 1130525563669954602) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 7305766419586253045782) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 128654135607336) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1117004865827799116) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 7010429355525432049672) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522845) (lf 7969885242734605287460) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 9150503893848021368884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592317) (lf 1053965465221382240) (lf 4362592317) (lf 4362592317)) (node (lf 61029942616103) (lf 8560081958509419560968) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 8560172060188781084734) (lf 3490135) (lf 3490135))) (node (node (lf 15235113123) (lf 136353133035596) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098593296452) (lf 1130496974890811412) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7449960551) (lf 7453232280287582666764) (lf 7449960551) (lf 7449960551)) (lf 3473791))) (node (node (node (lf 2751602697) (lf 116558702215196) (lf 2751602697) (lf 2751602697)) (node (lf 1351112876378849292) (lf 954868680830386240) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 121510599237781) (lf 972881980969123902) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 972859988790345750) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 9150548923247225389096) (lf 12013707411) (lf 12013707411)) (node (lf 532533) (lf 8634085149367948017748) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 7969669054559328321544) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7231979452087373643814) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230805) (lf 98962758123572) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 137997837049864) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 8781532959386884407304) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 891820483728162884) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 15033172058) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1130512368188047382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856716849) (lf 7010438369321756573716) (lf 62129856716849) (lf 62129856716849)) (lf 12482723847))) (node (node (node (lf 1155085) (lf 918820091930968092) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 8855446067257749012544) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1130522267282505802) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 909811792493494298) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 102266661453876) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051498) (lf 1117010363385856086) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123160269340878) (lf 7231862342004387381256) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522875) (lf 7453277332776530870314) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 8855491096656953032756) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 1130494775062216712) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644907176) (lf 8560262102494514708488) (lf 16644907176) (lf 16644907176)) (node (lf 3342703) (lf 1044943972181082182) (lf 3342703) (lf 3342703))) (node (node (lf 2751782921) (lf 16107044966) (lf 2751782921) (lf 2751782921)) (node (lf 1062962225558880396) (lf 1130522264061280282) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 7305793440084505690132) (lf 974947) (lf 974947)) (lf 15704580202))))) (node (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 7527136375461634375738) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1130496975964553252) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 891794095449096212) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000833945388945089052676) (lf 8634031075386093895708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1053947873035337792) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 138003205521488) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 8560262112390119358490) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283269) (lf 12080332852) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078634) (lf 117654590095446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122609909481630) (lf 8191093033839028895752) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 7969849217236121141290) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 1130512367248523272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 8781650087062056714310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 6711623691) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 9150539925943575281722) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978770998051014) (lf 1130525563401519142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056518695862450) (lf 6494019608349008805910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 810740297943646248) (lf 1302663) (lf 1302663)) (node (lf 1080961229026295952) (lf 112157031874636) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510288981) (lf 7231754255613330292744) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 792723699739787300) (lf 3227927) (lf 3227927))) (node (node (lf 5972877321) (lf 864790091347263540) (lf 5972877321) (lf 5972877321)) (node (lf 4228341791) (lf 136347495727194) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 7453250292487068925960) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 7305793455477668479024) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 128655746220096) (lf 2886000675) (lf 2886000675)) (node (lf 7047012361) (lf 1130507969470382092) (lf 7047012361) (lf 7047012361)) (node (lf 9224435015574619766954) (lf 675616915288408076) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375485))) (node (node (node (lf 13221798021) (lf 7527082315773431414812) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 7822338327135587500096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 16645021910) (lf 8781505945485701529622) (lf 16645021910) (lf 16645021910))) (node (node (lf 11879456909) (lf 7822338313941447966760) (lf 11879456909) (lf 11879456909)) (node (lf 3557187605) (lf 963886874530332756) (lf 3557187605) (lf 3557187605)) (node (lf 136354476007638) (lf 7969660047360073564168) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260711) (lf 999889283538616356) (lf 3260711) (lf 3260711))) (node (node (lf 837756402579759242) (lf 954862083894837300) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953567408) (lf 9150666047623862812768) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 855758701360300040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 8560181067388035842110) (lf 3490139) (lf 3490139))) (node (node (lf 6778429477) (lf 14227914836) (lf 6778429477) (lf 6778429477)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090831) (lf 8560054939110678544396) (lf 132507192090831) (lf 132507192090831)) (lf 10470088732))) (node (node (node (lf 92368171745412) (lf 128653330300956) (lf 92368171745412) (lf 92368171745412)) (node (lf 4228259887) (lf 963875879414054976) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1130512371275055172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941725) (lf 8560262110191096102934) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 1008898682353614888) (lf 12013756563) (lf 12013756563)) (node (lf 991297) (lf 1117009263874310228) (lf 991297) (lf 991297)) (node (lf 1008927826794610844) (lf 6493947543058389352456) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391797) (lf 7969876236634862157862) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1008905279289163828) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 138000118751274) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 8560181037701221892104) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408231) (lf 972885277557784644) (lf 3408231) (lf 3408231))) (node (node (lf 92370185240710) (lf 16643981402) (lf 92370185240710) (lf 92370185240710)) (node (lf 44535388921925) (lf 1130493676758532122) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107241) (lf 7231862348601457147924) (lf 132507192107241) (lf 132507192107241)) (lf 13691347020)))) (node (node (node (node (lf 1138821) (lf 105559827677191) (lf 1138821) (lf 1138821)) (node (lf 3288670217) (lf 864793389747929146) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 1130514568150859812) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1044916484390387732) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 1053928081825939484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288670225) (lf 9150666030031676768320) (lf 3288670225) (lf 3288670225)) (node (lf 9076770979996205891734) (lf 1130525566756962392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 7453232293481722200100) (lf 3383707) (lf 3383707))) (node (node (lf 954862087049461892) (lf 128654940913716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575931) (lf 1053959967663243350) (lf 4362575931) (lf 4362575931)) (node (lf 193520556818512) (lf 6494001586253917896712) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211591) (lf 7453367404769078444074) (lf 3211591) (lf 3211591))) (node (node (lf 12953297041) (lf 12483067962) (lf 12953297041) (lf 12953297041)) (node (lf 117661100425350) (lf 1130522262853320712) (lf 117661100425350) (lf 117661100425350)) (node (lf 1630363545428901930) (lf 6493920523659648335884) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391859) (lf 1044957166320730192) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 128651921014884) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1080966172667232314) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096337) (lf 855777395541000234) (lf 7584096337) (lf 7584096337)) (node (lf 958517) (lf 765694405394120726) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 112161460944936) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 1008918473428697164) (lf 3959857203) (lf 3959857203)) (node (lf 729173) (lf 7969624018563054534664) (lf 729173) (lf 729173)) (node (lf 3195163) (lf 7453340379872779288612) (lf 3195163) (lf 3195163))) (node (node (lf 729109) (lf 7822338320538517733428) (lf 729109) (lf 729109)) (node (lf 864796144299262110) (lf 1080992560946430042) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604255219359170628) (lf 8781415865796572561416) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391829) (lf 8191264192615101841456) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 117661435084876) (lf 11476967587) (lf 11476967587)) (node (lf 7047159877) (lf 1130522263121756172) (lf 7047159877) (lf 7047159877)) (node (lf 16175177933) (lf 7010501415318493364236) (lf 16175177933) (lf 16175177933)) (lf 3473789))) (node (node (node (lf 581639) (lf 8264952078723155656732) (lf 581639) (lf 581639)) (node (lf 4093992997) (lf 918839883811356736) (lf 4093992997) (lf 4093992997)) (node (lf 102762974708232082422267924) (lf 1130525564072607792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164312) (lf 7969876227838769135638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 918826689671823400) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 8855401042256591503444) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 6272568599774962565128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 6494019617145101828134) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 963869282344288308) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 1080992560946430052) (lf 5570650179) (lf 5570650179)) (node (lf 1908841) (lf 8781505937789120135176) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 8191264200311683235902) (lf 3408225) (lf 3408225))) (node (node (lf 810740302977712260) (lf 14362034262) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99740291233317385855918090) (lf 1130488178931875862) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317913600174) (lf 7969786150348663422988) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 810740300963545128))) (node (node (node (lf 221195) (lf 837755299309240348) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 8855401031261475225664) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 1130514570432561222) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986733119) (lf 7453250302382673575962) (lf 7986733119) (lf 7986733119))) (node (node (lf 3557007381) (lf 1080956277062664232) (lf 3557007381) (lf 3557007381)) (node (lf 34638710399019) (lf 8855491114249139077204) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690034719) (lf 7453178234893030866952) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178809) (lf 909818389563260966) (lf 3178809) (lf 3178809))) (node (node (lf 4228112407) (lf 98962892423220) (lf 4228112407) (lf 4228112407)) (node (lf 6778691653) (lf 16845283408) (lf 6778691653) (lf 6778691653)) (node (lf 8121098345) (lf 8560199052099731406856) (lf 8121098345) (lf 8121098345)) (node (lf 3391851) (lf 8560262135479863541828) (lf 3391851) (lf 3391851))) (node (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104516) (lf 1130500273828397082) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124990184) (lf 6494019607249497178132) (lf 132507124990184) (lf 132507124990184)) (lf 14362435670)))) (node (node (node (node (lf 1204359) (lf 1117004866834595916) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 9150449853951027707962) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 1130496976098770982) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7010456384819777716246) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 85768752889884) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 8634031101774372962380) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348821) (lf 5460866824533992112136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 837768492777685044) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 9150666042126304673878) (lf 4362575925) (lf 4362575925)) (node (lf 15101321433) (lf 747672310303211528) (lf 15101321433) (lf 15101321433)) (node (lf 3424585) (lf 891806190077001770) (lf 3424585) (lf 3424585))) (node (node (lf 105563720745104) (lf 136351925076026) (lf 105563720745104) (lf 105563720745104)) (node (lf 5973270597) (lf 1103463281961631756) (lf 5973270597) (lf 5973270597)) (node (lf 131407546245291) (lf 7453151215494289850380) (lf 131407546245291) (lf 131407546245291)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 128651921014886) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 8855446063959214129210) (lf 7181033515) (lf 7181033515)) (node (lf 5839167571) (lf 1130514568553513002) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 792716003158392854) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 123156577386536) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 112157031956556) (lf 3959840787) (lf 3959840787)) (node (lf 8120967257) (lf 6124985639985762959368) (lf 8120967257) (lf 8120967257)) (node (lf 3326235) (lf 882795692287361060) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 918833286875807796) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935485086) (lf 1053965465221365856) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134604253569890156580) (lf 792708306576998408) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539285) (lf 7453367415764194721854) (lf 3539285) (lf 3539285))) (node (node (lf 12013854883) (lf 13691043916) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 1130488178797658132) (lf 5973352457) (lf 5973352457)) (node (lf 7584211051) (lf 8191093036038052151308) (lf 7584211051) (lf 7584211051)) (lf 3383707))) (node (node (node (lf 1630343) (lf 9150395794262824747036) (lf 1630343) (lf 1630343)) (node (lf 3288637453) (lf 7896161332227578953792) (lf 3288637453) (lf 3288637453)) (node (lf 119311307530389) (lf 1130512370872401982) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521933528) (lf 8191246163922941165590) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5570256915) (lf 8265096200508301541416) (lf 5570256915) (lf 5570256915)) (node (lf 134152566751380) (lf 1117009263874228308) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 7969786164642314584102) (lf 3375405) (lf 3375405))) (node (node (lf 1279055281468375052) (lf 8855401024664405458996) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14161584323) (lf 1117021358502264934) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 7969876220142187741192) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 1071961172301447230) (lf 3514795) (lf 3514795))) (node (node (lf 98967120789636) (lf 128657222615126) (lf 98967120789636) (lf 98967120789636)) (node (lf 129206375243971) (lf 1130500273559961622) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 8781505939988143390732) (lf 1974385) (lf 1974385)) (lf 954862086109429812))) (node (node (node (lf 1269899) (lf 864776896402423836) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1053947873035239488) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 1130531063107223622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640521278) (lf 7453367395972985421850) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801122309) (lf 1116985074618515496) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115739) (lf 117654590013526) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 6125057697579801018376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 8560262118987189125158) (lf 3359035) (lf 3359035))) (node (node (lf 1302679) (lf 1053941275965571124) (lf 1302679) (lf 1302679)) (node (lf 116561924366530) (lf 1130485978969063432) (lf 116561924366530) (lf 116561924366530)) (node (lf 136905372803241) (lf 1044909887320621064) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244399) (lf 8781560015069509140550) (lf 3244399) (lf 3244399))) (node (node (lf 3288670247) (lf 16107044964) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1103492969715548186) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 8781442893991406600212) (lf 132506990739632) (lf 132506990739632)) (lf 1106020)))) (node (node (node (node (lf 1335435) (lf 1008923973335646294) (lf 1335435) (lf 1335435)) (node (lf 128104984289447) (lf 9150503897146556252218) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040714443) (lf 1130512369261789222) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 6272640665065582018582) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 1116978477548748828) (lf 1695889) (lf 1695889)) (node (lf 132504104607913) (lf 963882477154910284) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288983) (lf 6124949611188743929864) (lf 6510288983) (lf 6510288983)) (node (lf 3293455) (lf 8560054952304818077732) (lf 3293455) (lf 3293455))) (node (node (lf 117658348609670) (lf 7896071253637961613364) (lf 117658348609670) (lf 117658348609670)) (node (lf 4094074909) (lf 1117015860944044122) (lf 4094074909) (lf 4094074909)) (node (lf 7181475939) (lf 8781397851398063046664) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 8781650071668893925418) (lf 3342667) (lf 3342667))) (node (node (lf 123158188490896) (lf 12885639232) (lf 123158188490896) (lf 123158188490896)) (node (lf 7047094343) (lf 1130493675819008012) (lf 7047094343) (lf 7047094343)) (node (lf 131407411765419) (lf 8559955859918876213260) (lf 131407411765419) (lf 131407411765419)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 1116994970223165498) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 1130531061228175402) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 7453340372176197894166) (lf 974951) (lf 974951))) (node (node (lf 5435957257) (lf 131952670539816) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 1080976068271980620) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 7231790284410349322248) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227941) (lf 8191246171619522560036) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 7896161325630509187124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 1080987063388258400) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 8781442887394336833544) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 8781532989073698357310) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 12101532535097922191368) (lf 1130500273425743892) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7449960527) (lf 747674509326467084) (lf 7449960527) (lf 7449960527)) (lf 3506559))) (node (node (node (lf 335881) (lf 117658213859356) (lf 335881) (lf 335881)) (node (lf 1351112876781502476) (lf 954868680964603968) (lf 1351112876781502476) (lf 1351112876781502476)) (node (lf 119311307415701) (lf 1130522266477199422) (lf 119311307415701) (lf 119311307415701)) (node (lf 25502318652) (lf 999881586957221910) (lf 25502318652) (lf 25502318652))) (node (node (lf 14161191059) (lf 92365688356904) (lf 14161191059) (lf 14161191059)) (node (lf 8120705077) (lf 9150593983432754987092) (lf 8120705077) (lf 8120705077)) (node (lf 15101304989) (lf 8191029983444245594120) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 7453340380972290916390) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 98962892341300) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 137998105485324) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 7453376393276635529224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 7969885260326791331908) (lf 3457381) (lf 3457381))) (node (node (lf 10847144907794660253702) (lf 819290) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1053955576194228362) (lf 1130514567211335702) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1657386792662138960) (lf 7305586274501646270484) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12483387450))) (node (node (node (lf 1140957189) (lf 918820092736274460) (lf 1140957189) (lf 1140957189)) (node (lf 11745452199) (lf 105559962189888) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 999910175803162698) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 7969903251635556663322) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455804051482) (lf 1008923970986836054) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1008928926440472734) (lf 7305649318299359805448) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211583) (lf 7969786166841337839658) (lf 3211583) (lf 3211583))) (node (node (lf 12819095707) (lf 9150639001836842729524) (lf 12819095707) (lf 12819095707)) (node (lf 116561924366468) (lf 1130496974085505032) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355549880488) (lf 8781623031379431981064) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375473) (lf 8191327255104513048646) (lf 3375473) (lf 3375473))) (node (node (lf 7046766631) (lf 16643981414) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097464460) (lf 1130525562596212762) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 7453367392674450538516) (lf 974931) (lf 974931)) (lf 15704612970))))) (node (node (node (node (node (lf 548899) (lf 102263641817146) (lf 548899) (lf 548899)) (node (lf 2751766537) (lf 7822284280641524072506) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 1130500274499485732) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 7969885233938512265236) (lf 2023669) (lf 2023669))) (node (node (lf 112710479126669) (lf 9150539909450900865052) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 1080969471202213952) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 138003608223824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 123157382692916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 1053959967663226966) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 8560145027595900534826) (lf 3408193) (lf 3408193))) (node (node (lf 12953313437) (lf 117660227125306) (lf 12953313437) (lf 12953313437)) (node (lf 118211393151171) (lf 1103492968507588616) (lf 118211393151171) (lf 118211393151171)) (node (lf 58830516477995) (lf 6051198665889813790732) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506545) (lf 999910174259544138) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7158066364012550996100) (lf 128649974726663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 102261293006906) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223437) (lf 1130531060959739942) (lf 6510223437) (lf 6510223437)) (node (lf 991349) (lf 7010528442413815775254) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 810740298748952616) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 1053954470105006156) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769429) (lf 7305541231908302716936) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 729111) (lf 8633941016587685855284) (lf 729111) (lf 729111)) (node (lf 11732417495893935505438) (lf 128649974825050) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128658095751330) (lf 765686708812726280) (lf 128658095751330) (lf 128658095751330)) (node (lf 3244369) (lf 882802289357127728) (lf 3244369) (lf 3244369))) (node (node (lf 3422904355) (lf 131954281152576) (lf 3422904355) (lf 3422904355)) (node (lf 5973352517) (lf 1130512367516958732) (lf 5973352517) (lf 5973352517)) (node (lf 9224444022773874507946) (lf 7969669056758351577100) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3391869))) (node (node (node (lf 73735) (lf 7822230220953321111580) (lf 73735) (lf 73735)) (node (lf 3288686629) (lf 7896125303430559924288) (lf 3288686629) (lf 3288686629)) (node (lf 46734814781461) (lf 1130514568956166192) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 7896125290236420390952) (lf 1187977) (lf 1187977)) (node (lf 33538661834773) (lf 8265105231896812109908) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354476007636) (lf 8191020976244990836744) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 8560262117887677497380) (lf 3309863) (lf 3309863))) (node (node (lf 837755303000948874) (lf 8634031088580233429044) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1597507) (lf 128649974825060) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7969849198544423469064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211615) (lf 8781541996272953114686) (lf 3211615) (lf 3211615))) (node (node (lf 88255274414891845003001860) (lf 128657088397396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979607107) (lf 137998642053140) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090799) (lf 7010555458514021908492) (lf 132507192090799) (lf 132507192090799)) (lf 10470121500))) (node (node (node (lf 92368641532038) (lf 131951865233436) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449485359) (lf 8265105220901695832128) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 138001863278660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 137455329968348) (lf 8781650060673777647638) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14161240211) (lf 8634085125178692206632) (lf 14161240211) (lf 14161240211)) (node (lf 991273) (lf 1053958868151615572) (lf 991273) (lf 991273)) (node (lf 1826911) (lf 7010456377123196321800) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 7453376409769309945894) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 1008905279423381556) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 138000521404464) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121032805) (lf 909801896888844296) (lf 8121032805) (lf 8121032805)) (node (lf 3424615) (lf 999906875724660804) (lf 3424615) (lf 3424615))) (node (node (lf 95668787273862) (lf 15033204832) (lf 95668787273862) (lf 95668787273862)) (node (lf 44535388921869) (lf 1130494776270176282) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 7305649324896429572116) (lf 132507192107185) (lf 132507192107185)) (lf 14228185172)))) (node (node (node (node (lf 1204357) (lf 954875280248963148) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 864793389882146874) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 137999715794980) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8191327227616722354196) (lf 2007219) (lf 2007219))) (node (node (lf 918820095555379338) (lf 1008892085149630492) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7583703081) (lf 8265096220299510841420) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061472918) (lf 1130534362850115672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 8191102056431446442020) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957683957892) (lf 131953475846196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 1117010363385954390) (lf 4094124085) (lf 4094124085)) (node (lf 193520556769360) (lf 7231871349203642138632) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227975) (lf 882798990822244394) (lf 3227975) (lf 3227975))) (node (node (lf 15100780689) (lf 12483084346) (lf 15100780689) (lf 15100780689)) (node (lf 117661570228358) (lf 1130525561388253192) (lf 117661570228358) (lf 117661570228358)) (node (lf 1630361895557480490) (lf 7010429357724455305228) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424627) (lf 1071978764487606352) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 131950455947364) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957384) (lf 1116994970223067194) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223377) (lf 1130507971483648042) (lf 6510223377) (lf 6510223377)) (node (lf 2040053) (lf 7969759134248457289750) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 116559507521576) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 1008918473562914892) (lf 3557187619) (lf 3557187619)) (node (lf 8120901717) (lf 5534689829625983565832) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 7969849213937586257956) (lf 3244315) (lf 3244315))) (node (node (lf 729097) (lf 7896125296833490157620) (lf 729097) (lf 729097)) (node (lf 105565935583406) (lf 1117021358502264922) (lf 105565935583406) (lf 105565935583406)) (node (lf 13134604255219359170596) (lf 7231916385199915925512) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424597) (lf 972874282441506864) (lf 3424597) (lf 3424597))) (node (node (lf 12013838499) (lf 13690945612) (lf 12013838499) (lf 12013838499)) (node (lf 5973254153) (lf 1130525561656688652) (lf 5973254153) (lf 5973254153)) (node (lf 131957302051020) (lf 7453223273088327909388) (lf 131957302051020) (lf 131957302051020)) (lf 3506557))) (node (node (node (lf 1122439) (lf 810733701544968220) (lf 1122439) (lf 1122439)) (node (lf 2885984269) (lf 8633995066380284166208) (lf 2885984269) (lf 2885984269)) (node (lf 12544308434414017740820) (lf 1130531061630828592) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775456473) (lf 8560172038198548529174) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812111379) (lf 8633995053186144632872) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 9150548947436481200212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558297154224275530) (lf 6493929528659879837704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 7453250308979743342630) (lf 3244331) (lf 3244331))) (node (node (lf 1279055281468424212) (lf 8265105214304626065460) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 6644392003) (lf 1117021358502264932) (lf 6644392003) (lf 6644392003)) (node (lf 62129454243941) (lf 7305793433487435923464) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440993) (lf 8560199081786545356862) (lf 3440993) (lf 3440993))) (node (node (lf 98967322140834) (lf 123159664394326) (lf 98967322140834) (lf 98967322140834)) (node (lf 99740291233317385788735498) (lf 1130493676490096662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913600174) (lf 8560081960708442816524) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 11275395112))) (node (node (node (lf 352267) (lf 8633913981795782049820) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 9150548936441364922432) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 138001997496390) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449862207) (lf 7453277323980437848090) (lf 7449862207) (lf 7449862207))) (node (node (lf 5704491029) (lf 1116985074618499112) (lf 5704491029) (lf 5704491029)) (node (lf 34638710399003) (lf 9150639019429028773972) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338135) (lf 693629114774667272) (lf 6510338135) (lf 6510338135)) (node (lf 3227961) (lf 7969903258232626429990) (lf 3227961) (lf 3227961))) (node (node (lf 6375596055) (lf 1053941275965554740) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 138003608412254) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642281) (lf 8781559980984648679432) (lf 66528037642281) (lf 66528037642281)) (node (lf 3441003) (lf 8781695121958818873412) (lf 3441003) (lf 3441003))) (node (node (lf 2751782949) (lf 136354475212896) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 1130507970409906202) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085498367919587504) (lf 7453250299084138692628) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1138778)))) (node (node (node (node (lf 1335431) (lf 1008922873824018516) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 7822338323837052616762) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 1130500274633703462) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7453178242589612261398) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 1053928081826021404) (lf 1187975) (lf 1187975)) (node (lf 106114751783081) (lf 8855392030659290234956) (lf 106114751783081) (lf 106114751783081)) (node (lf 5973401685) (lf 5534653800828964536328) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 837768493582991412) (lf 86871553228934) (lf 86871553228934)) (node (lf 532541) (lf 123152013983834) (lf 532541) (lf 532541)) (node (lf 15101305049) (lf 7969741112153366380552) (lf 15101305049) (lf 15101305049)) (node (lf 3457353) (lf 909820588586516522) (lf 3457353) (lf 3457353))) (node (node (lf 123155906789520) (lf 112163071557696) (lf 123155906789520) (lf 123155906789520)) (node (lf 7047012421) (lf 1130484879725854732) (lf 7047012421) (lf 7047012421)) (node (lf 130307900334283) (lf 666609716033650700) (lf 130307900334283) (lf 130307900334283)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 136348502524006) (lf 11074084997) (lf 11074084997)) (node (lf 7181131819) (lf 1116994970223149114) (lf 7181131819) (lf 7181131819)) (node (lf 6107603027) (lf 138000118448170) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 7969786155846221561878) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 11275108392) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1053954470105088076) (lf 12550840499) (lf 12550840499)) (node (lf 991321) (lf 6272559592575707807752) (lf 991321) (lf 991321)) (node (lf 3440925) (lf 8781532974780047196196) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 8633995059783214399540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844126878) (lf 1080987063388242016) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604255219358924836) (lf 7969786148149640167432) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3359063) (lf 882809985938522174) (lf 3359063) (lf 3359063))) (node (node (lf 15235080355) (lf 128656551526476) (lf 15235080355) (lf 15235080355)) (node (lf 7047094281) (lf 1130493676355878932) (lf 7047094281) (lf 7047094281)) (node (lf 62129856929839) (lf 8560027917512914272268) (lf 62129856929839) (lf 62129856929839)) (lf 3408255))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 4093943821) (lf 954868680159297600) (lf 4093943821) (lf 4093943821)) (node (lf 121510330785989) (lf 1130514569895690302) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905574121688) (lf 8560181045397803286550) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10134659219) (lf 954855486690852904) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1008922871475208276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765570287405265141786) (lf 7453160220494521352200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391789) (lf 8560081975002093977638) (lf 3391789) (lf 3391789))) (node (node (lf 10537361557) (lf 9150548929844295155764) (lf 10537361557) (lf 10537361557)) (node (lf 15235326147) (lf 1117024657037197414) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 8191237149027105013768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375461) (lf 8560262132181328658494) (lf 3375461) (lf 3375461))) (node (node (lf 98967322140804) (lf 131955757547606) (lf 98967322140804) (lf 98967322140804)) (node (lf 129206509461699) (lf 1130507970141470742) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856913489) (lf 909804095912099852) (lf 62129856913489) (lf 62129856913489)) (lf 963869285364187188))) (node (node (node (lf 1400971) (lf 8633941003393546321948) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1080969471202115648) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 1130534361642156102) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014103650366) (lf 7453376403172240179226) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 83418980840616371454885892) (lf 8855491090059883266088) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576050203) (lf 1053959967663145046) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 6272631650169745866760) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391803) (lf 8781695105466144456742) (lf 3391803) (lf 3391803))) (node (node (lf 1564831) (lf 1080962874132447284) (lf 1564831) (lf 1564831)) (node (lf 954875284410613892) (lf 1130488177992351752) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644964585) (lf 1071931485487497224) (lf 16644964585) (lf 16644964585)) (node (lf 3285391) (lf 972886377069412422) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663433) (lf 16643981412) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 1130514567479771162) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974965) (lf 7231979442191768993812) (lf 974965) (lf 974965)) (lf 1138788)))) (node (node (node (node (lf 1597579) (lf 117656804687958) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 8265096210403906191418) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 1130514568285077542) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7231871356900223533078) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 98967321215016) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 963882477289128012) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288983) (lf 6272523563778688778248) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 7010555471708161441828) (lf 3326223) (lf 3326223))) (node (node (lf 1543675913) (lf 864790090541957172) (lf 1543675913) (lf 1543675913)) (node (lf 499741) (lf 6845923418) (lf 499741) (lf 499741)) (node (lf 7181492323) (lf 6494019600652427411464) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 7231979457584931782704) (lf 3391821) (lf 3391821))) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 1130494775330652172) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234498250) (lf 8781316788803793485836) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 756690506016423964) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 8855491099955487916090) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 1130534359763107882) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 7969849206241004863510) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 136350717116456) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1117004865827815500) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930389) (lf 7305577260705321746440) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 909817290051633188) (lf 3162407) (lf 3162407))) (node (node (lf 102815008792731) (lf 954862083089530932) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575921) (lf 1117015860944093280) (lf 4362575921) (lf 4362575921)) (node (lf 61029808365607) (lf 7231979435594699227144) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391835) (lf 7453376422963449479230) (lf 3391835) (lf 3391835))) (node (node (lf 3557105701) (lf 14227816532) (lf 3557105701) (lf 3557105701)) (node (lf 12101532535098593280008) (lf 1130507970007253012) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7449960495) (lf 7010528436916257636364) (lf 7449960495) (lf 7449960495)) (lf 3539327))) (node (node (node (lf 756683911430455428) (lf 123155772080156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 8634031095177303195712) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1130525565012131902) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 1044917583902015510) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 92365822574632) (lf 10403111059) (lf 10403111059)) (node (lf 434217) (lf 116555078467668) (lf 434217) (lf 434217)) (node (lf 14832804045) (lf 8559964864919107715080) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 7969849215037097885734) (lf 3244337) (lf 3244337))) (node (node (lf 14832345237) (lf 1053941275965472820) (lf 14832345237) (lf 14832345237)) (node (lf 14161633475) (lf 137999045009434) (lf 14161633475) (lf 14161633475)) (node (lf 7047274537) (lf 891787498379329544) (lf 7047274537) (lf 7047274537)) (node (lf 3506533) (lf 8191246189211708604484) (lf 3506533) (lf 3506533))) (node (node (lf 10847144907794593103878) (lf 835674) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053954476615417994) (lf 137998776270870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1657386792662138928) (lf 675621313334919188) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12886007872))) (node (node (node (lf 1946296333) (lf 8633995046589074866204) (lf 1946296333) (lf 1946296333)) (node (lf 12819226795) (lf 1053947873035321408) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 1130525565817438282) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 8191264180520473935898) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626117) (lf 112162266251316) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455803985946) (lf 8634085150467459645526) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123160269340830) (lf 7453223270889304653832) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244351) (lf 8560081977201117233194) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 9150666023434607001652) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1130500272620437512) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 8560289124092278980616) (lf 136355549880488) (lf 136355549880488)) (node (lf 3408241) (lf 8560262136579375169606) (lf 3408241) (lf 3408241))) (node (node (lf 57727112241161) (lf 131957099724906) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 1130531060154433562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 882786896194338836) (lf 811091) (lf 811091)) (lf 16107233392))))))
set_option maxRecDepth 524288 in
private def p32135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43646108c6f17f242b420a90e70d8543de32d86592197432c5a950c9a19241cc5be8c3321eb0e7c61b50c98cb6196483890c8a1e7030403050f180e600cc04450ef8cb619642da8a38a1db0144875c06121bf1984019803502c543266198051186e437c1c9809b219230c2874c411082a31b2873c681026a438a343c0930d0e1a7a872c68121c71a6404950e18f261c3a86fc18120d5436e36387490e214366025804d1839435e20d8504a18b067c12250ad834a076a0ebd0c503ae02cc856805120de2dfc05e8c48a15b2f5485690c503ae02cc869c04f20dd432e11b8a3aa1870d2c237838483af43140399089218e425c60b8271009607ac0eb816502fa2fb403690d683af43140399097182e422486d81d7185641ac05380af2186432c86c50c3834a431c138804b03d6196482f8bed2186076c2a28c451fe6434c62380930b0a1a5c33e871b21a2313426583cf21bb0d1c1c550c3a0be2fb4863827100961b0c3408699012605ac62690c31891075e039865b0cb2075a86dc65b0cb201b40378bed1856411413f8021048943668638271009607ac86bc0930d321a04361804b0cb619640ec9061033e30ac867c27f0489432e84790a4a18b42248639097182e09c402581eb0cb62e8c839806b18560cbc86590cf02ee024c19b80af218a2f54852816f20fa313486ac1910a0143160d282710096417c8698bed188a05ac2a28c4d03b6431462450d3a0be2fb40b58c4d21a3120c28250cf84e2012c0f590cd8d321a043619060a1972e8c05c8c48a19300e403050c78cb2104420a8c471fe6311282fc07520bd4316025806b081609c436186810d3202e404981650d8219f438d90c30836107c6238c450b0a0f9c1a583caa187140428285150906312c1cd8c44a18300d47e450bf9fe631ca85ecbf31fe62fda85dc0c721753f0601b8fc0a17700dc03150b9806a019285bc65b0cb2264c11b89fea16b014c0f150b380a6018a858c6a50dc31e4c34c46858d0a1b82857c20d16ed42b60918b7ea15701b40378beaa15302fc05d8b8aa14f426c5e950a597da059c5ea50a397d6059c5e950a197aa04845de509f80e6057482d46a38f421a8a84ec7770d61426e0908bbaa13305dc0585097850641b284ac177066d424e13f8336a1230ce4197508f82b241f2846c7a10d7d422e027805ea11341cc61f908118a2092c5d880c320e630fc8408c5104962ec40398247182600f482a808902ba2f2c01e812900c22e4a843c093210b1ab4841c7a30d2d42060bb865b04f20d0c199507f8066018a83ec65b20f701d40a2507982fa411283bc0d7022d41d63da878aa0e7196c32c907180ee075a837c03300c141b60bb906b8cb60cda7ebc0791fad41a632d832ea0cf1a1436350658f6e1db63d4876ca0c71b1c04986850d39417e32d905e83af09fc12041cf839e00440eb5061834a076282fc0df0291417604986dd0f421a5282dc03b0111416632c8413081e415e63b8ff31905415632d80a5014e0cda829c65b20a30264827c09b066d01960278064a09b014c141904b8356078a3c1c5df0d171a2c3c14fa78c6e19cc7d3864ca09303040315047818e017a822c65b208701d40a450418c3618441c5838d083e122a329c3510cc20e2c198c41f0a310cbe19880ab065d06de31884bb0ca506d60da81b70c4940fe3188666a07b18e42ad864ca07704cc0a750398c6e19d281bc64d0c4e1a243cb46e58f521b9281ac68d20671e9432e50318aea0a82817d0290a1140b6320838308e1407e32e850d203e1e9a815c50b20531d34344c6890f4e1972813c50b0c5610d43a7872f08954096317843b0976040c23150238a124086396901f8f521d3280ec4930a15406e31786528f1f1e3c30250198d6e1cbe3cd872ea02f01040e850158e56404e3da873ca0231cf43da8794a01f11c439587378f6a1cda806c65b060e0c2415e823e8dcf1e6c373500b853e0a6405850098042008c293500784fe08f2802c27d047d400e33885dd0f661ed43be50018f321e6c3a74fff8c56125c21a84489ffb003c01183769ff70c1c1858ff980ee06b413f823e9feb13647fa4ff789b63fd60cc819702ee0d12247c359091d3fce03c841906b20f827f8c63305a53fbe7f78d71073a35827f7cfe91aea0e846af4fed8d7e1e8436e430b8cb60c2a7f5c09d015a065a7f4c3b3073635927f3c05507153f9606380609fc70adc1694fe1814602a40134fdf8c5214dc7eec65d0eb61e6c3d541af835e06c43124fdb80aa10641c44fd980f219645c78fd788360f827eac0c702ea06527e9c42301613f4626d83fc89fb05e427e4fcf880a10c27e6c4eb0a193f2e0638175032d3f260638fc7809e01827e2c0d70211067626d84008333067404c81988caf18bc32b4fc3809e032411080629f83013c11280629f7f032c1534fbd84f61742247c07908320f62244c48f0c2a12227ddcb8909962e3a289c179032e144c33344ff80aa0d441c544fb89fe02b427d460d8c3618347dcc4e30ccd3ede1e184cf1f6b197439e8fb38f6a1e927d8c28104813ebe3cb87598f521d627d6c65d0db21e143d64fab89b6199a7d4c3c309a93e9e3ca8fa58f6a1eca7d1c31714c13e8621e843f004d3e7e14885e29f3b06cc13e81e89f3713a421c84ce9f3312742138f949f2f0a4412c464d8c4e19327cac3830775) (ReplayFast.packedGroup 6 0x5cc32881491402036416a833385c224320a2c0750cc2182430e86590cb6186c169890d13c2269431681730292051406c819113d613ac32e87a50f4e1ed43d4873d0e9a134428584370926118c4e3422186220bfc199911320a62ddc88b8b9b049e092c5f2822117d9445e01980c11f8d444e5f78b8122262e94060815921e1444e127824b1812088462043338cb60ccc5f7807502f62f5c850c17320bf052406c811f177d05ee0bd905e8667196c88a9053214205dc19950a186862fb41258b9b213e04a45da505382fa414c82f91132102428288ac28704f2075a889c17d0cb60a2c0eb9111850e0cda84fc0c3213d40d681a86f48f671ed43d99038a21f2fac2c28bf6a21b00dc032510b83ea2f9a7ddcfbb16ed43de143906aa1ab04d42798bfca193197c32c84230bea173a858c0ad0ba542a621085d2a14700dc030509b8cb2174a848d0d903d6305461981dd03b214f40d08c3d044a301283cc4230a01416e143906ca0ab0304878505381b241e25ecc099013e416a5a6c09321061b3235fc6bf169a2e82340c659186a3fcc61946798096099c04986990d021b0c34a86790dba196c86490ac96c7196c32c8240962306942a281de904f1e4c36146bf84aa092c602467d8b0a307a2a0c6590822105460f8ff3183914e60248093216204520ebd097211207ac0eb85390a821afc60f86591fe6307420a8bd100922d8c133865b065e05dc8368339015e09fc33e8c1500de024c34a8c210cf2176c36e82948d7f2c4429c908903ae196c32c9055065e414c83680a1015e09fc4138ff307c2004c1a986bf17b62f641cc806116e9302e05f80928d7f0ce40f586bf024601845be46bf8096099c32d90610d7e19e436e9091017e2e742a28237131d209e32d832f0672414c82a804b1622150484481d704ce07ac60581a503b21afc33c86dd104e4246133906f8b6a0a52640c7b50de931d629d854518e9309e0568336981741cc61a4c0382422f12588d0890cbe17c45884bcf8cb215144fc4b9d8cb23fcc63745d98342076a2a0d0890a72075c32d8659065e414c0bb906d014202bc13f854117a616141258b99211e2f341238bcf007a02240c8850117c2132c4f045418a7241b413f80af02ee196c19781d72112197c32c854102ce05bc2ec90a30b0a17c45fc85db13fd1766822907d01b20644280812117911506836827f0a82012c844841100e2075c13381eb024617645ce8b7d20c21b0c34086992152024a5ced06d04fe414c82a822520de430484d824b169b091c5ce45d98cbe17bc5888585187a176429d89fa962319644ff85b913f11506844853903ae425c32f86590c2218245e89073182a16142a0812316f608942f78c270ca217645a98b590aa22d3233ec16702de2f9c61290d520f9150660a8247180514e632d865920e214e229fcc1f0a8a31b229cc67d212e43dc29f8541183e425c84486591fe6307429c8b11184d2d8e05f8c209623425c0eb86591fe630741238c03044a2dec365c39f1841150684490970302417c33e853f0a8243dc85581d70cb214ec3658ff31902091c1258c0d175208945c49053213e04a45e246cba112151429d8c7503ae099c0f5865f048e302c11285f118de42a420585db0b760694025865b0cb22cb436586790dba424414a45418cb22f9c5fb85451fe62fca29fd0f70302417c33e90972112198432f86590b0a14fc5f3854517e6439c5fe85b90be22cb427884eb16222d0423f85188a7f422487b81810cfa075c84b83210a7e16148858c2521ce30742a08b6304924422885c65f0cb2132c2dc85f11659150e8768fca8a7f422487b81810cfa075c19085430a8a14fc124910916d6439c5b74fb38c0a19747d9878a8d971a543658093026a08e2884d1050ce9441e3139039220b19747d987b28d1b1d5c34687b30ce9440e7d28756a20331bc8738c86a1ff2e9c8738baea0eb181483a87568a7f19f4844853b0a7e43dc2c281d70cbe196c32c84cb145616e41788b2d0bde15d45978b210c4e091c87dcfdd0a5d1eae3d5865ca1ef060482f90ab0cfa42240eb826703d6425c32d8659182a2fac025854518663fcc87390f7186a30ec208816b01261a5433c86dd21930cbc19c85b905291dd601e80888cfb060482f908903ae099c0f590970cb243247f990e70eea41cc60a8c3b17d630d420b867ca1ef014405980bb016e2df48378ba08cfb06048738c3b099605ac038804b20be19f404980b3017602dc5be8ba121da43c233ec0710096196c34b86990cfa1a04356871b0d86076c001800720a60cdc09c83c90142052c1f18083011e2e82879c051006643ca3bac181219242240eb90970ee920ce3d186cc904f02ec05b8b8920de2ea23bac06f21ce19647f9905f04ce07ac3ba85db0526209c5fb8c1f18fe05ac02590ad082e418a370c6e10d85209e32c8585190e20cc02590fb104d20ce0f58411190e01bc41986810d8642b461048338d32024c0b58bf88eeb439c82f826703d643dc20885850b861dd434086c31066309487ec04b215920ce0f5865910662c9c85690fb89962f9a87bc06f21ce19647f9905f04ce2fdc60f8c7f009642b420b816b0d861a0434c8093017e31e2873c41f21a143260c0905f2112075c84b865f2192439c2f890f6a1f30dac7ef50e784ce07ac32c85db21de0a4c11b8b2700de)) (q (ReplayFast.packedGroup 6 0x45d2629c39918a544a683590cd0cb201e48944c63a112318a835d193185e41ac86680790cb202bc1f08353229d41ae8a4906aa327464c0578c690cb243347f9807907c20d4c8cbc66f22d345a463b519398d2433433780790cb2196c1208c3ea19b132c634905902d601b464191af219a30d48d88c57050609e48cb9192a363132c634915ea19b46bc63484cb2199465e05d9196a35f31a426591490cb6457c19b8c56a327307c62390e583ee19e2866cc8304fe19bc62b4c698cb2464c86680791fe6107463450cda32631fc0368047190e02f420290e504be09ec1428287050231346128c5f187607dc0b490cd01254396872909a9fdb07dc14a8fed20c143968c98c8708420e7c6394c43808e104c8728c42a35b02ec05a8ba29887011c36183991836310c0d281f703b5453e265914ea34b09247d9519f8cb217228c9d19f050a09ec12f80af0142132c0b5806d0cb2464c8d291a99fe60f841a991a9073e46ae1d58c64a353319c63751a783ee418a8d2c04718f2311c60f80bd0812468e0d281f701261a643c986c303b1464e8cf8281014e132c8c94c678732319a8cfc659233e468620e85d2a33f19642e984cb18f210841cf8c6ca327464c340519d8cb2466e14385d2a333030c0585197a102311a8cac65b00ee19641408245004a10741f0519389964524330865f0cb2462c03c841d07ba0f841a9840101860e7c0589191850230da8c7c659231b0a042e9518b873e31e28c4cc9108de2f8a8c3c3a5191146165f18c6301a20bdc09e518397ae2f748ab9160a27f19bc89f5181a2da30ba34fc69f012545fe3378c7ea2cf0bdc2c284cb099a08e45b7866b063e459a8becbe109962f728bdcc910996415a8bccc770cde31ca8bbd121213645da89ed13d04d609b484d8c62a27b4484617909b227945de3408411187d45c689e9170a0af196482b51758cb2315462f8ff30996315a8b9c5bb145145c6617826d18c545be1cc835318a545b68ae8c3ea2d7448487a5169873231aa8b3c1a9034e3eca8b2c1c322c7443c60051618b0a0f3a8afc66f190545763378c3aa27b09ac89e515b82f205dc62f5159863e3eca8abc26b05ee0014003813d078e08e28aac66f189919a67f98c7e85f319a417c8fb2a1d343a463b840d190545068a08265185d42f632c840f082642f28a9d15304e209cc60c5153985209bc631514982ea452285fd0bf18fd31a61f08c7306a60e64634515187322fc28a7cc3107321a028a5c39f18a90bc617882f90cd2452a8a6c5851455418e83181daa293048c05680ab0cb24524091817917c202ac337906d17ad452e1a6834f1f6545262e98be2a28f161461751458f521e363c6860491530c8c454514385ee0c9a862c0ab013e196432d819f034a4312609cc3f223e304a8a0c26b04c2310289fc58518fd44f61398c3ea27702b4055909aa0b3105c82c46e18dc2077289cc65b06462622380c7770e0144de37a8a10a107002404990830cf544d63a486d2a26717a42e5513184f6174a896d12d1801447e0d6911ea25f01440c1847b023144b617b8c3e8e0705a40368702a25701cc5b151298cb60902381c327026e1c0c3a486b2a24f1a5c049508585ee024c8428136a24b09ec2f6512398560bdc620512180ee2ed288fc6590cb642be03b8242a09710e427484d0976f014c8254bb58cb2196c5db46f78f521bda3ecc7770da105160a2911f17da42bc3ec8bb5028a07ac85c511f8fb22ed40a281eb223e013c01a80c900c5447e0e18b768eeb01cc06287748d0f1a1c3944bb7836609f4122488581da03c444247d981d22edc0a282df028a07ac32c87d902522ddc0638066976f182430e82d4976709dc0f0405f80be070e88f81c3176a05ec0918bb2838704a402fc05f223e2ddc5b9817b02422dd202fd11f028a031c89081eb0cc2182430e86590c36017c01b803905ae119c4f9890d138e070c0788bb6a23f196c88f87a780ea1e9a890c6590ff5447e0a281eb223e2f3409190b916ed447e02880d7022e02640a281eb00ce01745bb511d82ea045a825c27720954006800850a91771edc39fc7a90e7d1e663cd8798828b19640a288ba8d3b1a74049511b97de05ec5eb473b8e761d543de472d8f521cb2862c245185d1bd619c86590cb61bd44c84bbf8cb2196c5df50538bb628fa5dfc6f514211e9602586590cb641840ec90c517d51bd632c8323134908864f98a010ac227fa0a2c1450cb2196c4c84145828a414c11086f50f6a1e941888bbea22718fc2778674977f2d7c32e4145828a2fbc889814517de05ec5eb80d902422efa88ccc570822318a39ec0750cb2196c39e511382e64112853c27506891cf61218241004202ac8224145828a0c8432c865b06461cf403a817b134a0d140b982970292090406c90a68e7b196432d8beb0e7a01dc85bc19f048508861888221028a0c0415982ad0e7a01d4304861d0cb2196c48682d50f4f05cc06c81488e7b196432d8beb00ee090c1208025036602bc12f827505020f845f38bed18022fdc02581d900e2104436387490d3a2fe405f832501250516190814506461cf432c87a7068a26923d3c6090c221964111865117fe2694500829d216e15844f9473d8c1218745f2824f17360b4c32c890d059a427c5da414586420c44191814500ea182430e86110cb2196c4d283450446) (ReplayFast.packedGroup 6 0x141402d90f598aa439c23c8bd7024a3172835c3b718c1230602d839f20d60e7c46088f100b6310c036804721ea318c20a8c85033e1c3c3c98699012604d432f8c210be215141f950f5873e23c402d865923363162642cc85068e0d2c8c590ef8cb2439603c83e0990b10548a4850508d6011c1c28545184128ee2ea85b907e523c602d8c430cbe196420f842318c623c462a81a7147631142f8909703ae176c60e81f711ef23cc2dd88f69477016c621841f236223c602d8c430846318c32f8659073e31644608c490be2425c0eb8c210a8a07dc47885b511e5230602d839f18a50fce32d90ef1475067e1338271182d016e621819f017602d405e8c4911820bdc02d8b9d07e531c62c2899087e7069c32c865b18f244c44c885851915069e20f8c6e80b7067c05a80bd175601cc05d8c4911820bdc05991490cb2016c63d8c7107ba0fcc0d34c7b80a609dc058405b9886106c02d4c71a26231e4645858518e123065d590d5186d016e0cf80bd016a02ec6218bb518f231245d590d5186e0bdc2c28c71017602f462486590cb6016c1d288c1043a3222001c6ad0d9a1c6c0014c718cb2196c8958c20833f310c0cf841b00f219648d44c6780f219641f0835300320f7432f8277016203140ce4725876a31c20d3c39f18cd067e6219149033e100c28291bb034e31b4873847918f62f720d3cc43033e46ec202914908061414273914918de11e45b081251909067e0cf826b02d2310c0369149008e024c34b87a30d5a1b3438d81a70e4a000c63690e7083e2f74282847918f7049463d4725834e067c1358c43229206a4282846b16ba4104392880b18da439c5ee50418cb246f25aed1490352141463b8b5d08f204946474c2384ee426a392cc43229206a428085070a0a11ac0cf826b00da05a402380930d2e1e8c36686950f421c9417b84e70cb209cc0d282390786202c5ae85c90baa3f3c5b0d10117bd2d7663b90e717c5202e0b4806d18d106a620f842318ed069e0cf826b00da05a402380930d2e1e8c35686cd0e36308c8c5800385ee09ac0b4806d0cb2196c26691570b0a0f2c11c880b07c6000c0d181a9034e19ac09b814b063e020c7d98b5d16c200f40484c23988645241cf8bb50a020e8c28a8c84983719645da85d319152ed62118c8a833f05a4621806d0cb2067c1e0807908360f841a98bb50486465460d905708162e7260dc6591fe610548b44bb5a292106c282846b00f219641f08353068e00947f98321008e196c1218bb5232a09148a9827501261a643c9870f22d2306c8e38c1c9837011c60d838484870f0487a8680833f44a40cf840b082231e20cfcc432292067c890916b1866439c20f8bd30a0a11e40928c38833f44a462191c121ca067c621816900da090c139d149183a439c20f8bd10a0a11e40928c22848701dc13980470126452432c865b234e029c0578505238e439c23c8243004a4102625cc4b024a2f528e3c0770d321e4c3618273008e196432d8c4503ee453a8d3c07716c5067e139806d02d2011c04986990f261b0c1bf819f183e14fc62381f703b91b2e235811c833f01b4365834b00ee011c04986990f261c3c8a486590cb615141cf838508d6141405782451892067c8d351c5883e470e06580b0a38309cc0368169229243d461990e7083e47045e95129988646346419129080a322a894cc3f00ee2ed4190915302d201b48a4912918ee439c20f8be323831414068846b0a71304e34c87930d8630fc03b8bb518520c848a98047182607c40d081d8a31b1964211918d237b0a142e9518da292108c28291b7232246348de90e708f2463c8dfcc39024a2f4a8ded1bb18da101463751bb881a101c63c519184ca09bc60b518da292108c32c91912372463461951b988461414235816900da439c8c78c6917a546462118659073e46442e951b7884644c632c913098d3034429c4c43988631a48cbc6591fe631cc1cf8c8698d3310c63480bd190d459e6128c910cb2196c639912b8a8a28e286ac275225531a66348c43192231fc208916718be465c61d858521aa425c61250d598d2310c6489197187601b409886590cb6420462681d703ee19e486a88c0a32f452432d9092a2cf31a46218c91082201b4023816904e6024c34b87a30d5a1b348cb91211876161417b91670472000c09b519798d2310c648841100da05a4023827301261a5c3d186cd184a465c61d858505ee069411c5197988630946348c91082201b40b4804721ca31340fb9196a36b160c7d9519780ee09cc8c9c0930d321e4c36186590cb6453e121819f03b1439603b8659219b196c13a8240a0d7425c62c4c4398d24334621914f212e45d41cf8c5898a7420462c4c43a19a31a48c99197188602ec05e8c5904f23122621cc69219a41ac8c9919718c601e432c80af07c20d4c12f8ff320b205ac0368c5304f243946218c1b8a8a0e6460d4c5398a645d28cbc0790cb202bc1f083531fe6465a8d7c66f1915464e8c991af236702ec05e8c59210231228d7d06b18d2464c32c90cd1fe641640b5806d236643941cf91aea1cb318c62a8c1d21ca31128d9d193219a46bc32c8ff3073e46c68408c54a35f452432d833718b1464e63490cd229f19bc8a7516f86a60314200514f8cb23fcc63b9129873e322a835d193219a01e432c906b225202bc13f83e122de))) (q (q (ReplayFast.packedGroup 6 0x24c2c385c914521a5c2fa863d0f4615342a386ad0eca04f43d480d501a61e325b0c5b5164d2d762ed82f091c7315c2c28b2c905316d451645bd989a11bc5ea42f18cb22cb42dd8b28834f176c10688e2833f454c0cf9088800b45240028053224209dc0d3840305e220a48bb909b20b22d7463184110b792d7682c805b2292196c5b482f718de20248e2482985e2100c20684130b7b321c63c8c670a010bc62018407081610148209056834f0bc40d3816918a5069e84085bd05e2001413b912100b6069c84d8c59235e2d720d3c1a710522d8462c866f16d12d866458829884231ba2ded08105e2001413b912100b601b48a480470b7a20a48b880930d2e1e8c38d8c5916c231a42808c6722d6462c5d38c1a96c3001413b82f10b7a46bc414c6590b9e17a48c345bd85e20014890806d008e16f4414917101261a5c3d1871b05e220a4002912100b601b48b58c6908362ed45d38c789053108c64345bd85e20014890805b008e16f462c82f1235d16f603686590cb6107463c8c5916da20a461b42f1a2922d84178816902ce42043708bd70a0a120c8a542f1a1022d84002827700a6016c8a48659073e0bc48208b5d18c6317c62a8ff3238a16f462b4b5d84ee4484029805b2292196432d8b690a0a14045ae8c6718460bdc51588090b0a47146364c239866120c23c91be96d3196432d8c73187632447f982f7229a31fa178c06d008e2d840028277073e44f404986970f461c6c890805b0cb2196c6118c4316d230bc6318c551fe60bc462b4c2396c2308c0024c6980b601b46488c3b232e2e9c63f4c4396c2001413b912100a6016c09891490cb6032c05888090cde44b2408c3e710212d868408b60974f0d2c8b04b61873e2d840b486e1083e31525b0c39f000a44845b0917100b601b402386590cb6024c34b87a30e36310c5b48c2f18aa318c7f9841f18ae317c178c585174e0bc45154c43800a44845b0917100da011c049839f00b6196432d8c430cde2d8c17b917314552d8e61d841f18652d86002912100b601b402386590cb6108c20e84210dc20e7c62a8b6b186631cc636882985ee09ac51580930b0e19b434b87a30d5a04ec5b1813c8dc305a40b58c5e800b420400246698dc2024a1a6c26920c10016002834d18b116f632c8077228e20a21a6c00500b619641a684030cd244c45b08b5d0b7a27825b0c415191519a632c8b6120b2324420a84110cd245e25b0c40322610d361a6800518d205a40368047229244c48a980930d321e4c3878c8b190a141423584e710162d82634c05b0cb2196c05180af08362ed40d38c2118f215145938585048247021a6c005069a44c4632434d800a0d34632d1af190d304e2c3866d16c703540699158869b02bc0548169000a01b48a48047083a108463c8c87184231bc1a5826f01261a643c9870f069a430c1c286cb17bd0d3632c853d0b9617a46444005869a00148a48b630a0a0e7c87a4b63883e452a478c70d0e4b1e8c38d434d869a100c203840b080a44c482b434d82d2001402d806d2292011c32c834d0a0a11ac898915301261a5c3d186ad0d9a1c6c1cf872516ba01547f990e71016460c8e080cb118701dc13a80b08e4b4524282846b073e202c5ed847b0e4919e603c83dc869b0014211915300da05a402380930d2e1e8c38d841b083e02bc051805b0cb2196c1cf81a918da230c1e6858511e1001602d806d008e19641cf8005069e0d3462f8c5502d601547f98c570cf2454c63180930d2e1e8c38d90dd174d19e632c827b0b9e17a4835434f8cb2102420290be869b00141cf913122a645e432c8ff300da05a402380930d2e1e8c38d805b076a0d341a78c6902d201b402d86970f461ab417b813d019a01548a49185191e11fc08c434f8d2e1e8c38d805b00da3194609434d80aa437217cc077048100161cf805b00da011c32c80a3015e100c33c8c5f16d231540b58ff30842315c8a98c6301261a5c3d186ad0e362e9c002834d069e04f409c831316c60be46174ba7a2c20f2461783e721aa2e9233cc403073e016c03680470cb205a45d3915301261a5c3d1871b22f23fcc621867918ca31a68b0917e98cb19bc63f8c3b079243541f38bae8cf30e7c023805b174e100c036816922a6024c621917922921a5c3d186ad076a02a41a38005027a0bdc33c846b071919e620180af0152028c32c865b101619bc5f08c3b191a091423f867898871a5c3d186cd0d5a05a403690571826455c34b87a30e361ab40b48403013a028c02d806d20ae304c1e482f707c60f941f3813b18d62ec40a5803f01152e9e0b48403015e028c03686590cb610742108c6d183a09bc04986970f461ab4366871b11860f248ab88f1848230ca461c09d01460f8c1f283e718ca2e9c01f808c91832e9486a8c2e8cf3008408c405b80b646cc8b488c31182310c27388f1220231a403691490cb230846248c6f16c207dc7f9816718f2104433c9073186d23c6478805b2252318a461c8c322d3425c8804c69a1024402461c8c118864524478850508d6016c32f865b22d2318c2059101210217c40cf81d711ee439c23c906d04fe31a42ed919502ce04d45e881f711854656205806d04e60ed40fb8679187131a60368131214a31a45ea48f78cbe17c432c8c1d188a07dc2ed88f6a2d323c4894d19d22032304621914911e2) (ReplayFast.packedGroup 6 0x70c8a490e916da1a5413a916d00de44fc470c65b00ea45240a480cd02f600140cf8be3231214e405a88e096db00146008b6b8cde2ff234ac65b0d292d860029164945b28b45b08b69815e028c00281c32292196432d8bb508362fe463c81490b0a00841228c3696c31a045168c6496bb09145ae4a2d873e1a0405780a32292196432d8a2d02f6052401080d9048a2d747f985318a622f6a5aec005038620245138585069d28b605780a3000a070c32c865b17e630047f98241221d28a62c28bd2944f2f8c47bc11f17950d3e1a78bdc91c3423c5d84829987e151460a48118cc2197c03a807300f22e6c1fe881117ed20260eb8bd2900f09bc60a46dda2362fbc32d807521411a5603a8149002a470a340c65904f6174c33ec0050842028c8a4865b0cfa0e7c5fc817b02922f7c06c811f178d19f600291490cb615065f9817b02922f6c06c8531823e2f021a7c11f178909ce0bd8bd30cb601d48a4814901b2075e08f8bba833f05b40b88be102f62ff2069cc1918c6196462a8545164d001602c800480b7196c4c4400580b600140cf80d30a62422484b81d704e615040fb834e8a63034c0cf840323390e260238fec85e30d1412140d38712034a121d1391339034e121819f01a619646458415082231bc7f98c7884e7431c6284243833e09cc61782430d020f04207918d1875090e12191ba84e7100c8c7419f800a016c0cf827305e242240eb820d069f196447085bb11bd0bc6139914921ed09ce0698c5904e60bc4069800500b60bdc32d86591456197c2f88829191509ce17880d30a6201b4023819f000a09cc890914101261a543d086dd00b630fc61791410cb20d1419e820d20de29d2178c0d30a6201b4023819f000a09cc890914101261a5c3d186ad05e23164069805b00da196c17b8809027a04ec067814b0496091c5e38bab181e4104020809d01110bc68908c3684e7034c298819f00da011c1a7915301261a5434b86990f421e8c3c986dd0d5a1b0c47b827318b2016c06991530cb2196c17b8a2b173a0bc433e8c2885e3034c298806d00b60bdc09e80cd0cb6201c8a4804703ee42b45138117230909ce0698c5911ee0d3c1788c2904e62db2178c0d30a6201b4023834f22a6067c002805b03ee0bc2513c6590cb616ec2dc8a2b06460a52178c65f186e17c46458a270b720bc2513c0770cb2196c85b906291ef034c1a7800500b6197c32c8c210be2322c2a28b611651238e02391a28f1b07dc830453182d231621a7c34f07130014069805b0cb6316417b8345227228221a7c0d30cb2196c61b81a780ee3ec20cfc0d3000a3122069c05b0cb2196c0698403080e102c202834f20ae46740cf8ff318ae03548c6419f880e1014201865918da01e41f083532355035617b898881a7001402d865f01a617c406a908903ae069c1cf800501a6035484b908903ae23dc0cf865f0be201b40989149008e0e24049816b214a439c6264389a292196c34b87a30e360e248498c2a871319647f98c4700b601b42c283cd08522cb206ac0050cbe034c2f8839f00b6452432d80d514520e2489088e30a62176c3378a2d16d20bdc61185048a63034c1c4912122e201b4023805b073e001432f85f101aa238c0b480930d2e1e8c38d86cd0d5a04c432d878c871328a406a80050cbe034c2f8839f00b64524298838902d2059c51386e08713034c06a80050cbe17c402d838916ba318a1c4c0d322a601b402380930d2a1e8436e80d5000a197c2f8839f00b6196c1c485db0cde28b4191829503ee09cc612438981a6454c02d839f000a197c2f880d50a62015451483b50756323c6358351071211ac23f880b17c528a606a80050cbe034c2f8839f00b62dac890917111c605a451448e38cb2318c62a8c2f0bb63fcc4714a2980da011c04986970f461c6c36686ad2242001432f80d30be20e7c02d81310cb6306c20f8a289837196c63b8c330bb60bdc5164b6b81aa001432f80d30be20e7c02d8531083e1b8432c805b073e034c002865f0be203542988ff322a602bc051865b16d6318c62b85db165a16141208c2e96d7016c1cf80d3000a197c2f88531083e02bc05186590cb609045b54b6d8cde30925b5c06d008e024c34b87a30e361b3435680050cbe034c2f8839f00b604c432d8a2996d219bc3c6d057187e44b48ab8a2d08520f22298cb5d18ed035600280d3073e31046228c5101aa45548a48505090611e462540d5800a107c8aa40d3a292196c888839f000a016c03680470cb2196c3c68531224241048a08423083a10843708b6b18da31cc62a8c3301260bdc34b8a2b0f46161c33686ad027a035406991a48a630e7c3c6914916da14c40b481670dc23154513d0d117ad14c61cf878d16da016c03680470cb214c462a8c191fe6463c1318c57185e024c34b87a30ba61ab438d80a10136092c1238ba5181200f4046808907c6052c1e68237027514c61cf878d0b62001402d865f0cb2196c60d85f50a9a307417b8a2b0756091c514851f0c7a151c3b187b50eae14c45134c1d873e1e345b6918f186601541d5838b06a230c260dc39f0f1a467c5b6c05b00da011c32c80af084610843708c1d18aa09bc0fb80930d2a1e8436e85cb0baa44e414a478d8b62001402d806d008e197c32c865b188231145b381691fe610848c78c47208230ac89191911456)) (q (ReplayFast.packedGroup 6 0x196c4c883c31306445c1fe40d5800a196c5c08fbb01a9075e13d80050cc2197c32c8b7d186a013c06481d7084202c403987fd0fde14c61fe83c30fc9075e5e986110c3646dc61984911876070e23784cb139904ee0e1813b0a72075c29880c907c2032402881170036003c0588297208d14e68b181448a63027409d81c30cc2075c1a78531083e11fc28c85428a63075c1a7809d00a2047c32d842509ee3f2c0cd814b21be0ce48238227053a045c066853118ae307c64182f718ea263a298c6590a62306462c8c6318c231d42c285d716a514c617b870289eb28ec51f442fa2be31fa139c58522cd075e00286590cb62dec5c08b8917260bdc2c28a2b1f76439c8958b84827744c4065827b00a2001432c813b16ee0f8408b800f03ae411a09dc4210846032c0e18051023e0014304861d0cb609cc09d8c5f171e0bdc1f08339022e033406b870317920b5407688fa84e743640658051000a2e2462b8c1f07c209cc37f81170f26003c361904703d641821f0d0ed1fa909ce19c91428277108486c84030196070c08f90ab099604ec3d186970e8e024c139834f08d60f8427a434f80a20472139c4cb080601440028b8b085e1b2c27a413b89961084201871b027609cc62c8c5506960f241f39117174909ce26582f700b504ee36686ad099600145bd8b8116b6069417b8239027a304c09d41c380a2047c855800516fa30d460a804b038630fc208834f04e6024c8c090e70a0a30cc61b846b069620a405c838517421c4401990490e923f0c0f586c70bb23012139c27318690f862838542869f00145be8c35187e104460a804b00a2047c32f834f012646042738b63186e20a405c8ba10066412411385ed187a175c4fd434f800a2df461f8411182a012c0648c2f00a21a643c9870f0cde2d8c1a58829070a11ac030800f023109ce61f8411182a012c34c87930e1e46048738505186611ac1a588290709070e0028b7d0192014413d81c30162003403041c3986a30dc202827b182a012c5f58c2f000a2df408f90ab0cb2108c2108c3b0996070c04980b9174200cc824824303af0a742e541c3986a30cc1a58beb1876132c202800516fa42ac34b86990f461e4c38d86c307920f941f38c31174200e48489048823f047c13582691831047e4038c2e800b047c8a486590cb6070c03c80050292008c1f080af20d90016002865903863fcc34041c3823e452432c865b069e01d40a48021219e0d3c8a481d7023e00140e1853121120c9484782730b0a092c5d44531a0b6047a1a7c11f2292196c849811f2292196c1a743dd85060cda1a7d11116c1075e840811f800a047c36e41258846410208fc659023e3fcc03c80052292196c2a0811f024a196403c91490cb61a540a4802307c20e7c20d8c64824b19647f9800522921074877802306a641145f8839917e5047e092811f22422d8432d80752292052406c817b069e049408f912116c2196c03a9149029203640bd8005038644840eb411f87ba049408f91530a62196c03a9149029203640bd834f024a454c1ee811f0a621cf432d80752292052406c817b1012289a298c005229230045b08bed17ee2fcc5f38071082214c40b6819f21ce2f32298c1f7017601dc0239192823f049408f912117362d820ebc3f303ae161447b43f394522f8a192cc4718561614628411f86fe04941ee800522a60c940bd811f033e14c45b6411f87ba04948a983250cb601d48a4814901b20084308817b06fe186c1f98b6b024a454c1ee832500ea05ec32d91490292036408f812507ba454c192817b0cfa196c03a914902920334516837f21d216f429c467d8c3618441bf849100e2320c5ee8c7f0a7e11bc41045bd83ee011c47085450cd114e66238bd50b7a01c429c43f38cb2196c0578b5c864b0dfc87480050cbe30045fb8be70a8a19f42f8832507e519f62a28071000a2fb40fb80bb008e19a2298c39f16d1049633e90410cfa45241ee878d024a01d40bd865b0292005406c8023071614c2092d191000a45245fb8bf317ce238c282848308f22f340928bfa91c700148c78beb00e22fb405d819f17fa42f447144c989923eca3c6c67d208219f41bf869502f62db41ee8a2d0cb601d48a4814901b2426c140878d069d2db600291490c22186c0cf8b6b8a0a2ed42804a2da292423c8d6478d8696103403891910cb601d48a4814901b205ec02380930d2e1a643d187930cf61b0c139878d023f2f4408f8bb88f1b196c03a9149029203640668047034a0024015878d17791a56002839f17f11a065fc839f17e50f7600291490cb60f745f7911b00ea417a1eec6812292198432f8659145a2dac89082770d2a2d8403c83dd07c245bc63d4b6b945a00148a486590cb62db45b580791fe60f845f9802302912dae5b68681145a45245b5869504ea2e6e32d80752292052406c817b17360d3c404c65b00ea45240a480d902f600140e1858510112e6e32d80752292052406c817b144d2dae002914917e630045b0805500ee09d48e28b6a96db28b400291490cb22e6c516914916da1414235850106fe1a048a986110c362e740bd8bb58a2a12325cec37f21d200140238c0117ce2fdc5b085450696447c1c28be50e2206840f887490d8e076a5b6ca2d000a452432c8b6d173701e41f0802306a641148a84b6d8d020dfc8a98a2d000a) (q (ReplayFast.packedGroup 6 0x86c83f802922422e840028b7d186a1984304861d0cbe0bb460282d3028a00d486f8039177630c41ff814d059a0fa442240d580520354178c21b04ee014c0a281e38022078a177c17501610bb610d81d780a642ea0d4c65b141228bc16e891481ab00b40028b85171603540cfc2770cb244ca0a2c21b019642ca031c05300c6078a06ac39d172101f65a68238805b108482040298cbe00a40168bef17ee2fb406a807d180217c41a282ec80fb2fb45fc817917ce012c0388bef2322108c280851517f60d1403e81a902da2f34873839b17e501f634c87930d8601f206ac02d17ee01c40148bef17fa03543378c0081ab2ff45f7819f17ce012c8c88bed17f2075c34c87930d860d1403ecbe700962fbc885833d0fc21e94830828117d500b6014802d18ae01f41a28179000a03545c0407d9882306462f84cb068a07d462f86e1000a2e040638263009601b462c81d70d2e1a643d187930d5a1b0c03e8bd701a204e40ec814b218a065203ec0c707c100b6014800500fa05e40168b89068a0356063804f21d60652016c02d0052197c2f88345028a0354176c33d134e16d45df40d5868a197c2f8865b16ce035437a832305d9016e191805a828b46440b4806d0cb2196c6288c291916012c20280bf01261a5c34c87a30f261ab4361814500ee07d48a74145800a2e4c063816900da30fc896824b176243c484f814b028a2f2a120c4cd1f6504ee00286590cb62df45c582f70b0a414a03ec02d085e0bbc0168029048201f409d8b6f067a0352177c02906890bb62da899281ab090c266865b01aa2efa139c6590cb60c94891913681ab160c06a8980848304ec648402d8cb2196c0d38659005a02ac858402d8052196c0168c47186a0bdc1a281df867a26020ebc0bf0812024a0e1c559200504d634d809280fb04ec626402d805200b403e9117182e30541258b9e80fb00a4016807d222e04d20d4c405181504d6211850508d6140428a84e7232204d40d48c4904962eaa0d4c40503522e8c5d680bf10162e641cd90fe8353031c027824b049e428c6034135a32230ac5d08c37187202dc20291b9073630ca03ec04b232205a403e813505ee04ec6438405018e01b462680bf01261a5c3d186ad21e2427c0a58bc9028b033c09b4135827630ea03ec6610cbe0ff403e82f7028a04d41258c48828b2ebc09dc4cb05e104d632d83e71432092c2658c4c80fb2e8461d8c37099601f2016d19102d201b40028b7b17162df45bf804b017e101417b80930d2e1e8c356824b048e2dc45bc8073007a427c0618b730112033c0a581368053196432d8029013e02ac016913b048214e2016c02902ca02ac04f80050cb2196c036813b1702306402590c5028a454c6319119005a30bc460911f048a302409a8c610a7607cc62c80b920c500b609d814518c600a462b802d06fe16140bc865922ea2782031c01100c504ee01480ab013e05140d4813b1906196432d82f7132216ec4c741a9805205e40a2802d06fe00a4055809f0cb2196c120916d05ee196432d8991131216148bd4145a27600a209dc6590cb604ea02dc6590cb626444c483c3130500b60368029015a436489890e900b6315c60c8c6318aa43141a5854502ea2f5c06881450b0a30bc460911f181200b4004867b0f461c34861915a828b3064056913118c62f3c62a405b805202b489880ab013e196432d805b190614fc4c782f70277090461a405b805205e401480ad226202ac04f86590cb6016c1209180826b032400b801103ad047e21c8fb681ab0bd4177866b1f65034e2378a9a805319640148077219901f61f389ae8053196432d802900fa14e40b481670dc2315c60c8c2f18c62f5c873858518aa034c2a28135147101f603e8bef236e067a03ed1b70dc100a608f90ab000a04ec06a8539028a09cc0148b8118ae30646318bd701921614068804b000a2e041bf80550cb2196c4c889e1026645d4432841f0a0a437c23581150d4e1ddc362906103d6018a014c11f0cb2196c17b8029183e2f74641804b034a03444c8866f0b7631fc0ef841f0a0a1b1c23587490d520452014c11f06fe0bdc0e180c905ee196432d87db0fba26244c883c509960fcc2c283c701a230a464881a9034a1414235880b022a1a9c35287770f261a0c3578009026e00a403e814b01122ec2139c14501aa19641398c571832315463185450b0a27e2139c0d5028a14e432d82f704e6320c29f898e84e7051406a85390276016c13986110c362daa139c2f70386196c4c4809d0152198432f86590cb626444c78585078630a463b89830a7a0ff4649803303af089c03141c3800a196432d8c711725016e17b805b099609cc648414581aa14e409d811f185e30d45e98c3f082205148ae841f0a0a11ac405841f0a0a11e4280800516fa013c330865f186e02e45d081c30ca60fda0e1c03300e603240464145987e2d9432c865b186620a44c789df13f20bd417784cd0cd646d206ac13b000a198432f827b01aa05145f78bf716ee2fac5fc804f0192070c21080b100e614c440841c3979a05142c38b5f0c22196c30d91b717e612445fe846f130e273433682ed05e6132206ac27b027619640eb90a90c22186c8db849101aa150462b8c5518be070c5eb45418c3618448db84910cb60bdc02d917d0a8231b463f846f130d1506330865f0cb2) (ReplayFast.packedGroup 6 0x14de31485368a5b18a4296452f8c5214ba36dc79b0f1d1b663cd87668daf1e6c39c46d38f361c52366c79b0eb51b2e3d4871e8d8f1ea436b46518f261942361c7930ddd1af63c986bc8d431e4c35046bf8e161c2235dc70b0df51ae638586ea8d671c2c36d46b18e161aea357c7550ea51ab63aa87448d571d5439946a98eaa1c8a353c7550e311a963aa86b88d371e143b846998f0a1da234bc7850e411a563c287168d1f1e143ae46538f6a194a341c7b50ed51a063da87628cff1c143bd467d8e0a1ca233dc7490ef119b63bb86f08c131e8c304465d8f621972335c7af0cb919563d6865c8c0b1e4430246538f161812004c6830011194633f80088c1319ec00445d985ee05a41358326869b012c1a645d7818200cc84545bd80a62eca2d3c4e1204906de32181b68b4b01dc80245a380ee401a1ecc07907b102460398090811b01cc04642d78c660b5a1edc07907b50f7e03c83de8b4319642d041e980a607a20f2c05303c9091603b8244847b01dc11e423f80ee08fa183c65b060d118e31884628b3f19642d2411780a2045a033c04f00cd022e039808a811f01cc047411b80a2046a08cc051023111a6318846888cb18c423244618c621182233c63108cd161e32c85a28a8719642d345418cb2167a16ac63305a90b6631982d88a7f18bc328453d8c5e1952184c65b06110c1632d8304828701d40a1414180ea05020a3c075028d0e3602a838c871f01541c7405f8782017a29cc6331fc514c61ac8fda89eb00e47e444cd80a63e721c8c005171d0e2e0028b8c870300145c542f3800a2e22121c0051709085e0028b8283cf00145bf41e3800a2df2095c00516f104760028b74812700145b84089800a2e02030c005172100ae03080891dba3c0c79081e7099237e473890f31a863c840ba8f0300a20474015816b1e9a11ec0958f4a805700ac0fb80bb019e06940368263009604ac7a5847f08f63cfc0498f4c81130184121808905e6078c1c840938826024c83186970f4619ec1c0800883c7085c037826505ee078c0d282390d9e1e4c1c544c982ea10be02890768113090c04482f39cde3b4c77d806d05ee09bc0d282f28113090c030808907230e4469243f38a46009a1f0c5ab0ccd0e460ba8051022e035c6f7811d072204ac78c439188fe3c4c1cf8f16864b1e1436c42f384721b3c3c983248113018404482f287170994192c6c3009603548304089834a05d41328051022e008400780cd01c2035c0448bf505aa091c0ea8e6885eb05c473f848308f639dc1d18e7c8113030c039813b02960222179c24300c2344c0ba8051022e047406b8deb02563bbc178c47f1dce0e7c77642ed81860b4e039808884e7014488e4243829201820f0c24b048e36ba09dc06f02d20bdc09d8136829301440ba8117001e01447f2406180c205247908f031c7a07840f3c24b1ba50786090909f1bf105260f08e6f1da63bec719806d02d20bdc068804b04de069411c81490d9e1b3436987930f461d2435286fd0d6604548a18137067213c40a58f2d018e05e40ca41e1a22e079c0f08dc104aa3a5c10dc0371f91078610b81a500de012c13282f703c208e210bc24b1b5507860f086ce83cf3b3c0f1c24b1b7507863c986c303ea41820efc02503a9075e00a8023071505260368148835305e428a8196833f01541c8417b82f214120a4c13d027708e43ec86b080c3018409d81491a26048c710414981aa052469981231c65052619e81251c56048c692412584de012c0b49143024a418206ac1f501a904ee6a181231c79049636187930dfd03560fd8d3280c333b40918e1680bf4204001405b8e0a1c72016c68f0f421aaa001c00302f600b45ee817320fa055c601402d800605cc847802d174a016c620824b0e7a30ba016c0030262017c02d834502e6423c330865f07fa00b202dc00302f605cc03a865b029241f40ab805b001e00540658060805b00b4121405b800a2dd40908b72805b0f0c02d8996805300dc7e14003800a00a4890800316ee2fac29c8285005a2fb406a8217048e2f9206acbed17de014c1a2833d03c222ac0d5820117c900b60018029224214e40168bf3033e2fe41ce8bfe800700a4890800500062e0461780d51882049410b813a824b000c01480d51882448461781250277091c6044125800a075c5c040d5800a0bc45c0400380524484304861d0c22197c00180d505ee04ec092821f042e19441a282d303be06a42fa81e303ce182430886510cb60cf450a82e11225079e32c865b189e0c946288c490bae28fa0f1c2852191077e6238247181906a630e860905a60bdc0ef81a9048e30420efcc4d0353132c0d4413b81aa0bdc0018029224204ec0f182730cb6077a0f1c285028b014c0f3413b80060d12092c0d505ee000c0149121000a196c5bf813b068a049419e8a08824b00140928fba827700145bf8b890cbe2e4c2f8813a81ab00a48908003000a2df461580d5042e445c35f40d5800a00a48908b7d018e014c83f80292242000c615833d068a30d4330865f1742035461f85f1186e0ff42ed83e714a103560148053050a078c002912116fa031c8594003805203548909171028a0bc417b8169000a197c32c865b17122e4c20885851456000c3d186fd043608742f684f48437032c13b82a106720c9a0a2c0cb00524484029800516fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9e34186d48ebb159c32647398c66199a391c4930a3116362da858c8e3f1d3428444d389d6134a37ec7410da31cbc22546cf8202119a35ec18f031202c2350c10305ad1a4615b83048ca306b411f45d980e201bc0e3452582060b62193c7990edd071e28e858e8347040c2314171886e13520b0c0732331052633c90e506a6067207bc14902ce03da0a4c1491c2a05bc739414982da05a40b88e18827741ec70c40f782d605a472040b5817a02d405d8dca80fb037c139403781ca0adc0a0402b839e074415c82d4805300ac01b8ecf00521d9a017c0430e7100a678b8029017205246e0402980523a5c0d0804b1cda3c5c0f7875d00523a5c03680cf005e0b3427a8f0d029237040a683eb010a1a4435086bd0ca2071c07b403780fa016401b813b218233b209dc525006f01f4059802b006e33b46f180290ef500de01586cf006e05d41a185d8806f01f401581a3006e02e41348327005204ec6d781ef0f4504ee01581a3064e00a482a814b02c20b6409d46cf8d9e14960d1802b0e3e1492367c07d034600ac01b80b90e3e0c9c01486cf1c7a386c0f786d08d9f1b3c0908d948d9f09a42eb81eb02421b3a292d0c1064d0fce29283f285eb0bd420484131ee10bd67c384071ee501f603e81a300561bf473d81291bc60bd43c687231ce11e3617a80cb04d2012c037878d033607ec097834d1cfa419c28a8e7f081205c434e478d819602ac0bc8e7f08121e340ba8e168f1b09a4025806f02da1a7483387a906990bd6134804b00de0d0c73881fb025e048c73e8e17069a035c0ba9067225e046473f82f508121a72391c2790e011bf601581a300fa1bf438f872303f61b42391c123099238f2390c4df207d1bf637e871f84f20d0c380c17706691bf613487a50e011b46134879a865b09e4153407d8056068c13481a5009601f48608ced1ace1c7c19683270bb309e419a432784d206946a1879305ee05a41718326865b0d0c6a182f70dfa176203ec02b0196068c0d2804b006e1c8c6768cc10e3e04840968cd71ad2014403e814b0da20d0c196872080fb1c7c06581a9032a35ac1a1816b081201f46a147238056032c01487231bc61dee73482cd049e13d46d58e750066175c82a8161011a089c16c83f70f423a02391c02b0052068c065877b0f5a1e341a187228f5b0524015413b8056175c11381eb006600a406581a304d2069436780cf02763ab47a782cd011a13d41fb8f350f4316ac295896e8ef700a406581490ef61e3613487a30f4206940f7878c8f5307ac150471f82ca05dc0bc8d430e3e35aa01bc0cb1ace39ec70580291d7e093c6eb84f520aa00cc01b8161011a3d241fb8279068616b415342f186ba0d6c31241a38346344c0948deb025e048c7778e2101ae05d4178471f881201f2135c06f04d642120d1c02b01921c140d1407d80de09ac17b807c8e1f136c1fb41a3805600a47468deb1cd6068c06481491b761c3c76e834302ee1c7a3d2c1fb0f351b3e0d286cf1bf11e8e3cd87a19ba6093c756479b834a1b3a368cd430da233023c9c1a51a861b3e17b86cf04711e4621b84ce8f1f10847f3478d9b5e1c3c6f447178306045a1b3c5ab0b3d0cb61a18b8705e609e413480730e2e02c467f840303de0cb40b58d6b06ce107c6b78d5d0a8a43f436482a70cfe17542e1478b801a3f1a196c269034a01bc025869d226a0cb2177c05105dd0c9e19382388bb30ce42ec478589be199a38bc34304f203143ba803d0e2d1dee1a1877982ee06523bbc32b01611dc6084811101b63fc23b5c0c91f8d1da62e280b08e2f023415381610b5a199a0a4c0c921a500de0d180cf0e2e04ea015c02b006e34cc09181291c6613246f840379df6445c6e48fc9006e093c751402b805605243b3cd25024604a471584c91bdd1d8e38a837a82931d8c0a48e2a8ec704843aed0c11bdd0bee81a82fa8eb70d440cf4367850e3f4a0e3c367038d1b162d4859e8cdb19b4362475587d602123a9c4df08c51d26241819e8e8f0d441bb4745804a0de239ec62f0ccd1cce14385d08e1703e40e4802680571c2c015873304961cf2399c24b0e650cb611c82eb06591cf609184c91b451ce622e837a8e6704a46ca471f83361c7c0ca470b8056427c09480c3000a2f0c1238de9007a0bb40b086670e2237f41d58e0a83c3108427f402b805607841258ca883c3031c38681e08d9f1c2c367402b8056445c84f8cc1048e33fc01e812119ae05dc38d81168303060421747298d7e1972391c1770e43066c38fc4dd02c51c767ee85348e37008407082d503a91c661a8837a8e2f052c82a42f185e2046238ac35706aa1892388c03d07ea0232387c14d0da11c3601b8fc68e17209c1a646fd847220cc37e4701825237e2368c0cf02750c9e3688701064d077e00981de8e13012c8314669809619a2382c0351f8d0e261318388827709ac09d46ff80e22e9a37dc04d16211bd62a68fee8de3138c7fb46ef89c23fd2375c65b1ff51b861da8fe88a6718a429945358c5214d209bc06d026d076602581d8827301b409c413d80da04f21e5c07107950e16026838483b7012c0ed41dd8096077208ac04902290f2603883c8879b01c41e6408580d60212167c62d059d1136315844c88a318ac228444f8c56113a225c62b089508e60378238879f01c41e744498c56112236ec3171f2d) (ReplayFast.packedGroup 6 0x2f5e1cf8e4697a70064005837a979b2f24027853f179a2f4c5eac39f073a35fa5e9c05500a2013c6b181231ca92f2e321853e903b20745e48055009e2f2c6bc839f1ef92f4621a8448903b2f245e5805100aa12243f583b508d9205e40b864310392f3e3218bce902f20745e78816903b1284259881c979f0154028843b0919205e25684b3102d2f3605480a50c86140a236c05500a2013c6bc8cdd08da358a5e5c0a9014a1ec42814bc9979202a405285009793013c0288bc79cba048c6b941ed83da34ea5e2c10905b12f0e3e782df0fa11d563f4871e829b089c03340cf88fe0462016c0b902d605342658755005a033a0edc27103b52ef6270846080cb00e403240cf819e053409c41b5836a42d25d3c33d041e0a525d0c2d31f72023209ec4cb027904560b380d1022905be024816f0d392e76061815905a51c26220867f86c21892149c0db00220ae4083428d809a15140388585034a0a3438481db0d920a4c33f85c2851b0a3c1468ba70b852e3e20e859906c20f6a441c6550d3616223eac69b0e851f263e480ed01e2220a3e4c84f01de250a3e1c7d50f8603c43e447d581de03b43ea4b858cb6199a5aec6390c9928be1b688018a3a14b23fec80b09211fde1b585670a591fce0bb8b5c8fdf13ac3f785ff0bfa162483286708fdf13ac51787c68fdb18dc32647e9894a158c3f2c36d0f51111e2ff84470a691f762a9851b0a5a0fb43e9c6a90ebd1f1e27584ce8f8304bc28747b5868a0a2c2ef46bb8af214fa304c6cd0f010f1e3118ff080d301a43ee43c58b0a3b621bbc0a3014201e403b861317610c060778b9285ff070429b42b58952054e315902a82770c4431582fa810302046d283e51b4102061f383e91c9501a60348b83100a02043f787f3062201cc03a813b0f8e054c27081b702c61fb408184e90fa6127c316902a82a704ec0a987c68567109c1b48f6682a71fa43f98095003e00347e3815309c61f941bb842706d2392c0918d5282a718ac188807300ea058c07481518f6a2e6a09dc09f012a052c0cb408180d220145c180a3013e007c03a81910f8e1fbc099807f0fda020425f819f0a0a13c409d8e8308da39e2040c7e903221f1c09980950036003403a81091f8e03bc65881231bb101fe25e87b080d32e745c18b85177a1f1c3f981530fde1fa41888627026610dc32e90330d62404c341817109a201a43f2808302a101a620781330f820c44039806900ee01d40b684db10022eb43fe8237078e36a47098b8f00fe02040b78601056a0acc2c586090b6e449a0b6c4db1741054e3f7813309b218c43e083110c4e01e4039806900ee01d432e86b10d661aec17087d30cce054c3fb87fd046e36a41808e6d1c260bfc12c807f01020ad415983c5078e09940b690828fef0c442d485ab0fee20043f2856121f1054e0998311037a3fc416c82ab01d22e3c127815297833e943394bad80f201cc00f800d0b562eb25dfc36f0a592ef60c887f28c0b18145ddc6ab08912ee63558604970b2ee45c185070622189c3e38bbb170a1fa433586ab0d5e01e4039850f177a138c3f287ef086e2e6c22483eb07ca04846d14bbd80e601d40b180e917361fba5ddc07300ea13840b1810305c21f4a5dcc14b0a0e2ece04f8095032d2ec62cf85430b5217425d7c5b10ce52e862d68ba0975b0dec1ff46e98d1e1ba25d5c0e902c52ea626c84b90ef52e9e33d869c974b093c1238dc6974736b41258e9e974301e403983fc973f14742974b9d8142027c03c833700052e6e2548b99886e112a5c9c4350936112a5c8c6550d1617725c7c07700ea0c045f490348df308dc180858b0d361be25c6c6550d1e14b25c5d1050ce506ee18881ba9713159c81b4b8789d613425c2c7e9094e1fca5c1c01b013e045a5c0c4370da31b443d548d78f6a1122462c8d706d6231217dc5bb0d121edc5bc41bb846e0bea0dcc1b9037618925bfc62503760c2a478c40d06960e1447883ce96fb14542814b7b88220d2c2a2838496f318f43394b77819642625bac0cb02f202c25b9c421071d2dc613a8b6f835a08f25b6cb6d1a7607ec76b4b6d841e07d41068d1a8f671ecc3ca41a389ba12e421d81a2906b147429a482d905a20d42a9853696d70da41b6881296d30f9c1f28d9096cf177c345879c96cb37c46fa85851bd922ee45d84d096c7150c2d583d896c3030c6cb4b5f876a0eac7264b5d80ee09fc0584b5b9fe6123c2d585a096a703948214b4d808a009a031c0af013a018a588c5db0529294620f838e901710644054a3f8b1628ee1908233060928be35687bd0e861a6c2da8589145b17ec33842a9818a0232151c2a901360a8a515c2370b6a3c22514c15f0ccd289e2118fbc943310ac8014991892a409a4c4c51b0a5d260e28d85b90a5e152448ac6810ead244e28588f78d5e1ef2471c4d90ccd238626c8460822303640a0410b8222003c08548c18b6a19ca432c321222520a606c8142904309fc19a48118b52199a405c3591fcd202630a901a900f1b343b7437d837a3fc21bac37500260df23f0c291085a1f6e2b186550fb31a2c2f147b58d5619aa3d8c64320351ebe275850a8ebb18dc3ae47ad856e0c2a3d4c72d0eb214b42ff844889af13c426b47a5856e0b5a3d1c2b705a91e862d886708f370a742f747939f5a096a3c6c6550d36163a3bdc43b08c5)) (q (ReplayFast.packedGroup 6 0x3b3e18e862b078226dc041866b0d523b3a73dc62b06de39ea33fc35f0cfd2afe55f8ee78caa1a6c75f4e81813a3a0276ec5750a7d3b6631581c51c420b3c301864b8c96112a75fc51f0b761622756c62b1d7e3ab41b7831f0a3a1eac44186cd0b6239c42964ecf86d20fba5d7cbaf0bd93afe18f82fb12d93ab63158e6b863e39aa751c54d145d3a7e36687f69d2f1b346124e83838a309273fc31f1cfd3a06057841d18e640c42f6479381061e4a73fc62b12de24dc1b78e7d810639ee33586a907dd39e62a685f29cef00f40454df59bea240273ac6e9059d39ce2d88e718a9a17b2737c52d1f5e1fb2736c6ab08a11f4e3e983ee9cd724cc49a8e698b76220a1b0c3610a4d1f7621387dc9cbb10d43684849908a21241b78bd09cab159c62f4807908a213c1b788069c9b13bc8154e2ba02205c2710c51d21f5220e28e88828ae715cc2ad88ea9c3701e47d0846108c60d4c07d8026992716ec6494e1989e2133a70bc63f09e2442261ec079004e041c61e4c4f815a0cd243bc877189d384e2778af28d9f137c1b986ce9c171dbc36688009bfb10b42874dfb815a045a6fcc73f0e3d074e00981d29beb0b744cc4df185ba29ca6f1c0191bc537be22080269bdb114422482cd088d37660c88dd89bd705dc1834de98046004c0864de3815243926f0c2e512453766172892698ff0db463f4dd789b61cf26e9c4bd1b97190c2434dc983de15226e3c6ab0ebd330649f8cc1128d36ee21b84a719060b2c3a04daf90a20c644924cb19962212a6d6c2dd14e936962b085de9adf31dc3f642cb8e5e0b2c2254d6b9a4a2cba6aec131060d34ee2168c029a4b3ed46414ced85560c1a3eac7d5190533763bf85dc99af10b42ee4c9389e2324a662c63d0b7219c2660c9490fde2502648cc9115d932c618c891e950b2a242dc8a8499270e0c7c24c918b722b9a647c53f0cae190c2604c8d863a40aa645c5b50b762cf2644c5b50b762ba2643c35f0046190c642c1170921312e2da8c4a990710dc3e346f5886e1f1c25390110fd91b8637a86e098f310dc63c817098ff257c4b4897d086e129c63dc7c718f3405422448078a3a201c2964c7786da1ea43cb4c7582e6050a639c41d0be131c613f86bc98df230c1a24729862a1ca41a04807900e163a634cc6915c931b61c1854698d70db47ff4c6985ba296a633c2dd13493196889895298c7189c315894a98c316e45bc4c5f8d121e5c3f64327864e2d7262cc8070a5d315e366836d106921de18e831510ed314e3cb864c90e7314c18e831510e5314e42383191235314621685e2989f214c18c8926989b12745654c4b8b7625da5fbc51d0f192e8616e8a7e851b24ac49389230fda1474193858e84c30984146470b8cb62e82135c1cb0e1505a60b4826a8e37035c38d49838a9e260a5d3c63d17ed2e961328ba697472e945d147dd86d61f7237cc3110df12c4605f8b10871302ec1c44bf3862640ea5f6c3a517d92fc65f88bf28fdf16d43f7413d82d604f25bbc27916ed2df60bc8b7c89af10e426b46ff881a1bfa37dc26d0df5305e2028c16982705fc6094bad89b62eb2624c54f1311311e14281e8800b00147ec4c458cb6051c011865920f602b4872817d0005310e32c80a7003202a4872906d00052f3e25d8bce98833c5478783991a4d30ee2d485ad1882027461d4c418b5216b433c4c3f847e00840a14c3d86a6119a412c51f0b1d1766036807100de404c34185d90b1e20942ff84d49877023400983de9873106c33c4c3781e22e4a61ac54d0a7d30ce1b5852c986309dc0a24c2f8042003c0e941ab835607925b1cb630b412ede15b8306842b08545db4c2b834207bc0ec4c29884606142804c2586de20d2611c4d908c504b60968cae9843158c2ac856d16952fbe1cf8c008deb2dac37a46e196d635d43708d7a96d72dac5f74c1f95d60dbc55f4c1d834209bc0ec4c1b835a074260cc4a7206d305e1a483e5079116960d985a48cd309bc33440e781ce410a60ac0c700cd304e20d8500982316ac29183d50a8120fe41f81bf0382213a41fc83f038a20ea607c0cb0541172e0d581e88b93172405785ca981b00fc1694c0b998a048c6f0414d80723f1a064c0c90299076e2a281da97fb01445fe8399073e392a604c4df08cd301e1c98d72980b10dc2244c03a052143a600cc0107560ec47bd4c019eb60edc7b0403189c21dea016c03100592ffe26f843b08cd2fe61318bf897fb01440278cd317f70e4c66c4bed873a2fb25fcc2691a3d1a1e343843097ef16e42a34bf58c46185c2484bf397e63d741dc8f6097e70ebc1d88f7e97e30e641d283a31ed92dae1d1839f074a3e2a40cc24703c50bce22e8bd280bf017c17943e99ace0fa4655480f96d6203c1b5881897df2fbc1da83b71efd2fbe7bb83b91ef52fb61cb8d5283db07b468d4beb8c663ee25f4c019001616b41bc4be7838a14da5f2c5ad0b520f6a5eecbdd0fe12f8e17187ce97c3146c2964bdf824233525edc05517b60e7c1d58dfa97b701540278bcd997e0e4c65e4bc98c7e442240ec81d17b612ec5e68bc900aa013c3f88427085a1fac3ff87e30aea16b426f87f90706090c39c8bc297b72f343f88bc917b610b43ff85750f9d2f6e3178bda97bb10b43ff4bdb83d60064005837b0af21f9c3fa80a5012e013c213836d0fc6085c2d68fb9032d) (ReplayFast.packedGroup 6 0x129c325866b0caa1764355868f058a37b422385291f651c2e1b688d68bb3257c5978b19063618dc60c428d8c5636ec18d8d6a81eb0dbc46b4009801221dc7f9865b078203d46eb80eb032219e41ef80af015a1074639802500460d7c2f6829d047e050c6e9854d107e0c2c30b901b092613cc28e852f0eae1d7c34186ab100e21247398437051913ce4458347112903d631784f30a420f042ec870b01ea17b479091a081eb1474315854d0aea20fc448852f0eae2e8407a470b909a212c3ea8f148bb318ac427888f1a4a222a290c65b1f7113ce31583c10cf20f7c057841d1d02009400983530bda075411f854d04a23eb416382cb068e3c0c59981bf084e13ac7624347886e18ac28f85bb0c7a3afc412876f0f6e1b6c735867285972c5c6418b1e858f2a8c5568ab509d618f441287b71ca909460e382510eae28ba128d0130d063dc20e3c9651266256c4b684eb084e16ec7c740eb832230fa004c1c710ee03ac00484db0a320944249841d0bda153431582e106363eb40788b8081eb3eb44454009878219e41ef80af015a1074639802500460d1c11f828b0bda153400480f5032222047cb889881eb18ac32d80f509ba199c307830506421ca47d68a8281eb220444c8f4910f100262a680f5001206447c2400985d60024249851909ba3dca07ac0f503220a3643d8f97111503d62a6862b01ea137428c8493026f0c6c62f40f590f621d47a4888a81d7071c43b83c101d6136c28c849304a2107431580f510aa25cc0c8892b062e3bec44140f5826e03d2128cde300f243940a4801301861c2c5ce82d30c1e0c2c6388306826f18ac32d85f10bda153462f87ed0f2e199c39f860f02e204c4185830704660d0c18b828c81eb212c0c882e5123d03ae0e38877078219e41ef809d083a008c00985ed011a153407580f510aa25cc49d8f49032224aa07ac25109ba1464086849302c61fb40988e2a81d7212c0c88ece801310dc31b862b05ba317c3f682cb0f2e1e543a0872d0bb2133c0b8844b09e603d407582c7026e451484e85210a3a203400448258a3e10dc315873f0eda45140b88ead10493dae48f895d062e3b9a737c66b1f661aac162844a9cab16ec31e8670990716ec1b484271ed5181e21b88d6838f21dc31583c1038e181c72a8e6f1f62320c4f74fb18d5a0c6c3354e6f8c560c6c7e14e5586363ec2303c3c10c0e1e8618d8e548c1b0dbc3d446078c0e36ec4f346078c560c6c819868309333afc58f41c792223fcc1e08e6f0f423bbc7e981c7109a18342718b850c0e159c7e584930932121c4a741c7886e147431b862b190613ac3a087430d5a1b6c34d87bd0556071c51d90389fa7256425385671f9714743f687970eb21db4297824d038d1e8631b83c112b6259437acc8309d61bd4356854d0f7a1e842f64e6f878219e420e85ed0a9a242428e8e6f0dea241a737c9591262129c7374c5798ae1eaa7d6c31b1f5939ce1b78e730e621122692c31b1a4936ee3158dba9f87220c2dd8b2a9f2f0c6c5fb4f0d862e19aa767c95b123e3d244984e71866a4032735c32105560c126ddcdbb1a4921de7388877029618ac1e08e6b063a3b3c61f9033202627ac64189e08c9718ac0e287ab0dce1b3439782cf0c02180c325852e9cd7052c31583c112be39fc18f8c3f206625a45d0d013190521de0a58e7110ee196c7868ba11d0243940128023002607540878e8121ca0d4c0798ff313e6379e31581c50f56379c6f286e70e5e0b3c30183950895375e7408dd70cf12e86079862b07822e845a78b2f1cd610dc3d58d6b15821cbc5a1844b09b61c8a5d0ce5517413c360a588770c560f044af896f1cfe40cc8098c8312d2375c72a897c9d5b08cc7cb415581060552738cead063a18ac1e08f0d110607142d88e711c413c361e0862b063a40cc3418f0c9f7704c41844f038be20a744754c3f80f2136c7818b85015e02b4639860f0686403461f8304970318ac5c08b249f6318ac59c8d2516493eb60e28e209e9b190c3124f03a1ca004c0a4819305a53ab6756831f0c560f043d588830d9a16c47814ead863e3d340a58079078219e41ef80af015a008c0a1900d06423ab27cec4db0a313e5e09882ab06153d3631583c11e993e160a18343061139be1b78e6e9ee7050c7a54f4d8f5640cc39790131e993dc675f895d1906259a7a6c14b12b610dc641896509b6146424987c908953d2e19a83089cf70c9434d825d0b120a2c2d885f290771474314892d063e20ea736c233038d39ae18e8e7a8ee739b43af46a986de1dbc3b986cd0d52309412b83ee908b18ac2d68e6b10893a7e315896d1d3e213a7a4c31717ed3cfe28f85bb18d93cb614e83449e4344942fa4f1981960a8478bc0ab03293c5675f885091af18ac46b48918a3a153429788910eae1a0c75f47678a3a20d429783650a9a10042f685f500f616c414585890ece0972789c07b02a93c3e14e85f09e1b3afc4f84f039ce228ba72ac62b0956395277dc5bb12f13bbe31587ab0d9a3bb62b38a2e9cf7020c73d4e738a3a1a3c34d88011ce6162274fc31f1dcd21f63668c350a5d210e01e809090773a7c3d548079d7e21f23e9c6170a7d0946422884f17ee0c5c42182510a9a15a441d829d0be90946422884f06de1474403852d04a21f4a5fbc36f0c5619ac3d58bf70d521b341f7824f1849))) (q (q (ReplayFast.packedGroup 6 0x378c075828d89b2209433c83df015e02b4012802300260d7c1a98873109e30f2075c0eb07820a344b1896b09d61aa61288978864f1b9c165c601059d0a3641d80eb00121c8c1ef835f06a613842338679015e01e41e082cb10a60c84193831b0a3a18b43d590330d52404c42381c50519214e0ab900c8e4720ec075831b07be008c33c80ad028602bc03c83c1201a0c8416583270c5a1a2455f86a90f6e1c8c44e84eb1ca9211e30187c6864f0c9c59542cb964a2ce41658b4a89e7031416940eb90760f7c1af80130046009433c841d05c2378c00483c101d621cc42384e11c36124c48482c70c4e13cc2a685690be60a7445348478cf202bc1ef8023015a01e41e08143201a0c84193885112ce257418f84eb220d03ae41d83df06a60d7c33c80ad015e002403c885305c220ec1ef8013004a378c00483c1110a03ac2708e1b09260b1c43d40eb8a3a0f7c0118679015a02bc31383c1108e32c46d780eb04a213ac490488585c2378243dc2e5124921e618b892490ef0c5c490487586160c1c13f823e90e713640c88c3c90a71364162884f88ce055c738484d884e1422425cfaf0c992126301828c908f3dcc119878c908b04c441fc32106110b1605682c490770024412c6310b5a137c5c2480d87660eb41d08f5a900f1eac146c6e70d9a0b3c14685348fab18fc28e85bb1d7e0e0c2a9876f0db2151a391c31d0caa14747d68083038a153473d46a99dce2cfa162c09d03290a361b280e908cd03ae19d8326801300244e3828d00120b1407585ad07821c8c35440eb858a0a342d680eb0c5e1484004887307821f542d8862d1106270a3eac5ad07821aa63ea85ec858b0024075828d0b5a18bc2908847063e250c4a28629078239a2146c00907820b14354828c8f9315d414e822a8d5319e420e83c1100e17cc14e86a90f922b7c2b588d88f9318b43e4480787821f562a686a98c5a1aa43e4cebf0d360c6c32a46a98c5a3eb456f43278b763afc8328b78851b250c4a2855305190b1633c80af01d602b41ef83351fe6009400483c1047e0c1430b8c87058a30d419342c5927e251449e84f104a10a364a1892d128a3afc1b58e0a81d70b1414680eb0b5a1aa4391c41d21ca008c2e980ab06520a0418283090c1e14840a146a98b5a00242f6854d064d03ae14685ad058a00241e08c631296250c07589410962159c279cfcb18bd0a36162800907820a343548ae5063618b427946a987820a3431689c3138a15447d645d987d636d2193c62d1f5a270a165c4eb04a10a3649f894b128620ec4238191128213ac14642c580120b1416582e114c50b2e1658009058a0c54193862d078213ce44184998b762baa193c2dd05890b2e0048c69058b00241628942858f3afc2a88326858b0024162894b18c60f044a285bb1d7e1544441876f10e61e6426e872316b90b160048941127e13ac1e0828d928a094675f90651ca905c61b6810f945e2eec3af40099fe600242d683df004a008c009835f06a60754128810f1ba604340b882c7058a0db40e2828c858b2c8455b8b07168e0da416242c792be25bc4ba895306da0b1627883831ebd0a360788de482e30024128828d0b5a0f7c00980230cf210747f98665015e009411f81d506a602b461d862b00f20f0418d81710322050c3359033201a1a9434183431d7e17cc2a68fad09e61f240aa8ab482e30c6c0868f7302c604c43ea862b0cd640cc356868302e21262146c5ad0cf20f7c0578025047e0f042d6828d0322211474f8bf70d520c7c78a410f801216b4332825107be009400981d506a6008c61d8ff307820b1c16585d9058a043c442831b1bcd0b16315814b058a04340b181311f6205c22ecc2e1169d0b2e4be8e7f0bb10b1e16380090b5a0f7c012801303aa0d4c0118ff305961f56086831b01e2379a165c2c70012199461d85ad04a219e428c8493015e0f7c012823f0026008c20e80ad0c5601e41e0831b0cd61ab4165819102861f248068b81068639e462f42cb9ee604340b1813102e237c459242c787823fcc00485ad0cf20f7c0578025047e1994128851906be008c056828d0322050c08b830b0c2e12442614251801216b41ef8025002607541a98ff30782094437a82c705960dbc3d0c31b038a3acc75a839d1fbd0d1e18a8fb4859718ac5588d25154d0b1e3158b211a4a2cd2128c0090b5a0f7c33c841d015e009411f8353078209441638f970c560b2c7d6855315490b2e1a3862b1a4a2aba163c2c7059610dc1a38b3306360da425288d684a30a340e382510a9a17cc14e82b3068e15ac45342b3926225643ee895c851b18ac7b58347124a25b47a4893480130acc146800910ee3fcc32d8dd701d6064433c83df10a6225c43f841d18e600940098353038a0dbc14e85bd03aa3acc75b8e8b0a8a226a159c009051a18bc43b83c10f42148415947a18c56224c4468d2510a50ace7f983c10cf20f7c04e80ad1d0231cc0098353053a422c32582b306da1e8427884eb190e2bfa3d0cf671ebe0e7c6ab42b3966a2adc27582b28e53109c7b346f592de25a449b87dd12e9192e5908b19154e1f74593428d90ee00241468a0105c217666ec8852858b257c597888d032236b2146c00907820b142ec864b051a2d0a325c64b0f422cd2325c6370de9176663f896e858b18ac4af8b21165e2c6418d81c50c6e) (ReplayFast.packedGroup 6 0x4422184ce7101363f1c49e83090b4a09d4762493d850609e4762483f89d620fa2e7cebd056e248427d865b09c6047c4a885cf06420c248068275050224344b28ecf121d173e75e82b70c52248432d84e3023e173c738809b0335173e63284fb0156026405682a70b9e25944a883171d9e441449e4ecf8b6a0a447984965925210b44b24ec58452236275fc893015605dc8064bc9921218b418d884f17913af656f830691b30b6c46c4eb78a3a162a5e4cbc913a13196632894522093a7e0e2825b1d3e2e7a5bfc65b16fe21d275acfdd10013ab618d81c517ce096c74fc6b30ec13a5e25985089d170db46024873885a21ca740c36d0c0d1d56216875499bb10b42b187e919b939fe1b68563086e043a73dc62d1f5a29ca446c88d10e939e618b8a729ce710dc2688cb199621d02736c95f126e2eec4a34ba18c520fc618d81c510fa1eaa12bc36d094a18a449884270a121d343ac86cb0d12309412b83f0967f2e8459f4e6b8aa62622734c945170e24da70dc36b038a20d270cc493205536ee70d8e191b7524ce16d893296bb29345ae8a7e9c573a5c3d5470b89521c2a70dc9271c3312a41b6831b0c0d1ea63d48713077d384e3af86a7077d37ee213850e9bf30c5c5c34df1837a14e263cc3c306de301463c873102621a6c736830a9bdb10dc0b8c4a502e125ce4ad894d126225cc6f5c36f155d379e16d894c838f296c0e3891a92f30c544bc4de18cb621d418580211bc1379680987569bc70bc40cf4de1804a110c0dc4dd98c5238826ebcdc70a6d374e315836f184a1d7c34786ab0caa112421a8c629b97122c246841f0a0130ee0088021187536ee5ae89189b6b02742814daf951210ac527493992c22d7449c4dad81c6046a6b5cb9d0a11349619082330d21330646482e3149130fe3968c3e99631cbc61fcc3f1735324e18b8c87895240aa253c4eb086e0adc2538c830e821ee459c903902620c845db4c838e5e320a638c13118e1320e61f844a98ff24b449f89470786330263dc2b718e31bac29c4c6989e2404c2684c63862e299261fc0e905a930f63158b868e3f129438f4c3b821a2cea5ddc369084e2eae252902318092e863a0872f18092e763578786807f2cec01f8162970f109c4394adf82ee20861858821060d2236008802115bd0fbe12783ee8efb2704446843713b51a06340877c947f1dfc3be876d1f4a19c433b85fb147d2e061b48ffe96f322144bc497d925a25f448d4b4781e22e6a447c1ad111d0bee17d85bb0a3e28fa38fc43706d2109c5a38c0507861cb4552871e96bb10dc1e184a5168f0da4213844907da1a5c3984b3f886e134258ecab315ba2c747d48b429677058c061808c967310dc5c34b27862e1eaa58fc56d206d24ae18d831712552c664af89450c0d2c5e7f98486960b0af41824afd894a27ba56fc10d12492b7658e843715b92afe25589c09563444c4ec458d813e1632557c43511ad007603a801d10e92a96275895e92fb0c5c4a04979862e24624b9c317123d247618b891c92d30adc4b3c10305a925962da8f8f12a313bc275894c928b0c5c49349418786134a49ed11312a924d618b8928924b37ac4494921812a027c0cd48e5857a0afc01348df80ea01cc0b148d985be22aa453c63b1335226616d8898913b3fcc33c8dfb0921226617089a8912b10b47cf44d5a066404c82584d5148e0f0c535489382c6030c0cd489185b6267a447c275047d22364ed89b12066404c7d4488b8636407a442c3c30fdd21ee2748df91f3521ce2598c0290cb147c2dd8a3f16f1214e2fe83210b161344423c2331f7520fe2778a64907710ec25d84608fbb16e42ab85dc8ce710840cf458d8156061480644d3a066404c32a869b09d6134c3e381310bfe17f42c79109046620fa26bc58d0ce608cc1908fbb09ad1f5621c8e1889af276c26b89ce8ce716d42c485fb0ce51f2631687ab0caa1b9c19282cf04b601ec5d547a18a9a14f2394c43718f51c8e277850a8deb0e0c5d345d98876211a146c4710dae1d02004c0790012378c14680eb0bb220ec1e086f48c973d9c7bc83991ae51766316883b07be0d4c1af8013004a19e404e8ff301d600241e0808d03aa0b8439185d9108e192c3948fb11f351ca65508b070fba2c32391cb1916862cd442381c515fe2cec27883831d7917665978b4f158207143d084eb0bb23b121a3cfa510c9047e2d6873c81d70024075811f0567136425f8518823f03ac0048ff3104a19e41ef835f06a6211c1a3866509c210741e0811f056610742f6854d038f18a47d6411f838e214c42782510c5a2c7c55a8895160a0c7408f4347801203ac412867907be004c1af8353004a10740ea80af1fe607a442383c1068e1f24391887305671f5415984eb04a21ca449a487388c2124c442887310f613ac445472986d61ca2445c629063640aa43dc62910f6237a442c62910e6239443dc56b1f5921ce31485bb0636220a391c7230c5a214c4278251163e2ad4582831b023d214e57e8b3319262c5a1a3c679015e0f7c012823f06be02b403c83c1066a4034182813105560d1c3148807120e0acc27584d304a21ab443c866a900f147418d8629038a201a1a3c72313ce18b44278251163e29f41a384d2909f13ac70947d592ce1f544a7472392ca25b43918950908f12ec6e5472389de0942075c00900f2)) (q (ReplayFast.packedGroup 6 0x18a40a881c7088a135418b86550d1e162c4a08e6909d6190c5dd89c709c212ec41d853d06ca15345f3458b936e18a427586430682162c7d6854d1c3214f22c5c62912fa10dc38544d5820205440e384450c5213ac26a86890e9a162c2138e968b17293c1a08dbb148913560808151038e0c6c26a84eb124e0f0c128887889ab0c6c48c44458c52111426a831712822754314903320263e6c120851b13f11356222862912f226dc28e84d3048226b21a3cc351f59090681990130d121edc31f911320960d1c1204445888a18a426a894113491356314831b128a247428e83c30c7e10e47cd87410e861ab436d869b0f7a0aac2c78a3b222511162758629149e291c48c851d0c7e10e418d910909aa3ecc1a3c321026233b20e3c10102a2071c1a389ae8683190c31484e1097620ec29e83650681071e31481c68683153475a41c7923e292453a831b0caa1a3c70d4151838e05442758340868f18a46fc43418c5212cc18b902a85f70f0c5fb425389d640ac24f894113a90546080862902a2094c32182fb1bf2071a192c0e9037a0b5a17dcaa91dba3302129c1c70c520bec12989cc85f713bc4e64253862e37c20e3c9a5133a040427582b7132e0f0c12881c705aa040c52e41518202054412982fb064a18a416d84eb062e1a243db8cc512e90c962fb831516f10c26825884522250bee080815104a618a4148831705f62a9c21587da85f718a418b86890efe16d43f0425385f613ac2ea862904a6249c6d7888a85f729d448f85631cf50ad624e850884a717dc18d8b7882a304041a081510b4e1c1c27585d51d7a094c5278daf06de2eaa129c4eb056e335a0e3c4a918f1054641f86dd02a217545358daf1a4a127c28481310e960d1c5db4151856e1fbc1e18a4718e23492080c65b09c6047c184815102022a0459184eb062e071c16d8970838f169c15a8ae28203071c0a8810105f625ba080c151038e0c24490810104a50bee316831b10e504062718ec50b6a13ac40e8643062e111417d84bb10761dec080837111ca28fc3d0889485f70b6c4a1425394e6248c275862d06361a243db8cc514f9071e0a884e30612169c17d8325038e0adc2758252888b13ac31586890b161edc51641c795c20a442da81c7085a1782192cad1062e18ac19242fb856e29cc52d84eb095210b42848c3f0e99054633b84e30cb6047c0a882fb09d618a4222897b0636211a222c4e30cb6047c184815105f619dc35f8789088a147431483171e1a134c2c586ad0b0a2ce4098888d05561f244874847896640aa3c4c4eb0c52196c271811f062e1a2432a87b70d1e39543c4883b06ca20d40e289768f130b6c4a446bf8c5224a4544831b038a19543d5868f0e5e20d41b2883b168e298233bc65b09c6047c18485a702a20bec27586290cee2a246498aec8cef196c271811f0612169c15b815105f613ac3148677062e3c3434486ad0f6e39545748c71167119de32d84e3023e0c242d3815105f613ac53084a9056e0db46388b3e85f718a453b8b2d05f60b6c4b042fb94ee0c5c15b90330d060bec59445f78c521a2481987b720261a0c33b41518bee054233bc4eb0a3a16d433b88530ce1094e254850b0e9a1cb439f8b9b167203a40988924838f0c5c3bf8e710f11054612989210c52138c1848c5909d620740e386bf124e0c6c07881508d7f138c184825312423164275881d0d7e071a2c5c4eb0d1240cc3db90130d0619dc59c858b0642211a0e3c4e3038e249c52f831b038a20ec1b285631fbd071e27185b5038e12ec41d877b02020dc44728a54838f158c0e34c5994ea16d462c8cdd14ad316641d83650ac61f84304880084a70c242d3870709d63af42548754849314742ef824904a6316475b4ebd856e297c66bc5b514ab28fc3f0c56319ad1c1e53a8a570d7f16d466e465d87820a4418b86290cba1acc12e807b0caa1a3c41a836507f117de31483170fc10d063148317064b1a2432e87070d660d02184c65b09c6047c52a89f514aa0c24098884f1d7a1afc19285f70bf2134435687bd0ce21efe2da89f28d7f213c5908af3062e16d431f86710f6e1efc36386bf06823b1616d895a9d7b213c5348d2514e539ce4e6863f0ce216d44f04e6780f60d941e083f894ab18a418481310cb6138c08f8e6714a939c636386bf0681399e18b903320260c946f38e672096275a733caf91be3127c8154de789d613bc57c4325862e40cc80986890f6e1c1c32a83251be2379c82584d10bfa19c42da89d49bcf0c5c34487070caa0c948158341093e379a6f8c31706820b6c4a84a558cb6138c08f89a7107e18a452a868920661edc8098e671a4a134453585fd1be1399e5328a750c7e37c62da867094ab196c271811f134e20fc18d86dd14aa349448e4a55856e20fc36e8d251ce60b540818a549a4b18fc82586ad0f7a19c42da89a48dbb20fc5328a750c7e127c2da89130ce10d0614883411a4a37c436e4c658c7e27425e4c6291d6929b631f89028f9307143e4430986123af415b892114da2f22184c921061229b6190900d127b026c2e7c0ab03350c262e786291d7a0afc271811b09f6196c08f830905b620fc49e89a50b6a17247c981271ccd0c262e78ebd0c460adc2718921057a196c08f84c10d9e075418480ab01320a9c7e388d912cb07a4114493d907e29b431f85a58636) (q (ReplayFast.packedGroup 6 0x178426845a58c520c1c5bf83210c6a1692300c8991221111600481510c0204c4488844513b11806314830706422ac43db8689063624422f0c5ff1091176600489e48b7f0c5c5374589862e29e2120c1c90396009a07dc00913ee162407d800914020904004891081f70adc3198589001216fc5a18add0a7206f4375813101f62d1415a8ab3163a379461240fb801203ec5a145bf801228042c482b70b7e14e4375813119622ce22dfc0090b120adc16a84a90a7206f431980e90b7e2aac15a8b310b6a09342a78b2a8b7f0dbc3b98c248b1300244e5458385b6252a286c3171ddd135e2b0824c89ab0c5c74044d3933a0b74482432586de0d041928450849b18a41248689206638843bf86830bbe091c75b424984921dfc3ac876d049a2e7a24ace0b1d6d11ce1fb83c10ecd1116314831b0cd61ab482589e487e3071418d899718ce0d063148e2a861319347d78b9e856b16b4290425d8dae11ca00ec2e51331002600489e7001227ac004801d02a60972158cbb9089d0976321851d0c520fc448342418636090212bc4bb0a79094e314865d110509060e2824084a310dc07d42418c52315a07dc56306da12b4087401d801200740a980fb13b60bac0a583390a3a18a44e7903320263e9431f843909e2385c7d989070ce2134415885bf0e0503ee18d8906803b0024314801d048203ec4ed9033202626c44e783c30fa903ee004801d09c603ea120c31b10ed03ee32d811f01f505c628e87b70eb21b1c3b6883504ba399c2c440fb933e18a418b89ed1e1a40cc3568fa50d06135c32e81c5120d007615b896700120adc00e80fb0c520c5c3be813102032b7c5db40fb81f6296200ec2b712ce002415b801d09c6196c08f810109c60c5c15b86291e1a195481986ad0d363e944f68ff1037a197426b410194e2299c52c8a7b086e18fc27885b50ce21edc396873f1726134407481311d7d03ee533849b14e231e45254009820200240a980fb036e242431687ab0e5e27745a389c28203002407d810102e218a43d5872f13c22d1c0db89c682e318a432181710f55071e28e8ba082e3071428e887c820318a4004815301f604045528c87036e251a080c6290012054c07d865b0682195434781010bee25045e5854d1d6a0db44a4858b12590406321893f1d4614fa004c0fb020200240a989090c5a05c45908251160d05c607d800902a624243168c65109e277432d84d30d1225043db86710b6a160c1208a9d0b162c22004c0fb020205c427d81c709c200244f089d50c5240cc80986890f6e412c7cd83090262090411986010f910026314865b0a3a00242fb894109a609044eb858b135900264e686290caa1a3c34487b70e9a0b0c32d863f09de39cc4f1858b001219dc4d781cf038a20d476083e50569071e0e386290f561cbc4f08251168e2b2a128c6890f6e094419090332026412c184813100ee429c80641c78c52196c28e86890f6e071c2c5825309d625042698e5504822a7a129c6290caa1a3c1298ac51d062a6a129c9af137e0dbc24a8aae838f18a432a868f0d121edc28e81c70bee134c12089d6838f071c57c81c518922bd20e3c4ef1ce6278a0b8c0fb0cb6054c4a881710b16243431486890f6e071c72a895c838f18a428e894109a60904497417194da18a434490330f6e404c338890d0c5214742da896112aa10e412087c681f7054c222831b038e054c321825309aa143407d8edd1cda05c42f040fb8c86138421d84bb1076118c021837901f60d442ec8717091905c612b84370e3e05c42b588a08bc3228c496842706d612cc17f450d838e054c12984d50c5e16bc5c284e118fe39b449c8c4b0a19135632184eb09aa24c4213836b09660bfc76e88a485ff15ac02e8e1305fd163e353875e84a7071c0a9865b09c6047c26a825312f61ec40db84930eaa251a129c1530cb6138c08f86430a7e06dc625854d0a1a094c6f689488a1b337448044d589d62a9412985b5036e337449f41c7838e054c222c31b1211071e08084fb038e054c26a858f063613ac53684450a1a19dc0e0889e888b29b42758445001219dc0e785e08cef0a742ba83450cae0c8424985f9922619d22f0cec1078623fa26ac15309aa163e18d890c89ab071c0a9865b09c6047c26a82c90a1b312c53684eb0ce21edc3b6824d849a3ada26ac31b088b13ac5368c4b0ce21edc3de87590d5e2e7c2a6901d0cad094688989d4838f196c0a981c709aa1114129858b063624c44ae8e5504a216ec3db87bd0eb21db43578eb7049a20d41f2850c8b17138c08f44d58636257a222c1c70b6a39cc3dd868b0fc1094e18d8960838f0c6c4a84153856e054663d815705a904060808151038e111412984d502a624cc4f984eb07862504128862d12d9054e22284d50b4e054c5c3862b0bf22b841e187c70e7e109c3a68fcc82a72a4425984eb02a5135655184d512b618b45c344d58b4e30f4568425394fe293453989410c5a094a222c31b1cf20c5c129c9230b4e2d7452d41c78202054427d81c713ba094c42789b3088a18b44b783c3110a31f40758970888b25044f94253820205440e389dd056e213c22282530c5613544b38ae089ab0f0c12889f084a704040a881c713ba213c1298445856e2a7424f902b0c56259c54841c782a239e4080831714fe29a452683c3093e109c43d41518202) (ReplayFast.packedGroup 6 0xbee04d809906690b76004818910410b1e09b800900f612fc300425b8c2e406a126c3510719071e117870d045504de4b4807a81eb154c5ab407b8012064403d80f5056e04dc0e380f5056e183c03d824d056a096c16e825b11fe0c5c17d84d284b70fc447e424d838e01ec28680f5056e01ec31488fd1f5a15844d341c780f603d415b8df481eb03d403d824d038e04dc31982b505ca293c1b78a75180a1aac3cf875c849b01ec2d280f500f60934172807a849b093448d8637038a1afa126c2e50c660ad45228a5707860b1c52e4137826e0b74486413798ce249a07ac07b01ea04dc12683170c6e2e22126c6291252298412d8a89063610dc31b851d1cdd04de03d80f5026e1584314831718bd04de2b0862909ae04dc49340f580f6093407a432584823fc212dca7514ee16d42b08fa70fda0c843cb867706090936172824d151229dc21b8c830ede1ee44328a8684a711043848362849b15846b740f581ea071e1728a5e821f16d45b387ec81eb0b9426b8a6080f701ec07a86d7056e24ac12989ca81eb002403f80090322043c00484dd0cb61cf42d780f50c2e14fc2ba88d881eb00240c882b7021e03d449b8953128e25146f540f5821e0adc15586290a3a071c07a843714da0db430241c78c2e0adc126413f80ba340a087c0090322043c15b89c713c210dc09f410f8012064430782b5056e0aac087825b064a185c0e3425b84b62412192c43706da1b9c49a860684b70db407884b4821f0adc087424d8c520d1c48041718b6631b2087c90105b6266203dc00900f605c4087824d04b62cbc21b81910c91096e126817100f6043c004819104b631e426a8a52852316bc333425b8c52162455587ab06821cbc0e2832512c5093603d8171021e002454c8aef03222b541e1851d0c52298c18b836b0caa1e34347869707de20d20b8c07b021e1b5c0b8824d15161354597424d82e209342d6865b17d6096c4958e8084b7258c0e2836d106a1d5c7d2868310ca2caa126c171049a0c5c129ce8113c9093653c8e7f151905c65318aef0cb6180c57885ad17d6160a09fc36d16320c6c46b410f80fe002203dc07b0012064409f810f026205c438189c682e329d457b86ad15a504fe09f80f502e226f463c8a4712f23a020b8c10f026205c207ac0f5158a2a6c4a681c51ba503d64df8435133a129c4d7831501e904fe0878131027e05c44de8c7909aa291a0b8c62909e210e4268843909e217da09fc629027e2b145328c6315363c343558324827f26fc21a85e114920df46e9410f8012137437588751fe230ea03dc009021e064403d40eb827e163203dc62900f62c4c545831705222cba03dc0090cb605c42d68beb01d6196c2d68beb125601ec22384dd04a6255c56781c50499094e495807b0c520a4203dc07b0b122bec4b1863f02b20714183830b064208cc12d8e9f0daa15347d28bae849b16b431488d70caa0d94347847282e318a400484dd02e22794223824d151a1c1c58a424d8b6a093431f8670849b29bc2df825311ae14ac1264171801213745678a6315e218fc18b8ad509e205c40de81c51fe2252a075c5ad1fa203ac20d8148821f1b5c08744498db62b32087c653021e18a432d800909ba047c36e870b0c6a10dc381836d0262181c2248307062e1cac1908a8517811c2e31486dd0c5e37840988703886e0db43038449062e1cac6348a6a8dbb297c3838aca821f196c00484dd023e194c36e8703086e0db4303810f062e154c5434707862e0a42381ce7f0db91b9e1b68563021d1b7632d800909ba047c31486031f460a4456646db82a22b22338c4f10db619c409887b70cee0c2a36dc63f09e210e445d86708daf064400446ad886a1782329c9e10012196c26e811f13c605444ef46038b6a180a268c4d10e821cbc745464995de2a2c560831701e917de26886ad1e1a26622f0c36d062e235a253c973127d111e21b8439159d05462a785b3049903ee2708462801303ec4f380fb02a2002415b824882a3054400480fb049105464b3800901f60544124c2e11211054607d80091386129c4ee400981f600244fb40fb849227ac2f082e1001209240a882b712d6188c07d84e10556201a07dc0fb0492054415585e10a3a18a40e2831b1f5a19ac32a90330f56270432486ab0d1e194c37384471db117861248151056e241a124c5e105c209240048a008bc309240a882b7121912d60e2831b1cea20d2124c5f7049212d41248151056e1aa42f046c798722272354c4eb120917de1708249849203ec0a882ab0c461384403424982a20adc004896301f613ac124893b07861aa2124c82512fe17dc2da85630491180e2b1824c852313c436341518c06054400489ee82e316d414881710ce11b1e21c866b1c2e1ab41908d5d09a1180e1708151120e259c0a889eb0c06054448346038d8e180c0a88ff1037a1b6c5cf87571f4a1a0c43286d68db7154436bc4af15b11b1e30186371fe206f435fc5670611180e0a880090c0625aa34dc04506f2197601281d08c07259c07d44458c0613420a8c445096a054226bc5b509ad05460a8865d088919de119876d1d6d197627585e1a0021d722ecc2e511f905460a882e1088905460a889048b4b159c3f687970eb23bb2222c151001203ec2ec84450c6210ec270862909d624442d28131038a0c6c3d5866b0d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f046c381a1009636540388d9b1b2e07d405f85db09ea36445b481d90d821b2441387250cfa438c60b84ed1f9d2556143878f0842007c05849539f8e32524a6c581048925260318fe6928f1c545a649459b2e25064a0839f1929250e0918d8292830e4c27a8d90927f2ed4248493b927635541cf8f6492770e4c1cc8d7092730104084493793420c8c4c6493593460c8c4c7447788fa11dc3124933828a172c1184485890a189237ec4e307ed169621085a5004a067a267cc1f169510de0098fe684170d4c1bd420984123a441098cf48413081c1048d1a840b0c2c0be830483ff241c0fcc1c513cd07ce21b86fd099d05060728140809b01340f981ff03f201340f981ff19f107ce0268205041607cc68641f983f233d2288c6570b5219642888bcb09f51446288873c92630e7c1c98d58925f0db4484492d87523dda495cd73074a3de2494c29d0461249e08184e111bd1a96215850e829f19ac352814e80ef1eb403440758142027c03b80751e9508462a683a5180107fe0ff821104163a2248ec91d124e326c1238ca0924f092c1278cf88f1702543c549258146028403c80771761248e68585851a39247e21d84b909191eb603b80750f59247664f8cf704aa347a48dc84b100123b62b388ec8c13158c3044919a0ea14b2443c51b1719215644380f110a9099e05f8266847708ec0e8491389be21f20dac283036923e63148fdc83c70c440f148f39a020e8c75c474580221d12101c2b91fe107b61d58f2882e315640b8404d809a07b4683404d809a07dc0f88ea8809b3a441018ed68093011c024804d19a9030601980c08daf1b5c1a9800291db3bb4255884a91d72ea426c84b900861182472cbd1086a403a2b8c4e108cd15be587849b15d515a62d187a303a9158614082448abb15d432b4183830614122abc5710aba1584476855711d506fe0e081bf121115862a8856111e515762ae85690ade2d222b8c57111de158c47c45718ae215ac5a848e38c62238a45dc021020d22a600f8378914b06e411e48a386ae0de2450c1b90b4522761cf8ddc84fb003c13e489983060d3a44ac06f00da36a2133c26720ba1f8213ec02306f106ce0d9827d2169224e0ba8892911b0afc6378690911701140ea47d38fa63fc2441c6230c2e122a43ec6590b561cf243dc5b9131221243ac87b586421dfc3da460988520dac2ee86090a5921e660e866d8cda0ba243bc177018e065a432c807118117162e285a090a71a643dd48078642201a427c68b0a5a2e9c1c985dc909331848818c48908f320417e48239fae2c5a410c0450dcd1f5e2078409082e3e22371c67d0dc51e162d6878488db2084236881d098911b6410881d0fae208405480a50a061fc4028846d093e048c73147d78fae0b844114845886a11c241fc3991ed1208641087f090771fc440e882189de1faa40cc80310130b843e8480785160d123fbc6790b5a05223f7c63d13051f861338b108f8f190c3e342f589ce0bd21fdc0d702350fe61fd866507f10996132869d0d0a2e920eec54516f6436c0ee47db8c521a223eac0ef0da11f260218ffd02111f1e25e853c8f7b0aec16a47b3837a14da3d0c2e513491e3621b80ef089640645f947898f661fb21ffc07300f20ffa338cbf11aaa19c46bd477d8d2e122a300cf911efa0e946bc40c1818202322ecc601113217623bdc17320851dde22083628edf3b1c6bd81f11de91db617388aa8ecf055c080471f8b8e1c7c2f841e3846e09620e6c0410399024e0f381e301251d767f387558a0212423a5c07500ee0c2a3a1cba31df236fc12a8e948dcf01e437346db8db63bf46e6824f1d4d1b6e36d824704aa370a36dcdb304963a6a095c1e700061b6c095471f84ea09ec2d0471784ea08f237cc51f0b761be20f1d0730496078a385c1ad215d1c1e16f89108e07302c094812119b51b9e1a980268dbb02bc11e42f5881e0bd236dc65920e2206236bd0ef00051b5623386cf8c460b5235fc4b1157d135e26b86748d5b0a0c85a4697883e3f9a341c99d09d6267a33bcd351e4e0e647954671872e358225ac4b51351194e1a885f68c9322a4455460f9e463abc1238f048c0f3e0c5ea8f8c8c0b167c2e3823c8c0703e401345f785720aec01345e1813602742e9450d896e14322dfccdf08de35922d2c2852169163652085bb1479162621383be8b0710e4278902c8a570c8c4c3450d95fa272a26bc63d13f913562148f9489a7191431244d193520b8c45f44b586462652253c487041f2db4109820f03fa3432243c8d9113d11ce26e873c81b7036c06e862488930c8c630434189d62eea15fc3290eed01ee004819100f50af625684a6856b12b42434159857a3f42075caf109362c5203dc07b0926002426e80eb0b5a0ad428c860f031220840ac83fd057b05241e88fd681d703ac25b807a81d711cc300800909ba01ec249844900fe03ac1a0800881d7188c15e82bf0d9e11841b88fe10a3203ac2824341858e0d02224c00900fe01ec25689c709421122253c4a11595121e2508ace88e7002415b82c705a9111e328869080f700240c8807a8787392c5eb8cd2826f123438b848680f70f0c03d81370bb10fc628e87f687df0b842ec43c385c201ea1a3c4dd0ccd0b762bb86e0858f06240ab882080f704dc30082c704b6002403d82c705ba055c1a0c8091845) (ReplayFast.packedGroup 6 0xfda42ac5530a3630ca17ec00d115104ce09982fc909710ec470481190aa03bc076894a81cb03940a34471887213c423847858c621e123f0c4ef084e2a6a3ecc63712351f5629080088d3b153c34e4703873a24c2095c65b0255186626c87028c17182c30c470f8b5a1c3a1e6c15707991ece03588948f2710ec475460598aa000c32c8ff289af40e426b44158b5218120eec27103b9098620a82608e37003c38d471f8b521c7a15ac4b7056915ce2b3857288cf16b4639435b86a20d6c233459d844615e21d1c2810b3a19420c1c18312760e8c1cd83951aa5060e0c18793075e0e9c6af47939eb60ed46a7418383063d7230cc6130c4218641e547838b1e3e62287c7830a1d095e32182568f071f643a84769884e1cfa3a4c6390aa240da39fcc3306d6384a0d2c17903491c9631586d08e0712fc23146fb8d9231aa37bc33d0f051ba631587d48dcb189c62f46c99b8e14b20c1c1831eed1b1633784cd06090c3e29786e9061d1ad635a8b570b762d6235ac5b50b722d5234ec51b198a214c5d34693896612b42508ac6891b137c23040d7891a035c09b430f855a0c3c167467b845219be14181e884b7096c7f84669897e195a290c5ab0a410b2e0e287590dca0b2c297437387e61b12104c20906e5194e1b6836b152d179e2f3866688f711ec44c4445893a13a481742fda0721edc37b873f088a0bf22e1c317062221aa122c41b0489166602a865287cf354c1f38d50890b0204724441988321214466452b80220084084450381363c5a242c3691189120e021876288330db4462440f8186023a206d0e507f10f3e06e8dee879b036463a43cb85e20e321e4c52b13350e162d482a6841307f410440f5984203d42b3855b169103d661080f516a10dce10481fb03de341a07acc2101e9038e071856710950d2e012823d215e0a0460843498042003c0e842f78856177208fc4df023d0bbe2d68faa85d71964408426f8b8e1da212ac373181109161a990e483ef008c0098106819b03346e78db7048e37120edc1db1bbe04a466c41db8242048c66141d79bce2c6a0d2cfeb0a0506866bc8d7d0cde351a0c1c93b0756358209ec5a91146150209cc31f1cf904d618f8792825b0d943d940e38ace14da070c1850a05037e2d5800881a71c0c093812f0259021614390988003102405c83e7099604e435a909d00b61a4c1e480010109033e26580d2819b033477f824f1d51033612a824b1d3902f62e485d1083a167a031c2f11fcd001e0318c95000e364c1cf8d96800f365c0318c95076a36644a180070d92033a05dc0550162007c7f34047897e15da003c725128609bc0668023172e2e5406f80e101c6361403680bd026a001c6cf827b050e0a041428d8d1b1e362c6c480bb05ee012c0238d930906366c2428d95027a103c8434047817a001c6cf827b1b1a0a146c481f50502362c1a680bd000e367c1428d890096037c6c282871b1e0a046c582f7034a09ec6c680bb026a02bc036826f00461b04413883321c608e420685810341001e02386c1017a001c6c682771b1209d46c581d70df6364a023c0df1b0a02f40038d8d04f2363c13a8d8b05ee09dc6c481a5015e09bc0118833047216042c281a0800f001c0eb8d92800f037c6c280bd000e36241418d8f026a01b40318c95008e1054106833d04ce365a003c0bd0136003c00381eb03ee0bba003c0bb0306366c20b81350096037c6c2806d04de438c870869d20ce1b240eb8d930a8a076c003838508d60d3a0ebc0bd015e075a0c1c949009602ec09a80bd01be3614036826f00461a7483381831b1e04d406f8d8500da02f405780230e92364c2a28668830702bc13f8d8b034a076c3a48d92826b02f405780df1b0a008c0b58d9b00c632543a48d930746366423d8182817b02f409a81d71b2504d600d80150d9202f409a80b0834343946ca413592822d8205ec7e11b1202f409a8d8b0806012c06f8d8500da09bc0d08d93083e10642108d9b1b2a367c0b584cb0b0a1a7c02d83488343365c0078244826b037c6c2813502d6366c20f81a0826b003c09a84191b26365c122c09d079504d606f8d8500da09bc20187e11b12012c09a909d0d3e016c2cc809d019a003c0108d9506960914175813d1b36107c6c98d9707970e7c4a9434b9b2a367c201806d04de012c34f805b0d3a19ec2c083490996366c20f8d931b2e15141a585c308520f2a1a4c4030046003c1e783cd06920f8c1bc8d908b33100c06680210842108c20e8d931b363654265813d06962512242c6730b321212241c4830ce502f605e8d969293102c6cb4945879e0bac4a6426f8042097c0f4826e8fc300840f4426f9b1209bc6c782631b1a006c3f0801516ed1f866c482711b3e10840d04599883a166487240bd817a1c92364c0630d9102ee05d872580c63252364cc9502ea250a2edc68505290bbe8458c948197032c17745cd850a10842e6406389ea364403185db1b39018e0d080c700c6362410f89490026422a031c0c700c6367c3c780c980263f1a031c0c71f82361c60a81eb00c6363c60e88270dbe089c6c6833d0fc2365a031c0630191176e1d48d9689db004c33941a1928a364a064c04f018e1fcc6c58fc11b0e305411382471b19018e0648d89043e018a064c419083e100c02780c702ee25546cf81a1019236320d0c271018e)) (q (ReplayFast.packedGroup 6 0x1d8202ac00b07e5014e005832480a32e7417b404f82e6055c0ca4019835a15a200bc00b01fe180a00ac3e71949002e00b80510032002c16c825b097e25e2005c01900aa002c00a87df009e064408387ca809f005c0288053009e193c1168bc280ab005c80d800b0032005c00a84bf0f85006600b801900a23fc440e84e712da096c16c80a5012e0bcc4c384c08033005c00c8015001611b45e7810d06f61f32028c0170566014403f87ea80a316741598171002e015402887f1103a139c346854d0fa20b74321849112da10cc16a80e9014e02a4407881b089605c40de87310e5a1a3c3a685371bf6204a054c59d002a0acc3e8800b002e20742738bd305ba25b416a810901520064271887d21ca1f8e84f83f8814f1fd400a82b30b3a1f4400587df002e2074273868d05ba25b416a81090c5e029c052857904460d143f187d5066d1f8e15987d117a61fd43f1880f0152029c02a8053009e17440918d5b1a1e15146a747f5802e0b743218edd12e11f4600b8bcf0fd51f3e21681da8d1b005c0528097191e14fc30b897d05a9167615987eb002e2f3c0058015021a2f4c3e6454f8a9e21ea159cc430fbe1f4400b87cf012e0294028804f0fea034c081819709b21ce432b901b0c2a23841b2854d0c6a0064005837917d20acc489859d09ce0d14190868d12a91fd63e887cf002e029404b84bf0fea25f43d147f58f9e005c25f87d11886029404b87f5020613843f382d50e721c445a981628feb029404b81968fa31f3c23587df002e0054005846d12ae406c30a8191020e308a3e7c7cf08d60b723e7cbd312f21f364ba81210fc51f0e08689730f8519d61cc8ee285bb20ec00b417182e2124c40b801682e325c43ef82dd002e124c00a81910016406c30b82d50212136432b861511c20d9431a854d0f6206f400c855d04460de41a2887d05660c8427386750f6e1ee43ac86d912a620b4417882b103e147c0b842dd8fbe124c0c887cc802f0b744b980170fbe1f3c14e897710060b74028804f05c21f445ee810303b51f160c884c485bb1f1400a800b10321f3c3ef87f50212005c14e80a5012e0154027819709720b723fac09700a2013c16a80d3035225b23e2c80311de1f3c3ef8017053a1f143f587ff09460c7c58f47cf92c61f3a3e6c051009e0054005810701a51f2e028804f01a50c262d584db0e71005e4b18977002e1f2c4018ba909b21f3c40484b71886014c0278739045e08a42a681bd06111f2e4b187cf0f9a1f7c00b81910f960c7c0278053045220c431481bd045e153441b8fdd13111f8e02a8051009e2ff41e189611ca11f3625b8977002e13643ef8c4300a6013c00a800b0f9a06f440a81910a32041c25c8739045e1534184c8ef0fea038c184836b0ff616ac3f14815802e25dc26c87df18860154029804f002a002c0c8822f020e1ce428a818317d215da3e6c053009e08a200bc97712c6014c027897f102a20e421d89830f9a08a40528097002e065c44585708f9b0b843e64983931a0064005898306f126360528097130f1f9c0cb49839886014402784df03b6259c5ee483992fe014402784c501a520564bf89770fe2310c028804f03b610b421388390f0a20524bfc80312ee2024052809712fb040c0cb49798fbe0054005897c92ef25e43ef8015001625dc4bec191021125e64bc8051009e25ee26380d292f30154027897917a6060a4bcc7df032225e43e1c7c317a625d24bcc05500a20b543118617127e130a4bbc055009e2f4c263818292eb01540278bdb1c0a37fc1cc8cc292e706443ef46a182061a84311846292e3002c00b81d092df081c0fd8e8e92db01540288bf492d70bac00449678b5a1ce24b1c2e71005125611b849492c30eac66a46fb86da146c37d46b78d9a1ada4afc62318452546081857088d3040c23447e782061b3c2b847df8fce25443ef495d8c5639724adc4a1070635844acc1231ca5254617288029233146c21a864106da24623fcc51b070614b448a8ba68fcf25443ef80a9014e01545f185750ba21ffc4ac87f900fe16e43f584a107061f9c25f8f8092b3029404b819a8fcf1fd402a8051009e0064005837b0fce0db46a781231c8d255e25f8bcf08d925563fa895390021fea4a8c7f50a7e190c3fc805500a2013c2a987eb0706395c0918d64929f07d467c494d89b214624a5c5b30bb923d628d854f0a5923be31d87ea907f20fc2af856b169520fe477855311e91c0e3818d75107e3dea4a4c0450055251635a8f5892873b440fd8d2a928315042cf8281114924ee05783368e072fbc3818d6483e3146c2b581f088d3138423448a99eb23d3c2c28f068ffb045c3fe440b92a222a44ac42678816099a0f1c6b303c5105e04180068823102c20b84111f0d24b61cb892c8dff3db47bf83931f1509b6730826d1c5901c603580711b5514ce314862b15c901be037806b00e23702242ce251c7216147194081810212146d183eb1cb1101e7228e3b1c4e1bfc71e4405880e102c2028f7482f305e428c41f18d1e1a5434c8533077a07c42a54849837a2122498c5bf1afd246e0918121197523ae6ed812919a10c0e6458b40828305f41818140919b2a4c1b68ab4918b3a646d8824b1d4922a6278894e91473dbc78885851ec52266311843d087e0904350436f86de1dcc5df4895804643ba435c3fd181a) (ReplayFast.packedGroup 6 0x236e6b68d2b0b0a36023adc42d135113ce25088da883f1464370841f0eb50e062d784f307f1090e6b6893119e6132c57d42178702085c1c98242940f281c2b18b0b09e22c92503cb1509e22cc2502c70d1f8e041416c49f988ba1a861b886a093e712cc2508b02891b137c21f848d08c60dc407e85738ae6014a4f0d0b9221a0b624edc57905aa088c1a287f302ee20a43754293842a16f47f8829305b127567f5838e83af379c0eb49cd8c420d8a39fc4290e7d26fe077893a935f08dc510493b86da1dcc51745fd8c7e3cfa2dac31f0e49113e2fe84351616158c1b6844f0b69075e58084f103ad06160578c2681c3061449d80e0935335ac2f1498f95ae125450f498d9fe20b540208fc4930f153c583497f95ce153c5704313961a28e418986e892c32584252849715fd25866268ada92730db46eb8c6a805f010c01780230211229e4c382d8913734ec4f548978c561954347836d0a5a17fc46b489386da18ac3fd886f0caa235c34785ff0a5920fe44b854f113520be2bc88018a7e1f6630b891682f3136c7ce870f02f2435a0acc1591f391e8619e85de8f330c5c18d88fc8e5b0c5c4bf444f8eb21cb429685ff089d044601b81108e930c5c4b046f591260fe21bec2ab06f91a862b982d4863312dc18c463b8012287a096c12d0a490c6617283190ed918e61928ff08c63131c09b45898c2e131c4a9451f8a4a040c4a487e687df01742c443198f420fbc28f431586320c54420451f85ca26844bf874913450fbe28f83ef0c620b940d18999134618e447689a08c63156c318800912720b944cf8999134618e460c46318ab60fbc31883650fb220ba313cae710aa2a522b8c3111409147e3d0851f0ab618ec32687990c4e2c9a13bc27703d1147e45385710ab619343cb8759114e156c31383ef1332266c4d184350a3e45141558ff1037a26244d04631801625422b8c3ef0dea138431d855b0c9a1e5c3ac86310c8e189c00581030ae2118c1b2824d098a13d441f86a11002268418b86888d431e7434c87970eb227544f983830d42215412182ef136d20fe4f8880113f11bd631d855b0c9a1e5c31382e512fe1a22350c9f913fe27542fdc51b0de915ce31185fa8adf15cc41f44718c7e11c2165c31b05950c2632c830880e31384350400b924e002a036c06d00e114ce31385328067437c0078c450cc2196c01980350d790fce31487aa82d71eb41f9400182d60002251c4a30add228683988a090f307bc43c498780861dc24c1c3fb0f7a046a437c31f062221ba223c7a3056e14e43758447105100c6081803093030c5c1888a068b3b040c2ce80fa92ff0c7c42b4979862e0c44508486586d22e046028af290b30dac54a47a586da26aa368c36d06d6285a096c12d0fcd09167f982450921120e15b86330ec6120c0e587a48bf70ae44018255064916d62da877f0f6e21942ef40a792f240da00ec6270f561b3434487970c9a17ec2fe80a7003a2efc36880ef10b1029e2fe89c3014e218221fc623087e25f621e805292f30b94453497785e60c12436c311063e21b24bac009107121c618f831110e125ce170890692e3046c1fd843f184515462a8893492db24cc117481f862e207a4b5c18702e1208618b88208c7718e431d4963905e154417289a288db14e415b846c8b970a740bec231045e172c1418344828305040be811182220b524b0c3111415255e188831b11f5005e4a381cb0392005a4aac95305ae03fc1e780d692a7188c15d8136928f3fc416c80ff0649005e192801705a924e618b83111301245e7f888ef85aa230e1a48938913302ac11f88988a430ae4290489986561a42449c01305a5223618d831f108118ee31d89d28ab7156c2b389f0895f0c6c257488b879a1baa43dc2e1121d13e627c87de842308445f68d4f0752357a428c2e51155212e192880305a920ee170889e90730c5c1888a12906f042c003444781560cac223483186d22ae2417c2e5134120b604e82a6905709ec11740db81b60422257c311063e245c0048850894712bc2518ac890430c44506481f8622283a40ecdc70a69170e18f85c29037009400981d090330a140e348178876124240ac3810752085a409c099013a1402407c0991b69202602f80929007041440147938f2620222f7c6650bdd20261bc884a900703f401346e9886a1ba23ffc42101091fee15b8ff103961bac3d187f581b204223f9c177209e065a3f8c5ad0be91f7e26c87de8fd712e442547df897214623e8c31f0fb51f362d68bea8f97116c16a41b9837242ba3e1c04502191dae31884e112d511b623686ea8dcf0a6c14b80b087d3048c0908cc887cb05d41a740818102048c00ac01507d20f941f58ca88d9f05fc82146bd8ef6058a346cd7b02463992301c22d0ed608aa2fbc07d1125167608186ce8ad315dc11845218a560b5a236c14310520d243d240c5818a023a005c00b11310dce0058372879f002c1e7426f801609ba225c00b128d10ce0058820810b002c04243f3801622321f3c00b0dcd0afe00582be864b002c2fb42418016090217bc00b0fe50bce00588c285bb002c5ba42b380162dda0b0c00b02c109ae00586bc83c7002c13541718016402a058c00b0161009e0058026821b002c7d0407b8a4201ea083c63305d502a63068c52814f12bc37440a589c621f204bcb9f03c6))) (q (q (ReplayFast.packedGroup 6 0xb643b8867100260e32026c331005a18cc02682eb081e161c2f783450b8e42522c3c331081e013401685a916e220042c384c316e61b822c3c5a10c42245a2adcff10a720d1431081770e3e0cda198c04d005a16a441f87d90af501362ad804d0661156e2bf804d809a29c2289c67514ae296c00a81ef115913b60f78d18881f00b415b87a30082042406c823b061502f605e85a0881b355c6038d6287b71e944d9404d8af20134198c2b50986155c46d40538b42161c03c8054809b14fc30b88ee805b00b42da802d0a42014c02681a1853a19ea026c02d0a720684029802d0a421f4c2068331009a0ad426183da8663014c016852103421f4c198840da15e0ad426185bd0fe2103c36d43db8bea16b41ba841904d90cc601681a10fa6014c14f8521215e0ad426182350dc20934370853104da10642d683f90bda13b4169426d9eda3d941db8d54846b1dbc2b5855b146e2d3c11b805d1a5106860168539005a08d412d82b50a4242bc029898305b2427c36d82d90ee2004c84f88a7071618cc14f83430bd617a433382930a26103426d827107be068404081fb115908d60168521215e014c4c1883f05b2079484f85ad0bca17ac3b8834500261c9c1ef82d90ee2004c453867514de295c06a84190469010e6818ec3073e3aea01bc04306f500b610d802d00a600dc796829d0ff608bc1419094806f00b413683310cca245c15c81d1002600dc3704331805a09b402985ed122e0ae40e880130ce61b82136c053098614fc30b85cb122d00de0cf83311fd500b60168053130600dc0e5826d0b5a034c1ba810900460e340c1426d80a6260c7878b7301a609b40844037805a260c48b82d101a500b64498053098613042ba818b0a2a260c1a2904d1ff220fc48b85ad0bca0adc15c82d1006e103c1ba872703a2061400983db01020dd433a8a570e4a00b40fa88ce9127014c14e85eb130620fc46180d2881b3fac20684e48fb31f6480d483f8986130428b89170c3a1cf20f6c1ed1e5d20be7f882b90cf509c668b8ee507563bca134c26904e234b2393c185071d1c966978d351a6234f465083eb0a8a233206ac1f503f60352374c923041a0f12361c6c303ea07ec69b46c39a2e083476a43139a2e3bac1cf8ef280a7014c10d8726857b2bbc1b48ac080a7014c18982bd0d86130c53a46c3862620bc29f86171fe20b540e586c28ceb19d45294313905e0c4c029853910de0b64074854d138e0af44498725160e10e45904313837a20bc3fd8053057a21bc4ff897f107e0c4c3748986905f014c15e882f14e6195c53ac22111b529ce2bf882f0af2195a538cff10c2e1aea537c539030a4394534482f905e130a536c2d506ea042401183e294d702044674a69810226da533c4010cf1014e319805304363fc416c861d14cb185c310803501b5298e1a886e094c3011432ec65d06f5250e01180130211084e6bd8f6d07563e2a029c21300a6191c15a84c30ab6236e4c1868c889f026c05581968427014c323857680a7014c46d821305b21dc426182b5130600d407a868c8427086c0298983056a130c46d80d301d20104084802306f6427c338853101020fe454c8ac3089e084a46dc0530aed16d686082d884272a642da888080a7014c41741fd8426236c0fe89228427084c0fd89431dee16147784a5f841a081c0fd8e8894bb33fc684858519ed296e67e8d01072633ea529ca531a29295e526841914ad296610381fb1d263a1c2c28e8c94af048c1e14a559aee048c7304a539a1e0e4c68840d581aa28fe69e85851a3d00b611a89231352106451f81f501aa2d94672802d1a71293e26081930a2e0b4c0498666949b07ec33ac67507560e7c77046758cea3ba2525cdbd075636e2524cca519560e4c65343c59d9a0f147694a479a5235f42c28d68948b0e3c0c14a419a5e0e4c6984a3f993a07d465049239246344a51dcd1519de29046934a39993a328c64c8125193d283e117866f06891c9e16c80350ee11c0e6b8812719b1014e507819300a614fc30b8ff105aa072c38686c38212008c1bd83e3871a0846108870280a71fec029825b2036088c0e582250c2e0d1416a818502120e3c136c02306f6060a11acd211ab616146a84053941e064c51d8705067207ac16180530d860ba206ec1230b6e0f0a067cd5f1ace33bc0678cd880a70ce45078a3b0a56064c32780dd008219ec10e82971306004c1c68049001e0034029861d00761fec8578a390a0e07ac1618a3f0b92062c28b85150f4e02c439c80f70f66100c2d783e3046a048c02c83c321c60eac13642358f661c9c52282351936327443c8ca2948b31046778d15148304946a24a3f941e28ec29581930c9e037402083430cf516de1d583991ca108d605c90e3086208d42db8d2c8cf719ec1a240dd8c660b4c08487710576037480482230c4a28f60498344947728e450787fb032618cc16a82d90c3a260c11181cb044a1c2c16985170cce16bc1fc8531145d28e65078a2d06f6008c08482d90446260c1ba87fb0696064c169814d049a28be50f8a179426285c0908ccd0496333a44ec12902462272516c043008a0b6250fc129024622740ed4a17996e092c65c4a13992e04840034a0f8982323c507825a9423310433b824b1955283e3fd8a0d8446282e3f98344935335dc6b385851a4d24c62ac856313e1) (ReplayFast.packedGroup 6 0x647f8862311c212fc16c84d9213e0394034806f00323fc431188e1097e15fa05ac01900d201bc7f8862309b2187439c82d9020a185c29c808b016a0d140c583dc816b0a7410e8380811718cc14981b5068901be00c80690c6601bc03b808b03960724796829d032610fc42582d3012602d405f822f0aea04cc61182d10c8a1c52099c06f01160a740e5806903260b4c00c80771306072442580b506a205ac22e8a2e817f3cb40e4866e816b022c037829d0c660724796801900ee10fc0e5806903260b4c04984d90daa0b4447084bf016a0d8426940b5803201a426c86d505a201bc0458077087e238428a83cd0dd60a7431981c91e5a072c0c982d3012619bc11788e30bca153425f82ef064205ac0f589830baa06f42838339058602d2045c06f003201a4045876f008a1a6c015909f017d022e03480190426238430a843d2036022a067c3c30b6e033a014ca47024600a205fc5ad02b102d605a840308220e3c2028a54816b02d400a886f01022a8443f8aa7143613c40994015844226a400a892304d209fc05f82950dc610c213fca3f1a650886091848504420eac70f83891c51088671183891c5902d605a8081158102d617486ed0de6423433e80b51352005455d8431143a02fc04b40b5816a08841a68081024610c4716422194960f1412581231c39084e00c8069097e206c045c57b07c501be03b801900d201bc022821309b208840e48193091a212c04585af06a61ce400183430125088610984d90af2107a109c4d908ba0b5403b861d13f2084a037c01900d2136436a909f00de238403b843f11c2185480d84d90c361ce4072857f0b5e01dc246416b847e42bc04d80ab015e05aa0fec1fd14d103962ab80610e7216bc2c083f880df01bc00c806909b21b5484f84d9042214c41fc85af0e722054030406f8032011c034c01900de3fc429c82d90c3a0ae4034810510960394110845d06a2117c39c86e10bd6282a110c06f1fe200640728539057242bc311822104b61184016866504fe19c45b985ec84ff01bc29c8ff1057242bc072822104b606842bd422180320b640828ff10c3a1e1404885391306131422d87d30e7a17ac1a2872701ba2472072c01900de3fc415c82d9020a14e4034884b0c3a039422f8371042716bc39c40e580de3fc415c8539215e039412d802d030614c413f8447045a09b42e6821304420ec4523444780de039412d857685eb02044dd427f8afe155c10940e5803201bc7f882b905b214e4857861d13060ce431982c3098a116c32387d30cce09fc0f5909f0cf608742d783f901ca14c433a80dd14b621e41a18a3b1a820e4c69f427f80de182a067cbfb19a901be00c827f00de131406781cb03923cb40bb8197012a212c17a83510dc2033c10c827f003207240e58f2d02ee065c04a884b05ea0d441a98023023201bc262802d1fd6113c0f585d30fb10bd603784c502cb3fac52240cf84fe006403784c5005a0e2c3c2869b019e01bc08fc4c50651033e2bd806f84fe01bc2ba85ca80df09fc00c806f2036184430b881b023e0b541c6810506f2060a037c0191002206c1c6827f00321dbc3278633042e01bc00881af08aa00aa037c81b0ede085c08f83df069207440068105007a260c0d587a30cea1c2c0a380dd002a01bc3e58feb09fa165a037c5e90baa13ec212806f02ca05c2037c4fb00de01242068a49002a09a417a80cf01721a1c27587e084ff111c41f802d01ea15dc13f8d7b049a2daa41fc4470cae406c30b89da888f006431984c5107e072c22382230a7e184430b82d508b6199c22e83818b020e02223c345088e1fca41fc019098a15e4400c76f0a7e185c16a810503a200941f147d9862613ec0eec1dd081f103c0918e5a8b2f165c20647cb8cea07d45268d310cee0e4c697476f808a1174015460b94e213122f7c0811159171e52c8a5c8b2f232c46384e911911606298821089e712dc27943298cae15bc13f42818c2e1f2a13fc213005b12dc4f940198c6600b432c801904fe3fc453282d884ff086c00c404d857e168c0428542805338dc1c48e2e8033171c02680190a4219ea00cc04d005a072c0e480290031098668b8127199500a61ba837b06a616ac60880230a46167c14085ee803300b402685c7039600640148182803314c41c68b730c16008c2a1810900320d12014c04d0392171c01686590c66130c50783450c9e00a4393838d056e0bc2014c6330b8e130c02681cb068a293c01684c1061202440e48a0f0c9e14540bb86590cde01dc0c989830b0219d43b7827f050e0ca408880dd0e4a00a42cb80db142d00a606e8675010200a41ed83c31a9e33a46ad8d2102ce09823b7c6590c661f642cb876e8fb3196431980b1084a16443b7c0db0db71e8c19b45ef847a04243d141dd9ac2336c6b48d7d1af211bc0ee45c7809a260c0f5802d06720b0c14e82970db614844538ff10a720b6431082bb0e2e1dc4009803b0ce607a411685770c8e096c26083090b8e051c33a80dd14b617bc43c83db1a7d19ce29886730a851b6e026829d04461b6c26182b501ea236a36dc04d0446072c016853f191e185c1848a6c8bdf28ec51c83eb19d2348468781251a7d171e38b81850e662d8a2c3cb730a85103e1cf895886630cc468a83af1dc50cc61da83a71a1d01364f08331009a1f4c15a84c3114e)) (q (ReplayFast.packedGroup 6 0x3ce20d0c6e10e8e01c6038811907720eb41d98d528033068400c839907563d020d0cf371a7e0e7c7994047808e337a0b2c375023105662d485f4828f104c2048d5e823f0eac1cf8f2481c315ec10840b5923a02d41d5839f1e4a3c2c1238eb2816b19dc6208247118901c608c8071075e0e9c6ba40719ab20ed47b44069815a10ba025c5ad03c217c2022c045084e10b4468404591d210a4465402d843616d200ac02d002a086c16c402da182005600a802d008a056449389f90fcd011600a8191002a00b426084e102061f9c292896905aa09f430e8739031a1c4435e402d802a00b40c8901b0c2e0b54081869301fe260c12d865700d218cc2bc81eb0432088c1a2815f008a21f43ea85c90e4e03840c1820b03410116016901b0cae096c03485790446185c16a801502ba055c10c81eb0322040c3498983067206940c1853116e601b4138804b008a048c0b28702808b396c5af8cda805b01c408f8015034e07740c8802d130601141bd8351016a01a434684fb0c02051c2b681d683bb249c08186a080e3047c516801500e202d40daca6306f5069e08f8015034b05ac1ba82fd0e8a040c03887c308c506860ee8312823f005423482b5016a0466136811907520eac6bd41199ae20ec47c540b58aee01a608c8015016a047c0ac892700d214944fc85750d3502d608c8015016a406c30886170b160b540818374816b046400a81a1034a040c03880b508c5069608c82b506ea0e2c4b341a1823200540b5c4e109c60dd208cc119002a1f9c0acc1910981047e3e280148233047c08c815902ce0a745b985f282cf206c1c64159823e005432b87e7056a19c208cc119002a047c32b87e7056a0e2c39c85ad0c660bac0c880091fe20ae4338826d12520ad420c820902b216f42f94159834e169411a411f8306046400a87e703221a4c1c587390bd60d1431982eb00121c9a08cc01509c2137426081191306034a08cc15f002904360af82d8816b186c21e80450f0a0de2048c2b710ea226441440479cbe0eac72740199a820e4c6a24015803200540638a04802b006431980150cb2011c04885a905d60a7479688e30dde156c0bb8095039607242fa8f0f109615d45b98023098a0464069845f0305024600c8091023e28b405a8ff105b201dc2cc845d0dc102d602380910032047c0e4810d016a283a0a3ca070c020e84097812719a90436516807906a6212a05ac0470392047c516810d002a196400c863300ee212c01180b5056e191422540b5808e043400c80150122047c4c18077039228b4425835101ea148c0118b710a86051c370845d0dc2124c2d8828b144e02d43038a1f0485047e0238091023e3fc4118822d05720a5c0f4411f8122011c0e48a0f0122160402381c90396043400a8659003218cc03b843f1096148c1b1811f0e2e0adc269410d8122011c00a80190fa619a429f80690396072430a861306ee212c2c089d506c502d631b864d206e1e74438886d0d163692048c577016a006404882d908ba096a048c0b5145a011c00c8015122609f417e8055087e1d141f3824d03d6196419c8219044602441a28983021a406c30b82d508be1cf40ac8193009a06141e6830b0b2a01b4099c04902661c0c0b2816b19b505960938d3719e235f40b3826682b3113c7f581a50ba205640b2826103ba049c0b5c39b19a905961da840e82b31c0c099c12f081d043631984bf08ba193c22787a3114a28ba05ac577008e07ac00a865900320ce41618647016a3fc429c82d904b6260c03b86230c420ae4082845b109619ec39e821d0e2e043408fc5310b0d04361b186750b26037452d82690cda30aa05ac019002a011c32c81cb039201dc08689831096148c05a88e102c902d631984bf0c9e3fac312838f05a2022e0678a1f02422f340ed4047802a196400c8633008e0b6404585a905d6238c22d845f04b615ec194408b8032011c16c8ff10c2e188c4c180150cb215e43e98557016a1174045820909e61a3205ac0470a7200542bc8ff105721884108806f8a622dcc1c786dd0a85011e00a8659003218cc02385a905d601bc22b845f0f460b5430b862105760ae4219894080df011c00c80150cb216a4471863305d601bc08f853f0502195a037c57b00320054023881b071a060c2d486590f0a18cc175864f08a6116c3d182d50c421c7c4a088a50b8a0f62023c015003215e4023807700d201143b7869b0aae0d2440d8c1b06120154339802d16d635ea034c53f0cae185c22e82d4808f15e400c801500d201dc1a4881b023e136436a81051836015402340698af2005400c853f0c2e184c16a81051836206c023c6730421005600c806909b201bc7f882d900ee187415c81050e72212c00a83710b5e068403782d900323fc400a845d04b6187430b86231306022c2bd820909e615bc346401580d201bc00c8ff1002a02d411484d90c3a1ce411685eb0c46011c47040e587f20bd200ac0b5003201a40378ff10c46238426c861d0e7201dc4c18133068a064c28a80e5002a17cc3ff8210802b14e43198ff10c3a0bbc2ea82d9213e0d1415c90af0a0e0ce42f281850fee05ac5348159002905ae20887d71d963c741238f3082b3296413f82010b8d04ce05a801900d201bc7f884d90c3a1ce416c8105130618cc07282ef0bd6024410482110a6217ba072c06900de) (q (ReplayFast.packedGroup 6 0x88c07a80608127187416a909f053a024c796404b8096187416a8ff10082196c00a8a0b00be030c0db8feb112a0422061c04b0c3a3fc432d8a0b0eea0b5400a86610c22197c32c861b00da084c10e84c708ba1002039c57f048501b640480028097012c0368073002a190c76e8967036e035406580150c8606dc76e89170576188c0cb83450de2030c0bb82810ff9065e00a8643036e3b7448b862300ee0a7c7f5826904e23fcc37a40d5802a190c0db8edd122e0adc310862300ee16b4319894110160f4c1348a0a819728b432e88a680e7012c00a81b70c8614fc2bc8073114e120c5064073802a012c321853f0af201b403b80150c8614fc0db863300e60adc3d185390ff6263429581cb04460f3c06d83450a463fac195875c80e701dc00a86430a7e06dc7f5844f0fe617441a2829b04460b74065819705b23fc42908bd90c46188438b83f916b61242034c8d509d6234a025c06900e601b44b382670096202c37880c381860fe2067c0d50dd101ce133806d00ee202c17e82d905aa1dd413683f880d3099c067806d00e601dc405806905b20b5413683f9007a0be4015406985d215f403480410e3208d2174c2d3105d01ce13380cf00da01cc17e82d905aa1dd415d826d07f20d6412082e885fb01b40678267101601a43ba804105f901ce006807300f20bf638c83f880d300547f886230c2e01a2174c57f04690a062d6831284cf033c00a826705f909a614c826902e1099e067828100da099c17482d1122d099e00a829d1e5a0bf42d68267062730a42f842fd8b120b5217ac63701c50ba600a85891fe10a06067828101ea15dc263850d131a1a32140c5890029033e0368015019e01dc14082d504da2ffa140c80b05020dc43f140cf80ee01b426f8967019e15f4070c6e113f20842067c06d09be259c03b848d13f215dc108406d80da005407086430a7e15e407080cf05d20054321853f0c66088c1a28feb089e05dc7f382f1056e0cda174c015036e0b643b8801305033fac7f341a187d60f6a067c0e1002a190c29f806d019e15e208ac7cb0bdd037632186ba819f068407080150c8614fc0db864703d601dc11181c9039608641ba83451fd605dc04880cf0f460f3c3aa40cf82ee0244227801508d60ce41618b6f028219d406780dd05d21bb4351908d022a0d3467141a181c20054321853f00da15e40db82d90ee2004c7f886210a4214e433d8297047a3fac7de8b630b5e139439e40e180da0bd4070829705020c2c0e58223098e0682034c4c70ee2004c34b8fe700d2122a140c2f501c201dc17e8015062607240e5884b06ba0d4403680f5044618cc038847708fe0b44140431385ea038414b806d061715dc18542fd86260bf40368576862701b42bb831305aa0cc6108820b0dc10c4e07082f5052e01b42bb830b039201dc0e5884b0046005421d86330c2e188415b8953114a084421984590626150c14843299a56346c67981251a950c4e7de8a27015a045c40b430b9fe208b415c81e885fb0dd410840e181c20bf2104cff104120ae42de4309834e09fa17ac06d05ea0dd42bb823485fb01b4117c4c70a1a08ba17ac06d01c20bd417cc2d305b10bd6070806d05ea0ae41688229089e07a217acff105a707240b0c577141d03867f580e102c20b62070cbb305a60b4415c861700da0054401857d03ca082407083510aae01140388d7508fe04de091804681c303f421d813708ba0382169cff102c309fc34d80e080db01b400a86431dba06dc0b0891700ee188c15d8feb04e2004c40d8bc484e30a640b88fe704d105861a2844f02ee1b6c03680150c863b742278145068a05dc7f581610c6606dc48b862104e20a9621b80da84e30d140bb809106ea005431182d10922156c61c851284cf1324263848880db01b413384e50e720dd42f5823484cf3fac036801508760a7c03b8299016205d413382d50c2e09a4405826d04e10a061f4804684e30a7406285ef05ce0392136ca2d0b3109a60ba82dd0921099e036829d05320a7c03b80b102ea0a4c00a80c50c66041407e826d02e60b745db827104ce09a417c82810416116c39c85e70bd607f42f7428191063fc413fc81b1fcd099e133848884e319e424782eb08b61222136c34300d909a61b98fe7004a1c5a133c20b01c1098e198827084c319d4130839f07563c2c1c48f2484c331041c4867682df333c64b824b199901b6227834502ee01b419b41438246076c1d58e291b42092c718406d80da131c31982b70f4614e422d82eb111502ce33a80cf01ba29245fc840d00d6051c508816f0bb62902036c34502ee113c0368336812313243de811680db14e43d1863304c2072403682eb012101b63d1866500da117c1ba406d9fd617c41a28177032e1e8c29c804104c2172c2a6821903d602cc227816106421754036810900463f9c0c1406d8b621e8c29c842f056e0ce407e81430a020c2c1d1806d03da099c1988263052a1a1413483af076a048c72542698e060e9c6698d57081205ba133cfa701c907b60f68267075e0ed479342679a6a0e9c69741ed83da34da130c34502ee09842d4846c84c315ec2fa42438aae0182110c221046b131c038422f8afe05920adc009060e056c08342218876254210ecff3026e008c41142138d8e008c1ef420b88ba1f220d3c0af013a0a920d2cf510756) (ReplayFast.packedGroup 6 0xdd405a40318f4600240af8106805315340258045009a061c048818d068a0c8400a8077030a0cdc17b8085050600a44bd82d50c2e0aac3118187012201dc27087e700621e14083826d007e124c248813109ce01cc3c48b4f16961be451b4073825a1d5c7d284d68053012c0c380910baa0ce4081815f02ba1434263810712ce0dd40c18263101600a4534404d8096013416a80ff020600540398bcb098e06d403840738096013416a80ff02063fc403b80150c6615dc321876302be057439e807303c615e2039c4410e1218941fc85230b5d013615d86170c4601dc025801500e601345e5863104da0882026c5790a9a01cc15c82b7008a01dc0258015002e19ec0de82d10aee061c0c680910f620d1419084930c420aac0c2807d06fe0d64026809301661f3c4fa40b381661f941b687130a6e0eec1de875f085a1aac09b40b38c521f3c57681bb1445024e0498ad716662cd409d8a30812702cc0498537018a1d7c3538129077902ce1b689c08163042429b875f0d4e1aac1dd83bd085a04da03ec6170c461d52039c2b70576185c03b804b002a138408187e703ba09b401f807d0d9e205a022c04b002a02c405d8045053a01cc16a80ff0cba02cc5e5822081670114025807305aa18cc0664073809601dc02280b1053a206c4b580ad0c2e188c1a480bb002a045c0398bcb098e1df431840738162011414e8349009601dc168881b064a00f44b580ad022e005415b89490c4618cc14c8617114a188405d81bd051617a42f58beb0b42084c6e584930a9a022c1bf8073016602044d940b3816614dc3af86a70d5e0eec1de84270f5e017446440b381b21062039c0cb0266262c05987e50e260ef404b8140808b01dc05880bb0096005402282d501fe01cc32e80dd0afe0882039c04b05aa005419c81eb002e0a5c1118bcb042a1434263816500e62dc432880df07aa304437e81e10dc101ce07a8ef50d1a3c6c03e81811d0a04947ab40458162050c03b80bb00e60b444a482b903a200f41fc861701aa0dfc0de828b002a08bc3d8853f092611fc2a68119008a1c4c35387590f0e14dc0658c5113e9050e0588621056e0b4403b80bb00e6252406a881b16e21e3c5ad414180ba239a09bc9c902521142099c63b012e2b6a022c3bb077a0174022411982120464099842d0a1d04ce4188ae282332b5c1b48aac8213194c3e780b281ab15e410840738576185c00a82230a7e01ca05dc04b09c2040c3f3896905aa28b40ee82bb05521af2058c07700960054319852505b23fc44a380f90c46185c0588299053e02ec06a40e195c20da455b40d98da20dac1b681c1012e2a5206ac6310a7e03362f58a288163012c7f8861705b203e403b8525002a01cc29f85790096005403b8947052e0a6c05880bb870e061c05d40cb87f2020455640b386d60db454740b180963fc430b801500ee149429c82d901f201cc29f829b052e15343d8849305721c5c310862301d20a2c0c384c90162124420d842309ce150c059875b017d031631480c511360c4451940c5991624ec4c740bf9382279c49d89ea816727d44ff893b1391024e59b8303146a12545a040738c2e188c28684c70c6209b42bb811880c3132449f404b809602cc30e82d5213e28f400a86110cb201b47f980bf016619647f9861d1fe20b540208015009601fc03080930cba085a030c06100e502fe27c842f123d02ce02580c50c66032c17780bf068a062c0598091002a206c34d87eb122e188c30b82b701aa24fa05fc04b018a0d140c5809100ee005429c82d91fe206143118617057624fc13687eb086e0422059c04b018a062c0c980cb00ee0d1431982ef002a20bc73b81c90396033416a80bf01660afc27b87df0ff616a41378f0e8167012c0f5818b01220d142ea833902820cdc0c285a3050e1ecc05984ff041604ca059c04b032607ac00a83390fd604240118fe704c2060c33a8a4903521c9405b80b2819b005402580c5105e072c0c9863301960bbc73b818b012201dc1a286230c2e0adc1688325127e22845d4835103b6050c0b78a130242068465e40c58c66012c06582ef002a0a7414c80c500ee062c149817109ee1f7c06684f7012218cc177807f0d36245c3118617056e220c49f88a50a2e123c21082eb0af615bc0fe8419114629aa066c04b002a032c03b818b02e213dc3ef80910c660bbc062829d00fe3fc445386230c2e24fc247857b041217ba00dc01b0211032e065804b002a03341a2818b012203643d182d50c46185c15c893f01c2061413f40e1802a01fc0b040d980960334065801505a2010406c807f0c6615fc0e88917036210ec25c87df0c4a120437040d9802a01fc16940cd80ee033406c82d50c2e188c065804b002a062c0488309127d036600a804b05aa064c14b80cb0576090430b8623031602c40488387127d033606680cb05a201dc025801500fe15fc40d891709721e4c18480e0819b01dc0658343019903560c28fe6819b088c14b804b032607ac0208215002a01fc19c84c9031602c427b87df0212008c06c837b176e2dc407a81370651032e0658ff105720b6429c804b002a01fc06a83450b46427c2bf85570199035616c8ff10c66032c30b8623034e01dc310804b002a132449f826d0fd60a92065c82f052e012c00a807f0615030e330865f0cb2000c36b8a6680c3))))) (q (q (q (ReplayFast.packedGroup 6 0x12a0bbc01d0016138c31981150b910136005801d009a05dc2c586111db905de00e8015001601e400b83d506320d4c3f384b5009a16b419784c70a1a31745f5404d803a01e400b83d50b91002e00e800b009a05be2ae8edd0c2e0b5408180ce816724dc0848935079210d428d881d0899028672081231a91013600e804d145a0dd40b5827d0206018e3bd8b3a809b002c02a8035002a0cbc0bb8003003a01340c14055813602742e8404d8b9218cc3f384c100c63fc416a81c9039603e4026892502de005a026c5c900aa166c2c880a10099018e311862106c6249400b400b803a002c2ce837502f5002e00a801d1242005c0d280130046009400e8015098e131408187e709c2002c16a806306ae02cc59d8617092217840bf819a834f069c142882a834f1744416896c834b007400a84c7098a040c270800b0aee0b542fb86170922108c51385d1013620620d0cc130921065e49b84b502120db417a4177803a01e400b83530fce05dc0cac4c102f503f631480fc83030c5c2b841778c662e3c00e8079002e05dc7f883530fce06042638183044a05c20c2c67f0cb219e20c0c35f06a605bc3218659042505de00e8079002e05dc1a9817b805a060a0bbc177003a01e400b83530fce107406785d1015641e20bbc01d00f2005c1a987e702ee1302034cf5300d23d120bbc617003a01e400b83530fce0d7c0118025083a2e3c24881170cf202ac2c980cf00d905d649583b717aa358a0b8c175101a05c47b4839b1ec105d637f892d1eca0e747ae4171874e0e547bd416f8c86094a0b2cd4b1ea60e7c7a241619a9a3cf41d58f54828715dc07a8944813f024c04f8ae482830c644fb413d9bb23f7c05e836d0a362b9a09dca3716a22a0c2248b4a826f18a43d58dd91fbe1b341b68626826712d4255810993320c8c4c240fd8c5630b44d78ae081c71eac39789c310ca26ca06ec1090bfe147406e85630a52235c4e440dd9fbe225c42c40db926e03f449a40d7846209dc11640a79e72029c78240d3812639ac41a8b54814f0af404989af013f0da41b68aba81270dac1b68a9881231c6c08d408b8156024c4b6408581be1404409808480ef24dc2a884b4803b00b400e406987263cea013c39d072e3cda00ec015003a0bec3bc401d803a0adc18383cd0f45007600a801d012a027c0ca401d804e007403180d2806f046c0694027814e250c01b8026805f2bbc0dd8a24804f00540538943003a060c1628fe6803b029c00a80d7058a00bc16c82d5037a07240e586170576009c031801d00fe14fc1c7854d01160d942e1832f01c63f7c49b401d80c60bb428b86230c66187433386210c2e140c16284c3127e166400e406382ea024200ec32f003a045408c8319096900765b7849310860074175831901ba1fdc034401d8b860cbc2d7801d0032123c03b402f814e018c017852b002a140c06b81e9058a0cbc84f80c30a2e18cc09982ef022a0fe47df8361045225b40e5864f01b504ce00a80d7058a01fc1c785c3065e041400c40619fce0182031c0d7014e427c28b8015065e18cc0318115063212d4017811987f23fcc00c406381ae029c3198517002a0b1484f84c909260dd403182eb063219e4034406386ea005426182c5065e427c06185030b86124c3198fbf003a15a400c82d108fa018a08ac65907c1041649b8935017e03f647c80e58a3614b442a87a4803b24dc25a85670039029e06b80a701ca257c16a40e5814e035c26c80150c6603f4082811508c203941bc8351058a04640bd8518824b049471f81231a8d046626484d9065e01fc198857705d60c6425a8119024b049c0978cd082333d446a3839f1e850456311897c81cb0dc42b940a781ae136400a832f0c66124c25c84bf01ca0b6416a86d5037a072c15d832506ca0d4408d80a705d60c6408a40a78b860cbc0538115896a038e48d81db113a3342053c63701c627d42b680a681cb035c25f84b909b2005419780fd020a115422e83fb213e045418c84b50632006429880e4822b18cc84f8015065e0b14061850300aa0bac7df856905a2134a084c629017a158c32a86530d1e14d206fc0ab0132020206ec47f04260d8a06cc09b03d1035e00a819881ab06946a340cf8982131c3218edc819b190c06b4073856e0c941a58072819715d464740c58ac6154c4fd40bf926a154c49b40bd8c5243ea05dc6590e4102d62d484150a8102ce1f384150279024e0558099054d02160578081854e259203bc5d10a8501ce310804b064901b611e80bc80d3020450e888115321e34555404d8a46014c7f085d080970f541b340458a46150a01ecb2b17322baa01ac70d1f8e00d416c4015805a0052014ce4f0726395a00ac04b0322005402580290c3a0b5433086110cbe196430d81870122057403682450802084a015c42d137100a603b804b008a01341a2818d0062061404285f3008a01341a2801500ee012c0c38031066e0a0c0c68185010a02442a680290b4e190c2c58edd06ea17c403482d90056206c01e807280d30d1403b804b031a00540188185010a17c42d485a706ea190c76e87b1030e0cdc14182f701220c840ae80691fe2206c039cbe51fce0452034c0e906ea124c168807308f2202c05f80b309d601a404980cf11b902ce5e385f9084e18f44da406989d6024c067893b00d1024e0408aa680e7) (ReplayFast.packedGroup 6 0x42bc00a8319065e1f9c06584b513ee0374070836d13fa154c79d4069808a002c00a832f003a15342ba806900a60c6404984e30b5a01e41b281dd06a60d4429989f707fa021c0a680b3017d01e602280930b5a007401280150016014c857831900d215d42a6832f0fce27dc06e80e106da1bf41ac8f33003201e42a2821f1db5038624c8aee81bb3cf4784836d0219024e00e8045002a002c029831900d215d42a6832f01260d941a8837502d6040c29282d5007e08941558131017e033406dcb4b0b762d3a066c58d025a01e43ab8847018b16ec4bc40bf9e8e3d541cf8d4c81270c6419787e70a6627dc0498f3d016701e45f085bb0d1e25e432a4079903e2f245aa40538026008c01285a900a61c5c2f84069802a15d42a684b5126a24dc18c85a90a4615041a987e70266042463b903c808b002c00a832f003a01146088319069601a4059836503ba0d441aa8079028602fc06e80c5019902fe1978f591e12036c0704079926a24dc2a980788167002c022801d00d202cc05f40dd8f7e27d205fc015065e30443f3834b01fa02fc41089f513ce038c21684a5180502fe3f38c110696005419780bf01ba0db479d8f0101b7154c2b190ca817f005419780c51eb102ce00e87e7001601146088069002a02ca05ac51b0a8e245429740b3926e18a4084893506da02fc7b78be101b63f72034c045003a002c608834b002a0cbc2a680b3016a077407e810500160114608801d016a15dc1aa835103ba0d94059854d002a01a4066c0db01ba3f7c44b81bd09260332034c3650a9a304400a832f06963c2409b81bd0a6e1d643bf868f044a35341a88f4701fa0e7c2ee8068826f0d4c0018eb117d60fd41278dd4821b2bbc11b8a24816b00743f380b30a9a01140058c110696005419780fd016a041641089f513ce1954345842d0f7e1772071ca2114562b8205ac0b5003a01340058045182215dc3f380b30a9a0d2c00a832f01c63cf47808f3501b603742c2810512c2225a082c37f0c0a18cc32182f1020a08941688d3f025237da082c2d91d56093c0ae8dd081c702cc05a800b008a007460887e7002a0cbc1b680dd009a058488b83f881bb322464840b5802a0cbc05980b502e23fc406ac225003102d600e85770fce02cc00a832f06be035432180b50031035600e87e7032902d6011801f004a007411280b512a902ce2a6801d008a002c608801501660d9403c40b3802a00740058045182224dc2a687e702120db403cc9370c5224d45f0868f00d218a432a815112f101a64ba8654808b01a41a88079003a1f9c00a804d004a002c02280b3065e42bc06a80dd01c324c44fa40dd8ac6154c55e8653167a109c79b40d59e763d6445480e106da3242059c015017e02ca022c06900f2007402680250016011411e8717099a026c0e340b19a9a048c7224079803a002c034804d06a2005403c80b1002a0cbc00e800b0aee1f9c2a680b304b606f411280dd026e279c4e184a501a9037606d8160816300740058069009a0d443f3801500f215dc2d78025215e153419780030c66124c32782f10cce02cc07e810d037a089416881610162036c06e80e281b720e44bc85b3103d02c619780b301fa124c1bf847f016220844fa8d3b13cd02c609e80b10e9102ce06d8311062e20e43a48979030222145044079804a01e2042c1090792126c0594069803a01a400a832f020a000c042863302ed039604d896c810b021408280690016007400a87e702e20b54074817b01ca14f430a861306c503961978493004e02fc072417b802a0c6435a84b5065e05c479e8ff1099e280c42489f6810b00541978105000601a400e8633010a05de0b58290810b04140b88ff1010a08940c141718c462732042c01d0aee193c24987e70a9a041400a8023065e021400c8225078e02d2042c08501ca1ddc074862105a9041600e83530fce00540bb832f004e05c41e08493020905de1a9817b02ee00741a987e706be0f0400a8023065e124c3278105016a00620bbc35300d2002c00a8319096a0cbc35a8f471eaa0e4c79e4069804a002c00a806900f3011449e823c80db24dc0848935079218a428d84350c822ee45c9406980da01e400e83530fce01a4249853d0c861a4a034c06d003a0d4c3f383c1002a0cbc082802780d2009c79983a91e81041649b8109020a0db418883170e921ca4504406d80f20d4c0368183044a096a066c2d9019a1a4a036c07906a600743f3835f0046193c05a806c81cb24dc084893506da1dcc07240b5806a130404c88131909021649b810907921bec49a406d8c660f5c03c864f030a00741a987e706be004c00a84c1010a0b440368665167617dc0d040858046009406f8085190901e61a98079003902ae546830d148501f64b186370fda40dc3cb8821130218340c0406d87ae148c011802500da02ac08b807c80f31f9c2bb84c702e1002e00a832f003a002c026800300f2248400b835100961f342e4407980161e3c00e800b009a1084012835106ba311c3f38079016a05dc76e85750c2e0b542f085d30e0a20aa0bbc015063212d4012856106a2004c210832f013e3c042f085d3011a09ec6e8824b1e3d01e60058421002a01542e785d0809b01e41ac801680170054197801d0016013400187cd02ed05fe7a18f51073a3d5a025c5ab09c60ffc00b85230696)) (q (ReplayFast.packedGroup 6 0x1540c8807d0d7e021479683211f4e028431b833311da16ec4e2408590f61afc04287ed0f3a1a2c34c87970eb218dc28d8be10fba16e41c98546810b0b844854081804a074a02ac567010a015404040a18b563cb41908fa70b623c3a04fc1f50fdd02663f687951f4a18dc4608807021d0256277888881270ab44c94091878208cc2cf408d80021762045c51b0d9a1b646e4898880df01bc03e4087838a02f2042c015010301f425b8001111a1b9203ec2e7107501e62b186fa80ef0da41f7407390aa12c4426842706d60fc427584ef07da23c41dd4071870624d2037c01500a901b624f872280c7175c1fc406189a20b943b6405b85ce22da02cc0010a3d0156173800110a1014e00081e50356080a028c2e71169013602886a48097158c44b403f823e290201ec36d0f5100c624d895c805f13640cc401f870602d200ec6290e39006628d8548802f16ac05d400b860a081419a40099a963cec1d58f5280030074004800b0002137431982eb02a5000600e8015001218cc005832f005e0004177816d0c22187400180171dba0b541a98103098605e2000c0150012007426e863300160bac00c81cb0e1600bc048801f0aea19a476e861705aa03e4039855d029600b40de80e900620dd419785150ef6160401f80a1000200d61d883b71e6d007e1978319096a007c08187e709ea0112017c015003a002426e863300160bac18c807f096a0cbc01785ad05de05b40018089002e0f4488b8148805f0054004807f0032007426e863300160bac18c84b503461c2c0de832f06ea027c780810d005e0b54074809f0282034c3af86ab095a1142017c1cb09ba0aec1688062803f0dd426182b5014d006600e800909ba002c7f8861d0a4a185c76e8533002a18cc1758319096a0bbc1a382ab065e05040178ff10c4618cc30e861703720ae416c80ff0a4a0dd41b68eab1e02014c2f582471e3d002e00582b70f46007400a82c70011002e00e800909ba007c00b88df01d2003449380a3012a002c00a8319065e3f9c01a804b00fe0dec01e801880972e0c2e4832f096a1ad4058403d926e24d42a9803106fa012a00fc009007a01fc0118015065e007426e811b003e0b5435e86230556185c88b853f0c3215340258045923623aa00fc009007a01fc0058015065e00740748103005a01147f881bd0062022423985af003e195c0458055009a0d440ae83f880ab008c821811b065e052c01f815d0a2a0284013835300020edc1d28f40803f00541978009003a137401e807f005a011407481031fe206f401880890c66007c52882f10c9e146200fc01d001200f40228015065e01fc016800b01d2040c7f881bd0062022423985af0446009485785c904320a24011811b003e049428a826b07a21092022c009003a00f403f802d0206008c08d80250016005419782ab0c2e0b4429f854d008a0d2c06f9043031e0204057825f071e141402580f7009217240a580a102ba1ecc08c80bf06a61044000812300aa38f42658e148003350c6688ce71a8a328c068800080ab0164091869f00b6101a025c109126e24d41e4862b12310116004803d003a1874239800b0b5d00f600585c9002a0c6419784b50285002e00a832f0012007432c80551fe20b540de81c9039603a407c8103001611cc03f85ab06ea00c401e80171fc23f9c04a8035003100f600a832f003a015416a81030012002c7f8865908e616ac1ba807f0392148c03781bd01d200c4016803d042100fe72181232182352a01ec5ab06ea0352018c109126e0db4042400b803a015416a810301f23fc40e581c90cb200540048633008a191401880171fc22eb46f18071001500c632281031fe214cc00a80e9037a19643198715009601e401f866b206619543558fa50d1e04ec01884a3189203aa018c031189200f2005c5770015011600e805505aa03e47f881cb0392002402280171fc2249430f861300c1011600e80551fe20b5400a8103037a0cbc2bb80f5008a01b460883751e76027c25b807c80db04cc0cb4055803a188449280170026002426e805500d901ce154808d01820392038c4b500ee042449b82b50c6e02a4172899680db01c400e8621124a005c00982b90556005416c852501d201cc037806d005a0dd4197801880f30ad403e4071803a188449280170026002426e8055003a002403f8621124a005c00982b90aee014a02ac2d105761af40398b3b011a0264821405381ae180c06c8034808b0054029403f86220c5c50a403181562bc44ae8b1480170cbc15a84c302fd002600e800b0062007400582b70a7207243d1801500121b1402282fb065a071a004c00b003a0adc00487ad002e00fc60885230f4614e44b4865b002a18cc112857706ea01542608045148a01a60578c4e80ab11047a6405380aa00d40d3403f803a002c4b4803f019600540298733050e313a01fc00b003a18cc3ea800b003a00544b484c7007e0dd402982fb006a01c2029c00b056e00743d1804582ae0c1a01fc01d001600c42bb400b803a002c00b80151241002e00a801d008a05bc005806900a60c6425a8013003e0cbc03c836506a20d5401f853313ee021c4fe851b0aa603145c640879eb2154c4fe403f82d60d94081846313f20b5401f82ab02623f2404380db0b1a18a4066855303762d52043cf591e8e0e946a64079804a) (q (ReplayFast.packedGroup 6 0x1ae729812321823582033c00700ce01a603e8707117d019e00a801a808f21a417082e71082000441e40078036002433480150216001c431885d10b621041c180f1004a38242a98860800f0024334801b002a042c32b8493004e019c0038069063a011c4eb89bd00962742023c01b002a0024334810b004e195c033800700d20c74249804713f6271402589f0808f006c00a80090cd2042c013865700ce001c2498383004a38242ac89c917261cac39b858313c5009612680c9071e0e345b980af015a00941a781e903b6011c09183e9075232f2034c90b1206243c1c185590b7238245b98e1080cf19a400d8015004e002408586570926019c4858903113e157c1c1805d1c120324664406785be019c45840078012005408585cb222e0324003402781de03b44804007853a1fc40038083135a26d41c18e090aa626ca00dc0090092195c334853f092618d4013800100d20b8c4cd899910ae268c00d830080d322c441e8067917200a6457830107061cac39b84711165009e01382db1082242c480890307060c04395873700162112013c8fd133626644d18c3700370e0c395873708e22672005c90309e22412004c0090322006c0244009813a02bc26e80690a7e064430886170012002c39e84cd004e3f1c0338011038e0e1411f402780d214fc0c880af0c2e002400584cd09ba184439e809d004e0e14150888f0459009e034853f032202bc30b800900ea1d9c3d1400980d200a40c880ad0f8e0d3c04e80af00e6009c499896d041e1924035824d0011009e3e380c909ea009a03ac93312da129a039c0690a7e18440578029032202b460780010f8e0d3c334809d00e6009c1c680c9004a077c06b402783220844382802680e7027405780d9054d01a60c8804981021762014c19100d1006e024801b03220cba00dc049005214fc30b81910e960bec03982790506071c107848700361e8a024c0290a7e185c0c8804900ea0c1c18284cd04d6063c1e682750f46071c25340498f8e0f940c880290f8e0e3c02481db008a0f2449a8383113a2f7c65f40498f8e19a432b84930a7e0e3c0148189031e2df40c8814b0c6a03a40ae87a701ee03d40358049126901ae0b2811f1e820e946a2404984220d9402483c9021210d41c1844d0e561cdc23a8123022616fc65381471abe33ac2ac806b017209940b48d3105e6348a014d0c10a7e185c0a481311829009e0148027024224d449b8553019d052688b84dd1f92003c35e4131a22e1e2c26e816302e6031c7e4821b00221b1411582b312ed033e7068e09072613d4701409b9dba15742ba85cb0c2a033c7e3870504a9016e000805a80c304c40a480610c92053a030d0b90716026c3618f1902be018415186570bd61cf2098c1490d2214e43d18041026208ec44741318f4604c485c84c91a6e048c71b41318292026c09881511156031c36141518f460cf40a7d0b909920492098c149176e04c43d180e9056e05440fa88ab067a0cfc62d8767029e20f20a8c7a30a7201040a4809b1dbe0cf404d88ab21161b0a0a6c8670b72218a0a4c2fb065e05243d182b70035052617d806701361c0413c86c3090d026e04d82830e01026e0d58c310366183c04d864903ca06cc582409b9862026c106820703563a9a04dc14903ca0514008809b2115052669b82010356340a0a1cc61100e177a04bc28f0382159404b412b80021e8c85c8343041d030e3b4812906dd0206000806080bf1284816402980be02040148e5e81030e5c1ce8e4a80bf395c72883a91c8d011e023805f199614ec670405f876e0ec47254023802222ea001c0130cb6030c011800300be0cbc00a80810255008e32c8013004600947f983e7042d030e32d85d72116027482880c2828312a40824043808623cc1da839b19f904fe250813e827b21a40aa89ba82773b6c0fd8d3e826f06b40ea8001183502ae0558cc4811b023426841338a6209341fb412d838a07044888001117d00d619780028037013c080400d801a006a004c009006a35141d48d3e823f0edc1ce8d4081930e3c1c6809d01910466068838c812b0c7404a410f821e192a04ac4eb0129043e206839f07563d7a086c4eb20462e62082c7af20422e62026c5b9009903ae277842d01d503fe39d8cc481fb18fc72a88531e7d03e631e85f881eb05d430340e3885a038a075c50911ee3312072c5b90385038e2ac80b081c319d40f781fb14b5035606a896f09d9021618d808481bb18fc27780dc81bf0db436440dd886a142c4c8874f013f048412e408b8aca18f42dc808b0f02177c100809e81b731ac0f8873081831c4c3a680c081b3162c1ba40d592de3412069c0d314be253c67a40d3840207bc1038d0c81a307dc1ad40cd8ac624ea065c5ab013a0f4c435401f8b62007a062c1c5003d029e3bf87b7014d03062568099885a026200fc553003d02fe1b5878310a902ee0e2854e81530db405440b589de1a72059c63d0b72195437b8b8a816316e45c840a78b72029a055d10311e902a63148886814f1e8463040a388ce21aa042c1c50c520212050c19300cd02663e083be80e701a41354017802a159c02a8191002e12dc4b987ed0f2e1e743cf87590d961a5435782e100e623fa042c7ab064e02f200bc055010a005c412878500fa3cb40c39115066d005e042801710f60ccc25b8098810b) (ReplayFast.packedGroup 6 0xce428d804306360b2c0e28be7061e1d943b086b9059e0abc02f854d17ce1d8435981c50636275c28d81eb01ae03142fe854b0b820764360882710661b7c11c8ead04b202dc14a405f85be22f2021c7b10cae15d4032824d0586073c03e8042806300c41b2803701b6017c05584e70a32253426d837480bf1ec401b89d100be277206dc03106ca00dc32b854d0f6202c206cc85d019a217a058c5b9014223d43ab87591f4a1dfc0a140a193a203344f340318142406c00e8037019a02c401840d197161a243da40318c2a279c0c888e110c2270c18e8030816300dc2dc80b12035028601b87b10176274204ad0c108c900de01b801d0cae153404289f08123195c2ba80a0806f0054485401d806e025406c801d01e61ec442e814d0122406c30b80e905aa0344058c6350189007604a801d01b203b442d40958122007401b87b1032202544de89c9019a270204ac0f101b1024600e80d901e2271200ec0d90c5a00dc074901b0c2a1ec407d86190ea600744e98863136a27ec4f489df063a10ac222401da036185407484630cca1d4c30c846501f6036401b86350c26195c3d8801d06ca18b404a89d710ce26e40eb89e3063a10e47db89ff059a024204ac54d012a03344d640958b7218b421580b1012a400a06cc0372036185c07482d50cae153431a86150f62242c48785b901b218643a9890711fe102c50c40d9a036185c07482d5006e243c480901b0c2e0b5448587b1120601e44844037a036185c07482d50c6a195c3d8857501b2240c485889f12120e0c01b80db120100de32b8575203618543d8803681b3195c2ba80e9203618543d880d9006f1d4c232827d00ca00da06cd01b0c2203c4075858b01b103ae07889c3138a1ec44de89ab017e27040c880d981b2216a06dc49706da036a06ec58b121202fc47f40d9a036185c07482d5004d034648480f310c102be068819e80b702bc02d806a81af27ec1c189d6819f22f400fc2e3134d00764f381f91122005c16f88b4802f27a400b854f13d9005e00b89ef13d23b742ba829d0c6a190c4e7801d0b5a007c3cd401d82b227ac28e89b103f20dac18d801c819b1274075403f83da0024327803f019a01fc09481231be60fec71a40cd8c9e34d401fc07f007e033467c81e70c660f2c16882bb1972046c0908cce819b00041d581671d41021e28d8086816b158c05a8c6080bf10e427880ff00bd032e0778140817f154c05f406380ca018a057c647015d01de25980768193156426a40bd8ac61cfa05cc4ad137d00f62b5803c816b146c2dc87b70f721eec3ac86d9109d012e02589c0812304d4048813880eb236403a88fc815f005c02440ad86ca0272051c5630b7217ec34085dc813b158c3fc409b92262432035c64700d60122047ccc708de32ba03ec1bf113e071445b407585c6121a039c12d13ed014631f84350561006e024801b00a101a60248051802a01a201cc4db03260a7479685ad0322028c15f401b80022442004c007001200e44f7801b1122267c48382e3000222d201cc2e10072014200dc007001214fc30b801b06360c7c188890710be262c00087d305aa014c45a910d041e055c1a1830680730004483401b800e00244f4801513ce07fc28d8074801301f400486290072006c24f84ef01ba266403980590e5a40aa039c49f0c521e64815403985b60b8c039807d001218a418b8657092614fc72686430071002600489a100020b8c45b408b917a0004487401b80fa006c039408386761f6a040c99905c622ba03ec01500e602043148657092614fc3218083121601f44e9408380e6020429f86430106240c18d851b0aa6021a041c4ef00e602043148657092614fc308808b0aa60e0c05f80fd016a020c0e7808f113e22b4646858b1079023e16f81bf121a1444764408b89de001c03980810c52195c249853f0c86154c1c180bf01fa02d404185cb01923e0c288880f013626da041c9ff121e26e464680a510cd020632b84930a7e190c4e88015121218b403ec31b1c9901ce0248073002e016c035407380e624444fb89fd0a3604b418d80758aa602f2039c9f713fa146c02480070002014c45f808b0aaa280c09680bd063e0c440238995056e1e8c095815a80d7005c124402b884e00aa02ac99705b60b8c47f8001115900e648180011161006e003899b04ae323a004c90905b62682003c0070f8e006c40280070f8e01ac00d80490326002402a91170e0a3f1c5d480391022272c039819d0cbe198c03e4073800e1f1c035801b0092064c3828ba90012445c0398047010626ea02ac0070f8e01ac00d80490326002403a80070f8e01ac00d804900d2002402a84db0f8e05f450189f703161b9c27b80cb0fbe27945008251139501f626d811505de12b45008a03019a27da03ac047011e26ec041807300ea2ea427c8127025e10bc64b407580e62ea425c84f9085e32b40918da680e7204441b401b803601ae00387c7002a0122033c5bd0d5a0d1202ac29d0fe1009647f8843082d006e170800900aa2422003c00900ce000400380550491001e03380010012001c023891101da006c08582b513b227f42618383004a381a00dc009000e011c0338001122203b44ec89fd09b204641c1801b1c12154c4fb401b800e27f44ec83830942002426c8067000204641fd806b08ba084400d81930e09)))) (q (q (ReplayFast.packedGroup 6 0x8621680090a9a02641df874d02520b2a00ec7e906da030200cc011002e003c16d89a3006e00242a6807f097e27144e989f1038a24e200bc011001e0b844fe40138c5a300a008c00f05b6004400c802100fe005c0058023003a124c00980291161004e16d8023003a124c010807f063a03b40048575002627444ae89c2802700242a6851b0026275c4e480df0601004e18e8013015226f2009c31d0c5a19040094023804201fc00488d9133626642ba89a700f22682010c07f001212fc26c8043203623644cd86150aea11844d380ad134100660078017063a004416d862d0012006446c88910aea21cc4d34019801e005c07680110012002c00c802100be22da010c1b7001215342ba8021004500660088009001e00742498017063a18b400c8575004a27b402589e6804b038c4e480cb13c5006600b800b116a22bc06588b2802f003c008801700320094005862f00ea20f43ea88ad003a22d401384c111621dac06688bc804f109c0058075001e007424981b7115e03c408688b2804b18bc0048575004a009c3ea886110be219c0a680d919ba06dc42d4027803a124c00485750a9a009c0db802b014227d2015c031005626c44e7836b013900ae018802b0066028c4d6403386d602c2018c9ed13ae02fc4dc40278012153401389ed13ea27244dc851b0185009e004854d0176279c02689b2804b00242ba82db1122269c216863d0d06039200cc017002218bc00782db001201fc00c8575004a215c4d389a1133601ec250899706d621542c780c8804b002400880190aea01fc007801d097e0644430886710ba01e442d40198016009200bc011001e002c00b8019004b01d40c8883c803300242ba807f05b618b4012851b0032269c018809313ae12fc4e480f106da0142012c9a10322218200cc5b90c7a01fc00c80c51335006603f8191018a217200bc00f05b60064012899f13ce07fc00b40258022006400780090aea15344ab862d01c6008e03689f4804302ec0504019801e00242a6800b00da22da009c5b901a100460078049001215dc0088191008e0c7407682e113ee146c009804900d206444fb8805001215340398039027a1adc4c44013801215344ca89f700e60c3a008c00f05c227bc2598069001215dc0248f2d064203e427589e4801f242c007800b113e00240088907004615d4021807f0116242425f890300f22402008c0230016227c004854d0aea022c4848065085a146c3a687510eb21fa43458c331202252c04d88fe801f0044005889f0012012447e8575062a022c4848629001e21cc483400f80121534008804911fa24244858315004a003c25f807f09b225c4481811912b50046005889f00121534013800b113e00242a683390046191c2ba808b1216242405a863d0b72153c190887903220d1400c890705161b6421687810bc5003e0058009004200f4011889f00ae18bc2ba91170086022c48589090926193c0c6851b017a1c147e3818711fe004400780130066138c052807b0582058c29380e70c4900f644f80090a9a009e02488fd0aea022c4858909016a020c05340218016227c004854d0042012447e8575062a022c48589090c5202ca012c0a912010086010802380d6006a010c8410012002c44f822700ae15342ba91170086022c48589090926146c05e88ff09ea031c3788401068a16ac43b890d097e02e4480400b83d6305416f81eb00ea008c0c8890700d2010c24980210016009401388ff12120dac17f402783d601d4011819100d218bc16f87d511f6009c484400b89f6002c1c8402785be07ac03480a5121a162c04b890e8043017401082df03d601d40118191120e01a402184930012153425d8901004e23fc052890d121224ec01e8121023a0092013c54d00ee1c4c306890880430b7c0f5807500460644483818700d2010c23d81170042019c3548c2f01a900962168427121e162c47f402380d201d4021802305be002402e8027089e051401240279082153424984bd097e14541f289031202009c180808f0e621a5449783bc804b017416f8841063e008c0348075008601f425e84bf0a2a0f944818901004e0c0465a808f0e6a07bc65f86b1196614c4789802514c20fe203ec05d004601a403a80431fd601f425d8027196a07bc0e78cb280fb017416f8903121601f40e78383071e33f2011c06900ea010c011810b08ba116c0db84bf089e3fac0e690b5015e038201ac65b006901b618d808680cb12cc6fe4027804e216c078884080871ec400e80151206195c02180150aea007444f8657008600542ba801d00ca241c04881cf037e04fa032c043002a007401b901b0c22242406e884100da1f443a64043802a00744848031003a00dc2dc87b11206146c02189070706182434e88ff09ce3e72021c01d006e1ec4066890280630054487801d80ca010c01882c3203618543d8801d11c211945de809503ae13ec0fb838d021d007601880650f620214018806500860b0c00e80ab0322042c05b89f4815700c4032801d0f6202aa05bce0106da2722055c2c303ae13ec7078de9071a035c7be408593ae126c4e4406580ca195c00e805e80cb195c2ba82df116d017e2a680848087195c02f80430f6209342ba803713a20b0c1c181cf00fa128475d405f808600c44fa404386ca00c401b801d0cae153480d86350f62) (ReplayFast.packedGroup 4 0x140d74017800622d2008c0030c91003e0058001000622ca002c6330015000e00581eb00d2001400187a3056e0054007807f004207ac2508061097e00263b385390f46010415b80150fea0402002c1eb1829000e029800501a60054007807f0042000c00481eb054617ac2398f18800b005c007805303d6004425f801500fe008453081bd0102124c197863f09e200141e080190e1e006c09d807111c9001600a800f00fe008427884350c7e1e440f9809f0e81000e0f580350006005c278800480370da41ed4019802a007c0f582a3051e00fa008c015001e01fc01081eb203618540088c2309420182008c00f2036185c00a807f004207ac040849700c20b52007c00f003600740f58017019e00642758023036e13ec01082e303d6268c4d08383002202fc02e8055078216b426f80630266358a011c017001e00640f5801d019e00242a6800b01020d0417189a1132e37b406589a510ae19643e6402185c6266a00dc1eb05be01bc00d401d8baa07ac2bc800880330b8c4cf4017801e0b8c4ce4013802a0232008c4e91f3610e43208383093a0a32007c0150017004400588b90012005c008854d0aea27ec4f8801913d200744e2800f05b6268c01b849300420dac4da842d122612bc00940218012153401087130da61d6429b82c907e5)) (q (ReplayFast.packedGroup 3 0x62008c00121720492006c11b07f60aec16b4005802614e400a832f005a01fc00284bf003e00740924005802a14e400080110026000400a802d000614e4197807f004600347f8847309ba188c30b853f02ba00941978001000a1d0c2f582a2804b0004083857880470b5c15d811b0089003600a85390a56250c00686390076140c000832f1e3208f43a140218012007600a8001002100263d18015056e3fc40208009020205cc02782fb026e007200fc01f07f636b4231401f8026010c270802e803b016434881108007196c00190690c92022200dc1b70027016c009800a8013005415b80090f45001600281b88033) (q (ReplayFast.packedGroup 2 0x44010800107f600140064011800227840108003002a0494022819902061302003c015000d000e01080150006001e004832e800b0f9400340038026001403f80010692046c0018007a21a0112001c013000a000480b807f0692046c0088013000201fc002802d0006004c00084bf0692206c003864f0886) (ReplayFast.packedGroup 1 0x1600040018015002e001400d80810952001c0748105001d001e016801500120cbc01082d5008a0aec1394005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32135 : (runProg 6 (evenMask 217) (s32135,get4 s32135 0) p32135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h22 h27 h28 h36 h46 h54 h63 h64 h76 h80 h91 h94 h100 h104 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32135 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4360 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),(R (R Z5504 u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1976 u104 104),Z6292,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2946 57),Z7148,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u22 Z264 22),Z5010,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u71 Z1171 71),(R Z5640 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2232,Z6668,Z2232,Z2232⟩,⟨Z3322,Z7386,Z3322,Z3322⟩⟩,⟨⟨Z484,(R (R Z5317 u27 27) u91 91),Z484,Z484⟩,⟨(R Z1472 u61 61),Z5799,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6801 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3610,Z7652,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5418 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1768 36),Z5996,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2719,Z6883,Z2719,Z2719⟩,⟨Z3828,Z7829,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4603 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R Z5545 u114 114),Z1008,Z1008⟩,⟨(R u71 Z2022 71),(R Z6432 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7221,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z5077,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u86 86),Z5721,(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6720,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3415,Z7514,Z3415,Z3415⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5345,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1553,(R (R Z5824 u109 109) u114 114),Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6821,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3675,Z7699,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5437 u27 27) u91 91) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1826 36),Z6056,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2767,Z6909,Z2767,Z2767⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4937 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u86 86),Z5582,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u121 Z2123 121),Z6500,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7262,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z5111,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1282 u91 91),Z5748,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6742,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3500,Z7554,Z3500,Z3500⟩⟩,⟨⟨Z646,Z5375,Z646,Z646⟩,⟨(R (R Z1630 u16 16) u64 64),Z5847,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2630,Z6849,Z2630,Z2630⟩,⟨Z3737,(R Z7777 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u22 Z877 22),(R (R Z5466 u27 27) u91 91),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1871,Z6144,Z1871,Z1871⟩,⟨(R u63 Z2843 63),Z6976,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z3914 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4960 u27 27) u91 91) u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),Z5614,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z6596,Z2183,Z2183⟩,⟨(R u126 Z3198 126),(R Z7286 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5168 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5775 u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u126 Z2393 126),Z6763,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7605,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z693 80),(R Z5394 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1704 65),Z5898,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,Z6865,Z2677,Z2677⟩,⟨Z3783,Z7801,Z3783,Z3783⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5484 u27 27) u91 91) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1923 u109 109),Z6224,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7049,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4320 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4392 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z985 28),(R Z5513 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1986 7),Z6368,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),Z7156,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z5021 u109 109),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1177,Z5647,Z1177,Z1177⟩,⟨Z2237,(R Z6684 u104 104),Z2237,Z2237⟩,⟨Z3331,Z7490,Z3331,Z3331⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5321 u27 27) u91 91) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1497 u94 94),(R Z5804 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6805,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7659,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1813 u100 100),Z6008,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6888,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3832,(R Z7836 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z35,(R Z4636 u109 109),Z35,Z35⟩,⟨(R Z1017 u92 92),(R (R Z5561 u109 109) u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2042 36),Z6448,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7230,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5088 u27 27) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u86 86),(R Z5729 u109 109),(R Z1234 u86 86),(R Z1234 u86 86)⟩,⟨(R u12 Z2255 12),Z6725,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3428,Z7520,Z3428,Z3428⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5349,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1581,(R (R Z5829 u109 109) u115 115),Z1581,Z1581⟩,⟨Z2563,Z6825,Z2563,Z2563⟩,⟨Z3696,Z7708,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5441 u27 27) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1830 36),Z6080,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2800 126),Z6920,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1078 22),(R Z5600 u109 109),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2157 u46 46),(R Z6516 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u28 Z3080 28),Z7266,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5140 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1299 28),(R Z5756 u115 115),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2306,Z6746,Z2306,Z2306⟩,⟨Z3506,Z7564,Z3506,Z3506⟩⟩,⟨⟨(R Z651 u109 109),Z5379,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5854 u114 114) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6853,Z2635,Z2635⟩,⟨Z3756,(R Z7782 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z892,(R (R Z5470 u27 27) u91 91),Z892,Z892⟩,⟨Z1893,Z6160,Z1893,Z1893⟩,⟨(R (R Z2872 u115 115) u127 127),Z6986,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,Z4082⟩⟩,⟨⟨⟨Z194,(R (R Z4964 u27 27) u91 91),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5619 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z6620,Z2188,Z2188⟩,⟨(R u63 Z3228 63),Z7314,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z440,Z5175,Z440,Z440⟩,⟨(R u28 (R Z1416 u27 27) 28),(R Z5780 u115 115),(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2402,Z6771,Z2402,Z2402⟩,⟨Z3568,(R Z7613 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),Z5399,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1723 36),Z5918,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2681,Z6870,Z2681,Z2681⟩,⟨Z3789,(R Z7810 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R (R Z5489 u27 27) u91 91) u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1931,Z6245,Z1931,Z1931⟩,⟨Z2911,Z7089,Z2911,Z2911⟩,(R (R Z4332 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4524 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5517,Z989,Z989⟩,⟨(R u7 Z1993 7),Z6392,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z7172,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z298 u86 86),(R Z5037 u115 115),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1197 22),(R Z5711 u114 114),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2241,Z6708,Z2241,Z2241⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5325 u27 27) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u62 (R u22 Z1509 22) 62),Z5811,(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2481,Z6811,Z2481,Z2481⟩,⟨Z3649,Z7665,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5427 u27 27) u91 91),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1817 u115 115),Z6024,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2746,Z6893,Z2746,Z2746⟩,⟨Z3840,Z7849,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4686 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1022 u92 92),(R Z5566 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2054,Z6464,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7240,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5093 u27 27) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),Z5734,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z2259 36),Z6732,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3446,Z7538,Z3446,Z3446⟩⟩,⟨⟨Z599,(R Z5365 u109 109),Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5835 u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2583 u54 54),Z6832,(R Z2583 u54 54),(R Z2583 u54 54)⟩,⟨Z3712,Z7731,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5457 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1834 36),Z6100,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2825,(R Z6954 u104 104),Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4947 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 Z1084 22),Z5605,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2162 u46 46),Z6532,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7273 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z5145,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5762 u109 109) u114 114),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),Z6755,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,Z7576,Z3522,Z3522⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5384 u114 114),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5860 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6857,Z2668,Z2668⟩,⟨Z3761,(R Z7787 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R (R Z5475 u27 27) u91 91) u114 114),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1898,Z6184,Z1898,Z1898⟩,⟨(R (R Z2876 u115 115) u127 127),Z7001,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4976,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5625 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z6640,Z2210,Z2210⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7364,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5183 u115 115),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1455,Z5786,Z1455,Z1455⟩,⟨(R u63 Z2413 63),Z6775,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3585,Z7621,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z725 7),(R Z5405 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5956,Z1743,Z1743⟩,⟨(R u36 Z2685 36),(R Z6874 u104 104),(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3806,(R Z7818 u104 104),Z3806,Z3806⟩⟩,⟨⟨Z973,(R (R (R (R Z5494 u27 27) u91 91) u114 114) u115 115),Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),Z6264,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7122,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4342 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4566 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R Z5534 u109 109),Z1000,Z1000⟩,⟨(R u71 Z2016 71),Z6416,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z7185,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5045 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,Z5715,Z1217,Z1217⟩,⟨Z2245,Z6715,Z2245,Z2245⟩,⟨Z3385,(R Z7507 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z541 u76 76),Z5341,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1516 62),(R Z5819 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6815,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3658,Z7674,Z3658,Z3658⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5433 u27 27) u91 91),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u36 Z1822 36),Z6036,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2757,Z6897,Z2757,Z2757⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R Z5577 u115 115),Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z6480,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7247,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5097 u27 27) u91 91) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5740 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,Z6737,Z2269,Z2269⟩,⟨Z3456,(R Z7547 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z621,Z5370,Z621,Z621⟩,⟨Z1606,(R Z5841 u114 114),Z1606,Z1606⟩,⟨Z2619,Z6836,Z2619,Z2619⟩,⟨Z3719,Z7772,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5461 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1838 36),Z6120,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2830 63),Z6963,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4955 u27 27) u91 91),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R u22 Z1098 22) u54 54),Z5610,(R (R u22 Z1098 22) u54 54),(R (R u22 Z1098 22) u54 54)⟩,⟨Z2173,(R Z6584 u104 104),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7278 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5152 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5769 u115 115),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2386 126),(R Z6759 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z7587,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z680 80),(R Z5390 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),Z5869,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2672 36),Z6861,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3776,Z7796,Z3776,Z3776⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5479 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1919 u109 109),Z6204,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2885,Z7037,Z2885,Z2885⟩,Z4298⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4989,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5630 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,(R Z6656 u104 104),Z2220,Z2220⟩,⟨Z3318,Z7380,Z3318,Z3318⟩⟩,⟨⟨Z472,Z5190,Z472,Z472⟩,⟨Z1464,(R Z5793 u109 109),Z1464,Z1464⟩,⟨Z2434,Z6795,Z2434,Z2434⟩,⟨Z3594,Z7634,Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5410 u115 115),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5976,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6878,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3824,(R Z7824 u104 104),Z3824,Z3824⟩⟩,⟨⟨Z977,(R (R (R Z5499 u27 27) u91 91) u115 115),Z977,Z977⟩,⟨(R Z1972 u104 104),(R Z6276 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2936 57),Z7139,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4350 u27 27) u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4362 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R (R Z5506 u27 27) u91 91),Z982,Z982⟩,⟨Z1977,Z6352,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7150,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u22 Z267 22),(R Z5015 u114 114),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1172 71),(R Z5641 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z6672,Z2233,Z2233⟩,⟨Z3323,Z7392,Z3323,Z3323⟩⟩,⟨⟨Z485,(R (R Z5318 u27 27) u91 91),Z485,Z485⟩,⟨Z1485,Z5800,Z1485,Z1485⟩,⟨(R Z2452 u127 127),Z6802,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3611,Z7654,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5420 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1773 36),Z6000,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2731,Z6884,Z2731,Z2731⟩,⟨Z3829,Z7830,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z5548,Z1009,Z1009⟩,⟨(R u71 Z2023 71),Z6436,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7222 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z5078,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u86 86),(R (R Z5726 u109 109) u114 114),(R Z1230 u86 86),(R Z1230 u86 86)⟩,⟨(R u12 Z2252 12),Z6722,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5346 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u63 Z1557 63),(R (R Z5825 u109 109) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2550 121),Z6822,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3677,Z7701,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5438 u27 27) u91 91) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),Z6060,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2769,Z6911,Z2769,Z2769⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),Z5584,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u109 109),Z6504,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3047 121),Z7263,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5112,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1288,Z5750,Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6743 u104 104),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3501,(R Z7557 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u109 109),(R Z5376 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1640 80),Z5848,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2631,Z6850,Z2631,Z2631⟩,⟨Z3738,Z7778,Z3738,Z3738⟩⟩,⟨⟨Z879,(R (R (R Z5467 u27 27) u91 91) u114 114),Z879,Z879⟩,⟨Z1879,Z6146,Z1879,Z1879⟩,⟨Z2848,Z6978,Z2848,Z2848⟩,Z4058⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4961 u27 27) u91 91) u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1135 7),Z5615,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z6600,Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z7287,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5169 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5776 u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u126 Z2394 126),Z6767,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,(R Z7607 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R Z703 u94 94),(R Z5395 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z5902,Z1706,Z1706⟩,⟨(R u36 Z2678 36),Z6866,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3784,Z7806,Z3784,Z3784⟩⟩,⟨⟨(R Z966 u115 115),(R (R (R Z5485 u27 27) u91 91) u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1924,Z6232,Z1924,Z1924⟩,⟨(R (R Z2904 u54 54) u64 64),Z7062,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4326 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4408,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,Z5514,Z986,Z986⟩,⟨(R u7 Z1987 7),Z6376,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7158 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,(R (R Z5030 u109 109) u114 114),Z295,Z295⟩,⟨Z1182,Z5648,Z1182,Z1182⟩,⟨Z2238,(R Z6688 u104 104),Z2238,Z2238⟩,⟨Z3335,Z7493,Z3335,Z3335⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5322 u27 27) u91 91) u115 115),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1498 u94 94),(R Z5805 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6806,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3620,Z7660,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5424 u27 27) u91 91),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6012 u104 104),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6889,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,(R Z7844 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4674 u114 114) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1018 u92 92),(R Z5562 u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2044,Z6452,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7232,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5089 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5730 u109 109),Z1235,Z1235⟩,⟨(R u36 Z2256 36),(R Z6726 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3441,Z7531,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z561 12),Z5350,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1582,(R (R Z5830 u109 109) u115 115),Z1582,Z1582⟩,⟨Z2576,Z6827,Z2576,Z2576⟩,⟨Z3707,(R Z7713 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5454 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),(R Z6084 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2806 126),Z6926,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4944 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1079 22),Z5601,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2159 u46 46),Z6520,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u28 Z3091 28),(R Z7267 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5141,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 Z1300 28),Z5757,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,⟨Z3517,Z7565,Z3517,Z3517⟩⟩,⟨⟨Z652,Z5380,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5855 u114 114) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z6854,Z2637,Z2637⟩,⟨Z3758,Z7783,Z3758,Z3758⟩⟩,⟨⟨Z904,(R (R Z5471 u27 27) u91 91),Z904,Z904⟩,⟨Z1894,Z6168,Z1894,Z1894⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z6987 u104 104),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4966,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5621,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨(R u63 Z3229 63),Z7326,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z450,(R (R Z5178 u114 114) u115 115),Z450,Z450⟩,⟨Z1447,(R Z5781 u115 115),Z1447,Z1447⟩,⟨(R u63 Z2404 63),Z6772,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3570,Z7614,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),Z5401,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1724 36),Z5926,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2682 36),Z6871,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3801,(R Z7811 u104 104),Z3801,Z3801⟩⟩,⟨⟨Z970,(R (R Z5490 u27 27) u91 91),Z970,Z970⟩,⟨Z1937,Z6248,Z1937,Z1937⟩,⟨Z2917,Z7101,Z2917,Z2917⟩,(R (R Z4334 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4530 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z990 28),Z5518,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1995 7),Z6400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7176,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z5038,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u22 Z1198 22),(R Z5712 u115 115),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2242,Z6712,Z2242,Z2242⟩,⟨Z3376,Z7500,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z497 12),Z5327,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 Z1510 62),Z5812,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u80 Z2484 80),Z6812,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3653,Z7667,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5428 u27 27) u91 91),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1819 36),Z6028,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2748,Z6894,Z2748,Z2748⟩,⟨Z3854,Z7850,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4693 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5568,Z1023,Z1023⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7242,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z334,(R (R (R Z5094 u27 27) u91 91) u109 109),Z334,Z334⟩,⟨(R u57 Z1253 57),Z5736,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6734,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3447,Z7539,Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z5367 u114 114),Z609,Z609⟩,⟨(R Z1603 u127 127),(R (R Z5838 u114 114) u115 115),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2584,Z6833,Z2584,Z2584⟩,⟨Z3713,Z7769,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5458 u27 27) u91 91) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1835 36),Z6104,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2826,Z6955,Z2826,Z2826⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1087 22),Z5606,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2163,Z6572,Z2163,Z2163⟩,⟨(R (R Z3120 u92 92) u128 128),Z7274,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5149 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5764 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6756,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,Z7582,Z3524,Z3524⟩⟩,⟨⟨(R Z677 u46 46),Z5386,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),(R Z5863 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2669 36),(R Z6858 u104 104),(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3762,(R Z7789 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5476 u27 27) u91 91) u115 115),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1900,Z6188,Z1900,Z1900⟩,⟨(R (R Z2877 u115 115) u127 127),Z7003,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R (R Z4256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4981,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5626 u109 109) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7367,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R Z5184 u115 115),Z459,Z459⟩,⟨Z1458,(R (R Z5790 u109 109) u114 114),Z1458,Z1458⟩,⟨(R u63 Z2417 63),Z6777,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3587,(R Z7623 u104 104),Z3587,Z3587⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5406 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u36 Z2686 36),(R Z6875 u104 104),(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3808,Z7820,Z3808,Z3808⟩⟩,⟨⟨Z974,(R (R (R Z5495 u27 27) u91 91) u114 114),Z974,Z974⟩,⟨Z1957,Z6268,Z1957,Z1957⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7123 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R (R Z4344 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4570 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z5538,Z1002,Z1002⟩,⟨(R u71 Z2018 71),Z6420,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z7209,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5047 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1225,(R Z5717 u109 109),Z1225,Z1225⟩,⟨(R u12 Z2246 12),Z6717,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3386,Z7508,Z3386,Z3386⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5342,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u62 (R u22 Z1518 22) 62),(R Z5820 u109 109),(R u62 (R u22 Z1518 22) 62),(R u62 (R u22 Z1518 22) 62)⟩,⟨(R u57 Z2509 57),Z6816,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7683,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5434 u27 27) u91 91),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u36 Z1823 36),Z6040,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2758,Z6898,Z2758,Z2758⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4905,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R Z5578 u115 115),Z1067,Z1067⟩,⟨(R u121 Z2112 121),Z6484,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z7258,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5098 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5741 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z6739,Z2271,Z2271⟩,⟨Z3458,Z7548,Z3458,Z3458⟩⟩,⟨⟨Z623,Z5371,Z623,Z623⟩,⟨(R u28 Z1607 28),(R Z5843 u115 115),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2620,Z6837,Z2620,Z2620⟩,⟨Z3722,Z7774,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5462 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1839 36),Z6124,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u63 Z2836 63),Z6965,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4956 u27 27) u91 91),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R u22 Z1101 22) u54 54),(R Z5611 u114 114),(R (R u22 Z1101 22) u54 54),(R (R u22 Z1101 22) u54 54)⟩,⟨Z2175,Z6585,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7283 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5163,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5770,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u126 Z2388 126),Z6760,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7597,Z3534,Z3534⟩⟩,⟨⟨Z685,(R (R Z5391 u109 109) u114 114),Z685,Z685⟩,⟨(R u65 Z1700 65),Z5874,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2674 36),Z6862,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3778,(R Z7798 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z940,(R (R (R Z5481 u27 27) u91 91) u109 109),Z940,Z940⟩,⟨Z1920,Z6208,Z1920,Z1920⟩,⟨Z2888,Z7044,Z2888,Z2888⟩,(R (R Z4313 u27 27) u91 91)⟩⟩,⟨⟨⟨Z247,(R Z5004 u109 109),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5635,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,Z6660,Z2222,Z2222⟩,⟨Z3319,(R Z7383 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R Z5313 u27 27) u91 91),Z473,Z473⟩,⟨(R Z1469 u61 61),(R Z5794 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6798,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3596,Z7637,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),Z5412,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5980,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6879,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3825,(R Z7825 u104 104),Z3825,Z3825⟩⟩,⟨⟨(R u28 Z978 28),(R (R (R Z5500 u27 27) u91 91) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1973 u104 104),Z6280,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2939 57),Z7145,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4354 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4364 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z5510,Z983,Z983⟩,⟨(R u7 Z1981 7),Z6356,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7153 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z269,Z5017,Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5643 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,(R Z6676 u104 104),Z2235,Z2235⟩,⟨Z3326,Z7393,Z3326,Z3326⟩⟩,⟨⟨Z486,(R (R (R Z5319 u27 27) u91 91) u109 109),Z486,Z486⟩,⟨(R Z1495 u94 94),(R (R Z5802 u114 114) u115 115),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6803,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3613,Z7656,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5421 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z6004,Z1791,Z1791⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,⟨Z3830,Z7831,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4627 u109 109) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1012,Z5549,Z1012,Z1012⟩,⟨(R Z2024 u104 104),Z6440,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2964 121),Z7227,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5080 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u86 86),(R (R Z5727 u109 109) u115 115),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u36 Z2253 36),Z6723,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3425,(R Z7517 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z555 12),(R Z5347 u115 115),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u63 Z1569 63),(R (R Z5826 u109 109) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2551 121),Z6823,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7705,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5439 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1828 36),Z6068,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2770,(R Z6912 u104 104),Z2770,Z2770⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4941,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5598,Z1075,Z1075⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨(R (R (R Z3069 u91 91) u115 115) u127 127),Z7264,(R (R (R Z3069 u91 91) u115 115) u127 127),(R (R (R Z3069 u91 91) u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z5138,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1291 28),(R Z5753 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6744,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3503,(R Z7558 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u109 109),(R Z5377 u115 115),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5850,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2632,(R Z6851 u104 104),Z2632,Z2632⟩,⟨Z3739,Z7780,Z3739,Z3739⟩⟩,⟨⟨(R u22 Z882 22),(R (R (R Z5468 u27 27) u91 91) u115 115),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨Z2854,Z6980,Z2854,Z2854⟩,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4962 u27 27) u91 91),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1137 7),(R Z5617 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6604,Z2186,Z2186⟩,⟨(R u126 Z3207 126),Z7288,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5173 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5777 u114 114),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2396 u109 109),Z6768,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3564,Z7608,Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z5397 u114 114),Z705,Z705⟩,⟨Z1712,Z5906,Z1712,Z1712⟩,⟨Z2679,Z6867,Z2679,Z2679⟩,⟨Z3786,(R Z7808 u104 104),Z3786,Z3786⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1925,Z6240,Z1925,Z1925⟩,⟨Z2905,Z7087,Z2905,Z2905⟩,(R (R Z4328 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4445 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z987 28),(R Z5515 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z6380,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z7165 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z5032 u109 109),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1194 22),Z5650,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2239,Z6692,Z2239,Z2239⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5323 u27 27) u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u62 Z1504 62),(R Z5807 u115 115),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6807,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3644,Z7661,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6016,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6890,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3835,(R Z7846 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4678 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),(R Z5563 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2047 36),Z6457,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7233 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5091 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5732 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6727,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3443,Z7533,Z3443,Z3443⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5363,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1600 u91 91),(R Z5832 u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2581 u54 54),Z6828,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3708,Z7720,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5455 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1832 36),Z6088,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2812 126),Z6950,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1081 22),(R Z5602 u114 114),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2160,Z6524,Z2160,Z2160⟩,⟨(R Z3092 u64 64),Z7268,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R Z5142 u114 114),Z387,Z387⟩,⟨(R u28 Z1302 28),Z5758,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,Z6752,Z2313,Z2313⟩,⟨Z3519,Z7567,Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z5382 u109 109),Z657,Z657⟩,⟨(R u1 Z1677 1),(R Z5857 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2666,Z6855,Z2666,Z2666⟩,⟨Z3759,Z7784,Z3759,Z3759⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5473 u27 27) u91 91) u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1895,Z6172,Z1895,Z1895⟩,⟨(R Z2874 u115 115),Z6988,(R Z2874 u115 115),(R Z2874 u115 115)⟩,Z4126⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4973 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5622,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z6632,Z2198,Z2198⟩,⟨(R u63 Z3230 63),Z7337,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5180 u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1449,Z5783,Z1449,Z1449⟩,⟨Z2405,Z6773,Z2405,Z2405⟩,⟨Z3581,(R Z7618 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5403 u114 114) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1726 36),(R Z5934 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2683 36),Z6872,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3803,Z7813,Z3803,Z3803⟩⟩,⟨⟨Z971,(R (R Z5491 u27 27) u91 91),Z971,Z971⟩,⟨(R (R Z1945 u46 46) u54 54),Z6252,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7107,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4336 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z5519,Z997,Z997⟩,⟨(R u7 Z1996 7),Z6404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7179,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5042 u114 114) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,Z5713,Z1207,Z1207⟩,⟨Z2243,Z6713,Z2243,Z2243⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩,⟨⟨(R Z519 u27 27),(R Z5332 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u62 Z1513 62),Z5814,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u80 Z2487 80),(R Z6813 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3654,(R Z7668 u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5429 u27 27) u91 91),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u36 Z1820 36),Z6030,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2749,Z6895,Z2749,Z2749⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4694 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1027 22),Z5569,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u57 Z2086 57),Z6472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z7243 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5095 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R (R Z5738 u114 114) u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u12 Z2261 12),Z6735,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3449,(R Z7541 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z615,(R Z5368 u115 115),Z615,Z615⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5839 u114 114),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2585 u54 54),(R Z6834 u104 104),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3715,Z7770,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5459 u27 27) u91 91) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),Z6108,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2827 63),Z6956,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1088 22),Z5608,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2166,Z6576,Z2166,Z2166⟩,⟨(R Z3121 u92 92),Z7275,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z405 1),Z5150,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5766 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3527,Z7584,Z3527,Z3527⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5387,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5864 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,Z6859,Z2670,Z2670⟩,⟨Z3763,(R Z7790 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z5477 u27 27) u91 91),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1903,Z6192,Z1903,Z1903⟩,⟨Z2878,Z7008,Z2878,Z2878⟩,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4983 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5628 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,Z6648,Z2213,Z2213⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7371,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z460,(R Z5185 u115 115),Z460,Z460⟩,⟨Z1459,(R (R Z5791 u109 109) u115 115),Z1459,Z1459⟩,⟨Z2423,Z6793,Z2423,Z2423⟩,⟨Z3589,Z7628,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5408 u115 115),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5964,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2710,(R Z6876 u104 104),Z2710,Z2710⟩,⟨Z3821,Z7822,Z3821,Z3821⟩⟩,⟨⟨(R u28 Z975 28),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R (R Z2930 u104 104) u128 128),Z7127,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R (R (R Z4346 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z5540,Z1003,Z1003⟩,⟨(R u71 Z2019 71),Z6424,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z7215,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5049 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1226,(R Z5719 u114 114),Z1226,Z1226⟩,⟨(R u36 Z2247 36),Z6718,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3388,Z7510,Z3388,Z3388⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5343,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u62 Z1519 62),(R Z5821 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2512 57),Z6817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,Z7686,Z3670,Z3670⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5435 u27 27) u91 91) u109 109),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u36 Z1824 36),Z6048,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2761,Z6899,Z2761,Z2761⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4906 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u86 86),(R Z5579 u115 115),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2117 121),Z6488,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7259,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5099 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5744 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,Z6740,Z2274,Z2274⟩,⟨Z3491,Z7549,Z3491,Z3491⟩⟩,⟨⟨Z625,Z5373,Z625,Z625⟩,⟨(R u28 Z1611 28),(R Z5844 u115 115),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2623,Z6838,Z2623,Z2623⟩,⟨Z3733,Z7775,Z3733,Z3733⟩⟩,⟨⟨Z864,(R (R Z5464 u27 27) u91 91),Z864,Z864⟩,⟨(R u36 Z1842 36),Z6128,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u63 Z2839 63),(R Z6966 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4957 u27 27) u91 91),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R u22 Z1102 22) u54 54),(R Z5612 u115 115),(R (R u22 Z1102 22) u54 54),(R (R u22 Z1102 22) u54 54)⟩,⟨Z2177,Z6588,Z2177,Z2177⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7284 u104 104),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5166 u109 109) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1407 28),Z5772,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2390 126),Z6761,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z7599,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5392 u109 109) u115 115),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),Z5878,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,Z6863,Z2675,Z2675⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1921 u109 109),Z6212,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7046,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4316 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u22 Z259 22),(R Z5007 u115 115),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u71 Z1167 71),(R (R Z5638 u114 114) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,Z6661,Z2223,Z2223⟩,⟨Z3320,Z7384,Z3320,Z3320⟩⟩,⟨⟨Z476,(R (R Z5314 u27 27) u91 91),Z476,Z476⟩,⟨(R Z1470 u61 61),(R Z5796 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2449 u109 109),Z6799,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3608,Z7639,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z745 71),Z5413,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5984,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6880,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3826,Z7827,Z3826,Z3826⟩⟩,⟨⟨(R u28 Z979 28),(R (R (R Z5501 u27 27) u91 91) u115 115),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1974 u104 104),Z6284,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2940 57),Z7146,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4356 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4390 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z984 28),Z5511,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z6360,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z7154,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z288,Z5019,Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5644 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,(R Z6680 u104 104),Z2236,Z2236⟩,⟨Z3328,Z7489,Z3328,Z3328⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5320 u27 27) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5803 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z6804,Z2454,Z2454⟩,⟨Z3615,Z7658,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5422 u27 27) u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1802,Z6006,Z1802,Z1802⟩,⟨Z2738,Z6887,Z2738,Z2738⟩,⟨Z3831,(R Z7834 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4633 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1015,(R (R Z5560 u109 109) u114 114),Z1015,Z1015⟩,⟨(R u36 Z2041 36),Z6444,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7229,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5083 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u86 86),(R Z5728 u109 109),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2254,Z6724,Z2254,Z2254⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5348,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R Z1574 u27 27),(R (R Z5828 u109 109) u115 115),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6824 u104 104),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3691,(R Z7707 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5440 u27 27) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1829 36),Z6076,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2771,Z6913,Z2771,Z2771⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1077 22),Z5599,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2145,Z6512,Z2145,Z2145⟩,⟨Z3071,Z7265,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5139,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1294,Z5754,Z1294,Z1294⟩,⟨(R (R Z2294 u76 76) u100 100),Z6745,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3505,Z7562,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u109 109),Z5378,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1659,(R (R Z5853 u114 114) u115 115),Z1659,Z1659⟩,⟨Z2634,Z6852,Z2634,Z2634⟩,⟨Z3752,Z7781,Z3752,Z3752⟩⟩,⟨⟨Z888,(R (R Z5469 u27 27) u91 91),Z888,Z888⟩,⟨Z1888,(R Z6152 u104 104),Z1888,Z1888⟩,⟨Z2855,Z6983,Z2855,Z2855⟩,(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4963 u27 27) u91 91),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),Z5618,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,(R Z6612 u104 104),Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7291,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z5174,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5779 u115 115),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2401,Z6770,Z2401,Z2401⟩,⟨Z3566,Z7612,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z5398 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,Z5910,Z1720,Z1720⟩,⟨(R u36 Z2680 36),(R Z6869 u104 104),(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3787,(R Z7809 u104 104),Z3787,Z3787⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R (R Z5488 u27 27) u91 91) u114 114),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1928,Z6244,Z1928,Z1928⟩,⟨Z2908,Z7088,Z2908,Z2908⟩,(R (R Z4330 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z988 28),(R Z5516 u115 115),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1992 7),(R Z6384 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7167,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z297 u86 86),(R Z5036 u114 114),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u22 Z1195 22),Z5710,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2240,Z6700,Z2240,Z2240⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩,⟨⟨Z491,(R (R Z5324 u27 27) u91 91),Z491,Z491⟩,⟨(R u62 Z1507 62),(R Z5809 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6810,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3645,(R Z7662 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5426 u27 27) u91 91) u115 115),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6020,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6892,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3837,(R Z7847 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4682 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1021 u92 92),(R Z5564 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2048 36),Z6460,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7234,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5092 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R Z5733 u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2258 12),Z6731,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3445,Z7535,Z3445,Z3445⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5364,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5833 u109 109),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2582 u54 54),Z6831,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3710,(R Z7723 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1833 36),Z6092,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2821 u86 86) u114 114),Z6953,(R (R Z2821 u86 86) u114 114),(R (R Z2821 u86 86) u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 Z1082 22),Z5604,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2161 u46 46),Z6528,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3105,Z7270,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z392 1),Z5144,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5759,Z1313,Z1313⟩,⟨(R (R Z2316 u46 46) u61 61),Z6753,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5383,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5858 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2667,Z6856,Z2667,Z2667⟩,⟨Z3760,Z7785,Z3760,Z3760⟩⟩,⟨⟨(R (R Z912 u86 86) u114 114),(R (R Z5474 u27 27) u91 91),(R (R Z912 u86 86) u114 114),(R (R Z912 u86 86) u114 114)⟩,⟨Z1897,Z6180,Z1897,Z1897⟩,⟨(R Z2875 u127 127),Z6990,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4975,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5623,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z6636 u104 104),Z2207,Z2207⟩,⟨(R u63 Z3231 63),Z7347,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5181 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1450,Z5784,Z1450,Z1450⟩,⟨(R u63 Z2407 63),(R Z6774 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3583,Z7619,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z723 7),(R Z5404 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5942,Z1729,Z1729⟩,⟨Z2684,Z6873,Z2684,Z2684⟩,⟨Z3805,Z7817,Z3805,Z3805⟩⟩,⟨⟨(R u28 Z972 28),(R (R Z5492 u27 27) u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6260,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2926 u128 128),Z7112,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R (R Z4340 u27 27) u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4562,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5532,Z999,Z999⟩,⟨(R u7 Z1997 7),Z6408,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7182,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5043 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1213,Z5714,Z1213,Z1213⟩,⟨(R u36 Z2244 36),Z6714,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5335 u115 115),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R (R Z5817 u109 109) u114 114),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R u80 Z2493 80),Z6814,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3656,(R Z7673 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5432 u27 27) u91 91),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u36 Z1821 36),Z6032,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2751,(R Z6896 u104 104),Z2751,Z2751⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4702 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1032 22),(R Z5575 u114 114),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u57 Z2089 57),(R Z6476 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7244,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5739 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6736,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3454,Z7545,Z3454,Z3454⟩⟩,⟨⟨Z620,Z5369,Z620,Z620⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5840 u114 114),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2586 u54 54),Z6835,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3716,(R Z7771 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5460 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1837 36),Z6116,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2829,Z6957,Z2829,Z2829⟩,Z3882⟩⟩,⟨⟨⟨Z141,(R (R Z4953 u27 27) u91 91),Z141,Z141⟩,⟨(R u22 Z1093 22),(R Z5609 u109 109),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2167,Z6580,Z2167,Z2167⟩,⟨(R (R Z3123 u92 92) u128 128),Z7276,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5151 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R Z5768 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2321 u61 61),Z6758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3528,Z7586,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z679 80),Z5388,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1695 65),(R Z5866 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z6860,Z2671,Z2671⟩,⟨Z3775,Z7792,Z3775,Z3775⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),(R (R Z5478 u27 27) u91 91),(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z1909,Z6200,Z1909,Z1909⟩,⟨Z2884,(R Z7022 u104 104),Z2884,Z2884⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4987,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5629 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,Z6652,Z2217,Z2217⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7377,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z465,Z5187,Z465,Z465⟩,⟨Z1461,(R Z5792 u109 109),Z1461,Z1461⟩,⟨Z2432,Z6794,Z2432,Z2432⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5409 u115 115),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1760 u100 100),Z5968,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z6877 u104 104),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3823,(R Z7823 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z976,(R (R (R Z5497 u27 27) u91 91) u114 114),Z976,Z976⟩,⟨(R Z1971 u104 104),Z6272,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2933 57),Z7137,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4348 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4598 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,Z5544,Z1006,Z1006⟩,⟨(R u71 Z2021 71),Z6428,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7219,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5073 u27 27) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R Z5720 u115 115),Z1228,Z1228⟩,⟨(R u12 Z2249 12),Z6719,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3390,Z7513,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z548 12),(R Z5344 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 (R u22 Z1520 22) 62),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R u57 Z2518 57),Z6818,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,Z7697,Z3672,Z3672⟩⟩,⟨⟨Z811,(R (R Z5436 u27 27) u91 91),Z811,Z811⟩,⟨(R u36 Z1825 36),Z6052,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2766,Z6900,Z2766,Z2766⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4915 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),Z5581,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),Z6492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7261,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5100 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5745 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2280,Z6741,Z2280,Z2280⟩,⟨Z3498,(R Z7552 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z628,(R Z5374 u109 109),Z628,Z628⟩,⟨(R u28 Z1617 28),(R Z5845 u115 115),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩,⟨Z3735,Z7776,Z3735,Z3735⟩⟩,⟨⟨(R u22 Z875 22),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u36 Z1844 36),Z6136,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u63 Z2840 63),Z6973,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3886⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4959 u27 27) u91 91),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z5613,Z1129,Z1129⟩,⟨Z2180,Z6592,Z2180,Z2180⟩,⟨(R u126 Z3197 126),(R Z7285 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5167 u109 109) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5774 u114 114) u115 115),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u126 Z2391 126),Z6762,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,Z7601,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z691 80),(R Z5393 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1703 65),Z5890,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2676 36),(R Z6864 u104 104),(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3782,Z7800,Z3782,Z3782⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1922 u109 109),(R Z6216 u104 104),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7048 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4318 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z5008,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u71 Z1169 71),(R Z5639 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩,⟨⟨Z483,(R (R Z5316 u27 27) u91 91),Z483,Z483⟩,⟨(R Z1471 u61 61),Z5798,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6800,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3609,Z7641,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),Z5415,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5988,Z1765,Z1765⟩,⟨(R (R Z2718 u100 100) u114 114),Z6881,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3827,Z7828,Z3827,Z3827⟩⟩,⟨⟨Z980,(R (R Z5503 u27 27) u91 91),Z980,Z980⟩,⟨Z1975,Z6288,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z7147 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4358 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32135 ok32135)
